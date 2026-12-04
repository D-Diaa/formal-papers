module

public import PaperLib.Analysis.HarmonicAnalysis.CoifmanWeiss.GroupConvolution
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.MeasureTheory.Group.TypeTags

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.MeasureTheory.Function.Lp.Adjoint
import TauCeti.MeasureTheory.Group.Inversion

/-!
# Coifman–de Guzman Dyadic Mollifier Criterion on Compact Doubling Groups

This module establishes the Coifman–de Guzman dyadic mollifier criterion for left-invariant
singular integral operators on compact doubling groups $(G, \rho, \mu_{\mathrm{Haar}})$, proving
weak-type $(1, 1)$, strong-type $(p, p)$ ($1 < p < \infty$), unique bounded $L^p$ extension, and
$L^\infty \to \mathrm{BMO}$ ball mean-oscillation estimates with linear dependence on
$\|T\|_{L^2 \to L^2} + \sqrt{C_{\mathrm{cdg}}}$.

## Main definitions

* `PaperLib.CoifmanWeiss.IsDyadicMollifierFamily`,
  `PaperLib.CoifmanWeiss.isDyadicMollifierFamily_def`,
  `PaperLib.CoifmanWeiss.isDyadicMollifierFamily_iff`,
  `PaperLib.CoifmanWeiss.not_isDyadicMollifierFamily_zero`.

## Main results

* `PaperLib.CoifmanWeiss.coifmanDeGuzman_weakOneOne`,
  `PaperLib.CoifmanWeiss.coifmanDeGuzman_eLpNorm_le`,
  `PaperLib.CoifmanWeiss.coifmanDeGuzman_extendToLp`,
  `PaperLib.CoifmanWeiss.coifmanDeGuzman_ballOsc_le`.

## References

* R. R. Coifman, G. Weiss, *Analyse Harmonique Non-Commutative sur Certains Espaces Homogènes*,
  Lecture Notes in Mathematics 242, Springer, 1971. DOI: `10.1007/bfb0058946`.
* R. R. Coifman, G. Weiss, *Extensions of Hardy spaces and their use in analysis*,
  Bull. Amer. Math. Soc. 83 (1977), no. 4, 569–645. DOI: `10.1090/s0002-9904-1977-14325-5`.
-/

open Filter MeasureTheory Set TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology InnerProductSpace

namespace PaperLib.CoifmanWeiss

public section

/-! ### 1. Dyadic Mollifier Families and Weighted-$L^2$ Tail Estimates -/
section DyadicMollifier

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- A *dyadic mollifier family* `φ : ℕ → C(G, ℂ)` on a compact group equipped with gauge `ρ : G → ℝ`
and homogeneous dimension `n`, at dyadic scales `r k = r₀ * 2⁻ᵏ`. No nonnegativity is assumed, so
higher-moment Vandermonde mollifiers satisfy this predicate directly. -/
@[expose] def IsDyadicMollifierFamily (ρ : G → ℝ) (n r₀ C₁ C₂ R_supp C_lip : ℝ)
    (φ : ℕ → C(G, ℂ)) : Prop :=
  0 < r₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < R_supp ∧ 0 ≤ C_lip ∧
    ∀ k : ℕ,
      let r : ℝ := r₀ * (2 : ℝ)⁻¹ ^ k
      IsClassFun (φ k) ∧ IsSymmetricKernel (φ k) ∧
        ∫ x, φ k x ∂(haarProb G) = 1 ∧ ∫ x, ‖φ k x‖ ∂(haarProb G) ≤ C₁ ∧
        ‖ContinuousMap.toLp 2 (haarProb G) ℂ (φ k)‖ ≤ C₂ * r ^ (-(1 / 2 : ℝ)) ∧
        (∀ x, R_supp * r ^ (1 / n) < ρ x → φ k x = 0) ∧
        (∀ h : G, ∫ x, ‖φ k (h⁻¹ * x) - φ k x‖ ∂(haarProb G) ≤ C_lip * ρ h / r ^ (1 / n))

/-- Definitional unfolding of `PaperLib.CoifmanWeiss.IsDyadicMollifierFamily`. -/
theorem isDyadicMollifierFamily_def (ρ : G → ℝ) (n r₀ C₁ C₂ R_supp C_lip : ℝ) (φ : ℕ → C(G, ℂ)) :
    IsDyadicMollifierFamily ρ n r₀ C₁ C₂ R_supp C_lip φ =
      (0 < r₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < R_supp ∧ 0 ≤ C_lip ∧ ∀ k : ℕ,
        let r : ℝ := r₀ * (2 : ℝ)⁻¹ ^ k
        IsClassFun (φ k) ∧ IsSymmetricKernel (φ k) ∧
          ∫ x, φ k x ∂(haarProb G) = 1 ∧ ∫ x, ‖φ k x‖ ∂(haarProb G) ≤ C₁ ∧
          ‖ContinuousMap.toLp 2 (haarProb G) ℂ (φ k)‖ ≤ C₂ * r ^ (-(1 / 2 : ℝ)) ∧
          (∀ x, R_supp * r ^ (1 / n) < ρ x → φ k x = 0) ∧
          (∀ h : G, ∫ x, ‖φ k (h⁻¹ * x) - φ k x‖ ∂(haarProb G) ≤ C_lip * ρ h / r ^ (1 / n))) := rfl

/-- Logical characterization of `PaperLib.CoifmanWeiss.IsDyadicMollifierFamily`. -/
theorem isDyadicMollifierFamily_iff {ρ : G → ℝ} {n r₀ C₁ C₂ R_supp C_lip : ℝ} {φ : ℕ → C(G, ℂ)} :
    IsDyadicMollifierFamily ρ n r₀ C₁ C₂ R_supp C_lip φ ↔
      0 < r₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < R_supp ∧ 0 ≤ C_lip ∧ ∀ k : ℕ,
        let r : ℝ := r₀ * (2 : ℝ)⁻¹ ^ k
        IsClassFun (φ k) ∧ IsSymmetricKernel (φ k) ∧
          ∫ x, φ k x ∂(haarProb G) = 1 ∧ ∫ x, ‖φ k x‖ ∂(haarProb G) ≤ C₁ ∧
          ‖ContinuousMap.toLp 2 (haarProb G) ℂ (φ k)‖ ≤ C₂ * r ^ (-(1 / 2 : ℝ)) ∧
          (∀ x, R_supp * r ^ (1 / n) < ρ x → φ k x = 0) ∧
          (∀ h : G, ∫ x, ‖φ k (h⁻¹ * x) - φ k x‖ ∂(haarProb G) ≤
            C_lip * ρ h / r ^ (1 / n)) := Iff.rfl

@[simp]
theorem not_isDyadicMollifierFamily_zero {ρ : G → ℝ} {n r₀ C₁ C₂ R_supp C_lip : ℝ} :
    ¬ IsDyadicMollifierFamily ρ n r₀ C₁ C₂ R_supp C_lip 0 := by
  intro h; have h1 := (h.2.2.2.2.2 0).2.2.1; simp at h1

section Helpers

variable {ρ : G → ℝ} {n K C_d C_vol r₀ C₁ C₂ R_supp C_lip ε C_cdg : ℝ}

private lemma holderConjugate_two : Real.HolderConjugate 2 2 :=
  Real.holderConjugate_iff.mpr ⟨one_lt_two, by norm_num⟩

private lemma enorm_star_complex (z : ℂ) : ‖star z‖ₑ = ‖z‖ₑ := by
  simp only [← ofReal_norm, norm_star]

private lemma two_mul_ofReal (x : ℝ) : (2 : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (2 * x) := by
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]

private lemma enorm_smulRight_one_sub (a b : ℂ) :
    ‖ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a -
      ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) b‖ₑ = ‖a - b‖ₑ := by
  have h : ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a -
      ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) b =
      ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (a - b) :=
    ContinuousLinearMap.ext fun z ↦ by simp [mul_sub]
  rw [h, ← ofReal_norm, ← ofReal_norm, ContinuousLinearMap.norm_smulRight_apply, norm_one, one_mul]

private lemma dyadic_scale_rpow_eq (hr₀ : 0 ≤ r₀) (k : ℕ) :
    (r₀ * (2 : ℝ)⁻¹ ^ k) ^ (1 / n) = r₀ ^ (1 / n) * ((2 : ℝ) ^ (-(1 / n))) ^ k := by
  rw [Real.mul_rpow hr₀ (by positivity)]; congr 1
  rw [inv_pow, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_neg zero_le_two,
    ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast _ k, ← Real.rpow_mul zero_le_two]
  congr 1; ring

private lemma lintegral_enorm_continuousMap_le (g : C(G, ℂ)) {M : ℝ}
    (h : ∫ x, ‖g x‖ ∂(haarProb G) ≤ M) :
    ∫⁻ x, ‖g x‖ₑ ∂(haarProb G) ≤ ENNReal.ofReal M := by
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (integrable_continuousMap G g)]
  exact ENNReal.ofReal_le_ofReal h

private lemma opNorm_comp_convolutionOperator_le (Φ : C(G, ℂ)) {M : ℝ}
    (hL1 : ∫ x, ‖Φ x‖ ∂(haarProb G) ≤ M) (T : Lp ℂ 2 (haarProb G) →L[ℂ] Lp ℂ 2 (haarProb G)) :
    ‖T.comp (convolutionOperator Φ)‖ ≤ M * ‖T‖ := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_; rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((norm_convolutionOperator_le Φ).trans hL1) (norm_nonneg T)

private abbrev CdGWeightBound (ρ : G → ℝ) (n r₀ ε C_cdg : ℝ) (φ : ℕ → C(G, ℂ))
    (T : Lp ℂ 2 (haarProb G) →L[ℂ] Lp ℂ 2 (haarProb G)) : Prop :=
  ∀ k : ℕ, ∫⁻ x, ‖(T (ContinuousMap.toLp 2 (haarProb G) ℂ (φ k - φ (k + 1)))) x‖ₑ ^ (2 : ℝ) *
    ENNReal.ofReal (ρ x ^ (n * (1 + ε))) ∂(haarProb G) ≤
      ENNReal.ofReal (C_cdg * (r₀ * (2 : ℝ)⁻¹ ^ k) ^ ε)

/-- Transfer of the Coifman–de Guzman dyadic weighted-`L²` hypothesis from `T` to `T*`. -/
private lemma adjoint_weighted_L2_le (hρ_inv : ∀ x, ρ x⁻¹ = ρ x)
    {φ : ℕ → C(G, ℂ)} (hφ : IsDyadicMollifierFamily ρ n r₀ C₁ C₂ R_supp C_lip φ)
    {T : Lp ℂ 2 (haarProb G) →L[ℂ] Lp ℂ 2 (haarProb G)} (hT_inv : IsLeftInvariantOp T)
    (hwt : CdGWeightBound ρ n r₀ ε C_cdg φ T) :
    CdGWeightBound ρ n r₀ ε C_cdg φ (ContinuousLinearMap.adjoint T) := fun k ↦ by
  have hae := hT_inv.adjoint_apply_of_isClassFun_of_isSymmetricKernel (φ k - φ (k + 1))
    ((hφ.2.2.2.2.2 k).1.sub (hφ.2.2.2.2.2 (k + 1)).1)
    ((hφ.2.2.2.2.2 k).2.1.sub (hφ.2.2.2.2.2 (k + 1)).2.1)
  have hcongr : ∫⁻ x, ‖(ContinuousLinearMap.adjoint T
        (ContinuousMap.toLp 2 (haarProb G) ℂ (φ k - φ (k + 1)))) x‖ₑ ^ (2 : ℝ) *
      ENNReal.ofReal (ρ x ^ (n * (1 + ε))) ∂(haarProb G) =
      ∫⁻ x, ‖(T (ContinuousMap.toLp 2 (haarProb G) ℂ (φ k - φ (k + 1)))) x⁻¹‖ₑ ^ (2 : ℝ) *
        ENNReal.ofReal (ρ x⁻¹ ^ (n * (1 + ε))) ∂(haarProb G) :=
    lintegral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx, enorm_star_complex, hρ_inv x])
  rw [hcongr, lintegral_inv_eq_self (fun x ↦
    ‖(T (ContinuousMap.toLp 2 (haarProb G) ℂ (φ k - φ (k + 1)))) x‖ₑ ^ (2 : ℝ) *
      ENNReal.ofReal (ρ x ^ (n * (1 + ε))))]
  exact hwt k

/-- Cauchy–Schwarz + doubling bound on the ball average of `S (1_{qball d x₀ (α * R)} f)`. -/
private lemma setLAverage_local_indicator_le {d : G → G → ℝ}
    (hd : IsDoublingQuasiMetricMeasure d K (haarProb G) C_d)
    (f : Lp ℂ 2 (haarProb G)) (htop : eLpNorm f ∞ (haarProb G) ≠ ⊤) (x₀ : G) {R : ℝ} (hR : 0 < R)
    (α : ℝ) (S : Lp ℂ 2 (haarProb G) →L[ℂ] Lp ℂ 2 (haarProb G)) {A : ℝ} (hA : 0 ≤ A) (hS : ‖S‖ ≤ A)
    (hm₁ : MemLp ((qball d x₀ (α * R)).indicator f) 2 (haarProb G)) :
    ⨍⁻ x in qball d x₀ R, ‖(S (hm₁.toLp ((qball d x₀ (α * R)).indicator f))) x‖ₑ ∂(haarProb G) ≤
      ENNReal.ofReal (Real.sqrt (C_d ^ Nat.clog 2 ⌈α⌉₊) * A) * eLpNorm f ∞ (haarProb G) := by
  set B : Set G := qball d x₀ R; set Bstar : Set G := qball d x₀ (α * R)
  set C_dbl : ℝ := C_d ^ Nat.clog 2 ⌈α⌉₊
  have hCdbl_pos : 0 < C_dbl := zero_lt_one.trans_le (one_le_pow₀ hd.one_le_C)
  have hμB_ne0 : haarProb G B ≠ 0 := (hd.measure_qball_pos x₀ hR).ne'
  have hμB_ne_top : haarProb G B ≠ ⊤ := (hd.measure_qball_lt_top x₀ hR).ne
  set M_inf : ℝ := (eLpNorm f ∞ (haarProb G)).toReal
  have hMinf_nn : 0 ≤ M_inf := ENNReal.toReal_nonneg
  have hMinf_eq : ENNReal.ofReal M_inf = eLpNorm f ∞ (haarProb G) := ENNReal.ofReal_toReal htop
  have hf_ae_le : ∀ᵐ y ∂(haarProb G), ‖f y‖ₑ ≤ ENNReal.ofReal M_inf := by
    rw [hMinf_eq, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
    exact eNorm_ae_le_eLpNormEssSup f (haarProb G)
  set f₁ : Lp ℂ 2 (haarProb G) := hm₁.toLp (Bstar.indicator f)
  have hf₁_sq : ∫⁻ y, ‖f₁ y‖ₑ ^ (2 : ℝ) ∂(haarProb G) ≤
      ENNReal.ofReal (M_inf ^ 2 * C_dbl * (haarProb G B).toReal) := by
    have hae1 : ∀ᵐ y ∂(haarProb G),
        ‖f₁ y‖ₑ ^ (2 : ℝ) ≤ Bstar.indicator (fun _ ↦ ENNReal.ofReal (M_inf ^ 2)) y := by
      filter_upwards [hm₁.coeFn_toLp, hf_ae_le] with y hy hfy
      by_cases hyB : y ∈ Bstar
      · rw [hy, indicator_of_mem hyB, indicator_of_mem hyB]
        exact (ENNReal.rpow_le_rpow hfy zero_le_two).trans_eq
          (by rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow hMinf_nn])
      · rw [hy, indicator_of_notMem hyB, indicator_of_notMem hyB, eNorm_zero,
          ENNReal.zero_rpow_of_pos zero_lt_two]
    have hμBstar : haarProb G Bstar ≤ ENNReal.ofReal (C_dbl * (haarProb G B).toReal) :=
      (hd.measure_qball_mul_le x₀ hR α).trans_eq
        (by rw [ENNReal.ofReal_mul hCdbl_pos.le, ENNReal.ofReal_toReal hμB_ne_top])
    refine ((lintegral_mono_ae hae1).trans_eq
      (by rw [lintegral_indicator (hd.isOpen_qball x₀ (α * R)).measurableSet,
        setLIntegral_const])).trans ((mul_le_mul_right hμBstar _).trans_eq
          (by rw [← ENNReal.ofReal_mul (sq_nonneg M_inf), mul_assoc]))
  have hf₁_norm : ‖f₁‖ ≤ M_inf * Real.sqrt C_dbl * Real.sqrt (haarProb G B).toReal := by
    rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable f₁), ENNReal.toReal_ofNat]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top <|
      (ENNReal.rpow_le_rpow hf₁_sq (by positivity)).trans_eq
        (ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity))).trans_eq ?_
    rw [ENNReal.toReal_ofReal (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg M_inf), Real.sqrt_sq hMinf_nn]
  have hSf₁ : Real.sqrt (haarProb G B).toReal * ‖S f₁‖ ≤
      Real.sqrt C_dbl * A * M_inf * (haarProb G B).toReal := by
    have h1 : ‖S f₁‖ ≤ A * (M_inf * Real.sqrt C_dbl * Real.sqrt (haarProb G B).toReal) :=
      (S.le_opNorm f₁).trans ((mul_le_mul_of_nonneg_right hS (norm_nonneg f₁)).trans
        (mul_le_mul_of_nonneg_left hf₁_norm hA))
    refine (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)).trans_eq ?_
    linear_combination Real.sqrt C_dbl * A * M_inf *
      Real.mul_self_sqrt (ENNReal.toReal_nonneg (a := haarProb G B))
  rw [setLAverage_eq, ← hMinf_eq]
  refine (ENNReal.div_le_div_right ((setLIntegral_enorm_le_sqrt_mul_norm (S f₁) B
    ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hμB_ne_top).ge).trans
      (ENNReal.ofReal_le_ofReal hSf₁)) _).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal hμB_ne_top, ENNReal.mul_div_cancel_right hμB_ne0 hμB_ne_top]

/-- Dyadic shell Cauchy–Schwarz estimate from `∫⁻ ‖u x‖ₑ^2 * ρ(x)^{n(1+ε)} ≤ W`. -/
private lemma setLIntegral_tail_of_weighted_L2 (hn : 0 < n) (hε : 0 < ε) (hCvol : 0 ≤ C_vol)
    (hvol : ∀ s > 0, haarProb G {x | ρ x < s} ≤ ENNReal.ofReal (C_vol * s ^ n))
    (hρ_meas : Measurable ρ) (u : Lp ℂ 2 (haarProb G)) {W : ℝ} (hW : 0 ≤ W)
    (hwt : ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (ρ x ^ (n * (1 + ε))) ∂(haarProb G) ≤
      ENNReal.ofReal W) {s : ℝ} (hs : 0 < s) :
    ∫⁻ x in {x | s ≤ ρ x}, ‖u x‖ₑ ∂(haarProb G) ≤
      ENNReal.ofReal (Real.sqrt (C_vol * (2 : ℝ) ^ n) / (1 - (2 : ℝ) ^ (-(n * ε / 2))) *
        Real.sqrt W * s ^ (-(n * ε / 2))) := by
  set D : ℝ := 1 - (2 : ℝ) ^ (-(n * ε / 2))
  have h2neg : (2 : ℝ) ^ (-(n * ε / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by nlinarith)
  have : 0 < D := sub_pos.mpr h2neg
  let S (j : ℕ) : Set G := {x | (2 : ℝ) ^ j * s ≤ ρ x ∧ ρ x < (2 : ℝ) ^ (j + 1) * s}
  have hS_sub : {x | s ≤ ρ x} ⊆ ⋃ j : ℕ, S j := fun x hx ↦ by
    set j : ℕ := Nat.log 2 ⌊ρ x / s⌋₊
    have hdiv1 : 1 ≤ ρ x / s := (one_le_div hs).mpr hx
    have hfl : 1 ≤ ⌊ρ x / s⌋₊ := Nat.le_floor (by exact_mod_cast hdiv1)
    refine mem_iUnion.mpr ⟨j, (le_div_iff₀ hs).mp <|
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : ⌊ρ x / s⌋₊ ≠ 0) :
        (2 : ℝ) ^ j ≤ ⌊ρ x / s⌋₊).trans (Nat.floor_le (zero_le_one.trans hdiv1)),
      (div_lt_iff₀ hs).mp <| (Nat.lt_floor_add_one (ρ x / s)).trans_le
        (by exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two ⌊ρ x / s⌋₊)⟩
  have hS_bound : ∀ j : ℕ, ∫⁻ x in S j, ‖u x‖ₑ ∂(haarProb G) ≤
      ENNReal.ofReal (Real.sqrt (C_vol * (2 : ℝ) ^ n) * Real.sqrt W * s ^ (-(n * ε / 2)) *
        ((2 : ℝ) ^ (-(n * ε / 2))) ^ j) := fun j ↦ by
    set sj : ℝ := (2 : ℝ) ^ j * s
    have hsj_pos : 0 < sj := by positivity
    have hcs : ∫⁻ x in S j, ‖u x‖ₑ ∂(haarProb G) ≤ (haarProb G (S j)) ^ (1 / (2 : ℝ)) *
        (∫⁻ x in S j, ‖u x‖ₑ ^ (2 : ℝ) ∂(haarProb G)) ^ (1 / (2 : ℝ)) := by
      simpa only [Pi.mul_apply, one_mul, ENNReal.one_rpow, setLIntegral_one] using
        ENNReal.lintegral_mul_le_Lp_mul_Lq ((haarProb G).restrict (S j)) holderConjugate_two
          (f := fun _ ↦ (1 : ℝ≥0∞)) (g := fun x ↦ ‖u x‖ₑ)
          aemeasurable_const (Lp.aestronglyMeasurable u).eNorm.restrict
    have hmeas_Sj : haarProb G (S j) ≤ ENNReal.ofReal (C_vol * (2 : ℝ) ^ n * sj ^ n) :=
      (measure_mono fun _ (hx : _ ∈ S j) ↦ hx.2).trans <|
        (hvol ((2 : ℝ) ^ (j + 1) * s) (by positivity)).trans_eq <| by
          congr 1; rw [show (2 : ℝ) ^ (j + 1) * s = 2 * sj by dsimp [sj]; rw [pow_succ']; ring,
            Real.mul_rpow zero_le_two hsj_pos.le]; ring
    have hL2_Sj : ∫⁻ x in S j, ‖u x‖ₑ ^ (2 : ℝ) ∂(haarProb G) ≤
        ENNReal.ofReal (W * sj ^ (-(n * (1 + ε)))) := by
      have hmul : ENNReal.ofReal (sj ^ (n * (1 + ε))) *
          ∫⁻ x in S j, ‖u x‖ₑ ^ (2 : ℝ) ∂(haarProb G) ≤ ENNReal.ofReal W := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have hmS : MeasurableSet (S j) :=
          (hρ_meas measurableSet_Ici).inter (hρ_meas measurableSet_Iio)
        refine (setLIntegral_mono_ae' hmS (ae_of_all _ fun x hx ↦ ?_)).trans
          ((setLIntegral_le_lintegral _ _).trans hwt)
        rw [mul_comm]; exact mul_le_mul_right
          (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hsj_pos.le hx.1 (by positivity))) _
      calc ∫⁻ x in S j, ‖u x‖ₑ ^ (2 : ℝ) ∂(haarProb G)
        _ = ENNReal.ofReal (sj ^ (-(n * (1 + ε)))) * (ENNReal.ofReal (sj ^ (n * (1 + ε))) *
              ∫⁻ x in S j, ‖u x‖ₑ ^ (2 : ℝ) ∂(haarProb G)) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hsj_pos,
              neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal (W * sj ^ (-(n * (1 + ε)))) := (mul_le_mul_right hmul _).trans_eq
            (by rw [← ENNReal.ofReal_mul (by positivity), mul_comm])
    refine (hcs.trans (mul_le_mul' (ENNReal.rpow_le_rpow hmeas_Sj (by positivity))
      (ENNReal.rpow_le_rpow hL2_Sj (by positivity)))).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]; congr 1
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hW (by positivity),
      ← Real.rpow_mul hsj_pos.le, ← Real.rpow_mul hsj_pos.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hexp : sj ^ (n * (1 / 2)) * sj ^ (-(n * (1 + ε)) * (1 / 2)) =
        s ^ (-(n * ε / 2)) * ((2 : ℝ) ^ (-(n * ε / 2))) ^ j := by
      rw [← Real.rpow_add hsj_pos,
        show n * (1 / 2) + -(n * (1 + ε)) * (1 / 2) = -(n * ε / 2) by ring]; dsimp [sj]
      rw [Real.mul_rpow (by positivity) hs.le, ← Real.rpow_natCast (2 : ℝ) j,
        ← Real.rpow_mul zero_le_two, mul_comm (j : ℝ), Real.rpow_mul zero_le_two,
        Real.rpow_natCast, mul_comm]
    linear_combination Real.sqrt (C_vol * (2 : ℝ) ^ n) * Real.sqrt W * hexp
  calc ∫⁻ x in {x | s ≤ ρ x}, ‖u x‖ₑ ∂(haarProb G)
    _ ≤ ∑' j : ℕ, ∫⁻ x in S j, ‖u x‖ₑ ∂(haarProb G) :=
        (lintegral_mono_set hS_sub).trans (lintegral_iUnion_le _ _)
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (Real.sqrt (C_vol * (2 : ℝ) ^ n) * Real.sqrt W *
          s ^ (-(n * ε / 2)) * ((2 : ℝ) ^ (-(n * ε / 2))) ^ j) := _root_.tsum_le_tsum hS_bound
    _ = ENNReal.ofReal (Real.sqrt (C_vol * (2 : ℝ) ^ n) * Real.sqrt W * s ^ (-(n * ε / 2))) *
          ENNReal.ofReal (1 / D) := by
        rw [tsum_congr fun j ↦ ENNReal.ofReal_mul (by positivity), ENNReal.tsum_mul_left]; congr 1
        have hsum := hasSum_geometric_of_lt_one (by positivity : 0 ≤ (2 : ℝ) ^ (-(n * ε / 2))) h2neg
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum.summable, hsum.tsum_eq,
          one_div]
    _ = ENNReal.ofReal
          (Real.sqrt (C_vol * (2 : ℝ) ^ n) / D * Real.sqrt W * s ^ (-(n * ε / 2))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- Uniform `L¹` bound on `T (toLp ψ)` at scale `r > 0` by splitting at `ρ x < r^{1/n}`. -/
private lemma lintegral_enorm_T_dyadic_diff_le (hn : 0 < n) (hε : 0 < ε) (hCvol : 0 ≤ C_vol)
    (hvol : ∀ s > 0, haarProb G {x | ρ x < s} ≤ ENNReal.ofReal (C_vol * s ^ n))
    (hρ_meas : Measurable ρ) (hC₂ : 0 ≤ C₂) (hCcdg : 0 ≤ C_cdg) {r : ℝ} (hr : 0 < r)
    (T : Lp ℂ 2 (haarProb G) →L[ℂ] Lp ℂ 2 (haarProb G)) (ψ : C(G, ℂ))
    (hψ_L2 : ‖ContinuousMap.toLp 2 (haarProb G) ℂ ψ‖ ≤ C₂ * (1 + Real.sqrt 2) * r ^ (-(1 / 2 : ℝ)))
    (hwt : ∫⁻ x, ‖(T (ContinuousMap.toLp 2 (haarProb G) ℂ ψ)) x‖ₑ ^ (2 : ℝ) *
        ENNReal.ofReal (ρ x ^ (n * (1 + ε))) ∂(haarProb G) ≤ ENNReal.ofReal (C_cdg * r ^ ε)) :
    ∫⁻ x, ‖(T (ContinuousMap.toLp 2 (haarProb G) ℂ ψ)) x‖ₑ ∂(haarProb G) ≤
      ENNReal.ofReal ((Real.sqrt C_vol * C₂ * (1 + Real.sqrt 2) +
        Real.sqrt (C_vol * (2 : ℝ) ^ n) / (1 - (2 : ℝ) ^ (-(n * ε / 2)))) *
          (‖T‖ + Real.sqrt C_cdg)) := by
  set s : ℝ := r ^ (1 / n)
  have hs : 0 < s := Real.rpow_pos_of_pos hr _
  set u := T (ContinuousMap.toLp 2 (haarProb G) ℂ ψ)
  have hm_lt : MeasurableSet {x | ρ x < s} := hρ_meas measurableSet_Iio
  have h1 : ∫⁻ x in {x | ρ x < s}, ‖u x‖ₑ ∂(haarProb G) ≤
      ENNReal.ofReal (Real.sqrt C_vol * C₂ * (1 + Real.sqrt 2) * ‖T‖) := by
    have hvol_s : haarProb G {x | ρ x < s} ≤ ENNReal.ofReal (C_vol * r) :=
      (hvol s hs).trans_eq <| by
        congr 1; dsimp [s]; rw [← Real.rpow_mul hr.le, one_div_mul_cancel hn.ne', Real.rpow_one]
    refine (setLIntegral_enorm_le_sqrt_mul_norm u _ (mul_nonneg hCvol hr.le) hvol_s).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hu_norm := (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hψ_L2 (norm_nonneg T))
    refine (mul_le_mul_of_nonneg_left hu_norm (Real.sqrt_nonneg _)).trans_eq ?_
    have hr0 : r ^ (1 / 2 : ℝ) * r ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
    rw [Real.sqrt_mul hCvol, Real.sqrt_eq_rpow r]
    linear_combination Real.sqrt C_vol * C₂ * (1 + Real.sqrt 2) * ‖T‖ * hr0
  have h2 : ∫⁻ x in {x | ρ x < s}ᶜ, ‖u x‖ₑ ∂(haarProb G) ≤
      ENNReal.ofReal (Real.sqrt (C_vol * (2 : ℝ) ^ n) / (1 - (2 : ℝ) ^ (-(n * ε / 2))) *
        Real.sqrt C_cdg) := by
    rw [show {x | ρ x < s}ᶜ = {x | s ≤ ρ x} by ext x; simp]
    refine (setLIntegral_tail_of_weighted_L2 hn hε hCvol hvol hρ_meas u
      (mul_nonneg hCcdg (Real.rpow_nonneg hr.le ε)) hwt hs).trans_eq ?_
    congr 1
    have hcancel : r ^ (ε * (1 / 2)) * s ^ (-(n * ε / 2)) = 1 := by
      dsimp [s]; rw [← Real.rpow_mul hr.le, ← Real.rpow_add hr,
        show ε * (1 / 2) + 1 / n * -(n * ε / 2) = 0 by field_simp; ring, Real.rpow_zero]
    rw [Real.sqrt_mul hCcdg, Real.sqrt_eq_rpow (r ^ ε), ← Real.rpow_mul hr.le]
    linear_combination (Real.sqrt (C_vol * (2 : ℝ) ^ n) / (1 - (2 : ℝ) ^ (-(n * ε / 2))) *
      Real.sqrt C_cdg) * hcancel
  have hD_pos : 0 < 1 - (2 : ℝ) ^ (-(n * ε / 2)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by nlinarith))
  rw [← lintegral_add_compl (fun x ↦ ‖u x‖ₑ) hm_lt]
  refine (add_le_add h1 h2).trans ?_; rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hA : 0 ≤ Real.sqrt C_vol * C₂ * (1 + Real.sqrt 2) := by positivity
  have hB : 0 ≤ Real.sqrt (C_vol * (2 : ℝ) ^ n) / (1 - (2 : ℝ) ^ (-(n * ε / 2))) := by positivity
  exact ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg T, Real.sqrt_nonneg C_cdg])

/-- Two-regime geometric-series sum across dyadic scales `sk k = (r₀ * 2⁻ᵏ)^{1/n}`. -/
private lemma finset_sum_dyadic_smooth_tail_le {A_sm A_tl r : ℝ}
    (hn : 0 < n) (hr₀ : 0 < r₀) (hRsupp : 0 < R_supp) (hε : 0 < ε) (hr : 0 < r)
    (hAsm : 0 ≤ A_sm) (hAtl : 0 ≤ A_tl) (g : ℕ → ℝ≥0∞)
    (hsm : ∀ k, g k ≤ ENNReal.ofReal (A_sm * (r / (r₀ * (2 : ℝ)⁻¹ ^ k) ^ (1 / n))))
    (htl : ∀ k, R_supp * (r₀ * (2 : ℝ)⁻¹ ^ k) ^ (1 / n) ≤ r →
      g k ≤ ENNReal.ofReal (A_tl * ((r₀ * (2 : ℝ)⁻¹ ^ k) ^ (1 / n) / r) ^ (n * ε / 2))) (N : ℕ) :
    ∑ k ∈ Finset.range N, g k ≤ ENNReal.ofReal
      (A_sm * R_supp / (1 - (2 : ℝ) ^ (-(1 / n))) +
        A_tl * R_supp ^ (-(n * ε / 2)) / (1 - (2 : ℝ) ^ (-(ε / 2)))) := by
  set q_sm : ℝ := (2 : ℝ) ^ (-(1 / n))
  have hq_sm_lt : q_sm < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos (div_pos one_pos hn))
  have : 0 < 1 - q_sm := sub_pos.mpr hq_sm_lt
  set q_tl : ℝ := (2 : ℝ) ^ (-(ε / 2))
  have hq_tl_lt : q_tl < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos (half_pos hε))
  have : 0 < 1 - q_tl := sub_pos.mpr hq_tl_lt
  let sk (k : ℕ) : ℝ := (r₀ * (2 : ℝ)⁻¹ ^ k) ^ (1 / n)
  have hsk_geom : ∀ k : ℕ, sk k = r₀ ^ (1 / n) * q_sm ^ k := fun k ↦ dyadic_scale_rpow_eq hr₀.le k
  let S_hi : Finset ℕ := (Finset.range N).filter (fun k ↦ r < R_supp * sk k)
  let S_lo : Finset ℕ := (Finset.range N).filter (fun k ↦ ¬ (r < R_supp * sk k))
  have hShi : ∑ k ∈ S_hi, g k ≤ ENNReal.ofReal (A_sm * R_supp / (1 - q_sm)) := by
    by_cases hne : S_hi.Nonempty
    · set k_max : ℕ := S_hi.max' hne
      have hkmax_lt : r < R_supp * sk k_max := (Finset.mem_filter.mp (Finset.max'_mem S_hi hne)).2
      have hratio : ∀ k ∈ S_hi, r / sk k ≤ R_supp * q_sm ^ (k_max - k) := fun k hk ↦ by
        have hk_le : k ≤ k_max := Finset.le_max' S_hi k hk
        rw [div_le_iff₀ (by dsimp [sk]; positivity)]
        refine hkmax_lt.le.trans_eq ?_; rw [hsk_geom k_max, hsk_geom k]
        nth_rw 1 [← Nat.sub_add_cancel hk_le]; rw [pow_add]; ring
      have hsum_q : ∑ k ∈ S_hi, q_sm ^ (k_max - k) ≤ 1 / (1 - q_sm) := by
        rw [← Finset.sum_image (f := fun _ ↦ _) (g := fun k ↦ k_max - k) fun a ha b hb heq ↦ by
          dsimp only at heq
          have := Finset.le_max' S_hi a ha; have := Finset.le_max' S_hi b hb; omega]
        have hsum := hasSum_geometric_of_lt_one (by positivity : 0 ≤ q_sm) hq_sm_lt
        exact (hsum.summable.sum_le_tsum _ (fun _ _ ↦ by positivity)).trans_eq
          (by rw [hsum.tsum_eq, one_div])
      refine (Finset.sum_le_sum fun k hk ↦ (hsm k).trans (ENNReal.ofReal_le_ofReal <|
        mul_le_mul_of_nonneg_left (hratio k hk) hAsm)).trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show ∑ k ∈ S_hi, A_sm * (R_supp * q_sm ^ (k_max - k)) =
          A_sm * R_supp * ∑ k ∈ S_hi, q_sm ^ (k_max - k) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact (mul_le_mul_of_nonneg_left hsum_q (by positivity)).trans_eq (by ring)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; exact zero_le
  have hSlo : ∑ k ∈ S_lo, g k ≤ ENNReal.ofReal (A_tl * R_supp ^ (-(n * ε / 2)) / (1 - q_tl)) := by
    by_cases hne : S_lo.Nonempty
    · set k_min : ℕ := S_lo.min' hne
      have hkmin_le : R_supp * sk k_min ≤ r :=
        not_lt.mp (Finset.mem_filter.mp (Finset.min'_mem S_lo hne)).2
      have hratio : ∀ k ∈ S_lo,
          (sk k / r) ^ (n * ε / 2) ≤ R_supp ^ (-(n * ε / 2)) * q_tl ^ (k - k_min) := fun k hk ↦ by
        have hkge : k_min ≤ k := Finset.min'_le S_lo k hk
        have hsk_min_le : sk k_min / r ≤ R_supp⁻¹ :=
          (div_le_iff₀ hr).mpr ((le_inv_mul_iff₀ hRsupp).mpr hkmin_le)
        have hdiv_le : sk k / r ≤ R_supp⁻¹ * q_sm ^ (k - k_min) := by
          rw [show sk k = sk k_min * q_sm ^ (k - k_min) by
            rw [hsk_geom k, hsk_geom k_min, mul_assoc, ← pow_add, Nat.add_sub_of_le hkge],
            mul_div_right_comm]
          exact mul_le_mul_of_nonneg_right hsk_min_le (by positivity)
        refine (Real.rpow_le_rpow (div_nonneg (by dsimp [sk]; positivity) hr.le) hdiv_le
          (by positivity)).trans_eq ?_
        rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hRsupp.le,
          Real.rpow_neg hRsupp.le]; congr 1; dsimp [q_sm, q_tl]
        rw [← Real.rpow_natCast _ (k - k_min), ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast _ (k - k_min),
          ← Real.rpow_mul zero_le_two]; congr 1; field_simp
      have hsum_q : ∑ k ∈ S_lo, q_tl ^ (k - k_min) ≤ 1 / (1 - q_tl) := by
        rw [← Finset.sum_image (f := fun _ ↦ _) (g := fun k ↦ k - k_min) fun a ha b hb heq ↦ by
          dsimp only at heq
          have := Finset.min'_le S_lo a ha; have := Finset.min'_le S_lo b hb; omega]
        have hsum := hasSum_geometric_of_lt_one (by positivity : 0 ≤ q_tl) hq_tl_lt
        exact (hsum.summable.sum_le_tsum _ (fun _ _ ↦ by positivity)).trans_eq
          (by rw [hsum.tsum_eq, one_div])
      refine (Finset.sum_le_sum fun k hk ↦ (htl k (not_lt.mp (Finset.mem_filter.mp hk).2)).trans
        (ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_left (hratio k hk) hAtl)).trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show ∑ k ∈ S_lo, A_tl * (R_supp ^ (-(n * ε / 2)) * q_tl ^ (k - k_min)) =
          A_tl * R_supp ^ (-(n * ε / 2)) * ∑ k ∈ S_lo, q_tl ^ (k - k_min) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact (mul_le_mul_of_nonneg_left hsum_q (by positivity)).trans_eq (by ring)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; exact zero_le
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun k ↦ r < R_supp * sk k)]
  exact (add_le_add hShi hSlo).trans_eq (ENNReal.ofReal_add (by positivity) (by positivity)).symm

end Helpers

/-! ### 2. Truncated-Kernel Construction and Coifman–de Guzman Theorems -/
section MainTheorems

variable [SecondCountableTopology G]

/-- Squared dyadic mollifiers `Φ_k = φ_k * φ_k` form a class, symmetric, uniformly `L¹`-bounded
approximate identity in `L²(G)` with `Φ_k - Φ_{k+1} = (φ_k + φ_{k+1}) * (φ_k - φ_{k+1})`. -/
private lemma dyadicMollifier_squared_kernels {ρ : G → ℝ} {n K C_d r₀ C₁ C₂ R_supp C_lip : ℝ}
    (hn : 0 < n) (hd : IsDoublingQuasiMetricMeasure (fun x y : G ↦ ρ (y⁻¹ * x)) K (haarProb G) C_d)
    {φ : ℕ → C(G, ℂ)} (hφ : IsDyadicMollifierFamily ρ n r₀ C₁ C₂ R_supp C_lip φ) :
    let Φ_seq (k : ℕ) : C(G, ℂ) := convolutionCLM (φ k) (ContinuousMap.toLp 2 (haarProb G) ℂ (φ k))
    (∀ k, IsClassFun (Φ_seq k)) ∧ (∀ k, IsSymmetricKernel (Φ_seq k)) ∧
    (∀ k, ∫ x, ‖Φ_seq k x‖ ∂(haarProb G) ≤ C₁ ^ 2) ∧
    (∀ f : Lp ℂ 2 (haarProb G), Tendsto (fun N ↦ convolutionOperator (Φ_seq N) f) atTop (𝓝 f)) ∧
    (∀ k : ℕ, Φ_seq k - Φ_seq (k + 1) = convolutionCLM (φ k + φ (k + 1))
      (ContinuousMap.toLp 2 (haarProb G) ℂ (φ k - φ (k + 1)))) := by
  have ⟨hr₀, hC₁, _, _hRsupp, _, hφk⟩ := hφ
  let Φ_seq (k : ℕ) : C(G, ℂ) := convolutionCLM (φ k) (ContinuousMap.toLp 2 (haarProb G) ℂ (φ k))
  have hΦ_class : ∀ k, IsClassFun (Φ_seq k) := fun k ↦
    isClassFun_convolutionCLM (φ k) (φ k) (hφk k).1 (hφk k).1
  have hΦ_sym : ∀ k, IsSymmetricKernel (Φ_seq k) := fun k ↦
    isSymmetricKernel_convolutionCLM (φ k) (φ k) (hφk k).1 (hφk k).2.1 (hφk k).2.1
  have hΦ_L1 : ∀ k, ∫ x, ‖Φ_seq k x‖ ∂(haarProb G) ≤ C₁ ^ 2 := fun k ↦ by
    have hk1 := lintegral_enorm_continuousMap_le (φ k) (hφk k).2.2.2.1
    have hk2 : ∫⁻ x, ‖(ContinuousMap.toLp 2 (haarProb G) ℂ (φ k) : G → ℂ) x‖ₑ ∂(haarProb G) ≤
        ENNReal.ofReal C₁ := (lintegral_congr_ae <| (ContinuousMap.coeFn_toLp (E := ℂ) (p := 2)
      (haarProb G) (𝕜 := ℂ) (φ k)).mono fun x hx ↦ by rw [hx]).le.trans hk1
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top <|
      ((lintegral_enorm_convolutionCLM_le (φ k) _).trans (mul_le_mul' hk1 hk2)).trans_eq
        (by rw [← ENNReal.ofReal_mul hC₁, ← sq])
    rwa [← ofReal_integral_norm_eq_lintegral_eNorm (integrable_continuousMap G (Φ_seq k)),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
      ENNReal.toReal_ofReal (sq_nonneg C₁)] at h
  have hΦ_int : ∀ k, ∫ x, Φ_seq k x ∂(haarProb G) = 1 := fun k ↦ by
    let c1 : C(G, ℂ) := ContinuousMap.const G 1
    have hinner1 : ⟪ContinuousMap.toLp 2 (haarProb G) ℂ c1,
        convolutionOperator (φ k) (ContinuousMap.toLp 2 (haarProb G) ℂ (φ k))⟫_ℂ =
        ∫ x, Φ_seq k x ∂(haarProb G) := by
      rw [convolutionOperator_apply, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (haarProb G) (𝕜 := ℂ) c1,
        ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (haarProb G) (𝕜 := ℂ) (Φ_seq k)] with x h1 h2
      rw [h1, h2, RCLike.inner_apply]; simp [c1]
    have hself := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_convolutionOperator (φ k) fun g ↦
        by simpa [Complex.star_def] using (hφk k).2.1 g)
    have hc1_conv : convolutionOperator (φ k) (ContinuousMap.toLp 2 (haarProb G) ℂ c1) =
        ContinuousMap.toLp 2 (haarProb G) ℂ c1 := by
      rw [convolutionOperator_apply]; congr 1; ext x
      have hsub := convolutionCLM_toLp_sub_apply (φ k) c1 (hφk k).2.2.1 x
      simpa only [c1, ContinuousMap.const_apply, sub_self, mul_zero, integral_zero, sub_eq_zero]
        using hsub
    have hinner2 : ⟪ContinuousMap.toLp 2 (haarProb G) ℂ c1,
        ContinuousMap.toLp 2 (haarProb G) ℂ (φ k)⟫_ℂ = 1 := by
      rw [L2.inner_def, ← (hφk k).2.2.1]; refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (haarProb G) (𝕜 := ℂ) c1,
        ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (haarProb G) (𝕜 := ℂ) (φ k)] with x h1 h2
      rw [h1, h2, RCLike.inner_apply]; simp [c1]
    exact hinner1.symm.trans ((hself _ _).symm.trans
      (by rw [ContinuousLinearMap.coe_coe, hc1_conv, hinner2]))
  have hΦ_supp : ∀ k x, 2 * K * R_supp * (r₀ * (2 : ℝ)⁻¹ ^ k) ^ (1 / n) < ρ x →
      Φ_seq k x = 0 := fun k x hx ↦ by
    set sk : ℝ := (r₀ * (2 : ℝ)⁻¹ ^ k) ^ (1 / n)
    rw [show Φ_seq k x = ∫ z, φ k z * φ k (z⁻¹ * x) ∂(haarProb G) from
      convolutionCLM_toLp_apply (φ k) (φ k) x]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : R_supp * sk < ρ z
    · simp [(hφk k).2.2.2.2.2.1 z hz]
    · push Not at hz
      have htri : ρ x ≤ K * (ρ z + ρ (z⁻¹ * x)) := by
        simpa only [inv_one, one_mul, add_comm (ρ (z⁻¹ * x))] using hd.isQuasiMetric.triangle x z 1
      have hzx : R_supp * (r₀ * (2 : ℝ)⁻¹ ^ k) ^ (1 / n) < ρ (z⁻¹ * x) := by
        change R_supp * sk < ρ (z⁻¹ * x); nlinarith [hd.isQuasiMetric.pos_K]
      simp [(hφk k).2.2.2.2.2.1 (z⁻¹ * x) hzx]
  have hΦ_tend : ∀ f : Lp ℂ 2 (haarProb G),
      Tendsto (fun N ↦ convolutionOperator (Φ_seq N) f) atTop (𝓝 f) := by
    set q_sm : ℝ := (2 : ℝ) ^ (-(1 / n))
    have hq_sm_lt : q_sm < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos (div_pos one_pos hn))
    refine tendsto_convolutionOperator_of_unitIntegral_smallSupport Φ_seq (C₁ ^ 2) (sq_nonneg C₁)
      hΦ_int hΦ_L1 fun U hU ↦ ?_
    obtain ⟨r_U, hr_U, hball_U⟩ := hd.exists_qball_subset_of_mem_nhds hU
    have hq_tend : Tendsto (fun k : ℕ ↦ 2 * K * R_supp * r₀ ^ (1 / n) * q_sm ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq_sm_lt
        |>.const_mul (2 * K * R_supp * r₀ ^ (1 / n)))
    filter_upwards [hq_tend.eventually (gt_mem_nhds hr_U)] with k hk x hxU
    refine hΦ_supp k x ?_
    have hx_ge : r_U ≤ ρ x := by
      by_contra hlt; push Not at hlt
      exact hxU (hball_U (by simpa only [mem_qball, hd.isQuasiMetric.symm 1 x, inv_one, one_mul]
        using hlt))
    have hsk_eq : 2 * K * R_supp * (r₀ * (2 : ℝ)⁻¹ ^ k) ^ (1 / n) =
        2 * K * R_supp * r₀ ^ (1 / n) * q_sm ^ k := by rw [dyadic_scale_rpow_eq hr₀.le k]; ring
    linarith
  refine ⟨hΦ_class, hΦ_sym, hΦ_L1, hΦ_tend, fun k ↦ ?_⟩
  have hcomm := convolutionCLM_comm_of_isClassFun (φ (k + 1)) (φ k) (hφk (k + 1)).1
  ext x; dsimp only [Φ_seq]
  simp only [ContinuousMap.sub_apply, convolutionCLM_add, add_apply, ContinuousMap.add_apply,
    map_sub, hcomm]; ring

/-- Single-scale smoothness and off-support tail estimates on the dyadic difference kernel. -/
private lemma dyadicMollifier_piece_smooth_and_tail
    {ρ : G → ℝ} {n K C_d C_vol r₀ C₁ C₂ R_supp C_lip ε C_cdg : ℝ}
    (hn : 0 < n) (hε : 0 < ε) (hCvol : 0 ≤ C_vol) (hρ_meas : Measurable ρ)
    (hd : IsDoublingQuasiMetricMeasure (fun x y : G ↦ ρ (y⁻¹ * x)) K (haarProb G) C_d)
    (hvol : ∀ s > 0, haarProb G {x | ρ x < s} ≤ ENNReal.ofReal (C_vol * s ^ n))
    {φ : ℕ → C(G, ℂ)} (hφ : IsDyadicMollifierFamily ρ n r₀ C₁ C₂ R_supp C_lip φ)
    {T : Lp ℂ 2 (haarProb G) →L[ℂ] Lp ℂ 2 (haarProb G)} (hCcdg : 0 ≤ C_cdg)
    (hwt : CdGWeightBound ρ n r₀ ε C_cdg φ T)
    {h : G} {r : ℝ} (hr : 0 < r) (hρh : ρ h < r) (k : ℕ) :
    let C_tail : ℝ := Real.sqrt (C_vol * (2 : ℝ) ^ n) / (1 - (2 : ℝ) ^ (-(n * ε / 2)))
    let C_L1_psi : ℝ := Real.sqrt C_vol * C₂ * (1 + Real.sqrt 2) + C_tail
    let Kd : C(G, ℂ) := convolutionCLM (φ k + φ (k + 1))
      (T (ContinuousMap.toLp 2 (haarProb G) ℂ (φ k - φ (k + 1))))
    let sk : ℝ := (r₀ * (2 : ℝ)⁻¹ ^ k) ^ (1 / n)
    (∫⁻ x in {x | 4 * K ^ 2 * r ≤ ρ x}, ‖Kd (h⁻¹ * x) - Kd x‖ₑ ∂(haarProb G) ≤
      ENNReal.ofReal (C_lip * (1 + (2 : ℝ) ^ (1 / n)) * C_L1_psi *
        (‖T‖ + Real.sqrt C_cdg) * (r / sk))) ∧
    (R_supp * sk ≤ r → ∫⁻ x in {x | 4 * K ^ 2 * r ≤ ρ x}, ‖Kd (h⁻¹ * x) - Kd x‖ₑ ∂(haarProb G) ≤
      ENNReal.ofReal (4 * C₁ * C_tail * (‖T‖ + Real.sqrt C_cdg) * (sk / r) ^ (n * ε / 2))) := by
  have ⟨hr₀, hC₁, hC₂, hRsupp, hClip, hφk⟩ := hφ
  set C_tail : ℝ := Real.sqrt (C_vol * (2 : ℝ) ^ n) / (1 - (2 : ℝ) ^ (-(n * ε / 2)))
  set C_L1_psi : ℝ := Real.sqrt C_vol * C₂ * (1 + Real.sqrt 2) + C_tail
  set rk : ℝ := r₀ * (2 : ℝ)⁻¹ ^ k; have hrk : 0 < rk := by positivity
  set sk : ℝ := rk ^ (1 / n); have hsk : 0 < sk := Real.rpow_pos_of_pos hrk _
  let ψ : C(G, ℂ) := φ k - φ (k + 1)
  let Kd : C(G, ℂ) := convolutionCLM (φ k + φ (k + 1)) (T (ContinuousMap.toLp 2 (haarProb G) ℂ ψ))
  have hψ_L2 : ‖ContinuousMap.toLp 2 (haarProb G) ℂ ψ‖ ≤
      C₂ * (1 + Real.sqrt 2) * rk ^ (-(1 / 2 : ℝ)) := by
    have h2 : ‖ContinuousMap.toLp 2 (haarProb G) ℂ (φ (k + 1))‖ ≤
        C₂ * Real.sqrt 2 * rk ^ (-(1 / 2 : ℝ)) := ((hφk (k + 1)).2.2.2.2.1).trans_eq <| by
      rw [show r₀ * (2 : ℝ)⁻¹ ^ (k + 1) = rk * (2 : ℝ)⁻¹ by dsimp [rk]; rw [pow_succ]; ring,
        Real.mul_rpow hrk.le (by positivity), Real.inv_rpow zero_le_two,
        Real.rpow_neg zero_le_two, inv_inv, Real.sqrt_eq_rpow]; ring
    rw [show ContinuousMap.toLp 2 (haarProb G) ℂ ψ = ContinuousMap.toLp 2 (haarProb G) ℂ (φ k) -
      ContinuousMap.toLp 2 (haarProb G) ℂ (φ (k + 1)) from map_sub _ _ _]
    exact (norm_sub_le _ _).trans ((add_le_add (hφk k).2.2.2.2.1 h2).trans_eq (by ring))
  constructor
  · have hlip_sum : ∫⁻ z, ‖(φ k + φ (k + 1)) (h⁻¹ * z) - (φ k + φ (k + 1)) z‖ₑ ∂(haarProb G) ≤
        ENNReal.ofReal (C_lip * (1 + (2 : ℝ) ^ (1 / n)) * (r / sk)) := by
      have htri_pt : ∀ z : G, ‖(φ k + φ (k + 1)) (h⁻¹ * z) - (φ k + φ (k + 1)) z‖ₑ ≤
          ‖φ k (h⁻¹ * z) - φ k z‖ₑ + ‖φ (k + 1) (h⁻¹ * z) - φ (k + 1) z‖ₑ := fun z ↦ by
        rw [show (φ k + φ (k + 1)) (h⁻¹ * z) - (φ k + φ (k + 1)) z =
            (φ k (h⁻¹ * z) - φ k z) + (φ (k + 1) (h⁻¹ * z) - φ (k + 1) z) by
          simp only [ContinuousMap.add_apply]; ring]
        exact eNorm_add_le _ _
      have hm1 : Measurable (fun z : G ↦ ‖φ k (h⁻¹ * z) - φ k z‖ₑ) :=
        (((φ k).continuous.comp (continuous_const.mul continuous_id)).sub
          (φ k).continuous).measurable.eNorm
      have hl1 : ∫⁻ z, ‖φ k (h⁻¹ * z) - φ k z‖ₑ ∂(haarProb G) ≤ ENNReal.ofReal (C_lip * r / sk) :=
        lintegral_enorm_continuousMap_le ((φ k).comp (.mulLeft h⁻¹) - φ k)
          (((hφk k).2.2.2.2.2.2 h).trans <|
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hρh.le hClip) hsk.le)
      have hl2 : ∫⁻ z, ‖φ (k + 1) (h⁻¹ * z) - φ (k + 1) z‖ₑ ∂(haarProb G) ≤
          ENNReal.ofReal (C_lip * (2 : ℝ) ^ (1 / n) * r / sk) := by
        refine lintegral_enorm_continuousMap_le ((φ (k + 1)).comp (.mulLeft h⁻¹) - φ (k + 1))
          (((hφk (k + 1)).2.2.2.2.2.2 h).trans ?_)
        have hsk1 : (r₀ * (2 : ℝ)⁻¹ ^ (k + 1)) ^ (1 / n) = sk / (2 : ℝ) ^ (1 / n) := by
          rw [show r₀ * (2 : ℝ)⁻¹ ^ (k + 1) = rk / 2 by dsimp [rk]; rw [pow_succ]; ring,
            Real.div_rpow hrk.le zero_le_two]
        rw [hsk1, div_div_eq_mul_div]
        exact div_le_div_of_nonneg_right
          ((by gcongr : C_lip * ρ h * (2 : ℝ) ^ (1 / n) ≤ C_lip * r * (2 : ℝ) ^ (1 / n)).trans_eq
            (by ring)) hsk.le
      exact (((lintegral_mono htri_pt).trans_eq (lintegral_add_left hm1 _)).trans
        (add_le_add hl1 hl2)).trans_eq
        (by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring)
    have hTψ_L1 := lintegral_enorm_T_dyadic_diff_le hn hε hCvol hvol hρ_meas hC₂ hCcdg hrk T
      ψ hψ_L2 (hwt k)
    refine (setLIntegral_le_lintegral _ _).trans
      ((lintegral_enorm_convolutionCLM_left_sub_le _ _ h).trans ?_)
    exact (mul_le_mul' hlip_sum hTψ_L1).trans_eq
      (by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp [C_L1_psi, C_tail]; ring)
  · intro hsupp_le
    have hsupp_sum : ∀ z : G, R_supp * sk < ρ z → (φ k + φ (k + 1)) z = 0 := fun z hz ↦ by
      have hz1 : R_supp * (r₀ * (2 : ℝ)⁻¹ ^ (k + 1)) ^ (1 / n) < ρ z :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
          (by dsimp [rk]; rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) k])
          (by positivity)) hRsupp.le) hz
      simp [(hφk k).2.2.2.2.2.1 z hz, (hφk (k + 1)).2.2.2.2.2.1 z hz1]
    have hsum_L1 : ∫⁻ z, ‖(φ k + φ (k + 1)) z‖ₑ ∂(haarProb G) ≤ ENNReal.ofReal (2 * C₁) :=
      lintegral_enorm_continuousMap_le (φ k + φ (k + 1))
        (((integral_mono (integrable_continuousMap G _).norm
          ((integrable_continuousMap G (φ k)).norm.add
            (integrable_continuousMap G (φ (k + 1))).norm)
          fun _ ↦ norm_add_le _ _).trans_eq (integral_add (integrable_continuousMap G (φ k)).norm
            (integrable_continuousMap G (φ (k + 1))).norm)).trans
          ((add_le_add (hφk k).2.2.2.1 (hφk (k + 1)).2.2.2.1).trans_eq (two_mul C₁).symm))
    have hTψ_tail : ∫⁻ y in {y | r ≤ ρ y},
        ‖(T (ContinuousMap.toLp 2 (haarProb G) ℂ ψ)) y‖ₑ ∂(haarProb G) ≤
        ENNReal.ofReal (C_tail * Real.sqrt C_cdg * (sk / r) ^ (n * ε / 2)) := by
      refine (setLIntegral_tail_of_weighted_L2 hn hε hCvol hvol hρ_meas _
        (mul_nonneg hCcdg (Real.rpow_nonneg hrk.le ε)) (hwt k) hr).trans_eq ?_; congr 1
      have hrk_pow : Real.sqrt (C_cdg * rk ^ ε) * r ^ (-(n * ε / 2)) =
          Real.sqrt C_cdg * (sk / r) ^ (n * ε / 2) := by
        rw [Real.sqrt_mul hCcdg, Real.sqrt_eq_rpow (rk ^ ε), ← Real.rpow_mul hrk.le,
          Real.div_rpow hsk.le hr.le]; dsimp [sk]
        rw [← Real.rpow_mul hrk.le, Real.rpow_neg hr.le, div_eq_mul_inv, mul_assoc]
        congr 2; field_simp
      dsimp [C_tail]
      linear_combination (Real.sqrt (C_vol * (2 : ℝ) ^ n) / (1 - (2 : ℝ) ^ (-(n * ε / 2)))) *
        hrk_pow
    have hK_pos := hd.isQuasiMetric.pos_K
    have h2Kr : 2 * K * r ≤ 4 * K ^ 2 * r := by
      nlinarith [hd.isQuasiMetric.one_le, mul_pos hK_pos hr]
    have hsub_set : {x : G | 4 * K ^ 2 * r ≤ ρ x} ⊆ {x : G | 2 * K * r ≤ ρ x} :=
      fun _ hx ↦ h2Kr.trans hx
    have hterm_x : ∫⁻ x in {x | 4 * K ^ 2 * r ≤ ρ x}, ‖Kd x‖ₑ ∂(haarProb G) ≤
        ENNReal.ofReal (2 * C₁ * C_tail * Real.sqrt C_cdg * (sk / r) ^ (n * ε / 2)) :=
      (((lintegral_mono_set hsub_set).trans
        (setLIntegral_enorm_convolutionCLM_tail_le hρ_meas hd.isQuasiMetric
          (φ k + φ (k + 1)) _ hsupp_sum hsupp_le)).trans
        (mul_le_mul' hsum_L1 hTψ_tail)).trans_eq
        (by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring)
    have hterm_hx : ∫⁻ x in {x | 4 * K ^ 2 * r ≤ ρ x}, ‖Kd (h⁻¹ * x)‖ₑ ∂(haarProb G) ≤
        ENNReal.ofReal (2 * C₁ * C_tail * Real.sqrt C_cdg * (sk / r) ^ (n * ε / 2)) := by
      have hsub_hA : ∀ x : G, 4 * K ^ 2 * r ≤ ρ x → 2 * K * r ≤ ρ (h⁻¹ * x) := fun x hx ↦ by
        have htri : ρ x ≤ K * ρ h + K * ρ (h⁻¹ * x) := by
          simpa only [inv_one, one_mul, add_comm (ρ (h⁻¹ * x)), mul_add] using
            hd.isQuasiMetric.triangle x h 1
        by_contra hlt; push Not at hlt
        have h1 : K * ρ (h⁻¹ * x) < 2 * K ^ 2 * r := by
          simpa [show K * (2 * K * r) = 2 * K ^ 2 * r by ring] using
            mul_lt_mul_of_pos_left hlt hK_pos
        nlinarith [mul_le_mul_of_nonneg_left hρh.le hK_pos.le, hd.isQuasiMetric.one_le,
          mul_pos hK_pos hr]
      have hm4 : MeasurableSet {x | 4 * K ^ 2 * r ≤ ρ x} := hρ_meas measurableSet_Ici
      have hm2 : MeasurableSet {y | 2 * K * r ≤ ρ y} := hρ_meas measurableSet_Ici
      have hshift : ∫⁻ x in {x | 4 * K ^ 2 * r ≤ ρ x}, ‖Kd (h⁻¹ * x)‖ₑ ∂(haarProb G) ≤
          ∫⁻ y in {y | 2 * K * r ≤ ρ y}, ‖Kd y‖ₑ ∂(haarProb G) := by
        rw [← lintegral_indicator hm4, ← lintegral_indicator hm2,
          ← lintegral_mul_left_eq_self
            (fun y ↦ {w | 2 * K * r ≤ ρ w}.indicator (fun w ↦ ‖Kd w‖ₑ) y) h⁻¹]
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : x ∈ {w | 4 * K ^ 2 * r ≤ ρ w}
        · rw [indicator_of_mem hx, indicator_of_mem (hsub_hA x hx)]
        · rw [indicator_of_notMem hx]; exact zero_le
      exact ((hshift.trans (setLIntegral_enorm_convolutionCLM_tail_le hρ_meas hd.isQuasiMetric
        (φ k + φ (k + 1)) _ hsupp_sum hsupp_le)).trans (mul_le_mul' hsum_L1 hTψ_tail)).trans_eq
        (by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring)
    have hD_pos : 0 < 1 - (2 : ℝ) ^ (-(n * ε / 2)) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by nlinarith))
    have : 0 ≤ C_tail := by dsimp [C_tail]; positivity
    refine (((lintegral_mono fun _ ↦ eNorm_sub_le).trans_eq
      (lintegral_add_right _ Kd.continuous.measurable.eNorm)).trans
      (add_le_add hterm_hx hterm_x)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hfac : 0 ≤ 4 * C₁ * C_tail * (sk / r) ^ (n * ε / 2) := by positivity
    exact ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg T])

/-- Core uniform truncated-kernel construction and Hörmander bound for the Coifman–de Guzman
dyadic mollifier criterion. -/
private lemma coifmanDeGuzman_truncated_kernels
    {ρ : G → ℝ} {n K C_d C_vol r₀ C₁ C₂ R_supp C_lip ε : ℝ}
    (hn : 0 < n) (hε : 0 < ε) (hCvol : 0 ≤ C_vol) (hρ_meas : Measurable ρ)
    (hd : IsDoublingQuasiMetricMeasure (fun x y : G ↦ ρ (y⁻¹ * x)) K (haarProb G) C_d)
    (hvol : ∀ s > 0, haarProb G {x | ρ x < s} ≤ ENNReal.ofReal (C_vol * s ^ n))
    {φ : ℕ → C(G, ℂ)} (hφ : IsDyadicMollifierFamily ρ n r₀ C₁ C₂ R_supp C_lip φ) :
    ∃ (α B_geom : ℝ) (Φ_seq : ℕ → C(G, ℂ)),
      1 < α ∧ 0 ≤ B_geom ∧ (∀ k, IsClassFun (Φ_seq k)) ∧ (∀ k, IsSymmetricKernel (Φ_seq k)) ∧
      (∀ k, ∫ x, ‖Φ_seq k x‖ ∂(haarProb G) ≤ C₁ ^ 2) ∧
      (∀ f : Lp ℂ 2 (haarProb G), Tendsto (fun N ↦ convolutionOperator (Φ_seq N) f) atTop (𝓝 f)) ∧
      ∀ (T : Lp ℂ 2 (haarProb G) →L[ℂ] Lp ℂ 2 (haarProb G)) (C_cdg : ℝ),
        0 ≤ C_cdg → IsLeftInvariantOp T → CdGWeightBound ρ n r₀ ε C_cdg φ T →
        ∃ K_seq : ℕ → C(G, ℂ),
          (∀ N : ℕ, (T (ContinuousMap.toLp 2 (haarProb G) ℂ (Φ_seq N)) : G → ℂ) =ᵐ[haarProb G]
            K_seq N) ∧
          (∀ N : ℕ, HasOffSupportKernel (fun x y ↦ ρ (y⁻¹ * x)) (haarProb G) α
            (T.comp (convolutionOperator (Φ_seq N)))
            (fun x y ↦ ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (K_seq N (y⁻¹ * x)))) ∧
          (∀ N : ℕ, SatisfiesQuasiHormander (fun x y ↦ ρ (y⁻¹ * x)) (haarProb G) α
            (B_geom * (‖T‖ + Real.sqrt C_cdg))
            (fun x y ↦ ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (K_seq N (y⁻¹ * x)))) := by
  obtain ⟨hΦ_class, hΦ_sym, hΦ_L1, hΦ_tend, hΦ_diff⟩ := dyadicMollifier_squared_kernels hn hd hφ
  have ⟨hr₀, hC₁, hC₂, hRsupp, hClip, hφk⟩ := hφ
  set α : ℝ := 4 * K ^ 2
  have hα : 1 < α := by dsimp [α]; nlinarith [hd.isQuasiMetric.one_le]
  have hD_pos : 0 < 1 - (2 : ℝ) ^ (-(n * ε / 2)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by nlinarith))
  have h1_qsm : 0 < 1 - (2 : ℝ) ^ (-(1 / n)) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos (div_pos one_pos hn)))
  have h1_qtl : 0 < 1 - (2 : ℝ) ^ (-(ε / 2)) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos (half_pos hε)))
  set C_tail : ℝ := Real.sqrt (C_vol * (2 : ℝ) ^ n) / (1 - (2 : ℝ) ^ (-(n * ε / 2)))
  set C_L1_psi : ℝ := Real.sqrt C_vol * C₂ * (1 + Real.sqrt 2) + C_tail
  set B_0 : ℝ := 2 * C₁ * C₂ * r₀ ^ (-(1 / 2 : ℝ))
  set B_sm : ℝ := C_lip * (1 + (2 : ℝ) ^ (1 / n)) * C_L1_psi * R_supp / (1 - (2 : ℝ) ^ (-(1 / n)))
  set B_tl : ℝ := 4 * C₁ * C_tail * R_supp ^ (-(n * ε / 2)) / (1 - (2 : ℝ) ^ (-(ε / 2)))
  set B_geom : ℝ := B_0 + B_sm + B_tl
  have hBgeom_nn : 0 ≤ B_geom := by dsimp [B_geom, B_0, B_sm, B_tl, C_L1_psi, C_tail]; positivity
  let Φ_seq (k : ℕ) : C(G, ℂ) := convolutionCLM (φ k) (ContinuousMap.toLp 2 (haarProb G) ℂ (φ k))
  refine ⟨α, B_geom, Φ_seq, hα, hBgeom_nn, hΦ_class, hΦ_sym, hΦ_L1, hΦ_tend,
    fun T C_cdg hCcdg hT_inv hwt ↦ ?_⟩
  let K₀ : C(G, ℂ) := convolutionCLM (φ 0) (T (ContinuousMap.toLp 2 (haarProb G) ℂ (φ 0)))
  let Kd (k : ℕ) : C(G, ℂ) :=
    convolutionCLM (φ k + φ (k + 1)) (T (ContinuousMap.toLp 2 (haarProb G) ℂ (φ k - φ (k + 1))))
  let K_seq (N : ℕ) : C(G, ℂ) := K₀ - ∑ k ∈ Finset.range N, Kd k
  have hΦ_tele : ∀ N : ℕ, Φ_seq N = Φ_seq 0 - ∑ k ∈ Finset.range N, (Φ_seq k - Φ_seq (k + 1)) := by
    intro N; induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ← sub_sub, ← ih]; abel
  have hTΦ_ae : ∀ N : ℕ, (T (ContinuousMap.toLp 2 (haarProb G) ℂ (Φ_seq N)) : G → ℂ) =ᵐ[haarProb G]
      K_seq N := fun N ↦ by
    have h1 : T (ContinuousMap.toLp 2 (haarProb G) ℂ (Φ_seq N)) =
        ContinuousMap.toLp 2 (haarProb G) ℂ (K_seq N) := by
      dsimp only [K_seq]
      rw [hΦ_tele N, map_sub (ContinuousMap.toLp 2 (haarProb G) ℂ), map_sub T,
        map_sum (ContinuousMap.toLp 2 (haarProb G) ℂ), map_sum T,
        map_sub (ContinuousMap.toLp 2 (haarProb G) ℂ),
        map_sum (ContinuousMap.toLp 2 (haarProb G) ℂ)]
      congr 1
      · dsimp only [Φ_seq, K₀]
        rw [← convolutionOperator_apply, hT_inv.comp_convolutionOperator, convolutionOperator_apply]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [Kd]
        rw [hΦ_diff k, ← convolutionOperator_apply, hT_inv.comp_convolutionOperator,
          convolutionOperator_apply]
    rw [h1]; exact ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (haarProb G) (𝕜 := ℂ) (K_seq N)
  refine ⟨K_seq, hTΦ_ae,
    fun N ↦ hT_inv.hasOffSupportKernel_comp_convolutionOperator _ α (Φ_seq N) (hΦ_class N)
      (K_seq N) (hTΦ_ae N), fun N ↦ ?_⟩
  have hT_nn : 0 ≤ ‖T‖ + Real.sqrt C_cdg := add_nonneg (norm_nonneg T) (Real.sqrt_nonneg C_cdg)
  have haemeas : ∀ y₀ : G, AEMeasurable (fun p : G × G ↦
      ‖ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (K_seq N (p.2⁻¹ * p.1)) -
        ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (K_seq N (y₀⁻¹ * p.1))‖ₑ)
      ((haarProb G).prod (haarProb G)) := fun y₀ ↦
    (((K_seq N).continuous.comp (continuous_snd.inv.mul continuous_fst)).sub
      ((K_seq N).continuous.comp (continuous_const.mul continuous_fst))
        |>.measurable.eNorm.aemeasurable).congr
      (Eventually.of_forall fun p ↦ (enorm_smulRight_one_sub _ _).symm)
  refine ⟨hα, mul_nonneg hBgeom_nn hT_nn, haemeas, fun y₀ y r hr hyy₀ ↦ ?_⟩
  set h : G := y₀⁻¹ * y
  have hint_shift : ∫⁻ x in {x | α * r ≤ ρ (y₀⁻¹ * x)},
      ‖ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (K_seq N (y⁻¹ * x)) -
        ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (K_seq N (y₀⁻¹ * x))‖ₑ ∂(haarProb G) =
      ∫⁻ x in {x | α * r ≤ ρ x}, ‖K_seq N (h⁻¹ * x) - K_seq N x‖ₑ ∂(haarProb G) := by
    have hmA : MeasurableSet {x | α * r ≤ ρ (y₀⁻¹ * x)} :=
      (hρ_meas.comp (continuous_const.mul continuous_id).measurable) measurableSet_Ici
    have hmB : MeasurableSet {x | α * r ≤ ρ x} := hρ_meas measurableSet_Ici
    rw [← lintegral_indicator hmA, ← lintegral_mul_left_eq_self _ y₀, ← lintegral_indicator hmB]
    refine lintegral_congr fun x ↦ ?_
    have hmem_iff : y₀ * x ∈ {w | α * r ≤ ρ (y₀⁻¹ * w)} ↔ x ∈ {w | α * r ≤ ρ w} := by simp
    by_cases hx : x ∈ {w | α * r ≤ ρ w}
    · rw [indicator_of_mem (hmem_iff.mpr hx), indicator_of_mem hx, enorm_smulRight_one_sub]
      have ha1 : y⁻¹ * (y₀ * x) = h⁻¹ * x := by dsimp [h]; group
      have ha2 : y₀⁻¹ * (y₀ * x) = x := by group
      rw [ha1, ha2]
    · rw [indicator_of_notMem (mt hmem_iff.mp hx), indicator_of_notMem hx]
  rw [hint_shift]
  have hK₀_bound : ∫⁻ x in {x | α * r ≤ ρ x}, ‖K₀ (h⁻¹ * x) - K₀ x‖ₑ ∂(haarProb G) ≤
      ENNReal.ofReal (B_0 * (‖T‖ + Real.sqrt C_cdg)) := by
    have htot : ∫⁻ x, ‖K₀ (h⁻¹ * x) - K₀ x‖ₑ ∂(haarProb G) ≤ 2 * ∫⁻ x, ‖K₀ x‖ₑ ∂(haarProb G) :=
      ((lintegral_mono fun _ ↦ eNorm_sub_le).trans_eq
        (lintegral_add_right _ K₀.continuous.measurable.eNorm)).trans_eq
        (by rw [lintegral_mul_left_eq_self (fun x ↦ ‖K₀ x‖ₑ) h⁻¹, two_mul])
    have h1 := lintegral_enorm_continuousMap_le (φ 0) (hφk 0).2.2.2.1
    have h2 : ∫⁻ x, ‖(T (ContinuousMap.toLp 2 (haarProb G) ℂ (φ 0))) x‖ₑ ∂(haarProb G) ≤
        ENNReal.ofReal (C₂ * r₀ ^ (-(1 / 2 : ℝ)) * ‖T‖) := by
      rw [← setLIntegral_univ]
      refine (setLIntegral_enorm_le_sqrt_mul_norm _ univ zero_le_one (by simp)).trans
        (ENNReal.ofReal_le_ofReal ?_); rw [Real.sqrt_one, one_mul]
      exact (T.le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left (by simpa using (hφk 0).2.2.2.2.1) (norm_nonneg T)).trans_eq
          (mul_comm _ _))
    have hK₀_L1 : ∫⁻ x, ‖K₀ x‖ₑ ∂(haarProb G) ≤
        ENNReal.ofReal (C₁ * C₂ * r₀ ^ (-(1 / 2 : ℝ)) * ‖T‖) :=
      ((lintegral_enorm_convolutionCLM_le (φ 0) _).trans (mul_le_mul' h1 h2)).trans_eq
        (by rw [← ENNReal.ofReal_mul hC₁]; congr 1; ring)
    refine (setLIntegral_le_lintegral _ _).trans (htot.trans ((mul_le_mul_right hK₀_L1 2).trans ?_))
    rw [two_mul_ofReal]; have hfac : 0 ≤ 2 * C₁ * C₂ * r₀ ^ (-(1 / 2 : ℝ)) := by positivity
    exact ENNReal.ofReal_le_ofReal (by dsimp [B_0]; nlinarith [Real.sqrt_nonneg C_cdg])
  have hKd := fun k ↦ dyadicMollifier_piece_smooth_and_tail hn hε hCvol hρ_meas hd hvol hφ
    hCcdg hwt hr hyy₀ k
  have hmK0 : Measurable (fun x : G ↦ ‖K₀ (h⁻¹ * x) - K₀ x‖ₑ) :=
    ((K₀.continuous.comp (continuous_const.mul continuous_id)).sub K₀.continuous).measurable.eNorm
  have hmKd : ∀ k : ℕ, Measurable (fun x : G ↦ ‖Kd k (h⁻¹ * x) - Kd k x‖ₑ) := fun k ↦
    (((Kd k).continuous.comp (continuous_const.mul continuous_id)).sub
      (Kd k).continuous).measurable.eNorm
  have hsum_split : ∫⁻ x in {x | α * r ≤ ρ x}, ‖K_seq N (h⁻¹ * x) - K_seq N x‖ₑ ∂(haarProb G) ≤
      (∫⁻ x in {x | α * r ≤ ρ x}, ‖K₀ (h⁻¹ * x) - K₀ x‖ₑ ∂(haarProb G)) +
        ∑ k ∈ Finset.range N,
          ∫⁻ x in {x | α * r ≤ ρ x}, ‖Kd k (h⁻¹ * x) - Kd k x‖ₑ ∂(haarProb G) := by
    refine (lintegral_mono fun x ↦ ?_).trans_eq
      (by rw [lintegral_add_left hmK0, lintegral_finsetSum _ fun k _ ↦ hmKd k])
    rw [show K_seq N (h⁻¹ * x) - K_seq N x =
        (K₀ (h⁻¹ * x) - K₀ x) - ∑ k ∈ Finset.range N, (Kd k (h⁻¹ * x) - Kd k x) by
      simp only [K_seq, ContinuousMap.sub_apply, ContinuousMap.coe_sum, Finset.sum_apply,
        Finset.sum_sub_distrib]; ring]
    exact eNorm_sub_le.trans (add_le_add le_rfl (eNorm_sum_le _ _))
  have : 0 ≤ C_tail := by dsimp [C_tail]; positivity
  have : 0 ≤ C_L1_psi := by dsimp [C_L1_psi]; positivity
  have htail_sum := finset_sum_dyadic_smooth_tail_le hn hr₀ hRsupp hε hr
    (by positivity : 0 ≤ C_lip * (1 + (2 : ℝ) ^ (1 / n)) * C_L1_psi * (‖T‖ + Real.sqrt C_cdg))
    (by positivity : 0 ≤ 4 * C₁ * C_tail * (‖T‖ + Real.sqrt C_cdg))
    (fun k ↦ ∫⁻ x in {x | α * r ≤ ρ x}, ‖Kd k (h⁻¹ * x) - Kd k x‖ₑ ∂(haarProb G))
    (fun k ↦ (hKd k).1) (fun k ↦ (hKd k).2) N
  have : 0 ≤ B_0 := by dsimp [B_0]; positivity
  have : 0 ≤ B_sm := by dsimp [B_sm]; positivity
  have : 0 ≤ B_tl := by dsimp [B_tl]; positivity
  exact (hsum_split.trans (add_le_add hK₀_bound htail_sum)).trans_eq <| by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1
    dsimp [B_geom, B_sm, B_tl]; ring

variable [T2Space G]

/-- **Coifman–de Guzman weak-type `(1, 1)` theorem** on compact doubling groups. -/
theorem coifmanDeGuzman_weakOneOne {ρ : G → ℝ} {n K C_d C_vol r₀ C₁ C₂ R_supp C_lip ε : ℝ}
    (hn : 0 < n) (hε : 0 < ε) (hCvol : 0 ≤ C_vol) (hρ_meas : Measurable ρ)
    (hd : IsDoublingQuasiMetricMeasure (fun x y : G ↦ ρ (y⁻¹ * x)) K (haarProb G) C_d)
    (hvol : ∀ s > 0, haarProb G {x | ρ x < s} ≤ ENNReal.ofReal (C_vol * s ^ n))
    {φ : ℕ → C(G, ℂ)} (hφ : IsDyadicMollifierFamily ρ n r₀ C₁ C₂ R_supp C_lip φ) :
    ∃ C_w : ℝ, 0 < C_w ∧
      ∀ (T : Lp ℂ 2 (haarProb G) →L[ℂ] Lp ℂ 2 (haarProb G)) (C_cdg : ℝ),
        0 ≤ C_cdg → IsLeftInvariantOp T →
        (∀ k : ℕ,
          ∫⁻ x, ‖(T (ContinuousMap.toLp 2 (haarProb G) ℂ (φ k - φ (k + 1)))) x‖ₑ ^ (2 : ℝ) *
            ENNReal.ofReal (ρ x ^ (n * (1 + ε))) ∂(haarProb G) ≤
              ENNReal.ofReal (C_cdg * (r₀ * (2 : ℝ)⁻¹ ^ k) ^ ε)) →
        ∀ (f : Lp ℂ 2 (haarProb G)) (t : ℝ), 0 < t →
          ENNReal.ofReal t * haarProb G {x | ENNReal.ofReal t < ‖(T f) x‖ₑ} ≤
            ENNReal.ofReal (C_w * (‖T‖ + Real.sqrt C_cdg)) * ∫⁻ x, ‖f x‖ₑ ∂(haarProb G) := by
  obtain ⟨α, B_geom, Φ_seq, _, hBgeom_nn, _, _, hΦ_L1, hΦ_tend, htrunc⟩ :=
    coifmanDeGuzman_truncated_kernels hn hε hCvol hρ_meas hd hvol hφ
  set C_w : ℝ := weakOneOneConst K C_d α * (C₁ ^ 2 + B_geom + 1)
  have hwc_pos := weakOneOneConst_pos (K := K) (C_d := C_d) (α := α) (zero_le_one.trans hd.one_le_C)
  refine ⟨C_w, mul_pos hwc_pos (by positivity), fun T C_cdg hCcdg hT_inv hwt f t ht ↦ ?_⟩
  obtain ⟨K_seq, _, hOff, hHorm⟩ := htrunc T C_cdg hCcdg hT_inv hwt
  refine weakOneOne_of_tendsto_L2 (T_seq := fun N ↦ T.comp (convolutionOperator (Φ_seq N)))
    (fun g ↦ (T.continuous.tendsto g).comp (hΦ_tend g)) (fun N g s hs ↦ ?_) f ht
  refine (weakOneOne_of_quasiHormander hd (hOff N) (hHorm N) g hs).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  have hop_N := opNorm_comp_convolutionOperator_le (Φ_seq N) (hΦ_L1 N) T
  dsimp only [C_w]; rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (by nlinarith [hop_N, norm_nonneg T, Real.sqrt_nonneg C_cdg, sq_nonneg C₁]) hwc_pos.le

/-- **Coifman–de Guzman strong-type `(p, p)` theorem (`1 < p < ∞`)** on compact doubling groups.
Handles `1 < p < 2` by Marcinkiewicz interpolation, `p = 2` directly, and `2 < p < ∞` via the
adjoint inversion identity `adjoint_apply_of_isClassFun_of_isSymmetricKernel`. -/
theorem coifmanDeGuzman_eLpNorm_le {ρ : G → ℝ} {n K C_d C_vol r₀ C₁ C₂ R_supp C_lip ε p : ℝ}
    (hn : 0 < n) (hε : 0 < ε) (hCvol : 0 ≤ C_vol) (hρ_inv : ∀ x, ρ x⁻¹ = ρ x)
    (hρ_meas : Measurable ρ)
    (hd : IsDoublingQuasiMetricMeasure (fun x y : G ↦ ρ (y⁻¹ * x)) K (haarProb G) C_d)
    (hvol : ∀ s > 0, haarProb G {x | ρ x < s} ≤ ENNReal.ofReal (C_vol * s ^ n))
    {φ : ℕ → C(G, ℂ)} (hφ : IsDyadicMollifierFamily ρ n r₀ C₁ C₂ R_supp C_lip φ) (hp : 1 < p) :
    ∃ C_p : ℝ, 0 < C_p ∧
      ∀ (T : Lp ℂ 2 (haarProb G) →L[ℂ] Lp ℂ 2 (haarProb G)) (C_cdg : ℝ),
        0 ≤ C_cdg → IsLeftInvariantOp T →
        (∀ k : ℕ,
          ∫⁻ x, ‖(T (ContinuousMap.toLp 2 (haarProb G) ℂ (φ k - φ (k + 1)))) x‖ₑ ^ (2 : ℝ) *
            ENNReal.ofReal (ρ x ^ (n * (1 + ε))) ∂(haarProb G) ≤
              ENNReal.ofReal (C_cdg * (r₀ * (2 : ℝ)⁻¹ ^ k) ^ ε)) →
        ∀ f : Lp ℂ 2 (haarProb G),
          eLpNorm (T f) (ENNReal.ofReal p) (haarProb G) ≤
            ENNReal.ofReal (C_p * (‖T‖ + Real.sqrt C_cdg)) *
              eLpNorm f (ENNReal.ofReal p) (haarProb G) := by
  obtain ⟨C_w, hCw_pos, hweak_all⟩ := coifmanDeGuzman_weakOneOne hn hε hCvol hρ_meas hd hvol hφ
  have hsub : ∀ {q : ℝ}, 1 < q → q < 2 →
      ∀ (S : Lp ℂ 2 (haarProb G) →L[ℂ] Lp ℂ 2 (haarProb G)) (C_cdg : ℝ),
        0 ≤ C_cdg → IsLeftInvariantOp S → CdGWeightBound ρ n r₀ ε C_cdg φ S →
        ∀ f : Lp ℂ 2 (haarProb G),
          eLpNorm (S f) (ENNReal.ofReal q) (haarProb G) ≤
            ENNReal.ofReal (marcinkiewiczConst q * C_w ^ (1 - (2 - 2 / q)) *
              (‖S‖ + Real.sqrt C_cdg)) * eLpNorm f (ENNReal.ofReal q) (haarProb G) :=
      fun {q} hq1 hq2 S C_cdg hCcdg hS_inv hSwt f ↦ by
    set M := ‖S‖ + Real.sqrt C_cdg
    have hM_nn : 0 ≤ M := add_nonneg (norm_nonneg S) (Real.sqrt_nonneg C_cdg)
    have hθ_pos : 0 < 2 - 2 / q := by
      have := (div_lt_iff₀ (zero_lt_one.trans hq1)).mpr (by linarith : (2 : ℝ) < 2 * q); linarith
    have h1θ_pos : 0 < 1 - (2 - 2 / q) := by
      have : 2 < (2 + q) / q := (lt_div_iff₀ (zero_lt_one.trans hq1)).mpr (by linarith)
      rw [show (2 + q) / q = 2 / q + 1 by field_simp] at this; linarith
    refine (eLpNorm_le_geometricMean_of_weakOneOne S (mul_nonneg hCw_pos.le hM_nn) hM_nn
      (le_add_of_nonneg_right (Real.sqrt_nonneg C_cdg)) (hweak_all S C_cdg hCcdg hS_inv hSwt)
      hq1 hq2 f).trans_eq ?_
    congr 2; rw [Real.mul_rpow hCw_pos.le hM_nn, mul_assoc (marcinkiewiczConst q),
      mul_assoc (C_w ^ (1 - (2 - 2 / q))), ← mul_assoc (marcinkiewiczConst q)]; congr 1
    by_cases hM0 : M = 0
    · simp [hM0, Real.zero_rpow h1θ_pos.ne', Real.zero_rpow hθ_pos.ne']
    · rw [← Real.rpow_add (lt_of_le_of_ne hM_nn (Ne.symm hM0)), sub_add_cancel, Real.rpow_one]
  rcases lt_trichotomy p 2 with hp2 | rfl | hp2
  · exact ⟨marcinkiewiczConst p * C_w ^ (1 - (2 - 2 / p)),
      mul_pos (marcinkiewiczConst_pos hp hp2) (Real.rpow_pos_of_pos hCw_pos _),
      fun T C_cdg hCcdg hT_inv hwt f ↦ hsub hp hp2 T C_cdg hCcdg hT_inv hwt f⟩
  · refine ⟨1, one_pos, fun T C_cdg _ _ _ f ↦ ?_⟩; rw [ENNReal.ofReal_ofNat, one_mul]
    exact (by simpa only [Lp.eNorm_def, ofReal_norm] using T.le_opENorm f :
      eLpNorm (T f) 2 (haarProb G) ≤ ENNReal.ofReal ‖T‖ * eLpNorm f 2 (haarProb G)).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (Real.sqrt_nonneg _))) _)
  · have : SigmaFinite (haarProb G) := inferInstance
    set q : ℝ := p / (p - 1)
    have hq1 : 1 < q := by rw [one_lt_div (by linarith)]; linarith
    have hq2 : q < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
    have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) :=
      (Real.holderConjugate_iff.mpr ⟨by linarith, by dsimp [q]; field_simp; ring⟩).ennrealOfReal
    refine ⟨marcinkiewiczConst q * C_w ^ (1 - (2 - 2 / q)),
      mul_pos (marcinkiewiczConst_pos hq1 hq2) (Real.rpow_pos_of_pos hCw_pos _),
      fun T C_cdg hCcdg hT_inv hwt f ↦ ?_⟩
    simpa only [ContinuousLinearMap.adjoint.norm_map T] using
      ContinuousLinearMap.eLpNorm_le_of_eLpNorm_adjoint_le (𝕜 := ℂ)
        (p := ENNReal.ofReal p) (p' := ENNReal.ofReal q) (q := ENNReal.ofReal p)
        (q' := ENNReal.ofReal q) T ENNReal.ofReal_ne_top
        (fun g ↦ hsub hq1 hq2 (ContinuousLinearMap.adjoint T) C_cdg hCcdg hT_inv.adjoint
          (adjoint_weighted_L2_le hρ_inv hφ hT_inv hwt) g) f

/-- **Coifman–de Guzman `L^p` extension (`1 < p < ∞`)**: unique bounded linear extension to `L^p(G)`
with operator norm controlled linearly by `‖T‖ + √C_cdg`. -/
theorem coifmanDeGuzman_extendToLp {ρ : G → ℝ} {n K C_d C_vol r₀ C₁ C₂ R_supp C_lip ε p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)]
    (hn : 0 < n) (hε : 0 < ε) (hCvol : 0 ≤ C_vol) (hρ_inv : ∀ x, ρ x⁻¹ = ρ x)
    (hρ_meas : Measurable ρ)
    (hd : IsDoublingQuasiMetricMeasure (fun x y : G ↦ ρ (y⁻¹ * x)) K (haarProb G) C_d)
    (hvol : ∀ s > 0, haarProb G {x | ρ x < s} ≤ ENNReal.ofReal (C_vol * s ^ n))
    {φ : ℕ → C(G, ℂ)} (hφ : IsDyadicMollifierFamily ρ n r₀ C₁ C₂ R_supp C_lip φ) (hp : 1 < p) :
    ∃ C_p : ℝ, 0 < C_p ∧
      ∀ (T : Lp ℂ 2 (haarProb G) →L[ℂ] Lp ℂ 2 (haarProb G)) (C_cdg : ℝ),
        0 ≤ C_cdg → IsLeftInvariantOp T →
        (∀ k : ℕ,
          ∫⁻ x, ‖(T (ContinuousMap.toLp 2 (haarProb G) ℂ (φ k - φ (k + 1)))) x‖ₑ ^ (2 : ℝ) *
            ENNReal.ofReal (ρ x ^ (n * (1 + ε))) ∂(haarProb G) ≤
              ENNReal.ofReal (C_cdg * (r₀ * (2 : ℝ)⁻¹ ^ k) ^ ε)) →
        ∃! S : Lp ℂ (ENNReal.ofReal p) (haarProb G) →L[ℂ] Lp ℂ (ENNReal.ofReal p) (haarProb G),
          (∀ (f : Lp ℂ (ENNReal.ofReal p) (haarProb G)) (hf2 : MemLp f 2 (haarProb G)),
            (S f : G → ℂ) =ᵐ[haarProb G] T (hf2.toLp f)) ∧
          ‖S‖ ≤ C_p * (‖T‖ + Real.sqrt C_cdg) := by
  obtain ⟨C_p, hCp_pos, hLp⟩ := coifmanDeGuzman_eLpNorm_le hn hε hCvol hρ_inv hρ_meas hd hvol hφ hp
  refine ⟨C_p, hCp_pos, fun T C_cdg hCcdg hT_inv hwt ↦ ?_⟩
  have hT_bound := hLp T C_cdg hCcdg hT_inv hwt
  have hC_nn : 0 ≤ C_p * (‖T‖ + Real.sqrt C_cdg) :=
    mul_nonneg hCp_pos.le (add_nonneg (norm_nonneg T) (Real.sqrt_nonneg C_cdg))
  exact ⟨extendToLp T hT_bound,
    ⟨extendToLp_apply_of_memLp ENNReal.ofReal_ne_top hC_nn T hT_bound,
      opNorm_extendToLp_le ENNReal.ofReal_ne_top hC_nn T hT_bound⟩,
    fun S ⟨hS_ae, _⟩ ↦ extendToLp_unique ENNReal.ofReal_ne_top hC_nn T hT_bound S hS_ae⟩

omit [T2Space G] in
/-- **Coifman–de Guzman `L^∞ → BMO` mean-oscillation bound** on compact doubling groups. -/
theorem coifmanDeGuzman_ballOsc_le {ρ : G → ℝ} {n K C_d C_vol r₀ C₁ C₂ R_supp C_lip ε : ℝ}
    (hn : 0 < n) (hε : 0 < ε) (hCvol : 0 ≤ C_vol) (hρ_inv : ∀ x, ρ x⁻¹ = ρ x)
    (hρ_meas : Measurable ρ)
    (hd : IsDoublingQuasiMetricMeasure (fun x y : G ↦ ρ (y⁻¹ * x)) K (haarProb G) C_d)
    (hvol : ∀ s > 0, haarProb G {x | ρ x < s} ≤ ENNReal.ofReal (C_vol * s ^ n))
    {φ : ℕ → C(G, ℂ)} (hφ : IsDyadicMollifierFamily ρ n r₀ C₁ C₂ R_supp C_lip φ) :
    ∃ C_bmo : ℝ, 0 < C_bmo ∧
      ∀ (T : Lp ℂ 2 (haarProb G) →L[ℂ] Lp ℂ 2 (haarProb G)) (C_cdg : ℝ),
        0 ≤ C_cdg → IsLeftInvariantOp T →
        (∀ k : ℕ,
          ∫⁻ x, ‖(T (ContinuousMap.toLp 2 (haarProb G) ℂ (φ k - φ (k + 1)))) x‖ₑ ^ (2 : ℝ) *
            ENNReal.ofReal (ρ x ^ (n * (1 + ε))) ∂(haarProb G) ≤
              ENNReal.ofReal (C_cdg * (r₀ * (2 : ℝ)⁻¹ ^ k) ^ ε)) →
        ∀ (f : Lp ℂ 2 (haarProb G)) (x₀ : G) (R : ℝ), 0 < R →
          ⨍⁻ x in qball (fun x y : G ↦ ρ (y⁻¹ * x)) x₀ R,
              ‖(T f) x - (⨍ y in qball (fun x y : G ↦ ρ (y⁻¹ * x)) x₀ R,
                (T f) y ∂(haarProb G))‖ₑ ∂(haarProb G) ≤
            ENNReal.ofReal (C_bmo * (‖T‖ + Real.sqrt C_cdg)) * eLpNorm f ∞ (haarProb G) := by
  let d : G → G → ℝ := fun x y ↦ ρ (y⁻¹ * x)
  change IsDoublingQuasiMetricMeasure d K (haarProb G) C_d at hd
  obtain ⟨α, B_geom, Φ_seq, _, hBgeom_nn, hΦ_class, hΦ_sym, hΦ_L1, hΦ_tend, htrunc⟩ :=
    coifmanDeGuzman_truncated_kernels hn hε hCvol hρ_meas hd hvol hφ
  set C_dbl : ℝ := C_d ^ Nat.clog 2 ⌈α⌉₊
  have hCdbl_pos : 0 < C_dbl := zero_lt_one.trans_le (one_le_pow₀ hd.one_le_C)
  set C_bmo : ℝ := 2 * Real.sqrt C_dbl * C₁ ^ 2 + 2 * B_geom + 1
  have hCbmo_pos : 0 < C_bmo := by dsimp [C_bmo]; positivity
  refine ⟨C_bmo, hCbmo_pos, fun T C_cdg hCcdg hT_inv hwt f x₀ R hR ↦ ?_⟩
  set B : Set G := qball d x₀ R
  have hB_pos : 0 < haarProb G B := hd.measure_qball_pos x₀ hR
  have hB_top : haarProb G B < ⊤ := hd.measure_qball_lt_top x₀ hR
  by_cases h0 : ‖T‖ + Real.sqrt C_cdg = 0
  · have hT0 : T = 0 :=
      norm_eq_zero.mp (le_antisymm (by linarith [Real.sqrt_nonneg C_cdg]) (norm_nonneg T))
    rw [hT0, zero_apply]
    have hosc0 := setLAverage_osc_le_two_mul_sub_const B hB_pos hB_top 0 0
    have hint0 : ∫⁻ x in B, ‖(0 : Lp ℂ 2 (haarProb G)) x - 0‖ₑ ∂(haarProb G) = 0 :=
      (lintegral_congr_ae (ae_restrict_of_ae <| (Lp.coeFn_zero ℂ 2 (haarProb G)).mono fun x hx ↦ by
        rw [hx, Pi.zero_apply, sub_zero, eNorm_zero])).trans lintegral_zero
    exact (hosc0.trans_eq (by rw [setLAverage_eq, hint0, ENNReal.zero_div, mul_zero])).trans zero_le
  have hTB_pos : 0 < ‖T‖ + Real.sqrt C_cdg :=
    lt_of_le_of_ne (add_nonneg (norm_nonneg T) (Real.sqrt_nonneg C_cdg)) (Ne.symm h0)
  by_cases htop : eLpNorm f ∞ (haarProb G) = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mul_pos hCbmo_pos hTB_pos)).ne']
    exact le_top
  obtain ⟨K_T, hT_ae, _, _⟩ := htrunc T C_cdg hCcdg hT_inv hwt
  obtain ⟨K_adj, hTadj_ae, _, hHorm_adj⟩ := htrunc (ContinuousLinearMap.adjoint T) C_cdg hCcdg
    hT_inv.adjoint (adjoint_weighted_L2_le hρ_inv hφ hT_inv hwt)
  refine ballOsc_le_of_tendsto_L2 B hB_pos hB_top
    (T_seq := fun N ↦ T.comp (convolutionOperator (Φ_seq N)))
    (fun g ↦ (T.continuous.tendsto g).comp (hΦ_tend g)) f fun N ↦ ?_
  set T_N := T.comp (convolutionOperator (Φ_seq N))
  set Bstar : Set G := qball d x₀ (α * R)
  have hBstar_meas : MeasurableSet Bstar := (hd.isOpen_qball x₀ (α * R)).measurableSet
  have hm₁ := (Lp.memLp f).indicator hBstar_meas.nullMeasurableSet
  have hm₂ := (Lp.memLp f).indicator hBstar_meas.compl.nullMeasurableSet
  set f₁ : Lp ℂ 2 (haarProb G) := hm₁.toLp (Bstar.indicator f)
  set f₂ : Lp ℂ 2 (haarProb G) := hm₂.toLp (Bstarᶜ.indicator f)
  have hf_split : T_N f = T_N f₁ + T_N f₂ := by
    rw [← map_add]; congr 1; refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add f₁ f₂, hm₁.coeFn_toLp, hm₂.coeFn_toLp] with y ha h₁ h₂
    rw [ha, Pi.add_apply, h₁, h₂, indicator_self_add_compl_apply]
  have hop_N := opNorm_comp_convolutionOperator_le (Φ_seq N) (hΦ_L1 N) T
  have hterm₁ := setLAverage_local_indicator_le hd f htop x₀ hR α T_N (by positivity) hop_N hm₁
  let K_T_inv : C(G, ℂ) :=
    ⟨fun x ↦ star (K_T N x⁻¹), continuous_star.comp ((K_T N).continuous.comp continuous_inv)⟩
  have hK_eq : K_adj N = K_T_inv := by
    refine ContinuousMap.toLp_injective (E := ℂ) (𝕜 := ℂ) (p := 2) (haarProb G) (Lp.ext ?_)
    have hinv_ae : (fun x : G ↦ (T (ContinuousMap.toLp 2 (haarProb G) ℂ (Φ_seq N)) : G → ℂ) x⁻¹)
        =ᵐ[haarProb G] fun x ↦ K_T N x⁻¹ :=
      (Measure.measurePreserving_inv (haarProb G)).quasiMeasurePreserving.ae_eq_comp (hT_ae N)
    filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (haarProb G) (𝕜 := ℂ) (K_adj N),
      hTadj_ae N,
      hT_inv.adjoint_apply_of_isClassFun_of_isSymmetricKernel (Φ_seq N) (hΦ_class N) (hΦ_sym N),
      hinv_ae, ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (haarProb G) (𝕜 := ℂ) K_T_inv]
      with x h1 h2 h3 h4 h5
    rw [h1, ← h2, h3, h4, h5]; rfl
  have hKT_eq_adj : ∀ z : G, K_T N z = star (K_adj N z⁻¹) := fun z ↦ by
    simpa [K_T_inv] using (congrArg star (congrFun (congrArg DFunLike.coe hK_eq) z⁻¹)).symm
  have hint_f₂ : ∀ z : G, Integrable (fun y ↦ f₂ y * K_T N (y⁻¹ * z)) (haarProb G) := fun z ↦ by
    have hf₂_1 : Integrable f₂ (haarProb G) := (Lp.memLp f₂).integrable one_le_two
    have hcont : Continuous (fun y : G ↦ K_T N (y⁻¹ * z)) :=
      (K_T N).continuous.comp (continuous_inv.mul continuous_const)
    refine Integrable.mono' (hf₂_1.norm.mul_const ‖K_T N‖)
      (hf₂_1.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left ((K_T N).norm_coe_le_norm _) (norm_nonneg _)
  let c_N : ℂ := ∫ y, f₂ y * K_T N (y⁻¹ * x₀) ∂(haarProb G)
  have hf_ae_top : ∀ᵐ y ∂(haarProb G), ‖f y‖ₑ ≤ eLpNorm f ∞ (haarProb G) := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]; exact eNorm_ae_le_eLpNormEssSup f _
  have hterm₂ : ⨍⁻ x in B, ‖(T_N f₂) x - c_N‖ₑ ∂(haarProb G) ≤
      ENNReal.ofReal (B_geom * (‖T‖ + Real.sqrt C_cdg)) * eLpNorm f ∞ (haarProb G) := by
    have hae_B : ∀ᵐ x ∂(haarProb G).restrict B, ‖(T_N f₂) x - c_N‖ₑ ≤
        ENNReal.ofReal (B_geom * (‖T‖ + Real.sqrt C_cdg)) * eLpNorm f ∞ (haarProb G) := by
      filter_upwards [ae_restrict_of_ae (hT_inv.apply_convolutionOperator_eq_rightConv
        (Φ_seq N) (hΦ_class N) (K_T N) (hT_ae N) f₂),
        ae_restrict_mem (hd.isOpen_qball x₀ R).measurableSet] with x hTx hxB
      have hdx : d x x₀ < R := by rw [← hd.isQuasiMetric.symm x₀ x]; exact mem_qball.mp hxB
      have hsub_int : (T_N f₂) x - c_N =
          ∫ y, f₂ y * (K_T N (y⁻¹ * x) - K_T N (y⁻¹ * x₀)) ∂(haarProb G) := by
        change (T (convolutionOperator (Φ_seq N) f₂) : G → ℂ) x - c_N = _
        rw [hTx, ← integral_sub (hint_f₂ x) (hint_f₂ x₀)]
        exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; rw [mul_sub])
      have hae_y : ∀ᵐ y ∂(haarProb G),
          ‖f₂ y * (K_T N (y⁻¹ * x) - K_T N (y⁻¹ * x₀))‖ₑ ≤
            {y | α * R ≤ d y x₀}.indicator (fun y ↦ eLpNorm f ∞ (haarProb G) *
              ‖ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (K_adj N (x⁻¹ * y)) -
                ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (K_adj N (x₀⁻¹ * y))‖ₑ) y := by
        filter_upwards [hm₂.coeFn_toLp, hf_ae_top] with y hy₂ hfy
        have hBstar_compl : y ∈ Bstarᶜ ↔ α * R ≤ d y x₀ := by
          simp only [Bstar, mem_compl_iff, mem_qball, not_lt, hd.isQuasiMetric.symm x₀ y]
        by_cases hyc : y ∈ Bstarᶜ
        · rw [hy₂, indicator_of_mem hyc, indicator_of_mem (hBstar_compl.mp hyc), eNorm_mul]
          refine mul_le_mul' hfy (le_of_eq ?_)
          have hinv1 : (y⁻¹ * x)⁻¹ = x⁻¹ * y := by group
          have hinv2 : (y⁻¹ * x₀)⁻¹ = x₀⁻¹ * y := by group
          rw [hKT_eq_adj (y⁻¹ * x), hKT_eq_adj (y⁻¹ * x₀), hinv1, hinv2, ← star_sub,
            enorm_star_complex, enorm_smulRight_one_sub]
        · rw [hy₂, indicator_of_notMem hyc, indicator_of_notMem (mt hBstar_compl.mpr hyc)]; simp
      have hm_set : MeasurableSet {y | α * R ≤ d y x₀} := by
        rw [show {y | α * R ≤ d y x₀} = Bstarᶜ by
          ext y; simp [Bstar, mem_qball, hd.isQuasiMetric.symm x₀ y]]
        exact hBstar_meas.compl
      calc ‖(T_N f₂) x - c_N‖ₑ
        _ ≤ ∫⁻ y, ‖f₂ y * (K_T N (y⁻¹ * x) - K_T N (y⁻¹ * x₀))‖ₑ ∂(haarProb G) := by
            rw [hsub_int]; exact eNorm_integral_le_lintegral_eNorm _
        _ ≤ eLpNorm f ∞ (haarProb G) * ∫⁻ y in {y | α * R ≤ d y x₀},
              ‖ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (K_adj N (x⁻¹ * y)) -
                ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
                  (K_adj N (x₀⁻¹ * y))‖ₑ ∂(haarProb G) :=
            ((lintegral_mono_ae hae_y).trans_eq (lintegral_indicator hm_set _)).trans_eq
              (lintegral_const_mul' _ _ htop)
        _ ≤ ENNReal.ofReal (B_geom * (‖T‖ + Real.sqrt C_cdg)) * eLpNorm f ∞ (haarProb G) := by
            rw [mul_comm (eLpNorm f ∞ (haarProb G))]; refine mul_le_mul_left ?_ _
            simpa only [ContinuousLinearMap.adjoint.norm_map T] using
              (hHorm_adj N).2.2.2 x₀ x R hR hdx
    rw [setLAverage_eq]
    exact (ENNReal.div_le_div_right ((lintegral_mono_ae hae_B).trans_eq (setLIntegral_const _ _))
      _).trans_eq (ENNReal.mul_div_cancel_right hB_pos.ne' hB_top.ne)
  have hsum_avg : ⨍⁻ x in B, ‖(T_N f) x - c_N‖ₑ ∂(haarProb G) ≤
      (⨍⁻ x in B, ‖(T_N f₁) x‖ₑ ∂(haarProb G)) + ⨍⁻ x in B, ‖(T_N f₂) x - c_N‖ₑ ∂(haarProb G) := by
    have hae_add : ∀ᵐ x ∂(haarProb G).restrict B,
        ‖(T_N f) x - c_N‖ₑ ≤ ‖(T_N f₁) x‖ₑ + ‖(T_N f₂) x - c_N‖ₑ := by
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (T_N f₁) (T_N f₂))] with x hx
      rw [hf_split, hx, Pi.add_apply, add_sub_assoc]; exact eNorm_add_le _ _
    rw [setLAverage_eq, setLAverage_eq, setLAverage_eq]
    exact (ENNReal.div_le_div_right ((lintegral_mono_ae hae_add).trans_eq
      (lintegral_add_left (Lp.stronglyMeasurable (T_N f₁)).eNorm _)) _).trans_eq ENNReal.add_div
  refine (setLAverage_osc_le_two_mul_sub_const B hB_pos hB_top (T_N f) c_N).trans ?_
  refine (mul_le_mul_right (hsum_avg.trans (add_le_add hterm₁ hterm₂)) 2).trans ?_
  rw [← add_mul, ← mul_assoc]; refine mul_le_mul_left ?_ _
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), two_mul_ofReal]
  refine ENNReal.ofReal_le_ofReal ?_; dsimp only [C_bmo, C_dbl]
  nlinarith [Real.sqrt_nonneg C_cdg,
    mul_nonneg (Real.sqrt_nonneg (C_d ^ Nat.clog 2 ⌈α⌉₊)) (sq_nonneg C₁), hTB_pos]

end MainTheorems

end DyadicMollifier

/-! ### 3. Nontrivial Positive and Negative Witnesses -/
section Witnesses

/-- Positive witness: on the nontrivial compact group `Multiplicative (ZMod 2)` with discrete
topology and discrete gauge `ρ x = if x = 1 then 0 else 1`, the normalized point-mass family at `1`
satisfies `PaperLib.CoifmanWeiss.IsDyadicMollifierFamily`. -/
theorem exists_isDyadicMollifierFamily_mul_zmod2 :
    ∃ φ : ℕ → C(Multiplicative (ZMod 2), ℂ),
      IsDyadicMollifierFamily (fun x : Multiplicative (ZMod 2) ↦ if x = 1 then 0 else 1)
        1 1 2 2 1 4 φ := by
  let G₂ := Multiplicative (ZMod 2)
  let g₀ : G₂ := Multiplicative.ofAdd 1
  have hg₀_ne : g₀ ≠ 1 := by decide
  have hg₀_inv : g₀⁻¹ = g₀ := by decide
  have hg₀_sq : g₀ * g₀ = 1 := by decide
  have hor : ∀ x : G₂, x = 1 ∨ x = g₀ := fun x ↦ by
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  let f : C(G₂, ℂ) := ⟨fun x ↦ if x = 1 then 2 else 0, continuous_of_discreteTopology⟩
  have hsum_two : ∀ x : G₂, f x + f (g₀ * x) = 2 := fun x ↦ by
    rcases hor x with rfl | rfl <;> simp [f, hg₀_ne, hg₀_sq]
  have hint_one : ∫ x, f x ∂(haarProb G₂) = 1 := by
    have hf_int : Integrable (fun x ↦ f x) (haarProb G₂) := integrable_continuousMap G₂ f
    have hg_int : Integrable (fun x ↦ f (g₀ * x)) (haarProb G₂) :=
      integrable_continuousMap G₂ (f.comp (.mulLeft g₀))
    have h1 : (∫ x, f x ∂(haarProb G₂)) + ∫ x, f (g₀ * x) ∂(haarProb G₂) =
        ∫ _, (2 : ℂ) ∂(haarProb G₂) :=
      (integral_add hf_int hg_int).symm.trans (integral_congr_ae (Eventually.of_forall hsum_two))
    rw [integral_mul_left_eq_self (fun x ↦ f x) g₀, integral_const, probReal_univ, one_smul] at h1
    linear_combination (1 / 2 : ℂ) * h1
  refine ⟨fun _ ↦ f, one_pos, by norm_num, by norm_num, one_pos, by norm_num, fun k ↦ ?_⟩
  have hr_le1 : (1 : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ 1 := by
    rw [one_mul]; exact pow_le_one₀ (by positivity) (by norm_num)
  have hr_pos : 0 < (1 : ℝ) * (2 : ℝ)⁻¹ ^ k := by positivity
  refine ⟨fun x g ↦ by rw [mul_comm g x, mul_inv_cancel_right],
    fun x ↦ by rcases hor x with rfl | rfl <;> simp [f, hg₀_ne, hg₀_inv],
    hint_one, ?_, ?_, ?_, ?_⟩
  · exact (integral_mono (integrable_continuousMap G₂ f).norm (integrable_const (2 : ℝ))
      fun x ↦ by rcases hor x with rfl | rfl <;> simp [f, hg₀_ne]).trans_eq (by simp)
  · have hmass : measureUnivNNReal (haarProb G₂) = 1 :=
      ENNReal.coe_inj.1 (by simp [coe_measureUnivNNReal])
    have hop : ‖(ContinuousMap.toLp (E := ℂ) 2 (haarProb G₂) ℂ)‖ ≤ 1 := by
      simpa [hmass] using ContinuousMap.toLp_norm_le (E := ℂ) (p := 2) (𝕜 := ℂ) (haarProb G₂)
    have hf_norm : ‖f‖ ≤ 2 := (ContinuousMap.norm_le _ (by norm_num)).2 fun x ↦ by
      rcases hor x with rfl | rfl <;> simp [f, hg₀_ne]
    have hpow_ge1 : 1 ≤ ((1 : ℝ) * (2 : ℝ)⁻¹ ^ k) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hr_pos.le]
      exact one_le_inv₀ (Real.rpow_pos_of_pos hr_pos _) |>.mpr
        (Real.rpow_le_one hr_pos.le hr_le1 (by positivity))
    exact ((ContinuousMap.toLp (E := ℂ) 2 (haarProb G₂) ℂ).le_opNorm f).trans
      ((mul_le_mul_of_nonneg_right hop (norm_nonneg f)).trans (by nlinarith))
  · intro x hx; rcases hor x with rfl | rfl
    · exact absurd (by simpa using hx : (2 : ℝ)⁻¹ ^ k < 0) (not_lt_of_ge (by positivity))
    · simp [f, hg₀_ne]
  · intro h; rcases hor h with rfl | rfl
    · simp
    · simp only [div_one, Real.rpow_one, hg₀_ne, ↓reduceIte, mul_one]
      have h4 : ∫ x, ‖f (g₀⁻¹ * x) - f x‖ ∂(haarProb G₂) ≤ 4 :=
        (integral_mono (integrable_continuousMap G₂ (f.comp (.mulLeft g₀⁻¹) - f)).norm
          (integrable_const (4 : ℝ)) fun x ↦ by
            rcases hor x with rfl | rfl <;>
              norm_num [f, hg₀_ne, hg₀_inv, hg₀_sq]).trans_eq (by simp)
      exact h4.trans ((le_div_iff₀ hr_pos).mpr (by linarith))

/-- Negative witness: the unit-integral symmetric class family `φ _ = 1` on `Circle` fails the
small-support requirement of `PaperLib.CoifmanWeiss.IsDyadicMollifierFamily` with chordal gauge
`ρ z = ‖(z : ℂ) - 1‖`. -/
theorem not_isDyadicMollifierFamily_const_one_circle :
    ¬ IsDyadicMollifierFamily (fun z : Circle ↦ ‖(z : ℂ) - 1‖) 1 1 1 1 1 0
        (fun _ ↦ ContinuousMap.const Circle 1) := by
  intro h
  have hsupp := (h.2.2.2.2.2 0).2.2.2.2.2.1 (-1 : Circle)
  have hlt : (1 : ℝ) * ((1 : ℝ) * (2 : ℝ)⁻¹ ^ 0) ^ (1 / (1 : ℝ)) < ‖((-1 : Circle) : ℂ) - 1‖ := by
    simp; norm_num
  exact one_ne_zero (hsupp hlt)

end Witnesses

end

end PaperLib.CoifmanWeiss
