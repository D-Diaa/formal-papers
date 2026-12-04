module

public import PaperLib.Analysis.InnerProductSpace.SingularSystem
public import PaperLib.NumericalAnalysis.InverseProblem.Core.TikhonovMorozovLandweber

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily

/-!
# Spectral Filter Regularization, Qualification, Saturation, and Bakushinskii's Theorem

General spectral regularization theory for bounded linear operators `T : H₁ →L[ℝ] H₂` between
real Hilbert spaces (Engl–Hanke–Neubauer, Chapters 3–4), proved using standard Lean axioms:
spectral filters (`spectralFilterOp`, `spectralResidual`), qualification (`HasQualificationWith`),
optimal Hölder rates (`spectralFilter_qualificationNu_holderSourceOpt`), canonical methods
(Tikhonov `ν₀ = 1`, `m`-iterated Tikhonov `ν₀ = m`, Showalter/Landweber/TSVD `ν₀ = ⊤`),
Neubauer saturation (`showalterIteratedTikhonov_saturatesAt_qMul2`, `tikhonov_saturatesAt_one`),
Bakushinskii's theorem (`bakushinskiiImpossibility_noNoiseFreeRate`), and non-vacuity witnesses.
-/

universe u v w

open Filter Topology
open scoped ENNReal InnerProductSpace lp
open PaperLib.NumericalAnalysis.InverseRegularization

namespace PaperLib.NumericalAnalysis.SchwarzFilterHalko

public section

/-! ### 1. General Spectral Filter Regularization and Qualification -/

section SpectralFilterDefs

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- General spectral regularization operator `R_α = g_α(T* T) ∘L T*`. -/
noncomputable def spectralFilterOp (T : H₁ →L[ℝ] H₂) (g : ℝ → ℝ → ℝ) (α : ℝ) : H₂ →L[ℝ] H₁ :=
  cfc (g α) (normalOp T) ∘L T.adjoint

/-- Definitional equation for `spectralFilterOp`. -/
theorem spectralFilterOp_def (T : H₁ →L[ℝ] H₂) (g : ℝ → ℝ → ℝ) (α : ℝ) :
    spectralFilterOp T g α = cfc (g α) (normalOp T) ∘L T.adjoint := by rfl

/-- Pointwise evaluation of `spectralFilterOp`. -/
@[simp, grind =]
theorem spectralFilterOp_apply (T : H₁ →L[ℝ] H₂) (g : ℝ → ℝ → ℝ) (α : ℝ) (y : H₂) :
    spectralFilterOp T g α y = cfc (g α) (normalOp T) (T.adjoint y) := by rfl

/-- Spectral residual (bias) filter function `r_α(t) = 1 - t * g_α(t)`. -/
def spectralResidual (g : ℝ → ℝ → ℝ) (α t : ℝ) : ℝ := 1 - t * g α t

/-- Definitional equation for `spectralResidual`. -/
theorem spectralResidual_def (g : ℝ → ℝ → ℝ) (α : ℝ) :
    spectralResidual g α = fun t : ℝ ↦ 1 - t * g α t := by rfl

/-- Pointwise evaluation of `spectralResidual`. -/
@[simp, grind =]
theorem spectralResidual_apply (g : ℝ → ℝ → ℝ) (α t : ℝ) :
    spectralResidual g α t = 1 - t * g α t := by rfl

/-- Explicit-constant spectral filter qualification on `[0, M]` up to `ν₀ : WithTop ℝ`. -/
def HasQualificationWith (g : ℝ → ℝ → ℝ) (M γ : ℝ) (c : ℝ → ℝ) (ν₀ : WithTop ℝ) : Prop :=
  0 ≤ γ ∧ (∀ α > 0, ∀ t ∈ Set.Icc 0 M, Real.sqrt t * |g α t| ≤ γ / Real.sqrt α) ∧
  (∀ ν : ℝ, 0 ≤ ν → (ν : WithTop ℝ) ≤ ν₀ →
    0 ≤ c ν ∧ ∀ α > 0, ∀ t ∈ Set.Icc 0 M, |1 - t * g α t| * t ^ ν ≤ c ν * α ^ ν)

/-- Definitional characterization of `HasQualificationWith`. -/
theorem hasQualificationWith_iff (g : ℝ → ℝ → ℝ) (M γ : ℝ) (c : ℝ → ℝ) (ν₀ : WithTop ℝ) :
    HasQualificationWith g M γ c ν₀ ↔ 0 ≤ γ ∧
      (∀ α > 0, ∀ t ∈ Set.Icc 0 M, Real.sqrt t * |g α t| ≤ γ / Real.sqrt α) ∧
      (∀ ν : ℝ, 0 ≤ ν → (ν : WithTop ℝ) ≤ ν₀ →
        0 ≤ c ν ∧ ∀ α > 0, ∀ t ∈ Set.Icc 0 M, |1 - t * g α t| * t ^ ν ≤ c ν * α ^ ν) :=
  Iff.rfl

/-- Qualification `ν₀ : WithTop ℝ` of a spectral filter family `g` on `[0, M]`. -/
def HasQualification (g : ℝ → ℝ → ℝ) (M : ℝ) (ν₀ : WithTop ℝ) : Prop :=
  ∃ (γ : ℝ) (c : ℝ → ℝ), HasQualificationWith g M γ c ν₀

/-- Definitional characterization of `HasQualification`. -/
theorem hasQualification_iff (g : ℝ → ℝ → ℝ) (M : ℝ) (ν₀ : WithTop ℝ) :
    HasQualification g M ν₀ ↔ ∃ (γ : ℝ) (c : ℝ → ℝ), HasQualificationWith g M γ c ν₀ :=
  Iff.rfl

/-- Qualification is antitone in `ν₀`. -/
theorem HasQualificationWith.mono {g : ℝ → ℝ → ℝ} {M γ : ℝ} {c : ℝ → ℝ}
    {ν₁ ν₂ : WithTop ℝ} (h : HasQualificationWith g M γ c ν₂) (hle : ν₁ ≤ ν₂) :
    HasQualificationWith g M γ c ν₁ :=
  ⟨h.1, h.2.1, fun ν hν₀ hν₁ ↦ h.2.2 ν hν₀ (hν₁.trans hle)⟩

/-- Qualification on `[0, M₂]` restricts to `[0, M₁]` for `M₁ ≤ M₂`. -/
theorem HasQualificationWith.mono_domain {g : ℝ → ℝ → ℝ} {M₁ M₂ γ : ℝ} {c : ℝ → ℝ}
    {ν₀ : WithTop ℝ} (h : HasQualificationWith g M₂ γ c ν₀) (hM : M₁ ≤ M₂) :
    HasQualificationWith g M₁ γ c ν₀ :=
  ⟨h.1, fun α hα t ht ↦ h.2.1 α hα t ⟨ht.1, ht.2.trans hM⟩, fun ν hν₀ hν ↦
    ⟨(h.2.2 ν hν₀ hν).1, fun α hα t ht ↦ (h.2.2 ν hν₀ hν).2 α hα t ⟨ht.1, ht.2.trans hM⟩⟩⟩

/-- Antitonicity of `HasQualification` in the qualification index `ν₀`. -/
theorem HasQualification.mono {g : ℝ → ℝ → ℝ} {M : ℝ} {ν₁ ν₂ : WithTop ℝ}
    (h : HasQualification g M ν₂) (hle : ν₁ ≤ ν₂) : HasQualification g M ν₁ :=
  let ⟨γ, c, hq⟩ := h; ⟨γ, c, hq.mono hle⟩

/-- Domain restriction of `HasQualification` from `[0, M₂]` to `[0, M₁]` when `M₁ ≤ M₂`. -/
theorem HasQualification.mono_domain {g : ℝ → ℝ → ℝ} {M₁ M₂ : ℝ} {ν₀ : WithTop ℝ}
    (h : HasQualification g M₂ ν₀) (hM : M₁ ≤ M₂) : HasQualification g M₁ ν₀ :=
  let ⟨γ, c, hq⟩ := h; ⟨γ, c, hq.mono_domain hM⟩

private theorem spectrum_normalOp_subset_Icc (T : H₁ →L[ℝ] H₂) :
    spectrum ℝ (normalOp T) ⊆ Set.Icc 0 (‖T‖ ^ 2) :=
  fun _ ht ↦ ⟨spectrum_normalOp_nonneg T ht, spectrum_normalOp_le T ht⟩

private theorem normalOp_eq_cfc_id' (T : H₁ →L[ℝ] H₂) :
    normalOp T = cfc (fun t : ℝ ↦ t) (normalOp T) :=
  (cfc_id' ℝ (normalOp T) (isSelfAdjoint_normalOp T)).symm

/-- Spectral composition `spectralFilterOp T g α ∘L T = cfc (fun t ↦ t * g α t) (T* T)`. -/
theorem spectralFilterOp_comp_self (T : H₁ →L[ℝ] H₂) {g : ℝ → ℝ → ℝ} {α : ℝ}
    (hcont : ContinuousOn (g α) (spectrum ℝ (normalOp T))) :
    spectralFilterOp T g α ∘L T = cfc (fun t : ℝ ↦ t * g α t) (normalOp T) := by
  have hcomp : spectralFilterOp T g α ∘L T = cfc (g α) (normalOp T) * normalOp T := by
    ext x; simp [spectralFilterOp_apply, normalOp_apply]
  rw [hcomp]; nth_rw 2 [normalOp_eq_cfc_id' T]
  rw [← cfc_mul (g α) (fun t : ℝ ↦ t) (normalOp T) hcont continuousOn_id]
  exact cfc_congr fun t _ ↦ mul_comm (g α t) t

/-- Exact-data bias representation `spectralFilterOp T g α (T x†) - x†`. -/
theorem spectralFilterOp_exact_sub (T : H₁ →L[ℝ] H₂) {g : ℝ → ℝ → ℝ} {α : ℝ}
    (hcont : ContinuousOn (g α) (spectrum ℝ (normalOp T))) (x_exact : H₁) :
    spectralFilterOp T g α (T x_exact) - x_exact =
      - cfc (spectralResidual g α) (normalOp T) x_exact := by
  have hfilter : (1 : H₁ →L[ℝ] H₁) - spectralFilterOp T g α ∘L T =
      cfc (spectralResidual g α) (normalOp T) := by
    rw [spectralFilterOp_comp_self T hcont,
      ← cfc_const_one ℝ (normalOp T) (isSelfAdjoint_normalOp T),
      ← cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun t : ℝ ↦ t * g α t) (normalOp T)
        continuousOn_const (continuousOn_id.mul hcont)]
    exact cfc_congr fun _ _ ↦ rfl
  rw [← hfilter, sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, neg_sub]

/-- Bias-plus-noise decomposition for `spectralFilterOp T g α yδ - x†`. -/
theorem spectralFilterOp_sub_eq (T : H₁ →L[ℝ] H₂) {g : ℝ → ℝ → ℝ} {α : ℝ}
    (hcont : ContinuousOn (g α) (spectrum ℝ (normalOp T)))
    {y : H₂} {x_exact : H₁} (hy : y = T x_exact) (yδ : H₂) :
    spectralFilterOp T g α yδ - x_exact =
      - cfc (spectralResidual g α) (normalOp T) x_exact + spectralFilterOp T g α (yδ - y) := by
  subst hy
  rw [show spectralFilterOp T g α yδ - x_exact = (spectralFilterOp T g α (T x_exact) - x_exact) +
      (spectralFilterOp T g α yδ - spectralFilterOp T g α (T x_exact)) by abel,
    spectralFilterOp_exact_sub T hcont x_exact, ← map_sub]

private theorem norm_comp_selfAdjoint_le_sqrt (T : H₁ →L[ℝ] H₂) {S : H₁ →L[ℝ] H₁}
    (hS : IsSelfAdjoint S) {c : ℝ} (hc : 0 ≤ c) (hbound : ‖S * normalOp T * S‖ ≤ c) :
    ‖T ∘L S‖ ≤ Real.sqrt c := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg c) fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  calc ‖(T ∘L S) x‖ ^ 2 = ⟪T (S x), T (S x)⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = ⟪S x, normalOp T (S x)⟫_ℝ := by rw [normalOp_apply, ContinuousLinearMap.adjoint_inner_right]
    _ = ⟪x, (S * normalOp T * S) x⟫_ℝ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, hS.adjoint_eq]; rfl
    _ ≤ ‖x‖ * (c * ‖x‖) := (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (((S * normalOp T * S).le_opNorm x).trans (by gcongr)) (norm_nonneg x))
    _ = (Real.sqrt c * ‖x‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hc]; ring

/-- Noise amplification bound `‖spectralFilterOp T g α‖ ≤ γ / √α`. -/
theorem opNorm_spectralFilterOp_le (T : H₁ →L[ℝ] H₂) {g : ℝ → ℝ → ℝ} {α γ : ℝ}
    (hα : 0 < α) (hγ : 0 ≤ γ) (hcont : ContinuousOn (g α) (spectrum ℝ (normalOp T)))
    (hstab : ∀ t ∈ spectrum ℝ (normalOp T), Real.sqrt t * |g α t| ≤ γ / Real.sqrt α) :
    ‖spectralFilterOp T g α‖ ≤ γ / Real.sqrt α := by
  set S := cfc (g α) (normalOp T); have hSsa : IsSelfAdjoint S := cfc_predicate _ _
  have hadj : (T ∘L S).adjoint = spectralFilterOp T g α := by
    rw [ContinuousLinearMap.adjoint_comp, hSsa.adjoint_eq]; rfl
  have hSprod : S * normalOp T * S = cfc (fun t : ℝ ↦ t * (g α t) ^ 2) (normalOp T) := by
    simp only [S]; nth_rw 2 [normalOp_eq_cfc_id' T]
    rw [← cfc_mul (g α) (fun t : ℝ ↦ t) (normalOp T) hcont continuousOn_id,
      ← cfc_mul (fun t : ℝ ↦ g α t * t) (g α) (normalOp T) (hcont.mul continuousOn_id) hcont]
    exact cfc_congr fun t _ ↦ by ring
  have hcfc : ‖S * normalOp T * S‖ ≤ (γ / Real.sqrt α) ^ 2 := by
    rw [hSprod]; refine norm_cfc_le (sq_nonneg _) fun t ht ↦ ?_
    have ht0 := spectrum_normalOp_nonneg T ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0 (sq_nonneg _))]
    have hsq := (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg t) (abs_nonneg _))
      (div_nonneg hγ (Real.sqrt_nonneg α))).mpr (hstab t ht)
    rwa [mul_pow, Real.sq_sqrt ht0, sq_abs] at hsq
  rw [← hadj, LinearIsometryEquiv.norm_map]
  exact (norm_comp_selfAdjoint_le_sqrt T hSsa (sq_nonneg _) hcfc).trans_eq
    (Real.sqrt_sq (div_nonneg hγ (Real.sqrt_pos.mpr hα).le))

/-- Exact-data bias bound `‖spectralFilterOp T g α (T x†) - x†‖ ≤ c * α ^ ν * ρ`. -/
theorem norm_spectralFilterOp_exact_sub_le (T : H₁ →L[ℝ] H₂) {g : ℝ → ℝ → ℝ}
    {α ν c ρ : ℝ} (hα : 0 < α) (hν : 0 < ν) (hc : 0 ≤ c)
    (hcont : ContinuousOn (g α) (spectrum ℝ (normalOp T)))
    (hbias : ∀ t ∈ spectrum ℝ (normalOp T), |1 - t * g α t| * t ^ ν ≤ c * α ^ ν)
    {w x_exact : H₁} (hw : ‖w‖ ≤ ρ) (hsrc : x_exact = normalOpPow T ν w) :
    ‖spectralFilterOp T g α (T x_exact) - x_exact‖ ≤ c * α ^ ν * ρ := by
  rw [spectralFilterOp_exact_sub T hcont x_exact, hsrc, normalOpPow_eq_cfc, ← mul_apply_eq_comp,
    ← cfc_mul (spectralResidual g α) (fun t : ℝ ↦ t ^ ν) (normalOp T) (continuousOn_const.sub
      (continuousOn_id.mul hcont)) (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hν.le), norm_neg]
  have hop : ‖cfc (fun t : ℝ ↦ spectralResidual g α t * t ^ ν) (normalOp T)‖ ≤ c * α ^ ν :=
    norm_cfc_le (mul_nonneg hc (Real.rpow_nonneg hα.le ν)) fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (spectrum_normalOp_nonneg T ht) ν), spectralResidual_apply]
      exact hbias t ht
  exact (ContinuousLinearMap.le_opNorm _ w).trans
    (mul_le_mul hop hw (norm_nonneg w) (by positivity))

private theorem rpow_ratio_mul_eq' {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a / b) ^ p * b = b ^ (1 - p) * a ^ p := by
  rw [Real.div_rpow ha.le hb.le, div_eq_mul_inv, ← Real.rpow_neg hb.le, mul_assoc]
  nth_rw 2 [← Real.rpow_one b]; rw [← Real.rpow_add hb, sub_eq_neg_add, mul_comm]

private theorem rpow_ratio_mul_rho' {δ ρ p : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (hp : 0 < p) :
    (δ / ρ) ^ (2 * p / (2 * p + 1)) * ρ = ρ ^ (1 / (2 * p + 1)) * δ ^ (2 * p / (2 * p + 1)) := by
  have : 2 * p + 1 ≠ 0 := by positivity
  rw [rpow_ratio_mul_eq' hδ hρ]; congr 2; field_simp; ring

private theorem rpow_inv_ratio_mul_delta' {ρ δ p : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hp : 0 < p) :
    (ρ / δ) ^ (1 / (2 * p + 1)) * δ = ρ ^ (1 / (2 * p + 1)) * δ ^ (2 * p / (2 * p + 1)) := by
  have : 2 * p + 1 ≠ 0 := by positivity
  rw [rpow_ratio_mul_eq' hρ hδ, mul_comm]; congr 2; field_simp; ring

/-- General a priori Hölder convergence rate for spectral filters with qualification `ν₀`. -/
theorem spectralFilter_qualificationNu_holderSourceOpt_of_bounds
    (T : H₁ →L[ℝ] H₂) {g : ℝ → ℝ → ℝ} {γ : ℝ} {c : ℝ → ℝ} {ν₀ : WithTop ℝ}
    (hq : HasQualificationWith g (‖T‖ ^ 2) γ c ν₀)
    {ν ρ δ α c₁ c₂ : ℝ} (hν₀ : 0 < ν) (hν : (ν : WithTop ℝ) ≤ ν₀)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hc₁ : 0 < c₁)
    (hα_lo : c₁ * (δ / ρ) ^ (2 / (2 * ν + 1)) ≤ α)
    (hα_hi : α ≤ c₂ * (δ / ρ) ^ (2 / (2 * ν + 1)))
    (hcont : ContinuousOn (g α) (Set.Icc 0 (‖T‖ ^ 2)))
    {w x_exact : H₁} (hw : ‖w‖ ≤ ρ) (hsrc : x_exact = normalOpPow T ν w)
    {yδ : H₂} (hyδ : ‖yδ - T x_exact‖ ≤ δ) :
    ‖spectralFilterOp T g α yδ - x_exact‖ ≤
      (c ν * c₂ ^ ν + γ / Real.sqrt c₁) *
        ρ ^ (1 / (2 * ν + 1)) * δ ^ (2 * ν / (2 * ν + 1)) := by
  have hα_pos : 0 < α := lt_of_lt_of_le (mul_pos hc₁ (Real.rpow_pos_of_pos (div_pos hδ hρ) _)) hα_lo
  have hc₂ : 0 < c₂ := by nlinarith [Real.rpow_pos_of_pos (div_pos hδ hρ) (2 / (2 * ν + 1))]
  have hcs := hcont.mono (spectrum_normalOp_subset_Icc T); have hqν := hq.2.2 ν hν₀.le hν
  have hdecomp : ‖spectralFilterOp T g α yδ - x_exact‖ ≤
      ‖spectralFilterOp T g α (T x_exact) - x_exact‖ + ‖spectralFilterOp T g α (yδ - T x_exact)‖ :=
    (congrArg norm (by simp only [map_sub]; abel)).trans_le (norm_add_le _ _)
  have hα_pow : α ^ ν ≤ c₂ ^ ν * (δ / ρ) ^ (2 * ν / (2 * ν + 1)) :=
    (Real.rpow_le_rpow hα_pos.le hα_hi hν₀.le).trans_eq (by
      rw [Real.mul_rpow hc₂.le (Real.rpow_nonneg (div_pos hδ hρ).le _),
        ← Real.rpow_mul (div_pos hδ hρ).le, show (2 / (2 * ν + 1)) * ν =
          2 * ν / (2 * ν + 1) by ring])
  have hbias : ‖spectralFilterOp T g α (T x_exact) - x_exact‖ ≤
      c ν * c₂ ^ ν * ρ ^ (1 / (2 * ν + 1)) * δ ^ (2 * ν / (2 * ν + 1)) :=
    (norm_spectralFilterOp_exact_sub_le T hα_pos hν₀ hqν.1 hcs
      (fun t ht ↦ hqν.2 α hα_pos t (spectrum_normalOp_subset_Icc T ht)) hw hsrc).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_pow hqν.1) hρ.le).trans_eq (by
        rw [mul_assoc (c ν), mul_assoc (c₂ ^ ν), rpow_ratio_mul_rho' hδ hρ hν₀]; ring))
  have hsqrt_lo : Real.sqrt c₁ * (δ / ρ) ^ (1 / (2 * ν + 1)) ≤ Real.sqrt α :=
    (Real.sqrt_le_sqrt hα_lo).trans_eq' (by rw [Real.sqrt_mul hc₁.le, Real.sqrt_eq_rpow,
      Real.sqrt_eq_rpow, ← Real.rpow_mul (div_pos hδ hρ).le,
      show (2 / (2 * ν + 1)) * (1 / 2) = 1 / (2 * ν + 1) by ring])
  have hinv_le : γ / Real.sqrt α ≤ (γ / Real.sqrt c₁) * (ρ / δ) ^ (1 / (2 * ν + 1)) :=
    (mul_one_div γ _).symm ▸ (mul_le_mul_of_nonneg_left ((one_div_le_one_div_of_le (by positivity)
      hsqrt_lo).trans_eq (by rw [one_div, mul_inv, ← Real.inv_rpow (div_pos hδ hρ).le, inv_div,
        ← one_div])) hq.1).trans_eq (by ring)
  have hnoise : ‖spectralFilterOp T g α (yδ - T x_exact)‖ ≤
      (γ / Real.sqrt c₁) * ρ ^ (1 / (2 * ν + 1)) * δ ^ (2 * ν / (2 * ν + 1)) :=
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (opNorm_spectralFilterOp_le T hα_pos
      hq.1 hcs (fun t ht ↦ hq.2.1 α hα_pos t (spectrum_normalOp_subset_Icc T ht))) hyδ
      (norm_nonneg _) (div_nonneg hq.1 (Real.sqrt_nonneg α)))).trans
        ((mul_le_mul_of_nonneg_right hinv_le hδ.le).trans_eq
          (by rw [mul_assoc, rpow_inv_ratio_mul_delta' hρ hδ hν₀, mul_assoc]))
  linarith

/-- **Engl–Hanke–Neubauer Theorem 4.3 (Order-Optimal Hölder Convergence Rate)**. -/
theorem spectralFilter_qualificationNu_holderSourceOpt
    (T : H₁ →L[ℝ] H₂) {g : ℝ → ℝ → ℝ} {γ : ℝ} {c : ℝ → ℝ} {ν₀ : WithTop ℝ}
    (hq : HasQualificationWith g (‖T‖ ^ 2) γ c ν₀)
    {ν ρ δ α : ℝ} (hν₀ : 0 < ν) (hν : (ν : WithTop ℝ) ≤ ν₀)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hα : α = (δ / ρ) ^ (2 / (2 * ν + 1)))
    (hcont : ContinuousOn (g α) (Set.Icc 0 (‖T‖ ^ 2)))
    {w x_exact : H₁} (hw : ‖w‖ ≤ ρ) (hsrc : x_exact = normalOpPow T ν w)
    {yδ : H₂} (hyδ : ‖yδ - T x_exact‖ ≤ δ) :
    ‖spectralFilterOp T g α yδ - x_exact‖ ≤
      (c ν + γ) * δ ^ (2 * ν / (2 * ν + 1)) * ρ ^ (1 / (2 * ν + 1)) := by
  subst hα
  have hgen := spectralFilter_qualificationNu_holderSourceOpt_of_bounds T hq hν₀ hν hρ hδ
    zero_lt_one (by rw [one_mul]) (by rw [one_mul]) hcont hw hsrc hyδ
  rw [show c ν * (1 : ℝ) ^ ν + γ / Real.sqrt 1 = c ν + γ by simp] at hgen; linarith

/-- Existential-constant form of `spectralFilter_qualificationNu_holderSourceOpt`. -/
theorem spectralFilter_hasQualification_holderSourceOpt
    (T : H₁ →L[ℝ] H₂) {g : ℝ → ℝ → ℝ} {ν₀ : WithTop ℝ}
    (hq : HasQualification g (‖T‖ ^ 2) ν₀)
    {ν : ℝ} (hν₀ : 0 < ν) (hν : (ν : WithTop ℝ) ≤ ν₀)
    (hcont : ∀ α > 0, ContinuousOn (g α) (Set.Icc 0 (‖T‖ ^ 2))) :
    ∃ C > 0, ∀ {ρ δ α : ℝ} (_ : 0 < ρ) (_ : 0 < δ),
      α = (δ / ρ) ^ (2 / (2 * ν + 1)) →
      ∀ {w x_exact : H₁}, ‖w‖ ≤ ρ → x_exact = normalOpPow T ν w →
      ∀ {yδ : H₂}, ‖yδ - T x_exact‖ ≤ δ →
        ‖spectralFilterOp T g α yδ - x_exact‖ ≤
          C * δ ^ (2 * ν / (2 * ν + 1)) * ρ ^ (1 / (2 * ν + 1)) := by
  rcases hq with ⟨γ, c, hqw⟩
  refine ⟨c ν + γ + 1, by linarith [hqw.1, (hqw.2.2 ν hν₀.le hν).1],
    fun {ρ δ α} hρ hδ hα {w x_exact} hw hsrc {yδ} hyδ ↦ ?_⟩
  have hopt := spectralFilter_qualificationNu_holderSourceOpt T hqw hν₀ hν hρ hδ hα
    (hcont α (hα ▸ Real.rpow_pos_of_pos (div_pos hδ hρ) _)) hw hsrc hyδ
  have hfac : 0 ≤ δ ^ (2 * ν / (2 * ν + 1)) * ρ ^ (1 / (2 * ν + 1)) := by positivity
  nlinarith [hopt, hfac]

end SpectralFilterDefs

/-! ### 2. Comparison of Canonical Spectral Regularization Methods -/

section CanonicalFilters

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

private theorem div_add_mul_rpow_le_rpow {t α s : ℝ} (ht : 0 ≤ t) (hα : 0 < α)
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) : (α / (t + α)) * t ^ s ≤ α ^ s := by
  rcases eq_or_lt_of_le hs₀ with rfl | hs_pos
  · simp only [Real.rpow_zero, mul_one]; exact (div_le_one (by linarith)).mpr (by linarith)
  · have hta : 0 < t + α := by linarith
    have hmul := mul_le_mul_of_nonneg_left ((mul_le_mul (Real.rpow_le_rpow ht
      (le_add_of_nonneg_right hα.le) hs_pos.le) (Real.rpow_le_rpow hα.le (le_add_of_nonneg_left ht)
      (sub_nonneg.mpr hs₁)) (Real.rpow_nonneg hα.le _) (Real.rpow_nonneg hta.le _)).trans_eq
      (by rw [← Real.rpow_add hta, add_sub_cancel, Real.rpow_one])) (Real.rpow_pos_of_pos hα s).le
    rw [show α ^ s * (t ^ s * α ^ (1 - s)) = α * t ^ s by
      rw [mul_left_comm, ← Real.rpow_add hα, add_sub_cancel, Real.rpow_one, mul_comm]] at hmul
    rwa [div_mul_eq_mul_div, div_le_iff₀ hta]

private theorem exp_neg_mul_rpow_le {u ν : ℝ} (hu : 0 ≤ u) (hν : 0 < ν) :
    Real.exp (-u) * u ^ ν ≤ (ν / Real.exp 1) ^ ν := by
  have h1 : (u / ν) ^ ν ≤ Real.exp (u - ν) := (Real.rpow_le_rpow (div_nonneg hu hν.le)
    (show u / ν ≤ Real.exp (u / ν - 1) by linarith [Real.add_one_le_exp (u / ν - 1)])
    hν.le).trans_eq (by rw [← Real.exp_mul, show (u / ν - 1) * ν = u - ν by field_simp [hν.ne']])
  rw [Real.div_rpow hu hν.le, div_le_iff₀ (Real.rpow_pos_of_pos hν ν)] at h1
  refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc, ← Real.exp_add, show -u + (u - ν) = -ν by ring, Real.exp_neg,
    Real.div_rpow hν.le (Real.exp_pos 1).le, div_eq_mul_inv,
    Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul, mul_comm]

/-! #### 2a. Classical Tikhonov Filter (`ν₀ = 1`) -/

/-- Classical Tikhonov spectral filter `g_α(t) = (t + α)⁻¹`. -/
noncomputable def tikhonovFilter (α t : ℝ) : ℝ := (t + α)⁻¹

/-- Definitional equation for `tikhonovFilter`. -/
theorem tikhonovFilter_def (α : ℝ) : tikhonovFilter α = fun t : ℝ ↦ (t + α)⁻¹ := by rfl

/-- Pointwise evaluation of `tikhonovFilter`. -/
@[simp, grind =]
theorem tikhonovFilter_apply (α t : ℝ) : tikhonovFilter α t = (t + α)⁻¹ := by rfl

/-- Residual identity for classical Tikhonov: `1 - t * (t + α)⁻¹ = α / (t + α)`. -/
theorem tikhonovFilter_residual {α t : ℝ} (hne : t + α ≠ 0) :
    spectralResidual tikhonovFilter α t = α / (t + α) := by
  rw [spectralResidual_apply, tikhonovFilter_apply]; field_simp; ring

/-- The spectral filter operator of `tikhonovFilter` agrees with `tikhonovOp`. -/
theorem spectralFilterOp_tikhonovFilter (T : H₁ →L[ℝ] H₂) (α : ℝ) :
    spectralFilterOp T tikhonovFilter α = tikhonovOp T α := by
  rw [spectralFilterOp_def, tikhonovFilter_def, tikhonovOp_def, tikhonovResolvent_def]

/-- Classical Tikhonov has explicit qualification `ν₀ = 1` with `γ = 1 / 2` and `c ν = 1`. -/
theorem tikhonovFilter_hasQualificationWith (M : ℝ) :
    HasQualificationWith tikhonovFilter M (1 / 2) (fun _ ↦ 1) (1 : ℝ) := by
  refine ⟨by norm_num, fun α hα t ht ↦ ?_, fun ν hν₀ hν₁ ↦ ⟨zero_le_one, fun α hα t ht ↦ ?_⟩⟩
  · have hta : 0 < t + α := by linarith [ht.1]
    rw [tikhonovFilter_apply, abs_of_nonneg (inv_nonneg.mpr hta.le),
      ← div_eq_mul_inv, div_le_div_iff₀ hta (Real.sqrt_pos.mpr hα)]
    have h := sq_nonneg (Real.sqrt t - Real.sqrt α)
    rw [sub_sq, Real.sq_sqrt ht.1, Real.sq_sqrt hα.le] at h; linarith
  · have hta : 0 < t + α := by linarith [ht.1]
    rw [show 1 - t * tikhonovFilter α t = α / (t + α) by
        rw [← spectralResidual_apply, tikhonovFilter_residual hta.ne'],
      abs_of_nonneg (div_nonneg hα.le hta.le), one_mul]
    exact div_add_mul_rpow_le_rpow ht.1 hα hν₀ (WithTop.coe_le_coe.mp hν₁)

/-- Classical Tikhonov has qualification `ν₀ = 1` on every interval `[0, M]`. -/
theorem tikhonovFilter_hasQualification (M : ℝ) : HasQualification tikhonovFilter M (1 : ℝ) :=
  ⟨1 / 2, fun _ ↦ 1, tikhonovFilter_hasQualificationWith M⟩

/-- Negative witness: the trivial zero filter does not have qualification `ν₀ = 1` on `[0, M]`. -/
theorem not_hasQualification_zeroFilter {M : ℝ} (hM : 0 < M) :
    ¬ HasQualification (fun _ _ ↦ (0 : ℝ)) M (1 : ℝ) := by
  rintro ⟨_, c, _, _, hbias⟩
  have h1 := hbias 1 zero_le_one le_rfl; set α := M / (2 * (c 1 + 1))
  have hbd := h1.2 α (by positivity [h1.1]) M ⟨hM.le, le_rfl⟩
  simp only [mul_zero, sub_zero, abs_one, one_mul, Real.rpow_one] at hbd
  rw [show c 1 * α = M * (c 1 / (2 * (c 1 + 1))) by simp only [α]; ring] at hbd
  nlinarith [(div_lt_one (by linarith [h1.1])).mpr (by linarith [h1.1] : c 1 < 2 * (c 1 + 1))]

/-! #### 2b. `m`-Iterated Tikhonov Filter (`ν₀ = m`) -/

/-- Spectral filter of `m`-iterated Tikhonov regularization. -/
noncomputable def iteratedTikhonovFilter (m : ℕ) (α t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, α ^ j / (t + α) ^ (j + 1)

/-- Definitional equation for `iteratedTikhonovFilter`. -/
theorem iteratedTikhonovFilter_def (m : ℕ) (α : ℝ) :
    iteratedTikhonovFilter m α = fun t : ℝ ↦ ∑ j ∈ Finset.range m, α ^ j / (t + α) ^ (j + 1) := by
  rfl

/-- Pointwise evaluation of `iteratedTikhonovFilter`. -/
@[simp, grind =]
theorem iteratedTikhonovFilter_apply (m : ℕ) (α t : ℝ) :
    iteratedTikhonovFilter m α t = ∑ j ∈ Finset.range m, α ^ j / (t + α) ^ (j + 1) := by rfl

/-- `iteratedTikhonovFilter 0 α t = 0`. -/
theorem iteratedTikhonovFilter_zero (α t : ℝ) : iteratedTikhonovFilter 0 α t = 0 := by simp

/-- `iteratedTikhonovFilter 1` coincides with `tikhonovFilter`. -/
theorem iteratedTikhonovFilter_one (α t : ℝ) :
    iteratedTikhonovFilter 1 α t = tikhonovFilter α t := by
  simp [iteratedTikhonovFilter_apply, tikhonovFilter_apply]

/-- Residual identity for `m`-iterated Tikhonov: `1 - t * g_α^{(m)}(t) = (α / (t + α)) ^ m`. -/
theorem iteratedTikhonovFilter_residual (m : ℕ) {α t : ℝ} (hne : t + α ≠ 0) :
    spectralResidual (iteratedTikhonovFilter m) α t = (α / (t + α)) ^ m := by
  rw [spectralResidual_apply, iteratedTikhonovFilter_apply]; induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ← sub_sub, ih, div_pow, div_pow, pow_succ (t + α) k]
    field_simp [hne, pow_ne_zero (k + 1) hne]; ring

/-- Continuity of `iteratedTikhonovFilter m α` on `[0, M]` for `α > 0`. -/
theorem continuousOn_iteratedTikhonovFilter (m : ℕ) {α : ℝ} (hα : 0 < α) (M : ℝ) :
    ContinuousOn (iteratedTikhonovFilter m α) (Set.Icc 0 M) := by
  rw [iteratedTikhonovFilter_def]; induction m with
  | zero => simp [continuousOn_const]
  | succ k ih =>
    have hfun : (fun t : ℝ ↦ ∑ j ∈ Finset.range (k + 1), α ^ j / (t + α) ^ (j + 1)) =
        fun t ↦ (∑ j ∈ Finset.range k, α ^ j / (t + α) ^ (j + 1)) + α ^ k / (t + α) ^ (k + 1) :=
      funext fun t ↦ Finset.sum_range_succ _ k
    exact hfun ▸ ih.add (ContinuousOn.div continuousOn_const
      ((continuousOn_id.add continuousOn_const).pow _)
      fun t ht ↦ pow_ne_zero _ (by linarith [ht.1]))

/-- `m`-iterated Tikhonov has explicit qualification `ν₀ = m` (`m ≥ 1`), `γ = m / 2`, `c ν = 1`. -/
theorem iteratedTikhonovFilter_hasQualificationWith {m : ℕ} (hm : 1 ≤ m) (M : ℝ) :
    HasQualificationWith (iteratedTikhonovFilter m) M ((m : ℝ) / 2) (fun _ ↦ 1) (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  refine ⟨by positivity, fun α hα t ht ↦ ?_, fun ν hν₀ hνm ↦ ⟨zero_le_one, fun α hα t ht ↦ ?_⟩⟩
  · have hta : 0 < t + α := by linarith [ht.1]
    have hle_sum : iteratedTikhonovFilter m α t ≤ (m : ℝ) * (t + α)⁻¹ := by
      rw [iteratedTikhonovFilter_apply]
      refine (Finset.sum_le_sum (g := fun _ ↦ (t + α)⁻¹) fun j _ ↦ ?_).trans_eq (by simp)
      rw [pow_succ, ← div_div, div_le_iff₀ hta, inv_mul_cancel₀ hta.ne']
      exact (div_le_one (pow_pos hta j)).mpr (pow_le_pow_left₀ hα.le (by linarith [ht.1]) j)
    have htikh := (tikhonovFilter_hasQualificationWith M).2.1 α hα t ht
    rw [tikhonovFilter_apply, abs_of_nonneg (inv_nonneg.mpr hta.le)] at htikh
    have hnn : 0 ≤ iteratedTikhonovFilter m α t :=
      Finset.sum_nonneg fun j _ ↦ div_nonneg (pow_nonneg hα.le j) (pow_nonneg hta.le _)
    rw [abs_of_nonneg hnn]
    calc Real.sqrt t * iteratedTikhonovFilter m α t
        ≤ (m : ℝ) * (Real.sqrt t * (t + α)⁻¹) := by nlinarith [Real.sqrt_nonneg t]
      _ ≤ (m : ℝ) * ((1 / 2) / Real.sqrt α) := mul_le_mul_of_nonneg_left htikh hm_pos.le
      _ = ((m : ℝ) / 2) / Real.sqrt α := by ring
  · have hta : 0 < t + α := by linarith [ht.1]
    rw [show 1 - t * iteratedTikhonovFilter m α t = (α / (t + α)) ^ m by
        rw [← spectralResidual_apply, iteratedTikhonovFilter_residual m hta.ne'],
      abs_of_nonneg (pow_nonneg (div_nonneg hα.le hta.le) m), one_mul]
    have hpow := pow_le_pow_left₀ (mul_nonneg (div_nonneg hα.le hta.le) (Real.rpow_nonneg ht.1 _))
      (div_add_mul_rpow_le_rpow ht.1 hα (div_nonneg hν₀ hm_pos.le)
        ((div_le_one hm_pos).mpr (WithTop.coe_le_coe.mp hνm))) m
    rwa [mul_pow, ← Real.rpow_natCast (t ^ (ν / (m : ℝ))) m, ← Real.rpow_mul ht.1,
      div_mul_cancel₀ _ hm_pos.ne', ← Real.rpow_natCast (α ^ (ν / (m : ℝ))) m,
      ← Real.rpow_mul hα.le, div_mul_cancel₀ _ hm_pos.ne'] at hpow

/-- `m`-iterated Tikhonov (`m ≥ 1`) has qualification `ν₀ = m` on `[0, M]`. -/
theorem iteratedTikhonovFilter_hasQualification {m : ℕ} (hm : 1 ≤ m) (M : ℝ) :
    HasQualification (iteratedTikhonovFilter m) M (m : ℝ) :=
  ⟨(m : ℝ) / 2, fun _ ↦ 1, iteratedTikhonovFilter_hasQualificationWith hm M⟩

/-- Sharpness: for `M > 0` and `ν > m`, `iteratedTikhonovFilter m` fails qualification `ν`. -/
theorem not_hasQualification_iteratedTikhonovFilter_of_gt (m : ℕ) {M ν : ℝ}
    (hM : 0 < M) (hν : (m : ℝ) < ν) :
    ¬ HasQualification (iteratedTikhonovFilter m) M (ν : ℝ) := by
  rintro ⟨_, c, _, _, hbias⟩
  have hc := hbias ν (le_trans (Nat.cast_nonneg m) hν.le) le_rfl
  have hdiff : 0 < ν - (m : ℝ) := sub_pos.mpr hν
  set B : ℝ := M ^ ν / (2 * M) ^ m; have hB : 0 < B := by positivity
  have hc1 : (0 : ℝ) < c ν + 1 := by linarith [hc.1]
  set α : ℝ := min M ((B / (2 * (c ν + 1))) ^ (1 / (ν - (m : ℝ))))
  have hα_pos : 0 < α := lt_min hM (Real.rpow_pos_of_pos (div_pos hB (mul_pos zero_lt_two hc1)) _)
  have hta : 0 < M + α := by linarith
  have hbd := hc.2 α hα_pos M ⟨hM.le, le_rfl⟩
  rw [show 1 - M * iteratedTikhonovFilter m α M = (α / (M + α)) ^ m by
      rw [← spectralResidual_apply, iteratedTikhonovFilter_residual m hta.ne'],
    abs_of_nonneg (pow_nonneg (div_nonneg hα_pos.le hta.le) m)] at hbd
  have hlo : α ^ m * B ≤ c ν * α ^ ν :=
    (show α ^ m * B = (α / (2 * M)) ^ m * M ^ ν by simp only [B]; rw [div_pow]; ring).trans_le
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left hα_pos.le hta (by linarith [(min_le_left _ _ : α ≤ M)])) m)
        (Real.rpow_nonneg hM.le ν)).trans hbd)
  rw [show α ^ ν = α ^ m * α ^ (ν - (m : ℝ)) by
      rw [← Real.rpow_natCast α m, ← Real.rpow_add hα_pos, add_sub_cancel],
    ← mul_assoc, mul_comm (c ν), mul_assoc] at hlo
  have hcancel := le_of_mul_le_mul_left hlo (pow_pos hα_pos m)
  have hrpow : α ^ (ν - (m : ℝ)) ≤ B / (2 * (c ν + 1)) :=
    (Real.rpow_le_rpow hα_pos.le (min_le_right _ _) hdiff.le).trans_eq (by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hdiff.ne', Real.rpow_one])
  have hlt := mul_le_mul (by linarith : c ν ≤ c ν + 1) hrpow (Real.rpow_nonneg hα_pos.le _) hc1.le
  rw [show (c ν + 1) * (B / (2 * (c ν + 1))) = B / 2 by field_simp [hc1.ne']] at hlt; linarith

/-- Negative witness: classical Tikhonov fails qualification `ν` for every `ν > 1` on `[0, M]`. -/
theorem not_hasQualification_tikhonovFilter_of_gt_one {M ν : ℝ} (hM : 0 < M) (hν : 1 < ν) :
    ¬ HasQualification tikhonovFilter M (ν : ℝ) := by
  rw [show tikhonovFilter = iteratedTikhonovFilter 1 from by ext; simp]
  exact not_hasQualification_iteratedTikhonovFilter_of_gt 1 hM (by simpa using hν)

/-- The `m`-iterated Tikhonov regularization operator `R_α^{(m)} = g_α^{(m)}(T* T) ∘L T*`. -/
noncomputable def iteratedTikhonovOp (T : H₁ →L[ℝ] H₂) (m : ℕ) (α : ℝ) : H₂ →L[ℝ] H₁ :=
  spectralFilterOp T (iteratedTikhonovFilter m) α

/-- Definitional equation for `iteratedTikhonovOp`. -/
theorem iteratedTikhonovOp_def (T : H₁ →L[ℝ] H₂) (m : ℕ) (α : ℝ) :
    iteratedTikhonovOp T m α = spectralFilterOp T (iteratedTikhonovFilter m) α := by rfl

/-- Pointwise evaluation of `iteratedTikhonovOp`. -/
@[simp, grind =]
theorem iteratedTikhonovOp_apply (T : H₁ →L[ℝ] H₂) (m : ℕ) (α : ℝ) (y : H₂) :
    iteratedTikhonovOp T m α y = cfc (iteratedTikhonovFilter m α) (normalOp T) (T.adjoint y) := by
      rfl

/-- `iteratedTikhonovOp T 0 α = 0`. -/
@[simp]
theorem iteratedTikhonovOp_zero (T : H₁ →L[ℝ] H₂) (α : ℝ) : iteratedTikhonovOp T 0 α = 0 := by
  ext y; rw [iteratedTikhonovOp_apply,
    show iteratedTikhonovFilter 0 α = fun _ ↦ (0 : ℝ) from funext (iteratedTikhonovFilter_zero α),
    cfc_const_zero ℝ (normalOp T), zero_apply, zero_apply]

/-- `iteratedTikhonovOp T 1 α = tikhonovOp T α`. -/
@[simp]
theorem iteratedTikhonovOp_one (T : H₁ →L[ℝ] H₂) (α : ℝ) :
    iteratedTikhonovOp T 1 α = tikhonovOp T α := by
  rw [iteratedTikhonovOp_def, show iteratedTikhonovFilter 1 = tikhonovFilter from by ext; simp,
    spectralFilterOp_tikhonovFilter]

/-- Iterative Tikhonov recurrence `(T* T + α I) x_{k+1} = T* y + α x_k` for `α > 0`. -/
theorem iteratedTikhonovOp_recurrence (T : H₁ →L[ℝ] H₂) (k : ℕ) {α : ℝ} (hα : 0 < α) (y : H₂) :
    (normalOp T + α • (1 : H₁ →L[ℝ] H₁)) (iteratedTikhonovOp T (k + 1) α y) =
      T.adjoint y + α • iteratedTikhonovOp T k α y := by
  have hsa := isSelfAdjoint_normalOp T
  have hlin : normalOp T + α • (1 : H₁ →L[ℝ] H₁) = cfc (fun t : ℝ ↦ t + α) (normalOp T) := by
    rw [cfc_add (normalOp T) (fun t : ℝ ↦ t) (fun _ : ℝ ↦ α) continuousOn_id continuousOn_const,
      ← normalOp_eq_cfc_id' T, cfc_const α (normalOp T) hsa, Algebra.algebraMap_eq_smul_one]
  have hck := (continuousOn_iteratedTikhonovFilter k hα (‖T‖ ^ 2)).mono
    (spectrum_normalOp_subset_Icc T)
  have hck1 := (continuousOn_iteratedTikhonovFilter (k + 1) hα (‖T‖ ^ 2)).mono
    (spectrum_normalOp_subset_Icc T)
  have hmul : cfc (fun t : ℝ ↦ t + α) (normalOp T) *
      cfc (iteratedTikhonovFilter (k + 1) α) (normalOp T) =
      (1 : H₁ →L[ℝ] H₁) + α • cfc (iteratedTikhonovFilter k α) (normalOp T) := by
    rw [← cfc_mul (fun t : ℝ ↦ t + α) (iteratedTikhonovFilter (k + 1) α) (normalOp T)
        (continuousOn_id.add continuousOn_const) hck1, ← cfc_const_one ℝ (normalOp T) hsa,
      ← cfc_const_mul α (iteratedTikhonovFilter k α) (normalOp T) hck, ← cfc_add (normalOp T)
        (fun _ : ℝ ↦ (1 : ℝ)) (fun t : ℝ ↦ α * iteratedTikhonovFilter k α t)
        continuousOn_const (continuousOn_const.mul hck)]
    refine cfc_congr fun t ht ↦ ?_; have hta : t + α ≠ 0 := by
      linarith [spectrum_normalOp_nonneg T ht]
    rw [iteratedTikhonovFilter_apply, iteratedTikhonovFilter_apply, Finset.sum_range_succ',
      mul_add, Finset.mul_sum, Finset.mul_sum]
    simp only [pow_zero, zero_add, pow_one]; rw [mul_div_cancel₀ _ hta, add_comm]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [pow_succ α j, pow_succ' (t + α) (j + 1)]; field_simp [hta]
  rw [iteratedTikhonovOp_apply, iteratedTikhonovOp_apply, hlin, ← mul_apply_eq_comp, hmul]; simp

/-- Order-optimal Hölder convergence rate for `m`-iterated Tikhonov (`0 < ν ≤ m`). -/
theorem iteratedTikhonov_holderSourceOpt (T : H₁ →L[ℝ] H₂) {m : ℕ} (hm : 1 ≤ m)
    {ν ρ δ α : ℝ} (hν₀ : 0 < ν) (hν : ν ≤ (m : ℝ))
    (hρ : 0 < ρ) (hδ : 0 < δ) (hα : α = (δ / ρ) ^ (2 / (2 * ν + 1)))
    {w x_exact : H₁} (hw : ‖w‖ ≤ ρ) (hsrc : x_exact = normalOpPow T ν w)
    {yδ : H₂} (hyδ : ‖yδ - T x_exact‖ ≤ δ) :
    ‖iteratedTikhonovOp T m α yδ - x_exact‖ ≤
      (1 + (m : ℝ) / 2) * δ ^ (2 * ν / (2 * ν + 1)) * ρ ^ (1 / (2 * ν + 1)) :=
  spectralFilter_qualificationNu_holderSourceOpt T
    (iteratedTikhonovFilter_hasQualificationWith hm (‖T‖ ^ 2)) hν₀ (WithTop.coe_le_coe.mpr hν)
    hρ hδ hα (continuousOn_iteratedTikhonovFilter m
      (hα ▸ Real.rpow_pos_of_pos (div_pos hδ hρ) _) (‖T‖ ^ 2)) hw hsrc hyδ

/-! #### 2c. Showalter / Asymptotic Regularization (`ν₀ = ⊤`) -/

/-- Showalter spectral filter: `g_α(t) = (1 - exp(-t / α)) / t` for `t ≠ 0`, `α⁻¹` at `0`. -/
noncomputable def showalterFilter (α t : ℝ) : ℝ :=
  if t = 0 then α⁻¹ else (1 - Real.exp (-t / α)) / t

/-- Definitional equation for `showalterFilter`. -/
theorem showalterFilter_def (α : ℝ) :
    showalterFilter α = fun t : ℝ ↦ if t = 0 then α⁻¹ else (1 - Real.exp (-t / α)) / t := by rfl

/-- Value of `showalterFilter` at `t = 0`. -/
@[simp]
theorem showalterFilter_apply_zero (α : ℝ) : showalterFilter α 0 = α⁻¹ := by simp [showalterFilter]

/-- Formula for `showalterFilter α t` when `t ≠ 0`. -/
theorem showalterFilter_apply_of_ne_zero (α : ℝ) {t : ℝ} (ht : t ≠ 0) :
    showalterFilter α t = (1 - Real.exp (-t / α)) / t := by simp [showalterFilter, ht]

/-- Residual identity for Showalter regularization: `1 - t * g_α(t) = exp(-t / α)`. -/
theorem showalterFilter_residual (α t : ℝ) :
    spectralResidual showalterFilter α t = Real.exp (-t / α) := by
  rw [spectralResidual_apply]; by_cases ht : t = 0
  · subst ht; simp
  · rw [showalterFilter_apply_of_ne_zero α ht, mul_div_cancel₀ _ ht]; ring

/-- Continuity of `showalterFilter α` on `ℝ` for `α > 0`. -/
theorem continuous_showalterFilter {α : ℝ} (hα : 0 < α) : Continuous (showalterFilter α) := by
  rw [continuous_iff_continuousAt]; intro t₀; by_cases ht₀ : t₀ = 0
  · subst ht₀; rw [Metric.continuousAt_iff, showalterFilter_apply_zero]; intro ε hε
    refine ⟨min (α / 2) (ε * α ^ 2 / 4), lt_min (half_pos hα) (by positivity), fun {t} ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at ht; by_cases htz : t = 0
    · subst htz; simpa using hε
    · rw [showalterFilter_apply_of_ne_zero α htz, Real.dist_eq]; set u := t / α
      have hlt := (abs_lt.mp (ht.trans_le (min_le_left _ _))).1
      have h1u : 1 / 2 < 1 + u := by
        linarith [((lt_div_iff₀ hα).mpr (by linarith) : -(1 / 2 : ℝ) < u)]
      have hexp2 : Real.exp (-u) ≤ (1 + u)⁻¹ :=
        Real.exp_neg u ▸ inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp u])
      have he_le : Real.exp (-t / α) - (1 - u) ≤ 2 * u ^ 2 := by
        have hrat : (1 + u)⁻¹ - (1 - u) = u ^ 2 / (1 + u) := by
          field_simp [show 1 + u ≠ 0 by linarith]; ring
        rw [neg_div]; linarith [hexp2, (div_le_iff₀ (by linarith)).mpr
          (by nlinarith [sq_nonneg u] : u ^ 2 ≤ 2 * u ^ 2 * (1 + u))]
      rw [show (1 - Real.exp (-t / α)) / t - α⁻¹ = -(Real.exp (-t / α) - (1 - u)) / t by
        simp only [u]; field_simp [htz, hα.ne']; ring, abs_div, abs_neg,
        abs_of_nonneg (by rw [neg_div]; linarith [Real.add_one_le_exp (-u)])]
      have hdiv : (Real.exp (-t / α) - (1 - u)) / |t| ≤ 2 * |t| / α ^ 2 :=
        (div_le_div_of_nonneg_right he_le (abs_nonneg t)).trans_eq (by
          simp only [u]; rw [div_pow, ← sq_abs t]; field_simp [abs_ne_zero.mpr htz, hα.ne'])
      exact hdiv.trans_lt ((div_lt_iff₀ (sq_pos_of_pos hα)).mpr
        (by linarith [ht.trans_le (min_le_right _ _), abs_nonneg t]))
  · refine (ContinuousAt.div ((continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) t₀).sub
        (Real.continuous_exp.continuousAt.comp (continuousAt_id.neg.div_const α)))
        continuousAt_id ht₀).congr ?_
    filter_upwards [eventually_ne_nhds ht₀] with t ht
    exact (showalterFilter_apply_of_ne_zero α ht).symm

/-- Showalter regularization has infinite qualification `ν₀ = ⊤` with `γ = 1`, `c ν`. -/
theorem showalterFilter_hasQualificationWith (M : ℝ) :
    HasQualificationWith showalterFilter M 1 (fun ν ↦ max 1 ((ν / Real.exp 1) ^ ν)) ⊤ := by
  refine ⟨zero_le_one, fun α hα t ht ↦ ?_,
    fun ν hν₀ _ ↦ ⟨le_trans zero_le_one (le_max_left _ _), fun α hα t ht ↦ ?_⟩⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp only [Real.sqrt_zero, zero_mul]; positivity
    · rw [showalterFilter_apply_of_ne_zero α ht_pos.ne', abs_of_nonneg (div_nonneg (sub_nonneg.mpr
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.1) hα.le)))
        ht_pos.le)]
      by_cases htu : t ≤ α
      · have hlin : 1 - Real.exp (-t / α) ≤ t / α := by
          rw [neg_div]; linarith [Real.add_one_le_exp (-(t / α))]
        calc Real.sqrt t * ((1 - Real.exp (-t / α)) / t) ≤ Real.sqrt t * ((t / α) / t) := by gcongr
          _ = Real.sqrt t / α := by field_simp [ht_pos.ne']
          _ ≤ Real.sqrt α / α := by gcongr
          _ = 1 / Real.sqrt α := by rw [div_eq_div_iff hα.ne' (Real.sqrt_pos.mpr hα).ne',
              one_mul, Real.mul_self_sqrt hα.le]
      · push Not at htu
        have hle1 : 1 - Real.exp (-t / α) ≤ 1 := by linarith [Real.exp_pos (-t / α)]
        calc Real.sqrt t * ((1 - Real.exp (-t / α)) / t) ≤ Real.sqrt t * (1 / t) := by gcongr
          _ = 1 / Real.sqrt t := by rw [mul_one_div, div_eq_div_iff ht_pos.ne'
              (Real.sqrt_pos.mpr ht_pos).ne', one_mul, Real.mul_self_sqrt ht_pos.le]
          _ ≤ 1 / Real.sqrt α :=
              one_div_le_one_div_of_le (Real.sqrt_pos.mpr hα) (Real.sqrt_le_sqrt htu.le)
  · rw [← spectralResidual_apply, showalterFilter_residual, abs_of_pos (Real.exp_pos _)]
    rcases eq_or_lt_of_le hν₀ with rfl | hν_pos
    · simp only [Real.rpow_zero, mul_one]
      exact (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.1) hα.le)).trans (le_max_left _ _)
    · have hcore := exp_neg_mul_rpow_le (div_nonneg ht.1 hα.le) hν_pos
      rw [Real.div_rpow ht.1 hα.le, ← neg_div] at hcore
      have hmul := mul_le_mul_of_nonneg_right hcore (Real.rpow_pos_of_pos hα ν).le
      rw [mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hα ν).ne'] at hmul
      exact hmul.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hα.le ν))

/-- Showalter regularization has infinite qualification `ν₀ = ⊤` on every `[0, M]`. -/
theorem showalterFilter_hasQualification (M : ℝ) : HasQualification showalterFilter M ⊤ :=
  ⟨1, fun ν ↦ max 1 ((ν / Real.exp 1) ^ ν), showalterFilter_hasQualificationWith M⟩

/-- Showalter regularization operator `spectralFilterOp T showalterFilter α`. -/
noncomputable def showalterOp (T : H₁ →L[ℝ] H₂) (α : ℝ) : H₂ →L[ℝ] H₁ :=
  spectralFilterOp T showalterFilter α

/-- Definitional equation for `showalterOp`. -/
theorem showalterOp_def (T : H₁ →L[ℝ] H₂) (α : ℝ) :
    showalterOp T α = spectralFilterOp T showalterFilter α := by rfl

/-- Pointwise evaluation of `showalterOp`. -/
@[simp, grind =]
theorem showalterOp_apply (T : H₁ →L[ℝ] H₂) (α : ℝ) (y : H₂) :
    showalterOp T α y = cfc (showalterFilter α) (normalOp T) (T.adjoint y) := by rfl

/-- Order-optimal Hölder convergence rate for Showalter regularization for EVERY `ν > 0`. -/
theorem showalter_holderSourceOpt (T : H₁ →L[ℝ] H₂)
    {ν ρ δ α : ℝ} (hν₀ : 0 < ν) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hα : α = (δ / ρ) ^ (2 / (2 * ν + 1)))
    {w x_exact : H₁} (hw : ‖w‖ ≤ ρ) (hsrc : x_exact = normalOpPow T ν w)
    {yδ : H₂} (hyδ : ‖yδ - T x_exact‖ ≤ δ) :
    ‖showalterOp T α yδ - x_exact‖ ≤
      (max 1 ((ν / Real.exp 1) ^ ν) + 1) * δ ^ (2 * ν / (2 * ν + 1)) * ρ ^ (1 / (2 * ν + 1)) :=
  spectralFilter_qualificationNu_holderSourceOpt T
    (showalterFilter_hasQualificationWith (‖T‖ ^ 2)) hν₀ le_top hρ hδ hα
    (continuous_showalterFilter (hα ▸ Real.rpow_pos_of_pos (div_pos hδ hρ) _)).continuousOn
    hw hsrc hyδ

/-! #### 2d. Landweber Iteration Filter (`ν₀ = ⊤`) -/

/-- Continuous-parameter Landweber spectral filter with stopping index `⌊(ω * α)⁻¹⌋₊`. -/
noncomputable def landweberFilter (ω α t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range ⌊(ω * α)⁻¹⌋₊, ω * (1 - ω * t) ^ j

/-- Definitional equation for `landweberFilter`. -/
theorem landweberFilter_def (ω α : ℝ) :
    landweberFilter ω α = fun t ↦ ∑ j ∈ Finset.range ⌊(ω * α)⁻¹⌋₊, ω * (1 - ω * t) ^ j := by rfl

/-- Pointwise evaluation of `landweberFilter`. -/
@[simp, grind =]
theorem landweberFilter_apply (ω α t : ℝ) :
    landweberFilter ω α t = ∑ j ∈ Finset.range ⌊(ω * α)⁻¹⌋₊, ω * (1 - ω * t) ^ j := by rfl

private theorem geom_sum_landweber (k : ℕ) (ω t : ℝ) :
    1 - t * (∑ j ∈ Finset.range k, ω * (1 - ω * t) ^ j) = (1 - ω * t) ^ k := by
  induction k with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ← sub_sub, ih, pow_succ]; ring

/-- Residual identity for `landweberFilter`. -/
theorem landweberFilter_residual (ω α t : ℝ) :
    spectralResidual (landweberFilter ω) α t = (1 - ω * t) ^ ⌊(ω * α)⁻¹⌋₊ :=
  geom_sum_landweber ⌊(ω * α)⁻¹⌋₊ ω t

/-- Continuity of `landweberFilter ω α` on `ℝ`. -/
theorem continuous_landweberFilter (ω α : ℝ) : Continuous (landweberFilter ω α) := by
  rw [landweberFilter_def]; induction ⌊(ω * α)⁻¹⌋₊ with
  | zero => simp [continuous_const]
  | succ k ih =>
    have hfun : (fun t : ℝ ↦ ∑ j ∈ Finset.range (k + 1), ω * (1 - ω * t) ^ j) =
        fun t ↦ (∑ j ∈ Finset.range k, ω * (1 - ω * t) ^ j) + ω * (1 - ω * t) ^ k :=
      funext fun t ↦ Finset.sum_range_succ _ k
    exact hfun ▸ ih.add (by fun_prop)

/-- Exact identification of `spectralFilterOp T (landweberFilter ω) α y` with `landweberIter`. -/
theorem spectralFilterOp_landweberFilter_eq_landweberIter (T : H₁ →L[ℝ] H₂) (ω α : ℝ) (y : H₂) :
    spectralFilterOp T (landweberFilter ω) α y = landweberIter T ω y ⌊(ω * α)⁻¹⌋₊ := by
  rw [spectralFilterOp_apply, landweberFilter_def, landweberIter_eq_cfc]

/-- Landweber iteration has qualification `ν₀ = ⊤` on `[0, M]` when `0 < ω` and `ω * M ≤ 1`. -/
theorem landweberFilter_hasQualificationWith {ω M : ℝ} (hω : 0 < ω) (hωM : ω * M ≤ 1) :
    HasQualificationWith (landweberFilter ω) M 1 (fun ν ↦ max 1 ((2 * ν / Real.exp 1) ^ ν)) ⊤ := by
  refine ⟨zero_le_one, fun α hα t ht ↦ ?_,
    fun ν hν₀ _ ↦ ⟨le_trans zero_le_one (le_max_left _ _), fun α hα t ht ↦ ?_⟩⟩
  · set k := ⌊(ω * α)⁻¹⌋₊; have h1wt0 : 0 ≤ 1 - ω * t := by nlinarith [ht.2]
    have hsum_nn : 0 ≤ landweberFilter ω α t :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg hω.le (pow_nonneg h1wt0 j)
    have hsum_le : landweberFilter ω α t ≤ (k : ℝ) * ω := by
      rw [landweberFilter_apply]
      exact (Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right hω.le
        (pow_le_one₀ h1wt0 (by nlinarith [ht.1]))).trans_eq
        (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; rfl)
    have htsum_le : t * landweberFilter ω α t ≤ 1 := by
      have := landweberFilter_residual ω α t; rw [spectralResidual_apply] at this
      linarith [pow_nonneg h1wt0 k]
    have hk_le : (k : ℝ) * ω ≤ α⁻¹ := (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity))
      hω.le).trans_eq (by field_simp [hω.ne', hα.ne'])
    rw [abs_of_nonneg hsum_nn]
    refine (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg t) hsum_nn) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt ht.1, div_pow, one_pow, Real.sq_sqrt hα.le, one_div]
    nlinarith [htsum_le, hsum_le, hk_le, hsum_nn]
  · set k := ⌊(ω * α)⁻¹⌋₊; have h1wt0 : 0 ≤ 1 - ω * t := by nlinarith [ht.2]
    rw [← spectralResidual_apply, landweberFilter_residual, abs_of_nonneg (pow_nonneg h1wt0 k)]
    rcases eq_or_lt_of_le hν₀ with rfl | hν_pos
    · simp only [Real.rpow_zero, mul_one]
      exact (pow_le_one₀ h1wt0 (by nlinarith [ht.1])).trans (le_max_left _ _)
    · by_cases hk : k = 0
      · have hlt : (ω * α)⁻¹ < 1 := by
          have h := Nat.lt_floor_add_one (ω * α)⁻¹; rw [show ⌊(ω * α)⁻¹⌋₊ = 0 from hk] at h
          rw [Nat.cast_zero, zero_add] at h; exact h
        have hα_gt : M < α := by
          have : 1 < ω * α := by rwa [inv_lt_one₀ (mul_pos hω hα)] at hlt
          nlinarith
        rw [hk, pow_zero, one_mul]
        exact (Real.rpow_le_rpow ht.1 (ht.2.trans hα_gt.le) hν_pos.le).trans
          (le_mul_of_one_le_left (Real.rpow_nonneg hα.le ν) (le_max_left _ _))
      · have hkw_ge : (2 * α)⁻¹ ≤ (k : ℝ) * ω := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk)
          have hlt : (ω * α)⁻¹ < 2 * (k : ℝ) := by
            have h := Nat.lt_floor_add_one (ω * α)⁻¹; change (ω * α)⁻¹ < (k : ℝ) + 1 at h
            linarith
          have h1 : 1 < 2 * (k : ℝ) * (ω * α) := by
            have := mul_lt_mul_of_pos_right hlt (mul_pos hω hα)
            rwa [inv_mul_cancel₀ (mul_pos hω hα).ne'] at this
          rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
        have hexp_le : (1 - ω * t) ^ k ≤ Real.exp (-(t / (2 * α))) :=
          ((pow_le_pow_left₀ h1wt0 (show 1 - ω * t ≤ Real.exp (-(ω * t)) by
            linarith [Real.add_one_le_exp (-(ω * t))]) k).trans_eq
            (by rw [← Real.exp_nat_mul])).trans (Real.exp_le_exp.mpr (by
              linarith [((mul_le_mul_of_nonneg_right hkw_ge ht.1).trans_eq'
                (by rw [div_eq_inv_mul]) : t / (2 * α) ≤ (k : ℝ) * ω * t)]))
        have h2α : 0 < 2 * α := by positivity
        have hmul := mul_le_mul_of_nonneg_right
          (exp_neg_mul_rpow_le (div_nonneg ht.1 h2α.le) hν_pos) (Real.rpow_pos_of_pos h2α ν).le
        rw [Real.div_rpow ht.1 h2α.le, mul_assoc,
          div_mul_cancel₀ _ (Real.rpow_pos_of_pos h2α ν).ne',
          ← Real.mul_rpow (by positivity) h2α.le,
          show (ν / Real.exp 1) * (2 * α) = (2 * ν / Real.exp 1) * α by ring,
          Real.mul_rpow (by positivity) hα.le] at hmul
        exact ((mul_le_mul_of_nonneg_right hexp_le (Real.rpow_nonneg ht.1 ν)).trans hmul).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hα.le ν))

/-- Landweber iteration has qualification `ν₀ = ⊤` on `[0, M]` for `0 < ω` and `ω * M ≤ 1`. -/
theorem landweberFilter_hasQualification {ω M : ℝ} (hω : 0 < ω) (hωM : ω * M ≤ 1) :
    HasQualification (landweberFilter ω) M ⊤ :=
  ⟨1, fun ν ↦ max 1 ((2 * ν / Real.exp 1) ^ ν), landweberFilter_hasQualificationWith hω hωM⟩

/-- Order-optimal Hölder convergence rate for continuous-parameter Landweber iteration. -/
theorem landweberFilter_holderSourceOpt (T : H₁ →L[ℝ] H₂) {ω : ℝ}
    (hω : 0 < ω) (hωT : ω * ‖T‖ ^ 2 ≤ 1)
    {ν ρ δ α : ℝ} (hν₀ : 0 < ν) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hα : α = (δ / ρ) ^ (2 / (2 * ν + 1)))
    {w x_exact : H₁} (hw : ‖w‖ ≤ ρ) (hsrc : x_exact = normalOpPow T ν w)
    {yδ : H₂} (hyδ : ‖yδ - T x_exact‖ ≤ δ) :
    ‖spectralFilterOp T (landweberFilter ω) α yδ - x_exact‖ ≤
      (max 1 ((2 * ν / Real.exp 1) ^ ν) + 1) * δ ^ (2 * ν / (2 * ν + 1)) * ρ ^ (1 / (2 * ν + 1)) :=
  spectralFilter_qualificationNu_holderSourceOpt T
    (landweberFilter_hasQualificationWith hω hωT) hν₀ le_top hρ hδ hα
    (continuous_landweberFilter ω α).continuousOn hw hsrc hyδ

/-! #### 2e. Truncated SVD / Spectral Cut-Off (`ν₀ = ⊤`, Singular-System Realization) -/

/-- Truncated SVD (spectral cut-off) filter: `g_α(t) = t⁻¹` if `α ≤ t`, else `0`. -/
noncomputable def tsvdFilter (α t : ℝ) : ℝ := if α ≤ t then t⁻¹ else 0

/-- Definitional equation for `tsvdFilter`. -/
theorem tsvdFilter_def (α : ℝ) : tsvdFilter α = fun t : ℝ ↦ if α ≤ t then t⁻¹ else 0 := by rfl

/-- Pointwise evaluation of `tsvdFilter`. -/
@[simp, grind =]
theorem tsvdFilter_apply (α t : ℝ) : tsvdFilter α t = if α ≤ t then t⁻¹ else 0 := by rfl

/-- Truncated SVD has qualification `ν₀ = ⊤` on `[0, M]` with `γ = 1` and `c ν = 1`. -/
theorem tsvdFilter_hasQualificationWith (M : ℝ) :
    HasQualificationWith tsvdFilter M 1 (fun _ ↦ 1) ⊤ := by
  refine ⟨zero_le_one, fun α hα t ht ↦ ?_, fun ν hν₀ _ ↦ ⟨zero_le_one, fun α hα t ht ↦ ?_⟩⟩
  · rw [tsvdFilter_apply]; split_ifs with h
    · have ht_pos : 0 < t := lt_of_lt_of_le hα h
      rw [abs_of_nonneg (inv_nonneg.mpr ht_pos.le), ← div_eq_mul_inv,
        div_le_div_iff₀ ht_pos (Real.sqrt_pos.mpr hα), one_mul]
      exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg t)).trans_eq
        (Real.mul_self_sqrt ht.1)
    · simp only [abs_zero, mul_zero]; positivity
  · rw [tsvdFilter_apply, one_mul]; split_ifs with h
    · rw [mul_inv_cancel₀ (lt_of_lt_of_le hα h).ne', sub_self, abs_zero, zero_mul]
      exact Real.rpow_nonneg hα.le ν
    · push Not at h; rw [mul_zero, sub_zero, abs_one, one_mul]
      exact Real.rpow_le_rpow ht.1 h.le hν₀

/-- Truncated SVD has infinite qualification `ν₀ = ⊤` on every `[0, M]`. -/
theorem tsvdFilter_hasQualification (M : ℝ) : HasQualification tsvdFilter M ⊤ :=
  ⟨1, fun _ ↦ 1, tsvdFilter_hasQualificationWith M⟩

private theorem cfc_poly_apply_of_eigenvector (A : H₁ →L[ℝ] H₁) (hA : IsSelfAdjoint A)
    {μ : ℝ} {x : H₁} (hx : A x = μ • x) (p : Polynomial ℝ) :
    cfc (fun t : ℝ ↦ p.eval t) A x = p.eval μ • x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [show (fun t : ℝ ↦ (p + q).eval t) = fun t ↦ p.eval t + q.eval t from
        funext fun _ ↦ Polynomial.eval_add,
      cfc_add A _ _ p.continuous.continuousOn q.continuous.continuousOn]
    simp [hp, hq, add_smul]
  | monomial n a =>
    have hpow : ∀ k : ℕ, (A ^ k) x = (μ ^ k) • x := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, mul_apply_eq_comp, hx, map_smul, ih, smul_smul, pow_succ,
          mul_comm μ]
    rw [show (fun t : ℝ ↦ (Polynomial.monomial n a).eval t) = fun t ↦ a * t ^ n from
        funext fun _ ↦ Polynomial.eval_monomial, cfc_const_mul a (fun t : ℝ ↦ t ^ n) A,
      smul_apply, cfc_pow_id A n hA, hpow n, smul_smul, Polynomial.eval_monomial]

private theorem cfc_apply_of_eigenvector_normalOp (T : H₁ →L[ℝ] H₂) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 (‖T‖ ^ 2)))
    {μ : ℝ} (hμ : μ ∈ Set.Icc 0 (‖T‖ ^ 2)) {x : H₁} (hx : normalOp T x = μ • x) :
    cfc f (normalOp T) x = f μ • x := by
  refine eq_of_forall_dist_le fun ε hε ↦ ?_; rw [dist_eq_norm]; set δ := ε / (2 * (‖x‖ + 1))
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 (‖T‖ ^ 2) f hf δ (by positivity)
  have hsub : cfc f (normalOp T) x - f μ • x =
      cfc (fun t : ℝ ↦ f t - p.eval t) (normalOp T) x + (p.eval μ - f μ) • x := by
    rw [cfc_sub f _ (normalOp T) (hf.mono (spectrum_normalOp_subset_Icc T))
        p.continuous.continuousOn, sub_apply,
      cfc_poly_apply_of_eigenvector (normalOp T) (isSelfAdjoint_normalOp T) hx p, sub_smul]; abel
  have hop : ‖cfc (fun t : ℝ ↦ f t - p.eval t) (normalOp T)‖ ≤ δ := norm_cfc_le (by positivity)
    fun t ht ↦ by rw [Real.norm_eq_abs,
      abs_sub_comm]; exact (hp t (spectrum_normalOp_subset_Icc T ht)).le
  calc ‖cfc f (normalOp T) x - f μ • x‖
      ≤ ‖cfc (fun t : ℝ ↦ f t - p.eval t) (normalOp T) x‖ + ‖(p.eval μ - f μ) • x‖ :=
        hsub ▸ norm_add_le _ _
    _ ≤ δ * ‖x‖ + δ * ‖x‖ := add_le_add ((ContinuousLinearMap.le_opNorm _ x).trans (by gcongr))
        (by rw [norm_smul, Real.norm_eq_abs]; gcongr; exact (hp μ hμ).le)
    _ = ε * (‖x‖ / (‖x‖ + 1)) := by simp only [δ]; field_simp; ring
    _ ≤ ε := mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).mpr (by linarith))

private theorem normalOpPow_mem_ker_orthogonal (T : H₁ →L[ℝ] H₂) {ν : ℝ} (hν : 0 < ν) (w : H₁) :
    normalOpPow T ν w ∈ (LinearMap.ker (T : H₁ →ₗ[ℝ] H₂))ᗮ := by
  rw [Submodule.mem_orthogonal]; intro z hz
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ ν) (Set.Icc 0 (‖T‖ ^ 2)) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hν.le
  have hpowz : normalOpPow T ν z = 0 := by
    rw [normalOpPow_eq_cfc, cfc_apply_of_eigenvector_normalOp T hcont ⟨le_rfl, sq_nonneg _⟩
      (by rw [normalOp_apply, show T z = 0 from hz, map_zero, zero_smul])]
    rw [Real.zero_rpow hν.ne', zero_smul]
  rw [← ContinuousLinearMap.adjoint_inner_left, (isSelfAdjoint_normalOpPow T ν).adjoint_eq,
    hpowz, inner_zero_left]

private theorem inner_singularRight_normalOpPow {ι : Type w} {T : H₁ →L[ℝ] H₂}
    {σ : ι → ℝ} {v : ι → H₁} {u : ι → H₂} (hS : T.IsSingularSystem σ v u)
    {ν : ℝ} (hν : 0 < ν) (w : H₁) (i : ι) :
    ⟪v i, normalOpPow T ν w⟫_ℝ = ((σ i) ^ 2) ^ ν * ⟪v i, w⟫_ℝ := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ ν) (Set.Icc 0 (‖T‖ ^ 2)) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hν.le
  have hpow : normalOpPow T ν (v i) = (((σ i) ^ 2) ^ ν) • v i := by
    rw [normalOpPow_eq_cfc]
    exact cfc_apply_of_eigenvector_normalOp T hcont
      ⟨sq_nonneg _, pow_le_pow_left₀ (hS.sigma_nonneg i) (hS.sigma_le_opNorm i) 2⟩
      (by rw [normalOp_def]; exact hS.gram_right i)
  rw [← ContinuousLinearMap.adjoint_inner_left, (isSelfAdjoint_normalOpPow T ν).adjoint_eq,
    hpow, real_inner_smul_left]

/-- Truncated SVD regularization operator on a singular system `hS`, retaining `(σ i) ^ 2 ≥ α`. -/
noncomputable def tsvdOp {ι : Type w} {T : H₁ →L[ℝ] H₂}
    {σ : ι → ℝ} {v : ι → H₁} {u : ι → H₂} (hS : T.IsSingularSystem σ v u)
    (α : ℝ) (hα : 0 < α) : H₂ →L[ℝ] H₁ :=
  hS.spectralFilterOp (fun s ↦ if α ≤ s ^ 2 then 1 else 0) (1 / Real.sqrt α)
    (by positivity) fun i ↦ by
      split_ifs with h
      · rw [abs_one, one_div, inv_mul_eq_div, one_le_div (Real.sqrt_pos.mpr hα)]
        exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (hS.sigma_nonneg i))
      · rw [abs_zero]; exact mul_nonneg (by positivity) (hS.sigma_nonneg i)

/-- Definitional equation for `tsvdOp`. -/
theorem tsvdOp_def {ι : Type w} {T : H₁ →L[ℝ] H₂}
    {σ : ι → ℝ} {v : ι → H₁} {u : ι → H₂} (hS : T.IsSingularSystem σ v u)
    (α : ℝ) (hα : 0 < α) :
    tsvdOp hS α hα = hS.spectralFilterOp (fun s ↦ if α ≤ s ^ 2 then 1 else 0) (1 / Real.sqrt α)
      (by positivity) (fun i ↦ by
        split_ifs with h
        · rw [abs_one, one_div, inv_mul_eq_div, one_le_div (Real.sqrt_pos.mpr hα)]
          exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (hS.sigma_nonneg i))
        · rw [abs_zero]; exact mul_nonneg (by positivity) (hS.sigma_nonneg i)) := by rfl

/-- Noise stability bound `‖tsvdOp hS α hα‖ ≤ 1 / √α`. -/
theorem opNorm_tsvdOp_le {ι : Type w} {T : H₁ →L[ℝ] H₂}
    {σ : ι → ℝ} {v : ι → H₁} {u : ι → H₂} (hS : T.IsSingularSystem σ v u)
    {α : ℝ} (hα : 0 < α) : ‖tsvdOp hS α hα‖ ≤ 1 / Real.sqrt α :=
  hS.norm_spectralFilterOp_le _ _ _ _

/-- Exact-data bias bound `‖tsvdOp hS α hα (T x†) - x†‖ ≤ α ^ ν * ρ` for EVERY `ν > 0`. -/
theorem norm_tsvdOp_exact_sub_le {ι : Type w} {T : H₁ →L[ℝ] H₂}
    {σ : ι → ℝ} {v : ι → H₁} {u : ι → H₂} (hS : T.IsSingularSystem σ v u)
    {α ν ρ : ℝ} (hα : 0 < α) (hν : 0 < ν)
    {w x_exact : H₁} (hw : ‖w‖ ≤ ρ) (hsrc : x_exact = normalOpPow T ν w) :
    ‖tsvdOp hS α hα (T x_exact) - x_exact‖ ≤ α ^ ν * ρ := by
  have hdiff : HasSum (fun i ↦ (((if α ≤ (σ i) ^ 2 then (1 : ℝ) else 0) - 1) *
      ⟪v i, x_exact⟫_ℝ) • v i) (tsvdOp hS α hα (T x_exact) - x_exact) :=
    ((hS.hasSum_spectralFilterOp_apply_self _ _ _ _ x_exact).sub
      (hS.hasSum_of_mem_ker_orthogonal (hsrc ▸ normalOpPow_mem_ker_orthogonal T hν w))).congr_fun
      fun i ↦ by rw [sub_mul, one_mul, sub_smul]; split_ifs <;> simp
  have hnorm_sq : HasSum (fun i ↦ ‖((if α ≤ (σ i) ^ 2 then (1 : ℝ) else 0) - 1) *
      ⟪v i, x_exact⟫_ℝ‖ ^ 2) (‖tsvdOp hS α hα (T x_exact) - x_exact‖ ^ 2) :=
    (TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := ℝ) (fun i j hij ↦ by
      simp only [inner_smul_left, inner_smul_right, hS.orthonormal_right.2 hij, mul_zero])
      hdiff).congr_fun fun i ↦ by rw [norm_smul, hS.orthonormal_right.1 i, mul_one]
  have hterm : ∀ i, ‖((if α ≤ (σ i) ^ 2 then (1 : ℝ) else 0) - 1) * ⟪v i, x_exact⟫_ℝ‖ ^ 2 ≤
      (α ^ ν) ^ 2 * ‖⟪v i, w⟫_ℝ‖ ^ 2 := fun i ↦ by
    rw [hsrc, inner_singularRight_normalOpPow hS hν w i]; split_ifs with h
    · simp only [sub_self, zero_mul, norm_zero, zero_pow two_ne_zero]; positivity
    · push Not at h; simp only [zero_sub, neg_mul, one_mul, norm_neg, Real.norm_eq_abs, sq_abs,
        mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (Real.rpow_nonneg (sq_nonneg _) ν) (Real.rpow_le_rpow (sq_nonneg _) h.le hν.le) 2)
        (sq_nonneg _)
  have hsq : ‖tsvdOp hS α hα (T x_exact) - x_exact‖ ^ 2 ≤ (α ^ ν * ρ) ^ 2 :=
    calc ‖tsvdOp hS α hα (T x_exact) - x_exact‖ ^ 2
        ≤ (α ^ ν) ^ 2 * (∑' i, ‖⟪v i, w⟫_ℝ‖ ^ 2) := by
          rw [← hnorm_sq.tsum_eq, ← tsum_mul_left]; exact hnorm_sq.summable.tsum_le_tsum hterm
            ((Orthonormal.inner_products_summable (x := w) hS.orthonormal_right).mul_left _)
      _ ≤ (α ^ ν) ^ 2 * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_left
          (Orthonormal.tsum_inner_products_le w hS.orthonormal_right) (sq_nonneg _)
      _ ≤ (α ^ ν * ρ) ^ 2 := by rw [mul_pow]; gcongr
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg hα.le ν)
    (le_trans (norm_nonneg w) hw))).mp hsq

/-- Order-optimal Hölder convergence rate for Truncated SVD for EVERY `ν > 0`. -/
theorem tsvd_holderSourceOpt {ι : Type w} {T : H₁ →L[ℝ] H₂}
    {σ : ι → ℝ} {v : ι → H₁} {u : ι → H₂} (hS : T.IsSingularSystem σ v u)
    {ν ρ δ α : ℝ} (hν : 0 < ν) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hα : α = (δ / ρ) ^ (2 / (2 * ν + 1))) (hα_pos : 0 < α)
    {w x_exact : H₁} (hw : ‖w‖ ≤ ρ) (hsrc : x_exact = normalOpPow T ν w)
    {yδ : H₂} (hyδ : ‖yδ - T x_exact‖ ≤ δ) :
    ‖tsvdOp hS α hα_pos yδ - x_exact‖ ≤
      2 * δ ^ (2 * ν / (2 * ν + 1)) * ρ ^ (1 / (2 * ν + 1)) := by
  have hdecomp : ‖tsvdOp hS α hα_pos yδ - x_exact‖ ≤
      ‖tsvdOp hS α hα_pos (T x_exact) - x_exact‖ + ‖tsvdOp hS α hα_pos (yδ - T x_exact)‖ :=
    (congrArg norm (by simp only [map_sub]; abel)).trans_le (norm_add_le _ _)
  have hbias := (norm_tsvdOp_exact_sub_le hS hα_pos hν hw hsrc).trans_eq (by
    rw [hα, ← Real.rpow_mul (div_pos hδ hρ).le, show (2 / (2 * ν + 1)) * ν =
      2 * ν / (2 * ν + 1) by ring, rpow_ratio_mul_rho' hδ hρ hν, mul_comm])
  have hnoise := ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (opNorm_tsvdOp_le hS hα_pos)
    hyδ (norm_nonneg _) (by positivity))).trans_eq (by
      rw [show 1 / Real.sqrt α = (ρ / δ) ^ (1 / (2 * ν + 1)) by
        rw [hα, Real.sqrt_eq_rpow, ← Real.rpow_mul (div_pos hδ hρ).le,
          show (2 / (2 * ν + 1)) * (1 / 2) = 1 / (2 * ν + 1) by ring, one_div,
          ← Real.inv_rpow (div_pos hδ hρ).le, inv_div], rpow_inv_ratio_mul_delta' hρ hδ hν,
        mul_comm])
  linarith

end CanonicalFilters

/-! ### 3. Saturation of `q`-Iterated Tikhonov and Showalter Comparison -/

section Saturation

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Exact-data identity `((T* T + α I) ^ q) (x† - R_α^{(q)} (T x†)) = α ^ q • x†` for `α > 0`. -/
theorem iteratedTikhonovOp_exact_sub_pow_eq (T : H₁ →L[ℝ] H₂) (q : ℕ) {α : ℝ} (hα : 0 < α)
    (x_exact : H₁) :
    ((normalOp T + α • (1 : H₁ →L[ℝ] H₁)) ^ q) (x_exact - iteratedTikhonovOp T q α (T x_exact)) =
      (α ^ q) • x_exact := by
  have hsa := isSelfAdjoint_normalOp T
  have hbias : x_exact - iteratedTikhonovOp T q α (T x_exact) =
      cfc (fun t : ℝ ↦ (α / (t + α)) ^ q) (normalOp T) x_exact := by
    rw [iteratedTikhonovOp_def, ← neg_sub, spectralFilterOp_exact_sub T
      ((continuousOn_iteratedTikhonovFilter q hα (‖T‖ ^ 2)).mono (spectrum_normalOp_subset_Icc T))
      x_exact, neg_neg, cfc_congr fun t ht ↦ iteratedTikhonovFilter_residual q
        (by linarith [spectrum_normalOp_nonneg T ht])]
  have hlin : normalOp T + α • (1 : H₁ →L[ℝ] H₁) = cfc (fun t : ℝ ↦ t + α) (normalOp T) := by
    rw [cfc_add (normalOp T) (fun t : ℝ ↦ t) (fun _ : ℝ ↦ α) continuousOn_id continuousOn_const,
      ← normalOp_eq_cfc_id' T, cfc_const α (normalOp T) hsa, Algebra.algebraMap_eq_smul_one]
  have hcd : ContinuousOn (fun t : ℝ ↦ (α / (t + α)) ^ q) (spectrum ℝ (normalOp T)) :=
    (continuousOn_const.div (continuousOn_id.add continuousOn_const) fun t ht ↦ by
      simp only [Pi.add_apply, id_eq]; linarith [spectrum_normalOp_nonneg T ht]).pow q
  rw [hbias, hlin, ← cfc_pow (fun t : ℝ ↦ t + α) q (normalOp T) (continuousOn_id.add
      continuousOn_const), ← mul_apply_eq_comp, ← cfc_mul (fun t : ℝ ↦ (t + α) ^ q)
      (fun t : ℝ ↦ (α / (t + α)) ^ q) (normalOp T) ((continuousOn_id.add continuousOn_const).pow q)
      hcd, cfc_congr fun t ht ↦ by rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero q (by
        linarith [spectrum_normalOp_nonneg T ht]))],
    cfc_const (α ^ q) (normalOp T) hsa, Algebra.algebraMap_eq_smul_one]; simp

/-- Universal exact-data saturation lower bound for `q`-iterated Tikhonov. -/
theorem iteratedTikhonovOp_exact_sub_norm_ge (T : H₁ →L[ℝ] H₂) (q : ℕ) (x_exact : H₁)
    {α : ℝ} (hα : 0 < α) :
    (‖x_exact‖ / (‖T‖ ^ 2 + α) ^ q) * α ^ q ≤
      ‖iteratedTikhonovOp T q α (T x_exact) - x_exact‖ := by
  have hopq : ‖(normalOp T + α • (1 : H₁ →L[ℝ] H₁)) ^ q‖ ≤ (‖T‖ ^ 2 + α) ^ q := by
    rcases eq_or_ne q 0 with rfl | hq
    · rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
    · exact (norm_pow_le' _ (Nat.pos_of_ne_zero hq)).trans (pow_le_pow_left₀ (norm_nonneg _)
        ((norm_add_le _ _).trans (add_le_add (opNorm_normalOp T).le ((norm_smul α _).trans_le
          (by rw [Real.norm_of_nonneg hα.le]; exact mul_le_of_le_one_right hα.le
                ContinuousLinearMap.norm_id_le)))) q)
  have hlhs : α ^ q * ‖x_exact‖ = ‖((normalOp T + α • (1 : H₁ →L[ℝ] H₁)) ^ q)
      (x_exact - iteratedTikhonovOp T q α (T x_exact))‖ := by
    rw [iteratedTikhonovOp_exact_sub_pow_eq T q hα x_exact, norm_smul,
      Real.norm_of_nonneg (pow_nonneg hα.le q)]
  have hmul : α ^ q * ‖x_exact‖ ≤
      (‖T‖ ^ 2 + α) ^ q * ‖iteratedTikhonovOp T q α (T x_exact) - x_exact‖ :=
    hlhs.trans_le (norm_sub_rev x_exact _ ▸ (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hopq (norm_nonneg _)))
  rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos (by positivity) q)]; linarith

/-- Neubauer saturation for `q`-iterated Tikhonov: `o(α ^ q)` exact-data bias implies `x† = 0`. -/
theorem eq_zero_of_iteratedTikhonov_exact_sub_littleO (T : H₁ →L[ℝ] H₂) (q : ℕ) (x_exact : H₁)
    (h : Tendsto (fun α : ℝ ↦ ‖iteratedTikhonovOp T q α (T x_exact) - x_exact‖ / α ^ q)
      (𝓝[>] 0) (𝓝 0)) : x_exact = 0 := by
  have hle : ∀ᶠ α in 𝓝[>] (0 : ℝ), ‖x_exact‖ ≤ (‖T‖ ^ 2 + α) ^ q *
      (‖iteratedTikhonovOp T q α (T x_exact) - x_exact‖ / α ^ q) := by
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    have hge := iteratedTikhonovOp_exact_sub_norm_ge T q x_exact hα
    calc ‖x_exact‖ = ((‖T‖ ^ 2 + α) ^ q / α ^ q) *
            ((‖x_exact‖ / (‖T‖ ^ 2 + α) ^ q) * α ^ q) := by
          field_simp [(pow_pos (by positivity : 0 < ‖T‖ ^ 2 + α) q).ne', (pow_pos hα q).ne']
      _ ≤ ((‖T‖ ^ 2 + α) ^ q / α ^ q) * ‖iteratedTikhonovOp T q α (T x_exact) - x_exact‖ := by
        gcongr
      _ = (‖T‖ ^ 2 + α) ^ q * (‖iteratedTikhonovOp T q α (T x_exact) - x_exact‖ / α ^ q) := by
          rw [div_mul_eq_mul_div, mul_div_assoc]
  have hlim : Tendsto (fun α : ℝ ↦ (‖T‖ ^ 2 + α) ^ q *
      (‖iteratedTikhonovOp T q α (T x_exact) - x_exact‖ / α ^ q)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      ((tendsto_const_nhds.add tendsto_id).pow q)).mul h
  exact norm_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim hle)
    (norm_nonneg x_exact))

/-- **Saturation of `q`-iterated Tikhonov at `ν₀ = q` (`2q`) and comparison with Showalter**. -/
theorem showalterIteratedTikhonov_saturatesAt_qMul2 (T : H₁ →L[ℝ] H₂) (hT : T ≠ 0)
    {q : ℕ} (hq : 1 ≤ q) :
    HasQualification (iteratedTikhonovFilter q) (‖T‖ ^ 2) (q : ℝ) ∧
    (∀ ν : ℝ, (q : ℝ) < ν → ¬ HasQualification (iteratedTikhonovFilter q) (‖T‖ ^ 2) (ν : ℝ)) ∧
    (∀ {ρ δ α : ℝ}, 0 < ρ → 0 < δ → α = (δ / ρ) ^ (2 / ((q : ℝ) * 2 + 1)) →
      ∀ {w x_exact : H₁}, ‖w‖ ≤ ρ → x_exact = normalOpPow T (q : ℝ) w →
      ∀ {yδ : H₂}, ‖yδ - T x_exact‖ ≤ δ →
        ‖iteratedTikhonovOp T q α yδ - x_exact‖ ≤
          (1 + (q : ℝ) / 2) * δ ^ (((q : ℝ) * 2) / ((q : ℝ) * 2 + 1)) *
            ρ ^ (1 / ((q : ℝ) * 2 + 1))) ∧
    (∀ x_exact : H₁,
      Tendsto (fun α : ℝ ↦ ‖iteratedTikhonovOp T q α (T x_exact) - x_exact‖ / α ^ q)
        (𝓝[>] 0) (𝓝 0) → x_exact = 0) ∧
    HasQualification showalterFilter (‖T‖ ^ 2) ⊤ := by
  have hM : 0 < ‖T‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hT)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨iteratedTikhonovFilter_hasQualification hq (‖T‖ ^ 2),
    fun ν hν ↦ not_hasQualification_iteratedTikhonovFilter_of_gt q hM hν,
    fun {ρ δ α} hρ hδ hα {w x_exact} hw hsrc {yδ} hyδ ↦ ?_,
    fun x h ↦ eq_zero_of_iteratedTikhonov_exact_sub_littleO T q x h,
    showalterFilter_hasQualification (‖T‖ ^ 2)⟩
  have hα' : α = (δ / ρ) ^ (2 / (2 * (q : ℝ) + 1)) := by rwa [mul_comm (q : ℝ) 2] at hα
  simpa [mul_comm (2 : ℝ) (q : ℝ)] using
    iteratedTikhonov_holderSourceOpt T hq hq_pos le_rfl hρ hδ hα' hw hsrc hyδ

/-- Specialization of `showalterIteratedTikhonov_saturatesAt_qMul2` to `q = 1`. -/
theorem tikhonov_saturatesAt_one (T : H₁ →L[ℝ] H₂) (hT : T ≠ 0) :
    HasQualification tikhonovFilter (‖T‖ ^ 2) (1 : ℝ) ∧
    (∀ ν : ℝ, 1 < ν → ¬ HasQualification tikhonovFilter (‖T‖ ^ 2) (ν : ℝ)) ∧
    (∀ {ρ δ α : ℝ}, 0 < ρ → 0 < δ → α = (δ / ρ) ^ (2 / 3 : ℝ) →
      ∀ {w x_exact : H₁}, ‖w‖ ≤ ρ → x_exact = normalOpPow T 1 w →
      ∀ {yδ : H₂}, ‖yδ - T x_exact‖ ≤ δ →
        ‖tikhonovSolution T α yδ - x_exact‖ ≤
          (3 / 2 : ℝ) * δ ^ (2 / 3 : ℝ) * ρ ^ (1 / 3 : ℝ)) ∧
    (∀ x_exact : H₁,
      Tendsto (fun α : ℝ ↦ ‖tikhonovSolution T α (T x_exact) - x_exact‖ / α)
        (𝓝[>] 0) (𝓝 0) → x_exact = 0) :=
  ⟨tikhonovFilter_hasQualification _,
    fun _ hν ↦ not_hasQualification_tikhonovFilter_of_gt_one
      (sq_pos_of_pos (norm_pos_iff.mpr hT)) hν,
    fun {_ _ _} hρ hδ hα {_ _} hw hsrc {_} hyδ ↦
      (tikhonov_saturation_twoThirds T hρ hδ hα hw hsrc hyδ).trans_eq (by ring),
    eq_zero_of_tikhonov_exact_sub_littleO T⟩

end Saturation

/-! ### 4. Bakushinskii's Impossibility Theorem (1984) -/

section NoiseFreeDef

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Uniform convergence of a noise-level-independent regularization family `(R, α)` for `T`. -/
def IsNoiseFreeConvergent (T : H₁ →L[ℝ] H₂) (R : ℝ → H₂ → H₁) (α : H₂ → ℝ) : Prop :=
  ∀ x : H₁, ∀ ε > 0, ∃ δ > 0, ∀ y : H₂, ‖y - T x‖ ≤ δ → ‖R (α y) y - x‖ ≤ ε

/-- Definitional characterization of `IsNoiseFreeConvergent`. -/
theorem isNoiseFreeConvergent_iff (T : H₁ →L[ℝ] H₂) (R : ℝ → H₂ → H₁) (α : H₂ → ℝ) :
    IsNoiseFreeConvergent T R α ↔
      ∀ x : H₁, ∀ ε > 0, ∃ δ > 0, ∀ y : H₂, ‖y - T x‖ ≤ δ → ‖R (α y) y - x‖ ≤ ε :=
  Iff.rfl

/-- Equivalent `ℝ≥0∞`-supremum characterization of `IsNoiseFreeConvergent`. -/
theorem isNoiseFreeConvergent_iff_tendsto_iSup_edist (T : H₁ →L[ℝ] H₂)
    (R : ℝ → H₂ → H₁) (α : H₂ → ℝ) :
    IsNoiseFreeConvergent T R α ↔
      ∀ x : H₁, Tendsto
        (fun δ : ℝ ↦ ⨆ (y : H₂) (_ : ‖y - T x‖ ≤ δ), ENNReal.ofReal ‖R (α y) y - x‖)
        (𝓝[>] 0) (𝓝 0) := by
  constructor
  · intro h x; rw [ENNReal.tendsto_nhds_zero]; intro ε hε
    obtain ⟨r, hr_pos, hr_le⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
      rcases eq_or_ne ε ⊤ with rfl | hne
      · exact ⟨1, zero_lt_one, le_top⟩
      · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' hne, (ENNReal.ofReal_toReal hne).le⟩
    obtain ⟨δ₀, hδ₀, hbd⟩ := h x r hr_pos
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ ⟨_, hδ_lt⟩
    exact iSup₂_le fun y hy ↦ (ENNReal.ofReal_le_ofReal (hbd y (hy.trans hδ_lt.le))).trans hr_le
  · intro h x ε hε
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.mp
      ((ENNReal.tendsto_nhds_zero.mp (h x)) _ (ENNReal.ofReal_pos.mpr hε))
    have hpt : r / 2 ∈ Metric.ball (0 : ℝ) r ∩ Set.Ioi 0 :=
      ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos)]; linarith,
        half_pos hr_pos⟩
    exact ⟨r / 2, half_pos hr_pos, fun y hy ↦ (ENNReal.ofReal_le_ofReal_iff hε.le).mp
      ((le_iSup₂ (f := fun (y : H₂) (_ : ‖y - T x‖ ≤ r / 2) ↦
        ENNReal.ofReal ‖R (α y) y - x‖) y hy).trans (hr_sub hpt))⟩

/-- Every noise-level-independent convergent regularization forces `T` to be bounded below. -/
theorem bounded_below_of_isNoiseFreeConvergent (T : H₁ →L[ℝ] H₂)
    {R : ℝ → H₂ → H₁} {α : H₂ → ℝ} (hconv : IsNoiseFreeConvergent T R α) :
    ∃ c > 0, ∀ x : H₁, c * ‖x‖ ≤ ‖T x‖ := by
  have hleft : ∀ x : H₁, R (α (T x)) (T x) = x := fun x ↦ sub_eq_zero.mp (norm_eq_zero.mp (by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
    obtain ⟨δ, hδ, hbd⟩ := hconv x ε hε; linarith [hbd (T x) (by simp [hδ.le])]))
  obtain ⟨δ, hδ, h0⟩ := hconv 0 1 zero_lt_one; refine ⟨δ, hδ, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  · have hTx_pos : 0 < ‖T x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun hz ↦ hx (by
      have := hleft x; rw [norm_eq_zero.mp hz, ← map_zero T, hleft 0] at this; exact this.symm))
    set z : H₁ := (δ / ‖T x‖) • x
    have hTz : ‖T z - T 0‖ ≤ δ := by
      rw [map_zero, sub_zero, map_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hTx_pos.ne']
    have hz_le : ‖z‖ ≤ 1 := by simpa [hleft z] using h0 (T z) hTz
    rwa [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_one hTx_pos] at
      hz_le

private theorem cauchySeq_of_bounded_below {T : H₁ →L[ℝ] H₂} {c : ℝ} (hc : 0 < c)
    (hbb : ∀ x : H₁, c * ‖x‖ ≤ ‖T x‖) {xseq : ℕ → H₁}
    (hcauchy : CauchySeq (fun n ↦ T (xseq n))) : CauchySeq xseq := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy (c * ε) (mul_pos hc hε)
  refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
  refine lt_of_mul_lt_mul_left ((hbb (xseq m - xseq n)).trans_lt ?_) hc.le
  simpa only [map_sub, ← dist_eq_norm] using hN m hm n hn

end NoiseFreeDef

section Bakushinskii

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Every noise-level-independent convergent regularization forces `T` to have closed range. -/
theorem isClosed_range_of_isNoiseFreeConvergent (T : H₁ →L[ℝ] H₂)
    {R : ℝ → H₂ → H₁} {α : H₂ → ℝ} (hconv : IsNoiseFreeConvergent T R α) :
    IsClosed (LinearMap.range (T : H₁ →ₗ[ℝ] H₂) : Set H₂) := by
  obtain ⟨c, hc, hbb⟩ := bounded_below_of_isNoiseFreeConvergent T hconv
  rw [← isSeqClosed_iff_isClosed]; intro yseq y hyseq htend
  choose xseq hxseq using hyseq; have hTeq : ∀ n, T (xseq n) = yseq n := fun n ↦ hxseq n
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_bounded_below hc hbb ((htend.congr fun n ↦ (hTeq n).symm).cauchySeq))
  exact ⟨x, tendsto_nhds_unique
    ((T.continuous.continuousAt.tendsto.comp hx).congr fun n ↦ hTeq n) htend⟩

/-- **Bakushinskii's Impossibility Theorem (1984, Engl–Hanke–Neubauer Theorem 3.3)**. -/
theorem bakushinskiiImpossibility_noNoiseFreeRate (T : H₁ →L[ℝ] H₂)
    (hclosed : ¬ IsClosed (LinearMap.range (T : H₁ →ₗ[ℝ] H₂) : Set H₂))
    (R : ℝ → H₂ → H₁) (α : H₂ → ℝ) : ¬ IsNoiseFreeConvergent T R α :=
  fun hconv ↦ hclosed (isClosed_range_of_isNoiseFreeConvergent T hconv)

/-- `ℝ≥0∞`-supremum formulation of Bakushinskii's theorem. -/
theorem bakushinskiiImpossibility_exists_not_tendsto (T : H₁ →L[ℝ] H₂)
    (hclosed : ¬ IsClosed (LinearMap.range (T : H₁ →ₗ[ℝ] H₂) : Set H₂))
    (R : ℝ → H₂ → H₁) (α : H₂ → ℝ) :
    ∃ x : H₁, ¬ Tendsto
      (fun δ : ℝ ↦ ⨆ (y : H₂) (_ : ‖y - T x‖ ≤ δ), ENNReal.ofReal ‖R (α y) y - x‖)
      (𝓝[>] 0) (𝓝 0) := by
  by_contra hall; push Not at hall
  exact bakushinskiiImpossibility_noNoiseFreeRate T hclosed R α
    ((isNoiseFreeConvergent_iff_tendsto_iSup_edist T R α).mpr hall)

/-- Bakushinskii's theorem for compact operators on infinite-dimensional Hilbert spaces. -/
theorem bakushinskiiImpossibility_of_isCompactOperator (T : H₁ →L[ℝ] H₂)
    (hTc : IsCompactOperator T) (hinf : ¬ FiniteDimensional ℝ H₁)
    (R : ℝ → H₂ → H₁) (α : H₂ → ℝ) : ¬ IsNoiseFreeConvergent T R α := by
  intro hconv; obtain ⟨c, hc, hbb⟩ := bounded_below_of_isNoiseFreeConvergent T hconv
  obtain ⟨K, hKc, hsub⟩ := hTc.image_closedBall_subset_compact (1 : ℝ)
  have hball_compact : IsCompact (Metric.closedBall (0 : H₁) 1) := by
    rw [isCompact_iff_isSeqCompact]; intro xseq hxseq
    obtain ⟨y, _, φ, hφ_mono, hφ_tend⟩ := hKc.isSeqCompact fun n ↦ hsub ⟨xseq n, hxseq n, rfl⟩
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_bounded_below hc hbb hφ_tend.cauchySeq)
    exact ⟨x, Metric.isClosed_closedBall.mem_of_tendsto hx
      (Eventually.of_forall fun n ↦ hxseq (φ n)), φ, hφ_mono, hx⟩
  exact hinf (FiniteDimensional.of_isCompact_closedBall₀ ℝ zero_lt_one hball_compact)

end Bakushinskii

section BakushinskiiWitnesses

/-- Positive non-vacuity witness for `IsNoiseFreeConvergent` via `diagTwo 1 (1 / 2)`. -/
private theorem witness_isNoiseFreeConvergent_diagTwo :
    IsNoiseFreeConvergent (diagTwo 1 (1 / 2)) (fun _ y ↦ diagTwo 1 2 y) (fun _ ↦ 1) := by
  intro x ε hε; refine ⟨ε / 2, half_pos hε, fun y hy ↦ ?_⟩
  have hinv : diagTwo 1 2 (diagTwo 1 (1 / 2) x) = x := by
    ext i; fin_cases i <;> simp [diagTwo_apply_zero, diagTwo_apply_one]
  set d := y - diagTwo 1 (1 / 2) x
  have hnorm : ‖diagTwo 1 2 d‖ ≤ 2 * ‖d‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two (norm_nonneg _))).mp ?_
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, diagTwo_apply_zero, diagTwo_apply_one, one_mul]
    nlinarith [sq_nonneg (d.ofLp 0), sq_nonneg (d.ofLp 1)]
  rw [show diagTwo 1 2 y - x = diagTwo 1 2 d by rw [map_sub, hinv]]; exact hnorm.trans (by linarith)

/-- Negative non-vacuity witness for Bakushinskii's theorem on `ℓ^2(ℕ, ℝ)`. -/
private theorem witness_bakushinskii_l2_diagonal :
    ∃ (d : ℓ^∞(ℕ, ℝ)), (∀ n, d n = 1 / ((n : ℝ) + 1)) ∧
      IsCompactOperator (lp.diagonalCLM (p := 2) d) ∧
      ∀ (R : ℝ → ℓ^2(ℕ, ℝ) → ℓ^2(ℕ, ℝ)) (α : ℓ^2(ℕ, ℝ) → ℝ),
        ¬ IsNoiseFreeConvergent (lp.diagonalCLM (p := 2) d) R α := by
  obtain ⟨d, _, hd, hcomp, _⟩ :=
    ContinuousLinearMap.exists_mem_ker_orthogonal_not_solvable_diagonalCLM
  have hinf : ¬ FiniteDimensional ℝ (ℓ^2(ℕ, ℝ)) := fun _ ↦ by
    have hS := ContinuousLinearMap.isSingularSystem_diagonalCLM d (fun n ↦ by rw [hd n]; positivity)
    have hle := (hS.orthonormal_right.linearIndependent.comp (Fin.val :
      Fin (Module.finrank ℝ (ℓ^2(ℕ, ℝ)) + 1) → ℕ) Fin.val_injective).fintype_card_le_finrank
    rw [Fintype.card_fin] at hle; omega
  exact ⟨d, hd, hcomp, fun R α ↦ bakushinskiiImpossibility_of_isCompactOperator _ hcomp hinf R α⟩

end BakushinskiiWitnesses

/-! ### 5. Concrete 2D Tikhonov Saturation & Iterated-Tikhonov Witness -/

section ConcreteWitness

/-- **2D Tikhonov saturation (`ν₀ = 1`, `δ^{2/3}`) vs. 2-iterated Tikhonov (`O(α²)`)** witness. -/
private theorem tikhonovSaturation_nuOne_twoThirds_witness :
    let T := diagTwo 1 (1 / 2)
    ∃ w x_exact : EuclideanSpace ℝ (Fin 2),
      ‖w‖ = 1 ∧ x_exact ≠ 0 ∧ x_exact = normalOpPow T 1 w ∧ x_exact = normalOpPow T 2 w ∧
      (∀ {δ : ℝ}, 0 < δ → ∀ {yδ : EuclideanSpace ℝ (Fin 2)}, ‖yδ - T x_exact‖ ≤ δ →
        ‖tikhonovSolution T (δ ^ (2 / 3 : ℝ)) yδ - x_exact‖ ≤ (3 / 2 : ℝ) * δ ^ (2 / 3 : ℝ)) ∧
      (∀ {α : ℝ}, 0 < α → α ≤ 1 →
        (1 / 2 : ℝ) * α ≤ ‖tikhonovSolution T α (T x_exact) - x_exact‖) ∧
      (∀ {α : ℝ}, 0 < α → ‖iteratedTikhonovOp T 2 α (T x_exact) - x_exact‖ ≤ α ^ 2) ∧
      (∀ {α : ℝ}, 0 < α → α ≤ 1 / 4 →
        ‖iteratedTikhonovOp T 2 α (T x_exact) - x_exact‖ <
          ‖tikhonovSolution T α (T x_exact) - x_exact‖) := by
  intro T; set w : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hw_norm : ‖w‖ = 1 := by simp [w]
  have hw_ne : w ≠ 0 := fun h ↦ by rw [h, norm_zero] at hw_norm; norm_num at hw_norm
  have hw_src : ∀ ν : ℝ, w = normalOpPow T ν w := fun ν ↦ by
    rw [show T = diagTwo 1 (1 / 2) from rfl, normalOpPow_diagTwo]
    ext i; fin_cases i <;> simp [w, diagTwo_apply_zero, diagTwo_apply_one]
  have hlo : ∀ {α : ℝ}, 0 < α → α ≤ 1 → (1 / 2 : ℝ) * α ≤ ‖tikhonovSolution T α (T w) - w‖ := by
    intro α hα hα1; have hge := tikhonov_exact_sub_norm_ge T w hα
    rw [hw_norm, show T = diagTwo 1 (1 / 2) from rfl, opNorm_diagTwo_one_half, one_pow] at hge
    exact (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by linarith) (by linarith))
      hα.le).trans hge
  have hup : ∀ {α : ℝ}, 0 < α → ‖iteratedTikhonovOp T 2 α (T w) - w‖ ≤ α ^ 2 := fun {α} hα ↦ by
    have hq2 := (iteratedTikhonovFilter_hasQualificationWith (m := 2) (by decide) (‖T‖ ^ 2)).2.2
      2 (by norm_num) le_rfl
    rw [iteratedTikhonovOp_def]
    simpa using norm_spectralFilterOp_exact_sub_le T hα (by norm_num : (0 : ℝ) < 2) hq2.1
      ((continuousOn_iteratedTikhonovFilter 2 hα (‖T‖ ^ 2)).mono (spectrum_normalOp_subset_Icc T))
      (fun t ht ↦ hq2.2 α hα t (spectrum_normalOp_subset_Icc T ht)) hw_norm.le (hw_src 2)
  refine ⟨w, w, hw_norm, hw_ne, hw_src 1, hw_src 2, fun {δ} hδ {yδ} hyδ ↦ by
    simpa using tikhonov_saturation_twoThirds T (α := δ ^ (2 / 3 : ℝ)) zero_lt_one hδ
      (by rw [div_one]) hw_norm.le (hw_src 1) hyδ,
    hlo, hup, fun {α} hα hα4 ↦ by have h1 := hup hα; have h2 := hlo hα (by linarith); nlinarith⟩

end ConcreteWitness

end

end PaperLib.NumericalAnalysis.SchwarzFilterHalko
