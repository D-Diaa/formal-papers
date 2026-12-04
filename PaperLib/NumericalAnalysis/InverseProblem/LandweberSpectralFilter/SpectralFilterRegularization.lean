module

public import PaperLib.NumericalAnalysis.InverseProblem.SpectralFilterRegularization.SpectralFilterFamilies
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Basic

/-!
# Spectral-Filter Regularization and Landweber Monotonicity

General linear spectral-filter regularization theory (Engl–Hanke–Neubauer) for bounded linear
operators `T : H₁ →L[ℝ] H₂` between universe-polymorphic real Hilbert spaces under standard
Lean axioms: general filter operators, stability/bias bounds, exact-data / Moore–Penrose
convergence, optimal Hölder rates, canonical filters (`tikhonovFilter`, `lavrentievOp`,
`landweberFilter`, `tsvdDiagOp`) with saturation vs. infinite qualification, Landweber
discrepancy-principle monotonicity and rate (reusing `landweberIter` and
`truncatedSvdFilter`), and witnesses on `EuclideanSpace ℝ (Fin 2)`.
-/

universe u v

open Filter Topology
open scoped InnerProductSpace

namespace PaperLib.NumericalAnalysis.SchwarzFilterSketch

open PaperLib.LinearAlgebra.CohnWeyrRegularization (truncatedSvdFilter truncatedSvdFilter_def
  truncatedSvdFilter_of_le truncatedSvdFilter_of_lt)
open PaperLib.NumericalAnalysis.InverseRegularization (landweberIter landweberIter_zero
  landweberIter_succ normalOp normalOp_def normalOpPow normalOpPow_def normalOpPow_eq_cfc
  landweber_iteration_sourceCondition_rate)

public section

/-! ### 1. General Spectral Regularization Filter Theory -/

/-- A continuous linear spectral regularization filter family `g : ℝ → ℝ → ℝ` on `[0, specBound]`
satisfying uniform residual boundedness, uniform residual convergence away from `0`, and
inverse-square-root noise stability. -/
structure SpectralRegularizationFilter where
  /-- Filter kernel `g α t` for regularization parameter `α > 0` and spectral value `t`. -/
  g : ℝ → ℝ → ℝ
  /-- Upper spectral bound `B > 0` covering `[0, ‖T‖ ^ 2]`. -/
  specBound : ℝ
  /-- Strict positivity of the spectral bound. -/
  specBound_pos : 0 < specBound
  /-- Stability constant `C_s > 0` in `√t * |g α t| ≤ C_s / √α`. -/
  stabConst : ℝ
  /-- Strict positivity of the stability constant. -/
  stabConst_pos : 0 < stabConst
  /-- Uniform bias constant `C_b > 0` in `|1 - t * g α t| ≤ C_b`. -/
  biasConst : ℝ
  /-- Strict positivity of the bias constant. -/
  biasConst_pos : 0 < biasConst
  /-- Continuity of `g α` on `[0, specBound]` for every `α > 0`. -/
  continuousOn_g : ∀ α > 0, ContinuousOn (g α) (Set.Icc 0 specBound)
  /-- Uniform residual bound `|1 - t * g α t| ≤ biasConst` on `[0, specBound]`. -/
  residual_bound : ∀ α > 0, ∀ t ∈ Set.Icc 0 specBound, |1 - t * g α t| ≤ biasConst
  /-- Uniform convergence of `1 - t * g α t` to `0` on `[δ₀, specBound]` as `α → 0⁺`. -/
  residual_tendsto_zero : ∀ δ₀ > 0, ∀ ε > 0, ∃ α₀ > 0,
    ∀ α ∈ Set.Ioo 0 α₀, ∀ t ∈ Set.Icc δ₀ specBound, |1 - t * g α t| ≤ ε
  /-- Spectral noise stability bound `√t * |g α t| ≤ stabConst / √α` on `[0, specBound]`. -/
  stability_bound : ∀ α > 0, ∀ t ∈ Set.Icc 0 specBound,
    Real.sqrt t * |g α t| ≤ stabConst / Real.sqrt α

namespace SpectralRegularizationFilter

/-- Residual function `r_α(t) = 1 - t * g α t` of a spectral regularization filter. -/
def residual (F : SpectralRegularizationFilter) (α t : ℝ) : ℝ := 1 - t * F.g α t

/-- Definitional equation for `SpectralRegularizationFilter.residual`. -/
theorem residual_def (F : SpectralRegularizationFilter) (α : ℝ) :
    F.residual α = fun t ↦ 1 - t * F.g α t := by rfl

@[simp, grind =]
theorem residual_apply (F : SpectralRegularizationFilter) (α t : ℝ) :
    F.residual α t = 1 - t * F.g α t := by rfl

@[grind =]
theorem residual_zero (F : SpectralRegularizationFilter) (α : ℝ) :
    F.residual α 0 = 1 := by simp [residual_apply]

/-- Uniform residual bound phrased via `F.residual`. -/
theorem abs_residual_le (F : SpectralRegularizationFilter) {α t : ℝ}
    (hα : 0 < α) (ht : t ∈ Set.Icc 0 F.specBound) : |F.residual α t| ≤ F.biasConst :=
  F.residual_bound α hα t ht

/-- Continuity of `F.residual α` on `[0, F.specBound]` for `α > 0`. -/
theorem continuousOn_residual (F : SpectralRegularizationFilter) {α : ℝ} (hα : 0 < α) :
    ContinuousOn (F.residual α) (Set.Icc 0 F.specBound) :=
  continuousOn_const.sub (continuousOn_id.mul (F.continuousOn_g α hα))

/-- Qualification of a spectral filter: order `μ₀ > 0` with constant `Cq > 0` means
`t ^ μ * |1 - t * g α t| ≤ Cq * α ^ μ` for all `μ ∈ (0, μ₀]`, `α > 0`, and `t ∈ [0, B]`. -/
def HasQualification (F : SpectralRegularizationFilter) (μ₀ Cq : ℝ) : Prop :=
  0 < μ₀ ∧ 0 < Cq ∧ ∀ μ ∈ Set.Ioc 0 μ₀, ∀ α > 0, ∀ t ∈ Set.Icc 0 F.specBound,
    t ^ μ * |1 - t * F.g α t| ≤ Cq * α ^ μ

/-- Unfolded characterization of `HasQualification`. -/
theorem hasQualification_iff (F : SpectralRegularizationFilter) (μ₀ Cq : ℝ) :
    F.HasQualification μ₀ Cq ↔ 0 < μ₀ ∧ 0 < Cq ∧ ∀ μ ∈ Set.Ioc 0 μ₀, ∀ α > 0,
      ∀ t ∈ Set.Icc 0 F.specBound, t ^ μ * |1 - t * F.g α t| ≤ Cq * α ^ μ := by rfl

/-- Pointwise spectral qualification inequality extracted from `F.HasQualification μ₀ Cq`. -/
theorem HasQualification.bound {F : SpectralRegularizationFilter} {μ₀ Cq : ℝ}
    (hQ : F.HasQualification μ₀ Cq) {μ α t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ μ₀)
    (hα : 0 < α) (ht : t ∈ Set.Icc 0 F.specBound) : t ^ μ * |F.residual α t| ≤ Cq * α ^ μ :=
  hQ.2.2 μ ⟨hμ0, hμ1⟩ α hα t ht

/-- Monotonicity of `HasQualification`: shrinking `μ₀ > 0` or enlarging `Cq` preserves it. -/
theorem HasQualification.mono {F : SpectralRegularizationFilter} {μ₀ μ₁ Cq Cq' : ℝ}
    (hQ : F.HasQualification μ₀ Cq) (hμ₁ : 0 < μ₁) (hμ : μ₁ ≤ μ₀) (hC : Cq ≤ Cq') :
    F.HasQualification μ₁ Cq' :=
  ⟨hμ₁, lt_of_lt_of_le hQ.2.1 hC, fun μ hμI α hα t ht ↦ (hQ.2.2 μ ⟨hμI.1, hμI.2.trans hμ⟩ α
    hα t ht).trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hα.le μ))⟩

end SpectralRegularizationFilter

section OperatorTheory

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

private theorem isSelfAdjoint_adjoint_comp (T : H₁ →L[ℝ] H₂) : IsSelfAdjoint (T.adjoint ∘L T) :=
  (ContinuousLinearMap.isPositive_adjoint_comp_self T).isSelfAdjoint

private theorem nonneg_adjoint_comp (T : H₁ →L[ℝ] H₂) : (0 : H₁ →L[ℝ] H₁) ≤ T.adjoint ∘L T :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (ContinuousLinearMap.isPositive_adjoint_comp_self T)

private theorem spectrum_adjoint_comp_nonneg (T : H₁ →L[ℝ] H₂) {t : ℝ}
    (ht : t ∈ spectrum ℝ (T.adjoint ∘L T)) : 0 ≤ t :=
  spectrum_nonneg_of_nonneg (nonneg_adjoint_comp T) ht

private theorem spectrum_adjoint_comp_le (T : H₁ →L[ℝ] H₂) {t : ℝ}
    (ht : t ∈ spectrum ℝ (T.adjoint ∘L T)) : t ≤ ‖T‖ ^ 2 := by
  by_cases hnt : Nontrivial H₁
  · obtain ⟨x, y, hxy⟩ := hnt
    have : Nontrivial (H₁ →L[ℝ] H₁) := ⟨⟨1, 0, fun h ↦
      hxy (by simpa using (DFunLike.congr_fun h x).trans (DFunLike.congr_fun h y).symm)⟩⟩
    exact (le_abs_self t).trans ((Real.norm_eq_abs t ▸ spectrum.norm_le_norm_of_mem ht).trans
      (by rw [ContinuousLinearMap.norm_adjoint_comp_self, sq]))
  · have : Subsingleton H₁ := not_nontrivial_iff_subsingleton.mp hnt
    exact False.elim (ht ⟨⟨_, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, rfl⟩)

private theorem spectrum_adjoint_comp_subset (T : H₁ →L[ℝ] H₂) {B : ℝ} (hB : ‖T‖ ^ 2 ≤ B) :
    spectrum ℝ (T.adjoint ∘L T) ⊆ Set.Icc 0 B := fun _t ht ↦
  ⟨spectrum_adjoint_comp_nonneg T ht, (spectrum_adjoint_comp_le T ht).trans hB⟩

private theorem cfc_mul_self_apply {A : H₁ →L[ℝ] H₁} (hA : IsSelfAdjoint A) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (spectrum ℝ A)) (w : H₁) :
    cfc φ A (A w) = cfc (fun t : ℝ ↦ t * φ t) A w := by
  have h : cfc φ A * A = cfc (fun t : ℝ ↦ t * φ t) A := by
    nth_rw 2 [← cfc_id' ℝ A hA]
    rw [← cfc_mul φ (fun t : ℝ ↦ t) A hφ continuousOn_id]
    exact cfc_congr fun t _ ↦ mul_comm _ _
  exact DFunLike.congr_fun h w

private theorem cfc_comp_rpow_apply {A : H₁ →L[ℝ] H₁} (hA : 0 ≤ A) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (spectrum ℝ A)) {μ : ℝ} (hμ : 0 ≤ μ) (w : H₁) :
    cfc φ A ((A ^ μ) w) = cfc (fun t : ℝ ↦ t ^ μ * φ t) A w := by
  have h : cfc φ A * A ^ μ = cfc (fun t : ℝ ↦ t ^ μ * φ t) A := by
    rw [CFC.rpow_eq_cfc_real hA,
      ← cfc_mul φ (fun t : ℝ ↦ t ^ μ) A hφ (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hμ)]
    exact cfc_congr fun t _ ↦ mul_comm _ _
  exact DFunLike.congr_fun h w

private theorem norm_cfc_rpow_apply_le {A : H₁ →L[ℝ] H₁} (hA : 0 ≤ A) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (spectrum ℝ A)) {μ C E : ℝ} (hμ : 0 ≤ μ) (hC : 0 ≤ C)
    (hbound : ∀ t ∈ spectrum ℝ A, t ^ μ * |φ t| ≤ C)
    {w x : H₁} (hw : ‖w‖ ≤ E) (hsrc : x = (A ^ μ) w) : ‖- cfc φ A x‖ ≤ C * E := by
  have hop : ‖cfc (fun t : ℝ ↦ t ^ μ * φ t) A‖ ≤ C := norm_cfc_le hC fun t ht ↦ by
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (spectrum_nonneg_of_nonneg hA ht) μ)]
    exact hbound t ht
  rw [norm_neg, hsrc, cfc_comp_rpow_apply hA hφ hμ w]
  exact (ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul hop hw (norm_nonneg w) hC)

private theorem opNorm_comp_selfAdjoint_le_sqrt (T : H₁ →L[ℝ] H₂) {S : H₁ →L[ℝ] H₁}
    (hS : IsSelfAdjoint S) {c : ℝ} (hc : 0 ≤ c) (hbound : ‖S * (T.adjoint ∘L T) * S‖ ≤ c) :
    ‖T ∘L S‖ ≤ Real.sqrt c := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg c) fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  calc ‖(T ∘L S) x‖ ^ 2 = ⟪T (S x), T (S x)⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = ⟪x, (S * (T.adjoint ∘L T) * S) x⟫_ℝ := by
        rw [← ContinuousLinearMap.adjoint_inner_right T,
          ← ContinuousLinearMap.adjoint_inner_right S, hS.adjoint_eq]; rfl
    _ ≤ ‖x‖ * ‖(S * (T.adjoint ∘L T) * S) x‖ := real_inner_le_norm _ _
    _ ≤ ‖x‖ * (c * ‖x‖) := mul_le_mul_of_nonneg_left
        (((S * (T.adjoint ∘L T) * S).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right hbound (norm_nonneg x))) (norm_nonneg x)
    _ = (Real.sqrt c * ‖x‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hc]; ring

private theorem opNorm_cfc_comp_adjoint_le (T : H₁ →L[ℝ] H₂) {f : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ (T.adjoint ∘L T))) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ t ∈ spectrum ℝ (T.adjoint ∘L T), Real.sqrt t * |f t| ≤ C) :
    ‖cfc f (T.adjoint ∘L T) ∘L T.adjoint‖ ≤ C := by
  set A := T.adjoint ∘L T; set S := cfc f A; have hsaS : IsSelfAdjoint S := cfc_predicate f A
  have hprod : S * A * S = cfc (fun t : ℝ ↦ t * (f t) ^ 2) A := by
    change cfc f A * A * cfc f A = _; nth_rw 2 [← cfc_id' ℝ A (isSelfAdjoint_adjoint_comp T)]
    rw [← cfc_mul f (fun t : ℝ ↦ t) A hf continuousOn_id,
      ← cfc_mul (fun t : ℝ ↦ f t * t) f A (hf.mul continuousOn_id) hf]
    exact cfc_congr fun t _ ↦ by ring
  have hcfc : ‖S * A * S‖ ≤ C ^ 2 := hprod ▸ norm_cfc_le (sq_nonneg C) fun t ht ↦ by
    have ht0 := spectrum_adjoint_comp_nonneg T ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0 (sq_nonneg _)),
      show t * (f t) ^ 2 = (Real.sqrt t * |f t|) ^ 2 by rw [mul_pow, Real.sq_sqrt ht0, sq_abs]]
    exact pow_le_pow_left₀ (by positivity) (hbound t ht) 2
  rw [← hsaS.adjoint_eq, ← ContinuousLinearMap.adjoint_comp, LinearIsometryEquiv.norm_map]
  exact (opNorm_comp_selfAdjoint_le_sqrt T hsaS (sq_nonneg C) hcfc).trans_eq (Real.sqrt_sq hC)

/-- Spectral filter regularization operator `R_α = g_α(T^* T) ∘ T^* : H₂ →L[ℝ] H₁`. -/
noncomputable def SpectralRegularizationFilter.filterOp (F : SpectralRegularizationFilter)
    (T : H₁ →L[ℝ] H₂) (α : ℝ) : H₂ →L[ℝ] H₁ :=
  cfc (F.g α) (T.adjoint ∘L T) ∘L T.adjoint

/-- Definitional equation for `SpectralRegularizationFilter.filterOp`. -/
theorem SpectralRegularizationFilter.filterOp_def (F : SpectralRegularizationFilter)
    (T : H₁ →L[ℝ] H₂) (α : ℝ) :
    F.filterOp T α = cfc (F.g α) (T.adjoint ∘L T) ∘L T.adjoint := by rfl

@[simp, grind =]
theorem SpectralRegularizationFilter.filterOp_apply (F : SpectralRegularizationFilter)
    (T : H₁ →L[ℝ] H₂) (α : ℝ) (y : H₂) :
    F.filterOp T α y = cfc (F.g α) (T.adjoint ∘L T) (T.adjoint y) := by rfl

/-- Operator norm noise-stability bound `‖F.filterOp T α‖ ≤ F.stabConst / √α`
whenever `‖T‖ ^ 2 ≤ F.specBound` and `0 < α`. -/
theorem SpectralRegularizationFilter.opNorm_filterOp_le (F : SpectralRegularizationFilter)
    (T : H₁ →L[ℝ] H₂) (hT : ‖T‖ ^ 2 ≤ F.specBound) {α : ℝ} (hα : 0 < α) :
    ‖F.filterOp T α‖ ≤ F.stabConst / Real.sqrt α :=
  opNorm_cfc_comp_adjoint_le T ((F.continuousOn_g α hα).mono (spectrum_adjoint_comp_subset T hT))
    (div_nonneg F.stabConst_pos.le (Real.sqrt_nonneg α))
    fun t ht ↦ F.stability_bound α hα t (spectrum_adjoint_comp_subset T hT ht)

/-- Exact-data bias identity `F.filterOp T α (T x) - x = - cfc (F.residual α) (T^* T) x`. -/
theorem SpectralRegularizationFilter.filterOp_exact_sub (F : SpectralRegularizationFilter)
    (T : H₁ →L[ℝ] H₂) (hT : ‖T‖ ^ 2 ≤ F.specBound) {α : ℝ} (hα : 0 < α) (x : H₁) :
    F.filterOp T α (T x) - x = - cfc (F.residual α) (T.adjoint ∘L T) x := by
  set A := T.adjoint ∘L T; have hsaA := isSelfAdjoint_adjoint_comp T
  have hcg := (F.continuousOn_g α hα).mono (spectrum_adjoint_comp_subset T hT)
  have hres : (1 : H₁ →L[ℝ] H₁) - F.filterOp T α ∘L T = cfc (F.residual α) A := by
    rw [show F.filterOp T α ∘L T = cfc (fun t : ℝ ↦ t * F.g α t) A from
        ContinuousLinearMap.ext fun z ↦ cfc_mul_self_apply hsaA hcg z,
      ← cfc_const_one ℝ A hsaA, ← cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun t : ℝ ↦ t * F.g α t) A
        continuousOn_const (continuousOn_id.mul hcg)]; rfl
  have hx := DFunLike.congr_fun hres x
  simp only [sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply] at hx; rw [← hx, neg_sub]

/-- Spectral bias-plus-noise decomposition of `F.filterOp T α yδ - x`. -/
theorem SpectralRegularizationFilter.filterOp_sub_eq (F : SpectralRegularizationFilter)
    (T : H₁ →L[ℝ] H₂) (hT : ‖T‖ ^ 2 ≤ F.specBound) {α : ℝ} (hα : 0 < α) (x : H₁) (yδ : H₂) :
    F.filterOp T α yδ - x =
      - cfc (F.residual α) (T.adjoint ∘L T) x + F.filterOp T α (yδ - T x) := by
  rw [← F.filterOp_exact_sub T hT hα x, map_sub]; abel

/-- Uniform exact-data bias bound `‖F.filterOp T α (T x) - x‖ ≤ F.biasConst * ‖x‖`. -/
theorem SpectralRegularizationFilter.norm_filterOp_exact_sub_le (F : SpectralRegularizationFilter)
    (T : H₁ →L[ℝ] H₂) (hT : ‖T‖ ^ 2 ≤ F.specBound) {α : ℝ} (hα : 0 < α) (x : H₁) :
    ‖F.filterOp T α (T x) - x‖ ≤ F.biasConst * ‖x‖ := by
  rw [F.filterOp_exact_sub T hT hα x, norm_neg]
  exact (ContinuousLinearMap.le_opNorm _ x).trans (mul_le_mul_of_nonneg_right (norm_cfc_le
    F.biasConst_pos.le fun t ht ↦ (Real.norm_eq_abs _).symm ▸
      F.abs_residual_le hα (spectrum_adjoint_comp_subset T hT ht)) (norm_nonneg x))

private theorem range_orthogonal_eq_ker_of_isSelfAdjoint {A : H₁ →L[ℝ] H₁}
    (hA : IsSelfAdjoint A) : A.rangeᗮ = A.ker := by
  ext u; simp only [Submodule.mem_orthogonal, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
    LinearMap.mem_ker]
  refine ⟨fun hu ↦ (inner_self_eq_zero (𝕜 := ℝ)).mp ?_, fun hu v hv ↦ ?_⟩
  · have h := hu (A (A u)) ⟨A u, rfl⟩
    rwa [← ContinuousLinearMap.adjoint_inner_right A, hA.adjoint_eq] at h
  · obtain ⟨x, rfl⟩ := hv
    rw [← ContinuousLinearMap.adjoint_inner_right A, hA.adjoint_eq, hu, inner_zero_right]

private theorem ker_orthogonal_eq_range_closure_of_isSelfAdjoint {A : H₁ →L[ℝ] H₁}
    (hA : IsSelfAdjoint A) : A.kerᗮ = A.range.topologicalClosure := by
  have hcl : A.range.topologicalClosureᗮ = A.rangeᗮ :=
    le_antisymm (Submodule.orthogonal_le fun x hx ↦ A.range.le_topologicalClosure hx)
      fun u hu v hv ↦ closure_minimal (fun z hz ↦ hu z hz)
        (isClosed_eq (continuous_id.inner continuous_const) continuous_const) hv
  have : CompleteSpace A.range.topologicalClosure := isClosed_closure.completeSpace_coe
  rw [← range_orthogonal_eq_ker_of_isSelfAdjoint hA, ← hcl, Submodule.orthogonal_orthogonal]

private theorem ker_eq_ker_adjoint_comp (T : H₁ →L[ℝ] H₂) : T.ker = (T.adjoint ∘L T).ker := by
  ext x; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  refine ⟨fun hx ↦ by rw [hx, map_zero], fun hx ↦ (inner_self_eq_zero (𝕜 := ℝ)).mp ?_⟩
  rw [← ContinuousLinearMap.adjoint_inner_right T, hx, inner_zero_right]

private theorem tendsto_cfc_apply_of_ker_orthogonal {A : H₁ →L[ℝ] H₁} (hA : IsSelfAdjoint A)
    {φ : ℝ → ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (hcont : ∀ α > 0, ContinuousOn (φ α) (spectrum ℝ A))
    (hbound : ∀ α > 0, ‖cfc (φ α) A‖ ≤ C)
    (htend : ∀ δ > 0, ∃ α₀ > 0, ∀ α ∈ Set.Ioo 0 α₀, ‖cfc (fun t : ℝ ↦ t * φ α t) A‖ ≤ δ)
    {x : H₁} (hx : x ∈ A.kerᗮ) : Tendsto (fun α ↦ cfc (φ α) A x) (𝓝[>] 0) (𝓝 0) := by
  have hx_cl : x ∈ closure (A.range : Set H₁) :=
    show x ∈ (A.range.topologicalClosure : Set H₁) from
      ker_orthogonal_eq_range_closure_of_isSelfAdjoint hA ▸ hx
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨_, ⟨w, rfl⟩, hz_dist⟩ := Metric.mem_closure_iff.mp hx_cl (ε / (2 * C)) (by positivity)
  obtain ⟨α₀, hα₀, hsmall⟩ := htend (ε / (2 * (‖w‖ + 1))) (by positivity)
  refine Filter.mem_of_superset (Ioo_mem_nhdsGT hα₀) fun α hα ↦ ?_
  change dist (cfc (φ α) A x) 0 < ε
  rw [dist_zero_right, show x = (x - A w) + A w by abel, map_add]
  have h1 : ‖cfc (φ α) A (x - A w)‖ < ε / 2 := (ContinuousLinearMap.le_opNorm _ _).trans_lt
    ((mul_le_mul_of_nonneg_right (hbound α hα.1) (norm_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_left (by rwa [← dist_eq_norm]) hC).trans_eq (by field_simp [hC.ne'])))
  have h2 : ‖cfc (φ α) A (A w)‖ < ε / 2 := by
    rw [cfc_mul_self_apply hA (hcont α hα.1) w]
    exact (ContinuousLinearMap.le_opNorm _ w).trans_lt ((mul_le_mul_of_nonneg_right (hsmall α hα)
      (norm_nonneg w)).trans_lt ((mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)).trans_eq
      (by field_simp [show (‖w‖ + 1 : ℝ) ≠ 0 by positivity])))
  exact (norm_add_le _ _).trans_lt (by linarith)

private theorem tendsto_add_neg_cfc_of_ker_orthogonal {A : H₁ →L[ℝ] H₁} (hA : IsSelfAdjoint A)
    {f : ℝ → H₁} {r : ℝ → ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (hcont : ∀ α > 0, ContinuousOn (r α) (spectrum ℝ A))
    (hbound : ∀ α > 0, ‖cfc (r α) A‖ ≤ C)
    (htend : ∀ δ > 0, ∃ α₀ > 0, ∀ α ∈ Set.Ioo 0 α₀, ‖cfc (fun t : ℝ ↦ t * r α t) A‖ ≤ δ)
    {x : H₁} (hx : x ∈ A.kerᗮ) (heq : ∀ α > 0, f α - x = - cfc (r α) A x) :
    Tendsto f (𝓝[>] 0) (𝓝 x) :=
  by simpa using ((tendsto_cfc_apply_of_ker_orthogonal hA hC hcont hbound htend hx).neg.congr'
    (Filter.mem_of_superset self_mem_nhdsWithin fun α hα ↦ (heq α hα).symm)).add_const x

/-- Exact-data convergence theorem on arbitrary real Hilbert spaces: for every `x† ∈ T.kerᗮ`
with `‖T‖ ^ 2 ≤ F.specBound`, `F.filterOp T α (T x†) → x†` as `α → 0⁺`. -/
theorem SpectralRegularizationFilter.spectralFilter_tendsto_exact
    (F : SpectralRegularizationFilter) (T : H₁ →L[ℝ] H₂)
    (hT : ‖T‖ ^ 2 ≤ F.specBound) {x_exact : H₁} (hx : x_exact ∈ T.kerᗮ) :
    Tendsto (fun α ↦ F.filterOp T α (T x_exact)) (𝓝[>] 0) (𝓝 x_exact) := by
  have hsub := spectrum_adjoint_comp_subset T hT
  have hCb := F.biasConst_pos; have hB := F.specBound_pos
  refine tendsto_add_neg_cfc_of_ker_orthogonal (isSelfAdjoint_adjoint_comp T) hCb
    (fun α hα ↦ (F.continuousOn_residual hα).mono hsub)
    (fun α hα ↦ norm_cfc_le hCb.le fun t ht ↦
      (Real.norm_eq_abs _).symm ▸ F.abs_residual_le hα (hsub ht))
    (fun δ hδ ↦ by
      obtain ⟨α₀, hα₀, hres⟩ := F.residual_tendsto_zero (δ / F.biasConst) (by positivity)
        (δ / F.specBound) (by positivity)
      refine ⟨α₀, hα₀, fun α hα ↦ norm_cfc_le hδ.le fun t ht ↦ ?_⟩
      have htI := hsub ht; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg htI.1]
      by_cases htle : t ≤ δ / F.biasConst
      · exact (mul_le_mul htle (F.abs_residual_le hα.1 htI) (abs_nonneg _)
          (by positivity)).trans_eq (by field_simp [hCb.ne'])
      · exact (mul_le_mul htI.2 (hres α hα t ⟨le_of_not_ge htle, htI.2⟩)
          (abs_nonneg _) hB.le).trans_eq (by field_simp [hB.ne']))
    (by rwa [← ker_eq_ker_adjoint_comp T]) fun α hα ↦ F.filterOp_exact_sub T hT hα x_exact

/-- Exact-data convergence to any bounded Moore–Penrose pseudoinverse `B` of `T` on `y ∈ T.range`
whenever `‖T‖ ^ 2 ≤ F.specBound`. -/
theorem SpectralRegularizationFilter.spectralFilter_tendsto_moorePenrose
    (F : SpectralRegularizationFilter) (T : H₁ →L[ℝ] H₂) (B : H₂ →L[ℝ] H₁)
    (hT : ‖T‖ ^ 2 ≤ F.specBound)
    (hMP : LinearMap.IsMoorePenroseInverse (T : H₁ →ₗ[ℝ] H₂) (B : H₂ →ₗ[ℝ] H₁))
    {y : H₂} (hy : y ∈ T.range) :
    Tendsto (fun α ↦ F.filterOp T α y) (𝓝[>] 0) (𝓝 (B y)) := by
  obtain ⟨x₀, rfl⟩ := hy; have hTB : T (B (T x₀)) = T x₀ := hMP.apply_apply_apply x₀
  have hx : B (T x₀) ∈ T.kerᗮ := (Submodule.mem_orthogonal T.ker _).mpr fun z hz ↦ by
    have hs := hMP.isSymmetric_comp' z (B (T x₀))
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, show T z = 0 from hz,
      map_zero, inner_zero_left, hTB] at hs; exact hs.symm
  simpa only [ContinuousLinearMap.coe_coe, hTB] using F.spectralFilter_tendsto_exact T hT hx

end OperatorTheory

/-! ### 2. General Optimal Hölder Convergence Rates under Qualification -/

section HolderRates

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

private theorem rpow_inv_div_mul_right {E δ p : ℝ} (hE : 0 < E) (hδ : 0 < δ) (hp : 0 < p + 1) :
    (E / δ) ^ (1 / (p + 1)) * δ = E ^ (1 / (p + 1)) * δ ^ (p / (p + 1)) := by
  have hδ1 : δ ^ (-(1 / (p + 1))) * δ = δ ^ (p / (p + 1)) := by
    rw [← Real.rpow_add_one hδ.ne']; congr 1; field_simp [hp.ne']; ring
  rw [Real.div_rpow hE.le hδ.le, div_eq_mul_inv, ← Real.rpow_neg hδ.le, mul_assoc, hδ1]

private theorem rpow_alpha_mul_E {δ E k μ p : ℝ} (hδ : 0 < δ) (hE : 0 < E) (hp : 0 < p + 1)
    (hk : k * μ = p) :
    ((δ / E) ^ (k / (p + 1))) ^ μ * E = E ^ (1 / (p + 1)) * δ ^ (p / (p + 1)) := by
  have hE1 : E ^ (-(p / (p + 1))) * E = E ^ (1 / (p + 1)) := by
    rw [← Real.rpow_add_one hE.ne']; congr 1; field_simp [hp.ne']; ring
  rw [← Real.rpow_mul (div_pos hδ hE).le, show (k / (p + 1)) * μ = p / (p + 1) by
    rw [div_mul_eq_mul_div, hk], Real.div_rpow hδ.le hE.le, div_eq_mul_inv,
    ← Real.rpow_neg hE.le, mul_assoc, hE1, mul_comm]

private theorem sqrt_rpow_inv_mul_delta {δ E μ : ℝ} (hδ : 0 < δ) (hE : 0 < E) (hμ : 0 < μ) :
    (Real.sqrt ((δ / E) ^ (2 / (2 * μ + 1))))⁻¹ * δ =
      E ^ (1 / (2 * μ + 1)) * δ ^ (2 * μ / (2 * μ + 1)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (div_pos hδ hE).le,
    show (2 / (2 * μ + 1)) * (1 / 2) = 1 / (2 * μ + 1) by ring,
    ← Real.inv_rpow (div_pos hδ hE).le, inv_div]
  exact rpow_inv_div_mul_right hE hδ (by linarith)

/-- General quasi-optimal Hölder convergence rate for any `SpectralRegularizationFilter` with
qualification `F.HasQualification μ₀ Cq`: whenever `c₁ (δ/E)^{2/(2μ+1)} ≤ α ≤ c₂ (δ/E)^{2/(2μ+1)}`,
`‖F.filterOp T α yδ - x†‖ ≤ (Cq c₂^μ + F.stabConst / √c₁) E^{1/(2μ+1)} δ^{2μ/(2μ+1)}`. -/
theorem spectralFilter_holderSource_rate_of_bounds (F : SpectralRegularizationFilter)
    (T : H₁ →L[ℝ] H₂) (hT : ‖T‖ ^ 2 ≤ F.specBound)
    {μ₀ Cq μ E δ c₁ c₂ α : ℝ} (hQ : F.HasQualification μ₀ Cq)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ μ₀) (hE : 0 < E) (hδ : 0 < δ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hα_lo : c₁ * (δ / E) ^ (2 / (2 * μ + 1)) ≤ α)
    (hα_hi : α ≤ c₂ * (δ / E) ^ (2 / (2 * μ + 1)))
    {w x_exact : H₁} (hw : ‖w‖ ≤ E) (hsrc : x_exact = ((T.adjoint ∘L T) ^ μ) w)
    {yδ : H₂} (hyδ : ‖yδ - T x_exact‖ ≤ δ) :
    ‖F.filterOp T α yδ - x_exact‖ ≤
      (Cq * c₂ ^ μ + F.stabConst / Real.sqrt c₁) *
        E ^ (1 / (2 * μ + 1)) * δ ^ (2 * μ / (2 * μ + 1)) := by
  have hα : 0 < α := lt_of_lt_of_le (by positivity) hα_lo
  have hCq := hQ.2.1; have hCs := F.stabConst_pos; have hp : (0 : ℝ) < 2 * μ + 1 := by linarith
  have hsub := spectrum_adjoint_comp_subset T hT
  have hbias : ‖- cfc (F.residual α) (T.adjoint ∘L T) x_exact‖ ≤
      (Cq * c₂ ^ μ) * E ^ (1 / (2 * μ + 1)) * δ ^ (2 * μ / (2 * μ + 1)) := by
    refine (norm_cfc_rpow_apply_le (nonneg_adjoint_comp T) ((F.continuousOn_residual hα).mono hsub)
      hμ0.le (show 0 ≤ Cq * α ^ μ by positivity) (fun t ht ↦ hQ.bound hμ0 hμ1 hα (hsub ht))
      hw hsrc).trans ?_
    have hα_rpow : α ^ μ ≤ c₂ ^ μ * ((δ / E) ^ (2 / (2 * μ + 1))) ^ μ :=
      (Real.rpow_le_rpow hα.le hα_hi hμ0.le).trans_eq
        (Real.mul_rpow hc₂.le (Real.rpow_nonneg (div_pos hδ hE).le _))
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_rpow hCq.le) hE.le).trans_eq
      (by rw [show Cq * (c₂ ^ μ * ((δ / E) ^ (2 / (2 * μ + 1))) ^ μ) * E =
        (Cq * c₂ ^ μ) * (((δ / E) ^ (2 / (2 * μ + 1))) ^ μ * E) by ring,
        rpow_alpha_mul_E hδ hE hp rfl]; ring)
  have hinv : (Real.sqrt α)⁻¹ ≤ (Real.sqrt c₁)⁻¹ * (Real.sqrt ((δ / E) ^ (2 / (2 * μ + 1))))⁻¹ :=
    (inv_anti₀ (by positivity) ((Real.sqrt_le_sqrt hα_lo).trans_eq'
      (Real.sqrt_mul hc₁.le _))).trans_eq (mul_inv _ _)
  have hnoise : ‖F.filterOp T α (yδ - T x_exact)‖ ≤
      (F.stabConst / Real.sqrt c₁) * E ^ (1 / (2 * μ + 1)) * δ ^ (2 * μ / (2 * μ + 1)) :=
    ((ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul (F.opNorm_filterOp_le T hT hα) hyδ
      (norm_nonneg _) (by positivity)).trans_eq
      (by rw [div_eq_mul_inv F.stabConst (Real.sqrt α)]))).trans <|
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv hCs.le) hδ.le).trans_eq <| by
        rw [mul_assoc F.stabConst, mul_assoc (Real.sqrt c₁)⁻¹,
          sqrt_rpow_inv_mul_delta hδ hE hμ0, div_eq_mul_inv F.stabConst (Real.sqrt c₁)]
        ring
  rw [F.filterOp_sub_eq T hT hα x_exact yδ]; exact (norm_add_le _ _).trans (by linarith)

/-- Optimal Hölder convergence rate for any spectral regularization filter `F` with qualification
`F.HasQualification μ₀ Cq` under Hölder source condition `x† = ((T^* T) ^ μ) w` (`0 < μ ≤ μ₀`,
`‖w‖ ≤ E`) and a priori parameter choice `α = (δ / E) ^ (2 / (2 * μ + 1))`. -/
theorem spectralFilter_holderSource_optimalRate (F : SpectralRegularizationFilter)
    (T : H₁ →L[ℝ] H₂) (hT : ‖T‖ ^ 2 ≤ F.specBound)
    {μ₀ Cq μ E δ α : ℝ} (hQ : F.HasQualification μ₀ Cq)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ μ₀) (hE : 0 < E) (hδ : 0 < δ)
    (hα : α = (δ / E) ^ (2 / (2 * μ + 1)))
    {w x_exact : H₁} (hw : ‖w‖ ≤ E) (hsrc : x_exact = ((T.adjoint ∘L T) ^ μ) w)
    {yδ : H₂} (hyδ : ‖yδ - T x_exact‖ ≤ δ) :
    ‖F.filterOp T α yδ - x_exact‖ ≤
      (Cq + F.stabConst) * E ^ (1 / (2 * μ + 1)) * δ ^ (2 * μ / (2 * μ + 1)) := by
  simpa only [Real.one_rpow, mul_one, Real.sqrt_one, div_one] using
    spectralFilter_holderSource_rate_of_bounds F T hT (α := α) hQ hμ0 hμ1 hE hδ
      one_pos one_pos (by rw [one_mul, hα]) (by rw [one_mul, hα]) hw hsrc hyδ

end HolderRates

/-! ### 3. Canonical Spectral Filters and Qualification Separation -/

section TikhonovFilter

private theorem tikhonov_res_eq {α t : ℝ} (hpos : 0 < t + α) :
    1 - t * (t + α)⁻¹ = α / (t + α) := by field_simp [hpos.ne']; ring

/-- Classical Tikhonov spectral regularization filter `g α t = (t + α)⁻¹` on `[0, B]`. -/
noncomputable def tikhonovFilter (B : ℝ) (hB : 0 < B) : SpectralRegularizationFilter where
  g := fun α t ↦ (t + α)⁻¹
  specBound := B; specBound_pos := hB
  stabConst := 1 / 2; stabConst_pos := by norm_num
  biasConst := 1; biasConst_pos := one_pos
  continuousOn_g := fun α hα ↦ ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ by linarith [ht.1]
  residual_bound := fun α hα t ht ↦ by
    have hp : 0 < t + α := by linarith [ht.1]
    rw [tikhonov_res_eq hp, abs_of_nonneg (div_nonneg hα.le hp.le)]
    exact (div_le_one hp).mpr (by linarith [ht.1])
  residual_tendsto_zero := fun δ₀ hδ₀ ε hε ↦ ⟨ε * δ₀, by positivity, fun α hα t ht ↦ by
    have hp : 0 < t + α := by linarith [ht.1, hα.1]
    rw [tikhonov_res_eq hp, abs_of_nonneg (div_nonneg hα.1.le hp.le)]
    exact (div_le_div_of_nonneg_left hα.1.le hδ₀ (by linarith [ht.1, hα.1])).trans
      ((div_le_iff₀ hδ₀).mpr hα.2.le)⟩
  stability_bound := fun α hα t ht ↦ by
    have hp : 0 < t + α := by linarith [ht.1]
    rw [abs_of_nonneg (inv_nonneg.mpr hp.le), ← div_eq_mul_inv, div_div,
      div_le_div_iff₀ hp (by positivity)]
    nlinarith [sq_nonneg (Real.sqrt t - Real.sqrt α), Real.sq_sqrt ht.1, Real.sq_sqrt hα.le]

@[simp, grind =]
theorem tikhonovFilter_g (B : ℝ) (hB : 0 < B) (α t : ℝ) :
    (tikhonovFilter B hB).g α t = (t + α)⁻¹ := by rfl

@[simp, grind =]
theorem tikhonovFilter_specBound (B : ℝ) (hB : 0 < B) : (tikhonovFilter B hB).specBound = B := by
  rfl

@[simp, grind =]
theorem tikhonovFilter_stabConst (B : ℝ) (hB : 0 < B) :
    (tikhonovFilter B hB).stabConst = 1 / 2 := by rfl

@[simp, grind =]
theorem tikhonovFilter_biasConst (B : ℝ) (hB : 0 < B) : (tikhonovFilter B hB).biasConst = 1 := by
  rfl

private theorem tikhonov_qualification_pointwise {μ α t : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hα : 0 < α) (ht : 0 ≤ t) : t ^ μ * (α / (t + α)) ≤ α ^ μ := by
  have hp : 0 < t + α := by linarith
  have h1 := Real.rpow_le_one (div_nonneg ht hp.le) ((div_le_one hp).mpr (by linarith)) hμ0.le
  have h2 := Real.rpow_le_one (div_nonneg hα.le hp.le) ((div_le_one hp).mpr (by linarith))
    (sub_nonneg.mpr hμ1)
  have hα_s : α ^ μ * α ^ (1 - μ) = α := by
    rw [← Real.rpow_add hα, add_sub_cancel, Real.rpow_one]
  have hd_s : (t + α) ^ μ * (t + α) ^ (1 - μ) = t + α := by
    rw [← Real.rpow_add hp, add_sub_cancel, Real.rpow_one]
  calc t ^ μ * (α / (t + α))
      = (t ^ μ * (α ^ μ * α ^ (1 - μ))) / ((t + α) ^ μ * (t + α) ^ (1 - μ)) := by
        rw [hα_s, hd_s, mul_div_assoc]
    _ = α ^ μ * ((t / (t + α)) ^ μ * (α / (t + α)) ^ (1 - μ)) := by
        rw [Real.div_rpow ht hp.le, Real.div_rpow hα.le hp.le]; ring
    _ ≤ α ^ μ := (mul_le_mul_of_nonneg_left
        (by simpa using mul_le_mul h1 h2 (by positivity) zero_le_one)
        (Real.rpow_nonneg hα.le μ)).trans_eq (mul_one _)

/-- Tikhonov regularization has qualification `μ₀ = 1` with constant `Cq = 1`. -/
theorem tikhonovFilter_hasQualification_one (B : ℝ) (hB : 0 < B) :
    (tikhonovFilter B hB).HasQualification 1 1 := by
  refine ⟨one_pos, one_pos, fun μ hμ α hα t ht ↦ ?_⟩
  have hp : 0 < t + α := by linarith [ht.1]
  simp only [tikhonovFilter_g, tikhonov_res_eq hp, abs_of_nonneg (div_nonneg hα.le hp.le), one_mul]
  exact tikhonov_qualification_pointwise hμ.1 hμ.2 hα ht.1

/-- Saturation of Tikhonov regularization at `μ₀ = 1`: for every `μ₀ > 1` and every `Cq : ℝ`,
`tikhonovFilter B hB` fails `HasQualification μ₀ Cq`. -/
theorem tikhonovFilter_not_hasQualification_of_gt_one (B : ℝ) (hB : 0 < B)
    {μ₀ : ℝ} (hμ₀ : 1 < μ₀) (Cq : ℝ) : ¬ (tikhonovFilter B hB).HasQualification μ₀ Cq := by
  intro hQ; have hCq := hQ.2.1; have hμs : 0 < μ₀ - 1 := sub_pos.mpr hμ₀
  set α := min B ((B ^ μ₀ / (4 * B * Cq)) ^ (1 / (μ₀ - 1)))
  have hα : 0 < α := lt_min hB (by positivity); have hp : 0 < B + α := by linarith
  have hbound := hQ.2.2 μ₀ ⟨by linarith, le_rfl⟩ α hα B ⟨hB.le, le_rfl⟩
  simp only [tikhonovFilter_g, tikhonov_res_eq hp, abs_of_nonneg (div_nonneg hα.le hp.le)] at hbound
  have hαp : α ^ (μ₀ - 1) ≤ B ^ μ₀ / (4 * B * Cq) :=
    (Real.rpow_le_rpow hα.le (min_le_right _ _) hμs.le).trans_eq
      (by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hμs.ne', Real.rpow_one])
  have hup : Cq * α ^ μ₀ ≤ α * (B ^ μ₀ / (4 * B)) :=
    (show Cq * α ^ μ₀ = α * (Cq * α ^ (μ₀ - 1)) by
      nth_rw 1 [show μ₀ = 1 + (μ₀ - 1) by ring]; rw [Real.rpow_add hα, Real.rpow_one]; ring) ▸
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hαp hCq.le) hα.le).trans_eq
        (by field_simp [hCq.ne', hB.ne'])
  have hlo : α * (B ^ μ₀ / (2 * B)) ≤ B ^ μ₀ * (α / (B + α)) :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.rpow_nonneg hB.le μ₀) hp
      (by linarith [min_le_left B ((B ^ μ₀ / (4 * B * Cq)) ^ (1 / (μ₀ - 1)))]))
      hα.le).trans_eq (by ring)
  linarith [mul_lt_mul_of_pos_left (div_lt_div_of_pos_left (Real.rpow_pos_of_pos hB μ₀)
    (by positivity) (by linarith : (2 : ℝ) * B < 4 * B)) hα]

end TikhonovFilter

section Lavrentiev

variable {H₁ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]

/-- Lavrentiev regularization operator `(T + α I)⁻¹` for a positive self-adjoint operator `T`
on a real Hilbert space, defined via continuous functional calculus. -/
noncomputable def lavrentievOp (T : H₁ →L[ℝ] H₁) (α : ℝ) : H₁ →L[ℝ] H₁ :=
  cfc (fun t : ℝ ↦ (t + α)⁻¹) T

/-- Definitional equation for `lavrentievOp`. -/
theorem lavrentievOp_def (T : H₁ →L[ℝ] H₁) (α : ℝ) :
    lavrentievOp T α = cfc (fun t : ℝ ↦ (t + α)⁻¹) T := by rfl

@[simp, grind =]
theorem lavrentievOp_apply (T : H₁ →L[ℝ] H₁) (α : ℝ) (y : H₁) :
    lavrentievOp T α y = cfc (fun t : ℝ ↦ (t + α)⁻¹) T y := by rfl

/-- Right inverse identity `(T + α • 1) * lavrentievOp T α = 1` for `0 ≤ T` and `α > 0`. -/
theorem mul_lavrentievOp_eq_one {T : H₁ →L[ℝ] H₁} (hT : 0 ≤ T) {α : ℝ} (hα : 0 < α) :
    (T + α • (1 : H₁ →L[ℝ] H₁)) * lavrentievOp T α = 1 := by
  have hsa := IsSelfAdjoint.of_nonneg hT
  have hc : ContinuousOn (fun t : ℝ ↦ (t + α)⁻¹) (spectrum ℝ T) :=
    ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ by linarith [spectrum_nonneg_of_nonneg hT ht]
  rw [show T + α • (1 : H₁ →L[ℝ] H₁) = cfc (fun t : ℝ ↦ t + α) T by
    rw [cfc_add T (fun t : ℝ ↦ t) (fun _ : ℝ ↦ α) continuousOn_id continuousOn_const,
      cfc_id' ℝ T hsa, cfc_const α T hsa, Algebra.algebraMap_eq_smul_one],
    lavrentievOp_def, ← cfc_mul (fun t : ℝ ↦ t + α) _ T (by fun_prop) hc]
  exact (cfc_congr fun t ht ↦ mul_inv_cancel₀ (by linarith [spectrum_nonneg_of_nonneg hT ht])).trans
    (cfc_const_one ℝ T hsa)

/-- Stability norm bound `‖lavrentievOp T α‖ ≤ α⁻¹` for `0 ≤ T` and `α > 0`. -/
theorem opNorm_lavrentievOp_le {T : H₁ →L[ℝ] H₁} (hT : 0 ≤ T) {α : ℝ} (hα : 0 < α) :
    ‖lavrentievOp T α‖ ≤ α⁻¹ := by
  rw [lavrentievOp_def]; refine norm_cfc_le (inv_nonneg.mpr hα.le) fun t ht ↦ ?_
  have := spectrum_nonneg_of_nonneg hT ht
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by linarith))]
  exact inv_anti₀ hα (by linarith)

/-- Exact-data bias identity `lavrentievOp T α (T x) - x = - cfc (fun t ↦ α / (t + α)) T x`. -/
theorem lavrentievOp_exact_sub {T : H₁ →L[ℝ] H₁} (hT : 0 ≤ T) {α : ℝ} (hα : 0 < α) (x : H₁) :
    lavrentievOp T α (T x) - x = - cfc (fun t : ℝ ↦ α / (t + α)) T x := by
  have hsa := IsSelfAdjoint.of_nonneg hT
  have hc : ContinuousOn (fun t : ℝ ↦ (t + α)⁻¹) (spectrum ℝ T) :=
    ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ by linarith [spectrum_nonneg_of_nonneg hT ht]
  have hcomp : lavrentievOp T α * T = cfc (fun t : ℝ ↦ t / (t + α)) T := by
    ext z; simp only [mul_apply_eq_comp, lavrentievOp_apply]; rw [cfc_mul_self_apply hsa hc z]
    exact DFunLike.congr_fun (cfc_congr fun t _ ↦ (div_eq_mul_inv t (t + α)).symm) z
  have hres : (1 : H₁ →L[ℝ] H₁) - lavrentievOp T α * T = cfc (fun t : ℝ ↦ α / (t + α)) T := by
    rw [hcomp, ← cfc_const_one ℝ T hsa, ← cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun t : ℝ ↦ t / (t + α))
      T continuousOn_const (continuousOn_id.div₀ (by fun_prop : ContinuousOn (fun t : ℝ ↦ t + α) _)
      fun t ht ↦ by linarith [spectrum_nonneg_of_nonneg hT ht])]
    exact cfc_congr fun t ht ↦ by
      have hne : t + α ≠ 0 := by linarith [spectrum_nonneg_of_nonneg hT ht]
      field_simp; ring
  have hx := DFunLike.congr_fun hres x
  simp only [sub_apply, one_apply_eq_self] at hx; rw [← hx, neg_sub]; rfl

/-- Exact-data convergence of Lavrentiev regularization `lavrentievOp T α (T x†) → x†` as `α → 0⁺`
for every `0 ≤ T` and every `x† ∈ T.kerᗮ`. -/
theorem lavrentievOp_tendsto_exact {T : H₁ →L[ℝ] H₁} (hT : 0 ≤ T)
    {x_exact : H₁} (hx : x_exact ∈ T.kerᗮ) :
    Tendsto (fun α ↦ lavrentievOp T α (T x_exact)) (𝓝[>] 0) (𝓝 x_exact) :=
  tendsto_add_neg_cfc_of_ker_orthogonal (IsSelfAdjoint.of_nonneg hT) one_pos
    (fun α hα ↦ continuousOn_const.div₀ (by fun_prop) fun t ht ↦
      by linarith [spectrum_nonneg_of_nonneg hT ht, hα])
    (fun α hα ↦ norm_cfc_le zero_le_one fun t ht ↦ by
      have := spectrum_nonneg_of_nonneg hT ht
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hα.le (by linarith))]
      exact (div_le_one (by linarith)).mpr (by linarith))
    (fun δ hδ ↦ ⟨δ, hδ, fun α hα ↦ norm_cfc_le hδ.le fun t ht ↦ by
      have ht0 := spectrum_nonneg_of_nonneg hT ht; have hp : 0 < t + α := by linarith [hα.1]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0 (div_nonneg hα.1.le hp.le)),
        show t * (α / (t + α)) = α * (t / (t + α)) by ring]
      exact (mul_le_mul_of_nonneg_left ((div_le_one hp).mpr (by linarith [hα.1]))
        hα.1.le).trans (by linarith [hα.2])⟩)
    hx fun α hα ↦ lavrentievOp_exact_sub hT hα x_exact

/-- Optimal Hölder convergence rate for Lavrentiev regularization of a positive self-adjoint
operator `0 ≤ T` under `x† = (T ^ μ) w` (`0 < μ ≤ 1`, `‖w‖ ≤ E`) and `α = (δ / E)^(1/(μ+1))`:
`‖lavrentievOp T α yδ - x†‖ ≤ 2 * E ^ (1 / (μ + 1)) * δ ^ (μ / (μ + 1))`. -/
theorem lavrentievOp_holderSource_optimalRate {T : H₁ →L[ℝ] H₁} (hT : 0 ≤ T)
    {μ E δ α : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hE : 0 < E) (hδ : 0 < δ)
    (hα : α = (δ / E) ^ (1 / (μ + 1)))
    {w x_exact : H₁} (hw : ‖w‖ ≤ E) (hsrc : x_exact = (T ^ μ) w)
    {yδ : H₁} (hyδ : ‖yδ - T x_exact‖ ≤ δ) :
    ‖lavrentievOp T α yδ - x_exact‖ ≤ 2 * E ^ (1 / (μ + 1)) * δ ^ (μ / (μ + 1)) := by
  have hα_pos : 0 < α := by rw [hα]; positivity
  have hden : 0 < μ + 1 := by linarith
  have hc1 : ContinuousOn (fun t : ℝ ↦ α / (t + α)) (spectrum ℝ T) :=
    continuousOn_const.div₀ (by fun_prop) fun t ht ↦ by
      linarith [spectrum_nonneg_of_nonneg hT ht, hα_pos]
  have hbias : ‖- cfc (fun t : ℝ ↦ α / (t + α)) T x_exact‖ ≤
      E ^ (1 / (μ + 1)) * δ ^ (μ / (μ + 1)) :=
    (norm_cfc_rpow_apply_le hT hc1 hμ0.le (Real.rpow_nonneg hα_pos.le μ) (fun t ht ↦ by
      rw [abs_of_nonneg (div_nonneg hα_pos.le (by linarith [spectrum_nonneg_of_nonneg hT ht]))]
      exact tikhonov_qualification_pointwise hμ0 hμ1 hα_pos (spectrum_nonneg_of_nonneg hT ht))
      hw hsrc).trans_eq (by rw [hα]; exact rpow_alpha_mul_E hδ hE hden (one_mul μ))
  have hnoise : ‖lavrentievOp T α (yδ - T x_exact)‖ ≤ E ^ (1 / (μ + 1)) * δ ^ (μ / (μ + 1)) :=
    (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul (opNorm_lavrentievOp_le hT hα_pos) hyδ
      (norm_nonneg _) (inv_nonneg.mpr hα_pos.le)).trans_eq (by
        rw [hα, ← Real.inv_rpow (div_pos hδ hE).le, inv_div]
        exact rpow_inv_div_mul_right hE hδ hden))
  rw [show lavrentievOp T α yδ - x_exact =
    - cfc (fun t : ℝ ↦ α / (t + α)) T x_exact + lavrentievOp T α (yδ - T x_exact) by
    rw [← lavrentievOp_exact_sub hT hα_pos x_exact, map_sub]; abel]
  exact (norm_add_le _ _).trans (by linarith)

end Lavrentiev

section LandweberFilter

/-- Discrete `k`-step Landweber polynomial spectral filter
`g_k(t) = ∑ j ∈ Finset.range k, ω * (1 - ω * t) ^ j`. -/
def landweberFilterFn (ω : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, ω * (1 - ω * t) ^ j

/-- Definitional equation for `landweberFilterFn`. -/
theorem landweberFilterFn_def (ω : ℝ) (k : ℕ) :
    landweberFilterFn ω k = fun t ↦ ∑ j ∈ Finset.range k, ω * (1 - ω * t) ^ j := by rfl

@[simp, grind =]
theorem landweberFilterFn_apply (ω : ℝ) (k : ℕ) (t : ℝ) :
    landweberFilterFn ω k t = ∑ j ∈ Finset.range k, ω * (1 - ω * t) ^ j := by rfl

@[grind =]
theorem landweberFilterFn_zero (ω t : ℝ) : landweberFilterFn ω 0 t = 0 := by simp

/-- Exact polynomial residual identity `1 - t * landweberFilterFn ω k t = (1 - ω * t) ^ k`. -/
theorem landweberFilterFn_residual (ω : ℝ) (k : ℕ) (t : ℝ) :
    1 - t * landweberFilterFn ω k t = (1 - ω * t) ^ k := by
  rw [landweberFilterFn_apply, ← Finset.mul_sum, ← mul_assoc, mul_comm t ω]
  linarith [mul_geom_sum (1 - ω * t) k]

/-- Continuity of `landweberFilterFn ω k` on any set `s`. -/
theorem continuousOn_landweberFilterFn (ω : ℝ) (k : ℕ) (s : Set ℝ) :
    ContinuousOn (landweberFilterFn ω k) s := by
  rw [landweberFilterFn_def]; induction k with
  | zero => simp [continuousOn_const]
  | succ k ih => simp only [Finset.sum_range_succ]; exact ih.add (by fun_prop)

/-- Pointwise stability bound `√t * |landweberFilterFn ω k t| ≤ √(ω * k)` for `0 ≤ ω * t ≤ 1`. -/
theorem landweberFilterFn_stability_bound {ω t : ℝ} (hω : 0 < ω) (ht0 : 0 ≤ t)
    (hωt : ω * t ≤ 1) (k : ℕ) :
    Real.sqrt t * |landweberFilterFn ω k t| ≤ Real.sqrt (ω * k) := by
  have h1m : 0 ≤ 1 - ω * t := sub_nonneg.mpr hωt
  let G : ℝ := ∑ j ∈ Finset.range k, (1 - ω * t) ^ j
  have hGk : G ≤ k := (Finset.sum_le_sum fun j _ ↦ pow_le_one₀ h1m
    (by linarith [mul_nonneg hω.le ht0])).trans_eq (by simp)
  have hωtG : (ω * t) * G ≤ 1 := by
    simp only [G]; linarith [mul_geom_sum (1 - ω * t) k, pow_nonneg h1m k]
  rw [show landweberFilterFn ω k t =
    ω * G by simp only [landweberFilterFn_apply, G, Finset.mul_sum],
    abs_of_nonneg (mul_nonneg hω.le (Finset.sum_nonneg fun j _ ↦ pow_nonneg h1m j))]
  refine (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
  rw [mul_pow, Real.sq_sqrt ht0, Real.sq_sqrt (by positivity),
    show t * (ω * G) ^ 2 = ω * ((ω * t) * G) * G by ring]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hωtG hω.le)
    (Finset.sum_nonneg fun j _ ↦ pow_nonneg h1m j)).trans
    (by rw [mul_one]; exact mul_le_mul_of_nonneg_left hGk hω.le)

private theorem one_sub_pow_mul_rpow_le {s μ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hμ : 0 < μ) {k : ℕ} (hk : 1 ≤ k) :
    (1 - s) ^ k * s ^ μ ≤ (μ / Real.exp 1) ^ μ * (k : ℝ) ^ (-μ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk; set u := (k : ℝ) * s
  have hu0 : 0 ≤ u := mul_nonneg hk_pos.le hs0
  have hexp1 : (1 - s) ^ k ≤ Real.exp (-u) := (pow_le_pow_left₀ (sub_nonneg.mpr hs1)
    (show 1 - s ≤ Real.exp (-s) by linarith [Real.add_one_le_exp (-s)]) k).trans_eq
    (by rw [← Real.exp_nat_mul]; congr 1; simp only [u]; ring)
  have hu : u ^ μ * Real.exp (-u) ≤ (μ / Real.exp 1) ^ μ := by
    have hr := (Real.rpow_le_rpow (div_nonneg hu0 hμ.le)
      (show u / μ ≤ Real.exp (u / μ - 1) by linarith [Real.add_one_le_exp (u / μ - 1)])
      hμ.le).trans_eq (by rw [← Real.exp_mul, show (u / μ - 1) * μ = u - μ by field_simp])
    rw [Real.div_rpow hu0 hμ.le, Real.exp_sub,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hμ μ) (Real.exp_pos μ)] at hr
    rw [Real.exp_neg, Real.div_rpow hμ.le (Real.exp_pos 1).le, ← Real.exp_mul, one_mul,
      ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos u) (Real.exp_pos μ)]
    exact hr.trans_eq (mul_comm _ _)
  calc (1 - s) ^ k * s ^ μ ≤ Real.exp (-u) * s ^ μ := by gcongr
    _ = (u ^ μ * Real.exp (-u)) * (k : ℝ) ^ (-μ) := by
        rw [Real.mul_rpow hk_pos.le hs0, Real.rpow_neg hk_pos.le]
        field_simp [(Real.rpow_pos_of_pos hk_pos μ).ne']
    _ ≤ (μ / Real.exp 1) ^ μ * (k : ℝ) ^ (-μ) := by gcongr

/-- Infinite qualification of the discrete Landweber polynomial filter: for EVERY `μ > 0` and
`k ≥ 1`, `t ^ μ * |1 - t * g_k(t)| ≤ (μ / (ω * e)) ^ μ * (k⁻¹) ^ μ`. -/
theorem landweberFilterFn_qualification {ω μ t : ℝ} (hω : 0 < ω) (hμ : 0 < μ)
    (ht0 : 0 ≤ t) (hωt : ω * t ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    t ^ μ * |1 - t * landweberFilterFn ω k t| ≤
      (μ / (ω * Real.exp 1)) ^ μ * ((k : ℝ)⁻¹) ^ μ := by
  rw [landweberFilterFn_residual, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hωt) k), mul_comm]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  calc (1 - ω * t) ^ k * t ^ μ = (1 - ω * t) ^ k * (ω * t) ^ μ * ω ^ (-μ) := by
        rw [Real.mul_rpow hω.le ht0, Real.rpow_neg hω.le]
        field_simp [(Real.rpow_pos_of_pos hω μ).ne']
    _ ≤ (μ / Real.exp 1) ^ μ * (k : ℝ) ^ (-μ) * ω ^ (-μ) :=
        mul_le_mul_of_nonneg_right (one_sub_pow_mul_rpow_le (mul_nonneg hω.le ht0) hωt hμ hk)
          (by positivity)
    _ = (μ / (ω * Real.exp 1)) ^ μ * ((k : ℝ)⁻¹) ^ μ := by
        rw [Real.rpow_neg hk_pos.le, Real.inv_rpow hk_pos.le, Real.rpow_neg hω.le,
          ← Real.inv_rpow hω.le, mul_right_comm, ← Real.mul_rpow (by positivity) (by positivity)]
        congr 2; ring

/-- Continuous-parameter Landweber filter packaged as a `SpectralRegularizationFilter`
with `g α t = landweberFilterFn ω ⌊α⁻¹⌋₊ t` on `[0, B]` (`0 < ω`, `ω * B ≤ 1`). -/
noncomputable def landweberFilter (ω B : ℝ) (hω : 0 < ω) (hB : 0 < B) (hωB : ω * B ≤ 1) :
    SpectralRegularizationFilter where
  g := fun α t ↦ landweberFilterFn ω ⌊α⁻¹⌋₊ t
  specBound := B; specBound_pos := hB
  stabConst := Real.sqrt ω; stabConst_pos := Real.sqrt_pos.mpr hω
  biasConst := 1; biasConst_pos := one_pos
  continuousOn_g := fun α _ ↦ continuousOn_landweberFilterFn ω ⌊α⁻¹⌋₊ _
  residual_bound := fun α _ t ht ↦ by
    have hωt : ω * t ≤ 1 := (mul_le_mul_of_nonneg_left ht.2 hω.le).trans hωB
    rw [landweberFilterFn_residual, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hωt) _)]
    exact pow_le_one₀ (sub_nonneg.mpr hωt) (by linarith [mul_nonneg hω.le ht.1])
  residual_tendsto_zero := fun δ₀ hδ₀ ε hε ↦ by
    have hq0 : 0 ≤ 1 - ω * min δ₀ B := by
      linarith [(mul_le_mul_of_nonneg_left (min_le_right δ₀ B) hω.le).trans hωB]
    have hq1 : 1 - ω * min δ₀ B < 1 := by linarith [mul_pos hω (lt_min hδ₀ hB)]
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hq1
    refine ⟨((N + 1 : ℕ) : ℝ)⁻¹, by positivity, fun α hα t ht ↦ ?_⟩
    have hωt : ω * t ≤ 1 := (mul_le_mul_of_nonneg_left ht.2 hω.le).trans hωB
    have hN_le : N ≤ ⌊α⁻¹⌋₊ := Nat.le_floor <| by
      have := (lt_inv_comm₀ hα.1 (by positivity)).mp hα.2
      have : (N : ℝ) ≤ (N + 1 : ℕ) := by exact_mod_cast Nat.le_succ N
      linarith
    rw [landweberFilterFn_residual, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hωt) _)]
    exact ((pow_le_pow_left₀ (sub_nonneg.mpr hωt) (by nlinarith [min_le_left δ₀ B, ht.1]) _).trans
      (pow_le_pow_of_le_one hq0 hq1.le hN_le)).trans hN.le
  stability_bound := fun α hα t ht ↦ (landweberFilterFn_stability_bound hω ht.1
    ((mul_le_mul_of_nonneg_left ht.2 hω.le).trans hωB) ⌊α⁻¹⌋₊).trans
    ((Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Nat.floor_le (inv_nonneg.mpr hα.le))
      hω.le)).trans_eq (by rw [← div_eq_mul_inv, Real.sqrt_div hω.le]))

@[simp, grind =]
theorem landweberFilter_g (ω B : ℝ) (hω : 0 < ω) (hB : 0 < B) (hωB : ω * B ≤ 1) (α t : ℝ) :
    (landweberFilter ω B hω hB hωB).g α t = landweberFilterFn ω ⌊α⁻¹⌋₊ t := by rfl

/-- Infinite qualification of `landweberFilter`: for EVERY `μ₀ > 0`, there exists `Cq > 0`
such that `(landweberFilter ω B hω hB hωB).HasQualification μ₀ Cq`. -/
theorem landweberFilter_hasQualification (ω B : ℝ) (hω : 0 < ω) (hB : 0 < B) (hωB : ω * B ≤ 1)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) :
    (landweberFilter ω B hω hB hωB).HasQualification μ₀
      (max 1 (max (B ^ μ₀) ((2 * μ₀ / (ω * Real.exp 1)) ^ μ₀))) := by
  set Cq := max 1 (max (B ^ μ₀) ((2 * μ₀ / (ω * Real.exp 1)) ^ μ₀))
  have hCq1 : 1 ≤ Cq := le_max_left _ _
  refine ⟨hμ₀, lt_of_lt_of_le one_pos hCq1, fun μ hμ α hα t ht ↦ ?_⟩
  have hμpos : 0 < μ := hμ.1; simp only [landweberFilter_g]
  by_cases hα1 : 1 < α
  · rw [Nat.floor_eq_zero.mpr (inv_lt_one_of_one_lt₀ hα1), landweberFilterFn_zero,
      mul_zero, sub_zero, abs_one, mul_one]
    have htB : t ^ μ ≤ max 1 (B ^ μ₀) := by
      by_cases hB1 : B ≤ 1
      · exact (Real.rpow_le_one ht.1 (ht.2.trans hB1) hμpos.le).trans (le_max_left _ _)
      · exact ((Real.rpow_le_rpow ht.1 ht.2 hμpos.le).trans
          (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hB1) hμ.2)).trans (le_max_right _ _)
    exact (htB.trans (max_le hCq1 ((le_max_left _ _).trans (le_max_right _ _)))).trans
      (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hα1.le hμpos.le))
  · have hk_pos : 1 ≤ ⌊α⁻¹⌋₊ :=
      Nat.le_floor (by exact_mod_cast (one_le_inv₀ hα).mpr (le_of_not_gt hα1))
    have hk1 : (1 : ℝ) ≤ ⌊α⁻¹⌋₊ := by exact_mod_cast hk_pos
    have h2 : (2 * α)⁻¹ ≤ (⌊α⁻¹⌋₊ : ℝ) := by rw [mul_inv]; linarith [Nat.lt_floor_add_one α⁻¹]
    have hk_inv : ((⌊α⁻¹⌋₊ : ℝ)⁻¹) ≤ 2 * α := (inv_anti₀ (by positivity) h2).trans_eq (inv_inv _)
    have hconst : (2 * μ / (ω * Real.exp 1)) ^ μ ≤ Cq := by
      have hbase : 2 * μ / (ω * Real.exp 1) ≤ 2 * μ₀ / (ω * Real.exp 1) := by gcongr; exact hμ.2
      by_cases h1 : 2 * μ₀ / (ω * Real.exp 1) ≤ 1
      · exact (Real.rpow_le_one (by positivity) (hbase.trans h1) hμpos.le).trans hCq1
      · exact ((Real.rpow_le_rpow (by positivity) hbase hμpos.le).trans
          (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h1) hμ.2)).trans
          ((le_max_right _ _).trans (le_max_right _ _))
    exact ((landweberFilterFn_qualification hω hμpos ht.1
      ((mul_le_mul_of_nonneg_left ht.2 hω.le).trans hωB) hk_pos).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hk_inv hμpos.le)
        (by positivity))).trans <| by
      rw [Real.mul_rpow zero_le_two hα.le, ← mul_assoc, ← Real.mul_rpow (by positivity) zero_le_two,
        show (μ / (ω * Real.exp 1)) * 2 = 2 * μ / (ω * Real.exp 1) by ring]
      exact mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hα.le μ)

end LandweberFilter

section TSVD

/-- Uniform residual bound `|1 - t * truncatedSvdFilter α t| ≤ 1` for `α > 0`. -/
theorem truncatedSvdFilter_residual_bound {α t : ℝ} (hα : 0 < α) :
    |1 - t * truncatedSvdFilter α t| ≤ 1 := by
  by_cases h : α ≤ t
  · simp [truncatedSvdFilter_of_le h, (lt_of_lt_of_le hα h).ne']
  · simp [truncatedSvdFilter_of_lt (lt_of_not_ge h)]

/-- Stability bound `√t * |truncatedSvdFilter α t| ≤ 1 / √α` for `α > 0` and `t ≥ 0`. -/
theorem truncatedSvdFilter_stability_bound {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    Real.sqrt t * |truncatedSvdFilter α t| ≤ 1 / Real.sqrt α := by
  by_cases h : α ≤ t
  · have htpos : 0 < t := lt_of_lt_of_le hα h
    rw [truncatedSvdFilter_of_le h, abs_of_nonneg (inv_nonneg.mpr ht),
      show Real.sqrt t * t⁻¹ = (Real.sqrt t)⁻¹ by
        have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr htpos).ne'
        field_simp [hs, htpos.ne']; exact Real.sq_sqrt ht, one_div]
    exact inv_anti₀ (Real.sqrt_pos.mpr hα) (Real.sqrt_le_sqrt h)
  · rw [truncatedSvdFilter_of_lt (lt_of_not_ge h), abs_zero, mul_zero]; positivity

/-- Infinite qualification of TSVD with constant `1`:
for EVERY `μ > 0`, `α > 0`, and `t ≥ 0`, `t ^ μ * |1 - t * truncatedSvdFilter α t| ≤ α ^ μ`. -/
theorem truncatedSvdFilter_qualification {μ α t : ℝ} (hμ : 0 < μ) (hα : 0 < α) (ht : 0 ≤ t) :
    t ^ μ * |1 - t * truncatedSvdFilter α t| ≤ α ^ μ := by
  by_cases h : α ≤ t
  · simp [truncatedSvdFilter_of_le h, (lt_of_lt_of_le hα h).ne', Real.rpow_nonneg hα.le μ]
  · rw [truncatedSvdFilter_of_lt (lt_of_not_ge h), mul_zero, sub_zero, abs_one, mul_one]
    exact Real.rpow_le_rpow ht (le_of_lt (lt_of_not_ge h)) hμ.le

/-- Diagonal singular-value operator on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def diagOp {n : ℕ} (σ : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun i : Fin n ↦ σ i • ContinuousLinearMap.proj (R := ℝ) i) ∘L
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap

/-- Definitional equation for `diagOp`. -/
theorem diagOp_def {n : ℕ} (σ : Fin n → ℝ) :
    diagOp σ = (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap ∘L
      (ContinuousLinearMap.pi fun i : Fin n ↦ σ i • ContinuousLinearMap.proj (R := ℝ) i) ∘L
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap := by rfl

@[simp, grind =]
theorem diagOp_apply {n : ℕ} (σ : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (diagOp σ x).ofLp i = σ i * x.ofLp i := by rfl

/-- TSVD regularization operator `tsvdDiagOp σ α` associated with `diagOp σ`. -/
noncomputable def tsvdDiagOp {n : ℕ} (σ : Fin n → ℝ) (α : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  diagOp fun i ↦ truncatedSvdFilter α (σ i ^ 2) * σ i

/-- Definitional equation for `tsvdDiagOp`. -/
theorem tsvdDiagOp_def {n : ℕ} (σ : Fin n → ℝ) (α : ℝ) :
    tsvdDiagOp σ α = diagOp fun i ↦ truncatedSvdFilter α (σ i ^ 2) * σ i := by rfl

@[simp, grind =]
theorem tsvdDiagOp_apply {n : ℕ} (σ : Fin n → ℝ) (α : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (tsvdDiagOp σ α y).ofLp i = truncatedSvdFilter α (σ i ^ 2) * σ i * y.ofLp i := by rfl

private theorem opNorm_diagOp_le {n : ℕ} (d : Fin n → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ i, |d i| ≤ C) : ‖diagOp d‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  simp only [PiLp.norm_sq_eq_of_L2, diagOp_apply, Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    ((sq_abs (d i)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) (hd i) 2) (sq_nonneg _)

/-- Stability norm bound `‖tsvdDiagOp σ α‖ ≤ 1 / √α` for `α > 0`. -/
theorem opNorm_tsvdDiagOp_le {n : ℕ} (σ : Fin n → ℝ) {α : ℝ} (hα : 0 < α) :
    ‖tsvdDiagOp σ α‖ ≤ 1 / Real.sqrt α := by
  rw [tsvdDiagOp_def]; refine opNorm_diagOp_le _ (by positivity) fun i ↦ ?_
  rw [abs_mul, mul_comm, ← Real.sqrt_sq_eq_abs (σ i)]
  exact truncatedSvdFilter_stability_bound hα (sq_nonneg (σ i))

/-- Optimal Hölder convergence rate for TSVD on diagonal singular-system operators for EVERY
`μ > 0` (infinite qualification, no saturation):
`‖tsvdDiagOp σ α yδ - x†‖ ≤ 2 * E ^ (1 / (2 * μ + 1)) * δ ^ (2 * μ / (2 * μ + 1))`. -/
theorem tsvdDiagOp_holderSource_optimalRate {n : ℕ} (σ : Fin n → ℝ)
    {μ E δ α : ℝ} (hμ : 0 < μ) (hE : 0 < E) (hδ : 0 < δ)
    (hα : α = (δ / E) ^ (2 / (2 * μ + 1)))
    {w x_exact : EuclideanSpace ℝ (Fin n)} (hw : ‖w‖ ≤ E)
    (hsrc : x_exact = diagOp (fun i ↦ (σ i ^ 2) ^ μ) w)
    {yδ : EuclideanSpace ℝ (Fin n)} (hyδ : ‖yδ - diagOp σ x_exact‖ ≤ δ) :
    ‖tsvdDiagOp σ α yδ - x_exact‖ ≤ 2 * E ^ (1 / (2 * μ + 1)) * δ ^ (2 * μ / (2 * μ + 1)) := by
  have hα_pos : 0 < α := by rw [hα]; positivity
  have hp : (0 : ℝ) < 2 * μ + 1 := by linarith
  have hbias_eq : tsvdDiagOp σ α (diagOp σ x_exact) - x_exact =
      - diagOp (fun i ↦ (σ i ^ 2) ^ μ * (1 - σ i ^ 2 * truncatedSvdFilter α (σ i ^ 2))) w := by
    ext i; simp only [PiLp.sub_apply, PiLp.neg_apply, tsvdDiagOp_apply, diagOp_apply, hsrc]; ring
  have hbias : ‖tsvdDiagOp σ α (diagOp σ x_exact) - x_exact‖ ≤
      E ^ (1 / (2 * μ + 1)) * δ ^ (2 * μ / (2 * μ + 1)) :=
    (hbias_eq ▸ norm_neg _).trans_le ((ContinuousLinearMap.le_opNorm _ w).trans ((mul_le_mul
      (opNorm_diagOp_le _ (Real.rpow_nonneg hα_pos.le μ) fun i ↦ by
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) μ)]
        exact truncatedSvdFilter_qualification hμ hα_pos (sq_nonneg (σ i)))
      hw (norm_nonneg w) (Real.rpow_nonneg hα_pos.le μ)).trans_eq
      (by rw [hα]; exact rpow_alpha_mul_E hδ hE hp rfl)))
  have hnoise : ‖tsvdDiagOp σ α (yδ - diagOp σ x_exact)‖ ≤
      E ^ (1 / (2 * μ + 1)) * δ ^ (2 * μ / (2 * μ + 1)) :=
    (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul (opNorm_tsvdDiagOp_le σ hα_pos) hyδ
      (norm_nonneg _) (by positivity)).trans_eq
      (by rw [hα, one_div]; exact sqrt_rpow_inv_mul_delta hδ hE hμ))
  rw [show tsvdDiagOp σ α yδ - x_exact = (tsvdDiagOp σ α (diagOp σ x_exact) - x_exact) +
    tsvdDiagOp σ α (yδ - diagOp σ x_exact) by rw [map_sub]; abel]
  exact (norm_add_le _ _).trans (by linarith)

end TSVD

/-! ### 4. Landweber Iteration Monotonicity and Optimal Convergence Rate -/

section LandweberMonotonicity

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- One-step quadratic error-difference bound for `landweberIter`:
`‖x_{k+1}^δ - x†‖ ^ 2 - ‖x_k^δ - x†‖ ^ 2 ≤ ω * ‖r_k‖ * (2 * δ - ‖r_k‖)` where
`r_k = yδ - T x_k^δ`, whenever `0 < ω`, `ω * ‖T‖ ^ 2 ≤ 1`, and `‖yδ - T x†‖ ≤ δ`. -/
theorem landweberIter_norm_sub_sq_le (T : H₁ →L[ℝ] H₂) {ω δ : ℝ}
    (hω : 0 < ω) (hωT : ω * ‖T‖ ^ 2 ≤ 1)
    {x_exact : H₁} {yδ : H₂} (hyδ : ‖yδ - T x_exact‖ ≤ δ) (k : ℕ) :
    ‖landweberIter T ω yδ (k + 1) - x_exact‖ ^ 2 - ‖landweberIter T ω yδ k - x_exact‖ ^ 2 ≤
      ω * ‖yδ - T (landweberIter T ω yδ k)‖ * (2 * δ - ‖yδ - T (landweberIter T ω yδ k)‖) := by
  set e := landweberIter T ω yδ k - x_exact
  set r := yδ - T (landweberIter T ω yδ k); set η := yδ - T x_exact
  have hstep : landweberIter T ω yδ (k + 1) - x_exact = e + ω • T.adjoint r := by
    simp only [landweberIter_succ, e, r]; abel
  have hinner : ⟪e, T.adjoint r⟫_ℝ = ⟪η, r⟫_ℝ - ‖r‖ ^ 2 := by
    rw [ContinuousLinearMap.adjoint_inner_right, show T e = η - r by
      simp only [e, r, η, map_sub]; abel, inner_sub_left, real_inner_self_eq_norm_sq]
  have h2 : ‖T.adjoint r‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖r‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (by
      simpa only [LinearIsometryEquiv.norm_map] using T.adjoint.le_opNorm r) 2).trans_eq
      (mul_pow _ _ 2)
  have h3 : ω * (ω * ‖T‖ ^ 2) * ‖r‖ ^ 2 ≤ ω * 1 * ‖r‖ ^ 2 := by gcongr
  have hexpand : ‖e + ω • T.adjoint r‖ ^ 2 - ‖e‖ ^ 2 =
      2 * ω * ⟪e, T.adjoint r⟫_ℝ + ω ^ 2 * ‖T.adjoint r‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hω,
      mul_pow]; ring
  have hcs := (real_inner_le_norm η r).trans (mul_le_mul_of_nonneg_right hyδ (norm_nonneg r))
  rw [hstep, hexpand, hinner]; nlinarith [sq_nonneg ω]

/-- Strict one-step Landweber error decrease whenever `2 * δ < ‖yδ - T x_k^δ‖`. -/
theorem landweberIter_norm_sub_strictMono_of_discrepancy (T : H₁ →L[ℝ] H₂) {ω δ : ℝ}
    (hω : 0 < ω) (hωT : ω * ‖T‖ ^ 2 ≤ 1) (hδ : 0 ≤ δ)
    {x_exact : H₁} {yδ : H₂} (hyδ : ‖yδ - T x_exact‖ ≤ δ) {k : ℕ}
    (hdisc : 2 * δ < ‖yδ - T (landweberIter T ω yδ k)‖) :
    ‖landweberIter T ω yδ (k + 1) - x_exact‖ < ‖landweberIter T ω yδ k - x_exact‖ := by
  have hneg := mul_neg_of_pos_of_neg (mul_pos hω (by linarith)) (sub_neg.mpr hdisc)
  nlinarith [landweberIter_norm_sub_sq_le T hω hωT hyδ k,
    norm_nonneg (landweberIter T ω yδ (k + 1) - x_exact),
    norm_nonneg (landweberIter T ω yδ k - x_exact)]

/-- Non-strict one-step Landweber error decrease whenever `2 * δ ≤ ‖yδ - T x_k^δ‖`. -/
theorem landweberIter_norm_sub_le_of_discrepancy (T : H₁ →L[ℝ] H₂) {ω δ : ℝ}
    (hω : 0 < ω) (hωT : ω * ‖T‖ ^ 2 ≤ 1)
    {x_exact : H₁} {yδ : H₂} (hyδ : ‖yδ - T x_exact‖ ≤ δ) {k : ℕ}
    (hdisc : 2 * δ ≤ ‖yδ - T (landweberIter T ω yδ k)‖) :
    ‖landweberIter T ω yδ (k + 1) - x_exact‖ ≤ ‖landweberIter T ω yδ k - x_exact‖ := by
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg hω.le (norm_nonneg (yδ - T (landweberIter T ω yδ k)))) (sub_nonpos.mpr hdisc)
  nlinarith [landweberIter_norm_sub_sq_le T hω hωT hyδ k,
    norm_nonneg (landweberIter T ω yδ (k + 1) - x_exact),
    norm_nonneg (landweberIter T ω yδ k - x_exact)]

/-- Multi-step antitone error decrease up to any discrepancy stopping index `kStar`:
if `∀ j < kStar, 2 * δ ≤ ‖yδ - T (landweberIter T ω yδ j)‖`, then `j ↦ ‖x_j^δ - x†‖` is
non-increasing on `{0, ..., kStar}`. -/
theorem landweberIter_antitone_of_discrepancy (T : H₁ →L[ℝ] H₂) {ω δ : ℝ}
    (hω : 0 < ω) (hωT : ω * ‖T‖ ^ 2 ≤ 1)
    {x_exact : H₁} {yδ : H₂} (hyδ : ‖yδ - T x_exact‖ ≤ δ) {kStar : ℕ}
    (hdisc : ∀ j < kStar, 2 * δ ≤ ‖yδ - T (landweberIter T ω yδ j)‖)
    {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂) (h2 : j₂ ≤ kStar) :
    ‖landweberIter T ω yδ j₂ - x_exact‖ ≤ ‖landweberIter T ω yδ j₁ - x_exact‖ := by
  induction j₂ with
  | zero => rw [Nat.eq_zero_of_le_zero h12]
  | succ m ih =>
      rcases eq_or_lt_of_le h12 with rfl | hlt
      · exact le_rfl
      · exact (landweberIter_norm_sub_le_of_discrepancy T hω hωT hyδ
          (hdisc m (Nat.lt_of_succ_le h2))).trans
          (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le h2))

/-- Combined Landweber monotonicity up to the discrepancy stopping index and order-optimal
convergence rate for arbitrary `μ > 0` (infinite qualification, surpassing Tikhonov's `μ₀ = 1`
saturation ceiling; reuses `landweber_iteration_sourceCondition_rate`). -/
theorem landweberIteration_monotone_convergenceRate (T : H₁ →L[ℝ] H₂)
    {ω μ E δ : ℝ} (hω : 0 < ω) (hωT : ω * ‖T‖ ^ 2 ≤ 1)
    (hμ : 0 < μ) (hE : 0 < E) (hδ : 0 < δ)
    {w x_exact : H₁} (hw : ‖w‖ ≤ E) (hsrc : x_exact = ((T.adjoint ∘L T) ^ μ) w)
    {yδ : H₂} (hyδ : ‖yδ - T x_exact‖ ≤ δ)
    {kStar k : ℕ}
    (hdisc : ∀ j < kStar, 2 * δ ≤ ‖yδ - T (landweberIter T ω yδ j)‖)
    (hk : k = Nat.floor (ω⁻¹ * (E / δ) ^ (2 / (2 * μ + 1)))) :
    (∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → j₂ ≤ kStar →
      ‖landweberIter T ω yδ j₂ - x_exact‖ ≤ ‖landweberIter T ω yδ j₁ - x_exact‖) ∧
    (‖landweberIter T ω yδ k - x_exact‖ ≤
      ((2 * μ / Real.exp 1) ^ μ + 1) *
        E ^ (1 / (2 * μ + 1)) * δ ^ (2 * μ / (2 * μ + 1))) :=
  ⟨fun _ _ h12 h2 ↦ landweberIter_antitone_of_discrepancy T hω hωT hyδ hdisc h12 h2,
   landweber_iteration_sourceCondition_rate T hω hωT hμ hE hδ hw
     (by simpa only [normalOpPow_def, normalOp_def] using hsrc) hyδ hk⟩

end LandweberMonotonicity

/-! ### 5. Concrete Positive and Negative Non-Vacuity Witnesses -/

section Witnesses

private noncomputable def stdBasisZero2D : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private lemma stdBasisZero2D_apply_zero : stdBasisZero2D.ofLp 0 = 1 := by
  simp [stdBasisZero2D]

private lemma stdBasisZero2D_apply_one : stdBasisZero2D.ofLp 1 = 0 := by
  simp [stdBasisZero2D]

private theorem finTwo_ext {x y : EuclideanSpace ℝ (Fin 2)}
    (h0 : x.ofLp 0 = y.ofLp 0) (h1 : x.ofLp 1 = y.ofLp 1) : x = y := by
  ext i; fin_cases i <;> assumption

private theorem norm_stdBasisZero2D : ‖stdBasisZero2D‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _)]
  simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
    stdBasisZero2D_apply_zero, stdBasisZero2D_apply_one]; norm_num

private noncomputable def diagTwo (a b : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := diagOp ![a, b]

private theorem diagTwo_zero (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (diagTwo a b x).ofLp 0 = a * x.ofLp 0 := by rfl

private theorem diagTwo_one (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (diagTwo a b x).ofLp 1 = b * x.ofLp 1 := by rfl

private theorem diagTwo_mul (x₁ y₁ x₂ y₂ : ℝ) :
    diagTwo x₁ y₁ * diagTwo x₂ y₂ = diagTwo (x₁ * x₂) (y₁ * y₂) :=
  ContinuousLinearMap.ext fun z ↦ finTwo_ext
    (by change (diagTwo x₁ y₁ (diagTwo x₂ y₂ z)).ofLp 0 = _; simp [diagTwo_zero, mul_assoc])
    (by change (diagTwo x₁ y₁ (diagTwo x₂ y₂ z)).ofLp 1 = _; simp [diagTwo_one, mul_assoc])

private theorem adjoint_diagTwo (a b : ℝ) : (diagTwo a b).adjoint = diagTwo a b := by
  refine ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  change y.ofLp 0 * (diagTwo a b x).ofLp 0 + y.ofLp 1 * (diagTwo a b x).ofLp 1 =
    (diagTwo a b y).ofLp 0 * x.ofLp 0 + (diagTwo a b y).ofLp 1 * x.ofLp 1
  rw [diagTwo_zero, diagTwo_one, diagTwo_zero, diagTwo_one]; ring

private theorem diagTwo_one_half_apply_e0 : diagTwo 1 (1 / 2) stdBasisZero2D = stdBasisZero2D :=
  finTwo_ext (by simp [diagTwo_zero, stdBasisZero2D_apply_zero])
    (by simp [diagTwo_one, stdBasisZero2D_apply_one])

private theorem opNorm_diagTwo_one_half : ‖diagTwo 1 (1 / 2)‖ = 1 :=
  le_antisymm (opNorm_diagOp_le _ zero_le_one fun i ↦ by fin_cases i <;> norm_num) <| by
    have h := (diagTwo 1 (1 / 2)).le_opNorm stdBasisZero2D
    rwa [diagTwo_one_half_apply_e0, norm_stdBasisZero2D, mul_one] at h

private theorem normal_diagTwo_one_half_apply_e0 :
    ((diagTwo 1 (1 / 2)).adjoint ∘L diagTwo 1 (1 / 2)) stdBasisZero2D = stdBasisZero2D := by
  rw [ContinuousLinearMap.comp_apply, adjoint_diagTwo, diagTwo_one_half_apply_e0,
    diagTwo_one_half_apply_e0]

private theorem norm_witness_data_sub {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖(1 - δ) • stdBasisZero2D - diagTwo 1 (1 / 2) stdBasisZero2D‖ ≤ δ := by
  rw [diagTwo_one_half_apply_e0, show (1 - δ) • stdBasisZero2D - stdBasisZero2D =
    (-δ) • stdBasisZero2D by rw [sub_smul, one_smul, sub_sub_cancel_left, neg_smul], norm_smul,
    norm_stdBasisZero2D, mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg hδ]

/-- Positive non-vacuity witness: `tikhonovFilter 1 one_pos` satisfies all hypotheses of
`spectralFilter_holderSource_optimalRate` on `EuclideanSpace ℝ (Fin 2)` with `diag(1, 1/2)`
at `μ = 1`, `E = 1`, `δ = 1 / 8`. -/
private theorem witness_tikhonov_optimalRate_2d :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let T := diagOp (![(1 : ℝ), 1 / 2])
    let F := tikhonovFilter 1 one_pos
    let α : ℝ := ((1 / 8 : ℝ) / 1) ^ (2 / (2 * (1 : ℝ) + 1))
    let yδ : EuclideanSpace ℝ (Fin 2) := (1 - 1 / 8 : ℝ) • e₀
    ‖T‖ ^ 2 ≤ F.specBound ∧ F.HasQualification 1 1 ∧
    e₀ = ((T.adjoint ∘L T) ^ (1 : ℝ)) e₀ ∧
    ‖yδ - T e₀‖ ≤ 1 / 8 ∧
    ‖F.filterOp T α yδ - e₀‖ ≤
      (1 + F.stabConst) * (1 : ℝ) ^ (1 / (2 * (1 : ℝ) + 1)) *
        (1 / 8 : ℝ) ^ (2 * (1 : ℝ) / (2 * (1 : ℝ) + 1)) := by
  intro e₀ T F α yδ
  change _ ∧ _ ∧ stdBasisZero2D = _ ∧ _ ∧ _
  have hT : ‖T‖ ^ 2 ≤ F.specBound := by
    rw [show T = diagTwo 1 (1 / 2) from rfl, opNorm_diagTwo_one_half]; norm_num [F]
  have hQ := tikhonovFilter_hasQualification_one 1 one_pos
  have hsrc : stdBasisZero2D = ((T.adjoint ∘L T) ^ (1 : ℝ)) stdBasisZero2D :=
    (CFC.rpow_one _ (nonneg_adjoint_comp T)).symm ▸ normal_diagTwo_one_half_apply_e0.symm
  have hyδ : ‖yδ - T stdBasisZero2D‖ ≤ 1 / 8 := norm_witness_data_sub (by norm_num)
  exact ⟨hT, hQ, hsrc, hyδ, spectralFilter_holderSource_optimalRate F T hT hQ one_pos le_rfl
    one_pos (by norm_num) rfl (le_of_eq norm_stdBasisZero2D) hsrc hyδ⟩

/-- Negative sharpness witness: `tikhonovFilter 1 one_pos` fails qualification at `μ₀ = 2` for
every constant `Cq : ℝ` (confirming saturation at `μ₀ = 1`). -/
private theorem witness_tikhonov_saturation_2d (Cq : ℝ) :
    ¬ (tikhonovFilter 1 one_pos).HasQualification 2 Cq :=
  tikhonovFilter_not_hasQualification_of_gt_one 1 one_pos (by norm_num) Cq

/-- Positive non-vacuity witness for `landweberIteration_monotone_convergenceRate` on
`EuclideanSpace ℝ (Fin 2)` with `diag(1, 1/2)`, `ω = 1`, `μ = 2` (surpassing Tikhonov's `μ₀ = 1`
saturation ceiling), and strict monotone error decrease at `kStar = 1`. -/
private theorem witness_landweber_monotone_superSaturation_2d :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let T := diagOp (![(1 : ℝ), 1 / 2])
    let yδ : EuclideanSpace ℝ (Fin 2) := (1 - 1 / 8 : ℝ) • e₀
    let k := Nat.floor ((1 : ℝ)⁻¹ * ((1 : ℝ) / (1 / 8 : ℝ)) ^ (2 / (2 * (2 : ℝ) + 1)))
    ‖landweberIter T 1 yδ 1 - e₀‖ < ‖landweberIter T 1 yδ 0 - e₀‖ ∧
    ‖landweberIter T 1 yδ k - e₀‖ ≤
      ((2 * (2 : ℝ) / Real.exp 1) ^ (2 : ℝ) + 1) *
        (1 : ℝ) ^ (1 / (2 * (2 : ℝ) + 1)) *
        (1 / 8 : ℝ) ^ (2 * (2 : ℝ) / (2 * (2 : ℝ) + 1)) := by
  intro e₀ T yδ k
  change ‖landweberIter T 1 yδ 1 - stdBasisZero2D‖ <
      ‖landweberIter T 1 yδ 0 - stdBasisZero2D‖ ∧
    ‖landweberIter T 1 yδ k - stdBasisZero2D‖ ≤ _
  have hωT : (1 : ℝ) * ‖T‖ ^ 2 ≤ 1 := by
    rw [show T = diagTwo 1 (1 / 2) from rfl, opNorm_diagTwo_one_half]; norm_num
  have hsrc : stdBasisZero2D = ((T.adjoint ∘L T) ^ (2 : ℝ)) stdBasisZero2D := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, CFC.rpow_natCast _ 2 (nonneg_adjoint_comp T),
      sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      show T = diagTwo 1 (1 / 2) from rfl,
      normal_diagTwo_one_half_apply_e0, normal_diagTwo_one_half_apply_e0]
  have hyδ : ‖yδ - T stdBasisZero2D‖ ≤ 1 / 8 := norm_witness_data_sub (by norm_num)
  have hdisc0 : 2 * (1 / 8 : ℝ) < ‖yδ - T (landweberIter T 1 yδ 0)‖ := by
    rw [landweberIter_zero, map_zero, sub_zero, norm_smul,
      show e₀ = stdBasisZero2D from rfl, norm_stdBasisZero2D, mul_one,
      Real.norm_eq_abs]; norm_num
  exact ⟨landweberIter_norm_sub_strictMono_of_discrepancy T one_pos hωT (by norm_num) hyδ hdisc0,
    (landweberIteration_monotone_convergenceRate T one_pos hωT (by norm_num : (0 : ℝ) < 2)
      one_pos (by norm_num : (0 : ℝ) < 1 / 8) (le_of_eq norm_stdBasisZero2D) hsrc hyδ
      (fun j hj ↦ (Nat.lt_one_iff.mp hj).symm ▸ hdisc0.le) rfl).2⟩

/-- Positive non-vacuity witness for TSVD infinite qualification on `EuclideanSpace ℝ (Fin 2)`
with `σ = ![1, 1/2]` at `μ = 3` (well beyond Tikhonov's `μ₀ = 1` ceiling). -/
private theorem witness_tsvd_infiniteQualification_2d :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let σ : Fin 2 → ℝ := ![1, 1 / 2]
    let α : ℝ := ((1 / 8 : ℝ) / 1) ^ (2 / (2 * (3 : ℝ) + 1))
    let yδ : EuclideanSpace ℝ (Fin 2) := (1 - 1 / 8 : ℝ) • e₀
    ‖tsvdDiagOp σ α yδ - e₀‖ ≤
      2 * (1 : ℝ) ^ (1 / (2 * (3 : ℝ) + 1)) *
        (1 / 8 : ℝ) ^ (2 * (3 : ℝ) / (2 * (3 : ℝ) + 1)) := by
  intro e₀ σ α yδ
  change ‖tsvdDiagOp σ α yδ - stdBasisZero2D‖ ≤ _
  have hsrc : stdBasisZero2D = diagOp (fun i ↦ (σ i ^ 2) ^ (3 : ℝ)) stdBasisZero2D := finTwo_ext
    (by rw [diagOp_apply, stdBasisZero2D_apply_zero]; simp only [σ,
      Matrix.cons_val_zero]; norm_num) (by rw [diagOp_apply, stdBasisZero2D_apply_one, mul_zero])
  exact tsvdDiagOp_holderSource_optimalRate σ (by norm_num : (0 : ℝ) < 3) one_pos (by norm_num)
    rfl (le_of_eq norm_stdBasisZero2D) hsrc (norm_witness_data_sub (by norm_num))

/-- Positive non-vacuity witness for Lavrentiev regularization on the positive self-adjoint
operator `diag(1, 1/2)` on `EuclideanSpace ℝ (Fin 2)` at `μ = 1`. -/
private theorem witness_lavrentiev_optimalRate_2d :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let T := diagOp (![(1 : ℝ), 1 / 2])
    let α : ℝ := ((1 / 4 : ℝ) / 1) ^ (1 / ((1 : ℝ) + 1))
    let yδ : EuclideanSpace ℝ (Fin 2) := (1 - 1 / 4 : ℝ) • e₀
    (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ≤ T ∧
    ‖lavrentievOp T α yδ - e₀‖ ≤
      2 * (1 : ℝ) ^ (1 / ((1 : ℝ) + 1)) * (1 / 4 : ℝ) ^ ((1 : ℝ) / ((1 : ℝ) + 1)) := by
  intro e₀ T α yδ
  change _ ∧ ‖lavrentievOp T α yδ - stdBasisZero2D‖ ≤ _
  have hT_nonneg : (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ≤ T := by
    have hfac : (diagTwo 1 (1 / Real.sqrt 2)).adjoint ∘L diagTwo 1 (1 / Real.sqrt 2) = T := by
      rw [adjoint_diagTwo, ← ContinuousLinearMap.mul_def, diagTwo_mul, one_mul,
        div_mul_div_comm, one_mul, Real.mul_self_sqrt zero_le_two]; rfl
    exact hfac ▸ nonneg_adjoint_comp _
  exact ⟨hT_nonneg, lavrentievOp_holderSource_optimalRate hT_nonneg one_pos le_rfl one_pos
    (by norm_num) rfl (le_of_eq norm_stdBasisZero2D)
    ((CFC.rpow_one T hT_nonneg).symm ▸ diagTwo_one_half_apply_e0.symm)
    (norm_witness_data_sub (by norm_num))⟩

end Witnesses

end

end PaperLib.NumericalAnalysis.SchwarzFilterSketch
