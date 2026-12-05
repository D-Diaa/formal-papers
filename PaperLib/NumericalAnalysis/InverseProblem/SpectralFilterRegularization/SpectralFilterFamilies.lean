module

public import PaperLib.Analysis.InnerProductSpace.SingularSystem
public import PaperLib.NumericalAnalysis.InverseProblem.Core.TikhonovMorozovLandweber

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Spectral Filter Regularization Families, Showalter Flow, and A Priori Hölder Rates

Unified qualification-`ν₀` spectral regularization filter families for bounded linear operators
`T : H₁ →L[ℝ] H₂` between real Hilbert spaces (Engl–Hanke–Neubauer 1996, Chapter 4), proved
under standard Lean axioms:

1. **Qualification-`ν₀` spectral filters**: `SpectralFilterFamily`, universal stability
   `√λ |g_α(λ)| ≤ √(C_s C_f) / √α`, residual interpolation `λ^ν |1 - λ g_α(λ)| ≤ C_q α^ν`,
   `spectralFilterRegOp`, `cfc` equivalence, and Lavrentiev/iterated Tikhonov equivalence.
2. **Canonical instantiations**: `truncatedSvdFilterFamily`, `iteratedTikhonovFilterFamily`
   (order `m ≥ 1`, overcoming `ν₀ = 1` saturation), and `showalterFilterFamily` with
   gradient-flow ODE `hasDerivAt_showalterFlow`.
3. **A priori Hölder rates**: `spectralFilter_exact_sub_norm_le` and optimal rate
   `spectralFilter_holderSource_optimalRate` (`O(δ^{2ν/(2ν+1)})` for `0 < ν ≤ G.qual`).
-/

universe u v w

open Filter Topology
open scoped InnerProductSpace

namespace PaperLib.LinearAlgebra.CohnWeyrRegularization

open PaperLib.NumericalAnalysis.InverseRegularization

public section

/-! ### 1. General Qualification-`ν₀` Spectral Filter Framework -/

/-- Parameterized spectral filter family `filter α lam` of qualification `qual > 0` on `[0, ∞)`
for `α > 0`. -/
structure SpectralFilterFamily where
  /-- Regularizing filter function `g_α(λ)`. -/
  filter : ℝ → ℝ → ℝ
  /-- Qualification exponent `ν₀ > 0`. -/
  qual : ℝ
  /-- Strict positivity of `qual`. -/
  qual_pos : 0 < qual
  /-- Stability constant `C_s ≥ 0` (`|g_α(λ)| ≤ C_s / α`). -/
  stabConst : ℝ
  /-- Nonnegativity of `stabConst`. -/
  stabConst_nonneg : 0 ≤ stabConst
  /-- Filter product bound `C_f ≥ 0` (`|λ g_α(λ)| ≤ C_f`). -/
  filtBound : ℝ
  /-- Nonnegativity of `filtBound`. -/
  filtBound_nonneg : 0 ≤ filtBound
  /-- Residual bound `C_r ≥ 0` (`|1 - λ g_α(λ)| ≤ C_r`). -/
  resBound : ℝ
  /-- Nonnegativity of `resBound`. -/
  resBound_nonneg : 0 ≤ resBound
  /-- Qualification constant `C_q ≥ 0` (`λ^{ν₀} |1 - λ g_α(λ)| ≤ C_q α^{ν₀}`). -/
  qualConst : ℝ
  /-- Nonnegativity of `qualConst`. -/
  qualConst_nonneg : 0 ≤ qualConst
  /-- Stability bound `|g_α(λ)| ≤ C_s / α` for `α > 0`, `λ ≥ 0`. -/
  abs_filter_le : ∀ {α lam : ℝ}, 0 < α → 0 ≤ lam → |filter α lam| ≤ stabConst / α
  /-- Product bound `|λ g_α(λ)| ≤ C_f` for `α > 0`, `λ ≥ 0`. -/
  abs_mul_filter_le : ∀ {α lam : ℝ}, 0 < α → 0 ≤ lam → |lam * filter α lam| ≤ filtBound
  /-- Residual bound `|1 - λ g_α(λ)| ≤ C_r` for `α > 0`, `λ ≥ 0`. -/
  abs_residual_le : ∀ {α lam : ℝ}, 0 < α → 0 ≤ lam → |1 - lam * filter α lam| ≤ resBound
  /-- Qualification decay `λ^{ν₀} |1 - λ g_α(λ)| ≤ C_q α^{ν₀}` for `α > 0`, `λ ≥ 0`. -/
  rpow_mul_abs_residual_le : ∀ {α lam : ℝ},
    0 < α → 0 ≤ lam → lam ^ qual * |1 - lam * filter α lam| ≤ qualConst * α ^ qual

namespace SpectralFilterFamily

/-- Residual filter function `1 - λ g_α(λ)`. -/
def residual (G : SpectralFilterFamily) (α lam : ℝ) : ℝ := 1 - lam * G.filter α lam

/-- Definitional equation for `SpectralFilterFamily.residual`. -/
theorem residual_def (G : SpectralFilterFamily) (α lam : ℝ) :
    G.residual α lam = 1 - lam * G.filter α lam := by rfl

@[simp, grind =]
theorem residual_apply (G : SpectralFilterFamily) (α lam : ℝ) :
    G.residual α lam = 1 - lam * G.filter α lam := by rfl

/-- Universal `O(α^{-1/2})` filter stability bound `√λ |g_α(λ)| ≤ √(C_s C_f) / √α`. -/
theorem sqrt_mul_abs_filter_le (G : SpectralFilterFamily) {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 ≤ lam) :
    Real.sqrt lam * |G.filter α lam| ≤
      Real.sqrt (G.stabConst * G.filtBound) / Real.sqrt α := by
  have hsq : (Real.sqrt lam * |G.filter α lam|) ^ 2 ≤
      (Real.sqrt (G.stabConst * G.filtBound) / Real.sqrt α) ^ 2 := by
    calc (Real.sqrt lam * |G.filter α lam|) ^ 2
        = |lam * G.filter α lam| * |G.filter α lam| := by
          rw [mul_pow, Real.sq_sqrt hlam, abs_mul, abs_of_nonneg hlam]; ring
      _ ≤ G.filtBound * (G.stabConst / α) := mul_le_mul (G.abs_mul_filter_le hα hlam)
          (G.abs_filter_le hα hlam) (abs_nonneg _) G.filtBound_nonneg
      _ = (Real.sqrt (G.stabConst * G.filtBound) / Real.sqrt α) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (mul_nonneg G.stabConst_nonneg G.filtBound_nonneg),
            Real.sq_sqrt hα.le]; ring
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq

/-- Log-convex interpolation: `λ^ν |1 - λ g_α(λ)| ≤ C_q^{ν/ν₀} C_r^{1 - ν/ν₀} α^ν`
for every `0 < ν ≤ G.qual`. -/
theorem rpow_mul_abs_residual_le_of_le (G : SpectralFilterFamily) {α lam ν : ℝ}
    (hα : 0 < α) (hlam : 0 ≤ lam) (hν₀ : 0 < ν) (hνq : ν ≤ G.qual) :
    lam ^ ν * |1 - lam * G.filter α lam| ≤
      G.qualConst ^ (ν / G.qual) * G.resBound ^ (1 - ν / G.qual) * α ^ ν := by
  set r : ℝ := |1 - lam * G.filter α lam|
  have hr_nn : 0 ≤ r := abs_nonneg _
  have hθ₀ : 0 < ν / G.qual := div_pos hν₀ G.qual_pos
  have h1mθ : 0 ≤ 1 - ν / G.qual := sub_nonneg.mpr ((div_le_one G.qual_pos).mpr hνq)
  have hC_nn : 0 ≤ G.qualConst ^ (ν / G.qual) * G.resBound ^ (1 - ν / G.qual) * α ^ ν :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg G.qualConst_nonneg _)
      (Real.rpow_nonneg G.resBound_nonneg _)) (Real.rpow_nonneg hα.le _)
  rcases eq_or_lt_of_le hlam with rfl | _
  · rwa [Real.zero_rpow hν₀.ne', zero_mul]
  rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
  · rwa [← hr0, mul_zero]
  have hp1 := Real.rpow_le_rpow (by positivity) (G.rpow_mul_abs_residual_le hα hlam) hθ₀.le
  have hp2 := Real.rpow_le_rpow hr_nn (G.abs_residual_le hα hlam) h1mθ
  have hlhs : (lam ^ G.qual * r) ^ (ν / G.qual) * r ^ (1 - ν / G.qual) = lam ^ ν * r := by
    rw [Real.mul_rpow (Real.rpow_nonneg hlam _) hr_nn, ← Real.rpow_mul hlam, mul_assoc,
      ← Real.rpow_add hr_pos, add_sub_cancel, Real.rpow_one, mul_div_cancel₀ _ G.qual_pos.ne']
  have hrhs : (G.qualConst * α ^ G.qual) ^ (ν / G.qual) * G.resBound ^ (1 - ν / G.qual) =
      G.qualConst ^ (ν / G.qual) * G.resBound ^ (1 - ν / G.qual) * α ^ ν := by
    rw [Real.mul_rpow G.qualConst_nonneg (Real.rpow_nonneg hα.le _), ← Real.rpow_mul hα.le,
      mul_div_cancel₀ _ G.qual_pos.ne']; ring
  calc lam ^ ν * r = (lam ^ G.qual * r) ^ (ν / G.qual) * r ^ (1 - ν / G.qual) := hlhs.symm
    _ ≤ (G.qualConst * α ^ G.qual) ^ (ν / G.qual) * G.resBound ^ (1 - ν / G.qual) :=
        mul_le_mul hp1 hp2 (Real.rpow_nonneg hr_nn _)
          (Real.rpow_nonneg (mul_nonneg G.qualConst_nonneg (Real.rpow_nonneg hα.le G.qual))
            (ν / G.qual))
    _ = G.qualConst ^ (ν / G.qual) * G.resBound ^ (1 - ν / G.qual) * α ^ ν := hrhs

/-- Pointwise convergence of the residual `1 - λ g_α(λ) → 0` as `α → 0⁺` for every `λ > 0`. -/
theorem tendsto_residual_zero (G : SpectralFilterFamily) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun α : ℝ ↦ 1 - lam * G.filter α lam) (𝓝[>] 0) (𝓝 0) := by
  have hpow : Tendsto (fun α : ℝ ↦ α ^ G.qual) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.zero_rpow G.qual_pos.ne'] using
      (Real.continuous_rpow_const G.qual_pos.le).tendsto 0
  have hlim : Tendsto (fun α : ℝ ↦ (G.qualConst / lam ^ G.qual) * α ^ G.qual)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) hpow).const_mul
        (G.qualConst / lam ^ G.qual)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  rw [Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hlam _), mul_comm]
  exact G.rpow_mul_abs_residual_le hα hlam.le

end SpectralFilterFamily

/-- Orthonormal coordinate extraction from a convergent orthonormal series expansion. -/
theorem hasSum_inner_orthonormal {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : ι → E} (hv : Orthonormal ℝ v)
    {c : ι → ℝ} {w : E} (hw : HasSum (fun j ↦ c j • v j) w) (i : ι) :
    ⟪v i, w⟫_ℝ = c i := by
  classical
  have hinner : HasSum (fun j ↦ ⟪v i, c j • v j⟫_ℝ) ⟪v i, w⟫_ℝ :=
    hw.map (innerSL ℝ (v i)).toAddMonoidHom (innerSL ℝ (v i)).continuous
  have hfg : (fun j ↦ if j = i then c i else 0) = fun j ↦ ⟪v i, c j • v j⟫_ℝ := by
    ext j; by_cases hji : j = i
    · subst hji; simp [inner_smul_right, hv.norm_eq_one j]
    · simp [hji, inner_smul_right, hv.2 (Ne.symm hji)]
  exact hinner.unique (hfg ▸ hasSum_ite_eq i (c i))

/-- Parseval identity for a convergent orthonormal expansion in a real Hilbert space. -/
theorem tsum_sq_eq_norm_sq_of_hasSum_orthonormal {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : ι → E} (hv : Orthonormal ℝ v)
    {c : ι → ℝ} {w : E} (hw : HasSum (fun j ↦ c j • v j) w) :
    ‖w‖ ^ 2 = ∑' j, c j ^ 2 := by
  have hp := TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := ℝ)
    (fun i j hij ↦ by dsimp only; rw [inner_smul_left, inner_smul_right, hv.2 hij, mul_zero,
      mul_zero]) hw
  have hfg : (fun j ↦ ‖c j • v j‖ ^ 2) = fun j ↦ c j ^ 2 := by
    ext j; rw [norm_smul, hv.norm_eq_one j, mul_one, Real.norm_eq_abs, sq_abs]
  rw [hfg] at hp; exact hp.tsum_eq.symm

/-- Bessel square-summability of inner products along an orthonormal family. -/
theorem summable_sq_inner {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : ι → E} (hv : Orthonormal ℝ v) (w : E) :
    Summable fun i ↦ ⟪v i, w⟫_ℝ ^ 2 :=
  (hv.summable_norm_apply_sq (innerSL ℝ w)).congr fun i ↦ by
    rw [innerSL_apply_apply, norm_inner_symm, Real.norm_eq_abs, sq_abs]

/-- Weighted `ℓ²` norm estimate for an orthonormal series with uniformly bounded multipliers. -/
theorem norm_le_mul_of_hasSum_orthonormal {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : ι → E} (hv : Orthonormal ℝ v)
    {a b : ι → ℝ} {w : E} {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (ha : ∀ i, |a i| ≤ C) (hb : Summable fun i ↦ b i ^ 2) (hb_le : (∑' i, b i ^ 2) ≤ B ^ 2)
    (hw : HasSum (fun i ↦ (a i * b i) • v i) w) :
    ‖w‖ ≤ C * B := by
  have hterm : ∀ i, (a i * b i) ^ 2 ≤ C ^ 2 * b i ^ 2 := fun i ↦ by
    rw [mul_pow, ← sq_abs (a i)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (ha i) 2) (sq_nonneg _)
  have hsum : Summable fun i ↦ (a i * b i) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm (hb.mul_left _)
  have hsq : ‖w‖ ^ 2 ≤ (C * B) ^ 2 := calc
    ‖w‖ ^ 2 = ∑' i, (a i * b i) ^ 2 := tsum_sq_eq_norm_sq_of_hasSum_orthonormal hv hw
    _ ≤ ∑' i, C ^ 2 * b i ^ 2 := hsum.tsum_le_tsum hterm (hb.mul_left _)
    _ = C ^ 2 * ∑' i, b i ^ 2 := tsum_mul_left
    _ ≤ C ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_left hb_le (sq_nonneg _)
    _ = (C * B) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC hB)).mp hsq

/-- Bessel inequality along the right singular vectors of a singular system. -/
theorem tsum_norm_sq_inner_right_le {H₁ H₂ ι : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {T : H₁ →L[ℝ] H₂} {σ : ι → ℝ} {v : ι → H₁} {u : ι → H₂}
    (hS : T.IsSingularSystem σ v u) (w : H₁) :
    (∑' i, ⟪v i, w⟫_ℝ ^ 2) ≤ ‖w‖ ^ 2 := by
  rw [← tsum_sq_eq_norm_sq_of_hasSum_orthonormal hS.orthonormal_right
    (hS.hasSum_starProjection_ker_orthogonal w)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (Submodule.norm_starProjection_apply_le (LinearMap.ker (T : H₁ →ₗ[ℝ] H₂))ᗮ w) 2

/-- Action of the continuous functional calculus on an eigenvector of a self-adjoint operator. -/
theorem cfc_apply_of_eigenvector {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {f : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ A)) {μ : ℝ} {x : H} (hx : x ≠ 0) (heig : A x = μ • x) :
    cfc f A x = f μ • x := by
  have hμ_mem : μ ∈ spectrum ℝ A := by
    rintro ⟨U, hU⟩
    have hUx : (U : H →L[ℝ] H) x = 0 := by
      rw [hU, Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply, one_apply_eq_self, heig,
        sub_self]
    have hx_eq : x = ((U⁻¹ : (H →L[ℝ] H)ˣ) : H →L[ℝ] H) ((U : H →L[ℝ] H) x) := by
      rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
    rw [hUx, map_zero] at hx_eq; exact hx hx_eq
  have hnorm_le : ∀ ε : ℝ, 0 < ε → ‖cfc f A x - f μ • x‖ ≤ ε * ‖x‖ := fun ε hε ↦ by
    rcases Metric.continuousOn_iff.mp hf μ hμ_mem ε hε with ⟨η, hη, hη_ball⟩
    let p : ℝ → ℝ := fun t ↦ (t - μ) ^ 2 / η ^ 2
    let h : ℝ → ℝ := fun t ↦ min 1 (p t)
    have hh_cont : ContinuousOn h (spectrum ℝ A) :=
      (continuous_const.min (by fun_prop : Continuous p)).continuousOn
    have hp_x : cfc p A x = 0 := by
      have hsub : cfc (fun t : ℝ ↦ t - μ) A = A - μ • (1 : H →L[ℝ] H) := by
        rw [cfc_sub (fun t : ℝ ↦ t) (fun _ : ℝ ↦ μ) A (by fun_prop) continuousOn_const,
          cfc_id' ℝ A hA, cfc_const μ A hA, Algebra.algebraMap_eq_smul_one]
      have hAx : (A - μ • (1 : H →L[ℝ] H)) x = 0 := by
        rw [sub_apply, smul_apply, one_apply_eq_self, heig, sub_self]
      rw [show p = fun t : ℝ ↦ (η ^ 2)⁻¹ * ((t - μ) * (t - μ)) by ext t; dsimp only [p]; ring,
        cfc_const_mul (η ^ 2)⁻¹ (fun t : ℝ ↦ (t - μ) * (t - μ)) A (by fun_prop),
        cfc_mul (fun t : ℝ ↦ t - μ) (fun t : ℝ ↦ t - μ) A (by fun_prop) (by fun_prop),
        hsub, smul_apply, mul_apply_eq_comp, hAx, map_zero, smul_zero]
    have hle_sq : cfc (fun t ↦ h t ^ 2) A ≤ cfc p A := cfc_mono (fun t _ ↦ by
      rw [sq]; exact (mul_le_of_le_one_left (le_min zero_le_one (by positivity))
        (min_le_left _ _)).trans (min_le_right _ _)) (hh_cont.pow 2) (by fun_prop)
    have hhx : cfc h A x = 0 := by
      have hsq_eq : ‖cfc h A x‖ ^ 2 = ⟪x, cfc (fun t ↦ h t ^ 2) A x⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
          (cfc_predicate h A).adjoint_eq, ← mul_apply_eq_comp, ← cfc_mul h h A hh_cont hh_cont,
          show (fun t ↦ h t * h t) = fun t ↦ h t ^ 2 from funext fun t ↦ (sq (h t)).symm]
      have hnn := (ContinuousLinearMap.le_def.mp hle_sq).2 x
      simp only [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, sub_apply, hp_x,
        zero_sub, inner_neg_left, neg_nonneg] at hnn
      rw [real_inner_comm] at hnn
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hsq_eq.le.trans hnn) (sq_nonneg _)))
    have h1mh : cfc (fun t ↦ 1 - h t) A x = x := by
      rw [cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) h A continuousOn_const hh_cont, cfc_const_one ℝ A hA,
        sub_apply, one_apply_eq_self, hhx, sub_zero]
    have hprod_le : ‖cfc (fun t ↦ (f t - f μ) * (1 - h t)) A‖ ≤ ε := norm_cfc_le hε.le fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hlt : |t - μ| < η
      · have h0 : 0 ≤ h t := le_min zero_le_one (by positivity)
        have h1 : h t ≤ 1 := min_le_left _ _
        exact (mul_le_mul (hη_ball t ht (by simpa [Real.dist_eq] using hlt)).le
          (by rw [abs_of_nonneg (by linarith)]; linarith) (abs_nonneg _) hε.le).trans_eq (mul_one ε)
      · have hge : 1 ≤ p t := (one_le_div (sq_pos_of_pos hη)).mpr
          (by rw [← sq_abs (t - μ)]; exact pow_le_pow_left₀ hη.le (not_lt.mp hlt) 2)
        rw [show h t = 1 from min_eq_left hge, sub_self, abs_zero, mul_zero]; exact hε.le
    have hdiff_eq : cfc f A x - f μ • x = cfc (fun t ↦ (f t - f μ) * (1 - h t)) A x := by
      have h1 : cfc (fun t ↦ f t - f μ) A x = cfc f A x - f μ • x := by
        rw [cfc_sub f (fun _ ↦ f μ) A hf continuousOn_const, cfc_const (f μ) A hA,
          Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply, one_apply_eq_self]
      rw [← h1, cfc_mul (fun t ↦ f t - f μ) (fun t ↦ 1 - h t) A (hf.sub continuousOn_const)
        (continuousOn_const.sub hh_cont), mul_apply_eq_comp, h1mh]
    rw [hdiff_eq]
    exact (ContinuousLinearMap.le_opNorm _ x).trans
      (mul_le_mul_of_nonneg_right hprod_le (norm_nonneg x))
  refine sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _)))
  by_contra hpos
  have hε := hnorm_le (‖cfc f A x - f μ • x‖ / (2 * ‖x‖))
    (div_pos (not_le.mp hpos) (mul_pos zero_lt_two (norm_pos_iff.mpr hx)))
  rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (norm_pos_iff.mpr hx).ne'] at hε; linarith

section SingularFilterOp

variable {H₁ : Type u} {H₂ : Type v} {ι : Type w}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {T : H₁ →L[ℝ] H₂} {σ : ι → ℝ} {v : ι → H₁} {u : ι → H₂}

/-- Singular-value filter stability bound `|σ_i^2 g_α(σ_i^2)| ≤ (√(C_s C_f) / √α) σ_i`. -/
theorem spectralFilter_singular_bound (G : SpectralFilterFamily)
    (hS : T.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α) (i : ι) :
    |σ i ^ 2 * G.filter α (σ i ^ 2)| ≤
      (Real.sqrt (G.stabConst * G.filtBound) / Real.sqrt α) * σ i := by
  have hb := G.sqrt_mul_abs_filter_le hα (sq_nonneg (σ i))
  rw [Real.sqrt_sq (hS.sigma_nonneg i)] at hb
  calc |σ i ^ 2 * G.filter α (σ i ^ 2)|
      = (σ i * |G.filter α (σ i ^ 2)|) * σ i := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (σ i))]; ring
    _ ≤ (Real.sqrt (G.stabConst * G.filtBound) / Real.sqrt α) * σ i :=
        mul_le_mul_of_nonneg_right hb (hS.sigma_nonneg i)

/-- Bounded linear spectral filter regularization operator `R_α^G : H₂ →L[ℝ] H₁`. -/
noncomputable def spectralFilterRegOp (G : SpectralFilterFamily)
    (hS : T.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α) : H₂ →L[ℝ] H₁ :=
  hS.spectralFilterOp (fun s ↦ s ^ 2 * G.filter α (s ^ 2))
    (Real.sqrt (G.stabConst * G.filtBound) / Real.sqrt α) (by positivity)
    (fun i ↦ spectralFilter_singular_bound G hS hα i)

/-- Definitional equation for `spectralFilterRegOp`. -/
theorem spectralFilterRegOp_def (G : SpectralFilterFamily)
    (hS : T.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α) :
    spectralFilterRegOp G hS hα =
      hS.spectralFilterOp (fun s ↦ s ^ 2 * G.filter α (s ^ 2))
        (Real.sqrt (G.stabConst * G.filtBound) / Real.sqrt α) (by positivity)
        (fun i ↦ spectralFilter_singular_bound G hS hα i) := by rfl

@[simp, grind =]
theorem spectralFilterRegOp_apply (G : SpectralFilterFamily)
    (hS : T.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α) (y : H₂) :
    spectralFilterRegOp G hS hα y =
      ∑' i, (σ i * G.filter α (σ i ^ 2) * ⟪u i, y⟫_ℝ) • v i := by
  rw [spectralFilterRegOp_def, hS.spectralFilterOp_apply]
  congr 1 with i; simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [show (σ i ^ 2 * G.filter α (σ i ^ 2)) / σ i = σ i * G.filter α (σ i ^ 2) by
    field_simp [hS.sigma_ne_zero i]]

/-- Regularized solution `spectralFilterRegOp G hS hα y` for datum `y : H₂`. -/
noncomputable def spectralFilterSolution (G : SpectralFilterFamily)
    (hS : T.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α) (y : H₂) : H₁ :=
  spectralFilterRegOp G hS hα y

/-- Definitional equation for `spectralFilterSolution`. -/
theorem spectralFilterSolution_def (G : SpectralFilterFamily)
    (hS : T.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α) (y : H₂) :
    spectralFilterSolution G hS hα y = spectralFilterRegOp G hS hα y := by rfl

@[simp, grind =]
theorem spectralFilterSolution_apply (G : SpectralFilterFamily)
    (hS : T.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α) (y : H₂) :
    spectralFilterSolution G hS hα y =
      ∑' i, (σ i * G.filter α (σ i ^ 2) * ⟪u i, y⟫_ℝ) • v i :=
  spectralFilterRegOp_apply G hS hα y

/-- Operator norm bound `‖spectralFilterRegOp G hS hα‖ ≤ √(C_s C_f) / √α`. -/
theorem spectralFilter_opNorm_le (G : SpectralFilterFamily)
    (hS : T.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α) :
    ‖spectralFilterRegOp G hS hα‖ ≤ Real.sqrt (G.stabConst * G.filtBound) / Real.sqrt α :=
  hS.norm_spectralFilterOp_le _ _ (by positivity) _

/-- Convergent right-singular series expansion of `spectralFilterSolution`. -/
theorem hasSum_spectralFilter_coord (G : SpectralFilterFamily)
    (hS : T.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α) (y : H₂) :
    HasSum (fun i ↦ (σ i * G.filter α (σ i ^ 2) * ⟪u i, y⟫_ℝ) • v i)
      (spectralFilterSolution G hS hα y) := by
  rw [spectralFilterSolution_def, spectralFilterRegOp_def]
  have h1 := hS.hasSum_spectralFilterOp (fun s ↦ s ^ 2 * G.filter α (s ^ 2))
    (Real.sqrt (G.stabConst * G.filtBound) / Real.sqrt α) (by positivity)
    (fun i ↦ spectralFilter_singular_bound G hS hα i) y
  have hfg : (fun i ↦ (((σ i ^ 2 * G.filter α (σ i ^ 2)) / σ i : ℝ) * ⟪u i, y⟫_ℝ) • v i) =
      fun i ↦ (σ i * G.filter α (σ i ^ 2) * ⟪u i, y⟫_ℝ) • v i := by
    ext i; congr 1; field_simp [hS.sigma_ne_zero i]
  simpa only [RCLike.ofReal_real_eq_id, id_eq, hfg] using h1

/-- Eigenvalue action of `normalOpPow T ν` on a right singular vector `v i`. -/
theorem normalOpPow_right (hS : T.IsSingularSystem σ v u) {ν : ℝ} (hν : 0 < ν) (i : ι) :
    normalOpPow T ν (v i) = ((σ i ^ 2) ^ ν) • v i := by
  have hv_ne : v i ≠ 0 := fun h0 ↦ by
    have hn := hS.orthonormal_right.norm_eq_one i; rw [h0, norm_zero] at hn; norm_num at hn
  have heig : normalOp T (v i) = (σ i ^ 2) • v i := by
    rw [normalOp_def]; simpa only [RCLike.ofReal_real_eq_id, id_eq] using hS.gram_right i
  rw [normalOpPow_eq_cfc]
  exact cfc_apply_of_eigenvector (isSelfAdjoint_normalOp T)
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hν.le) hv_ne heig

/-- Exact spectral series expansion of `spectralFilterSolution G hS hα (T x)`. -/
theorem hasSum_spectralFilterSolution_exact (G : SpectralFilterFamily)
    (hS : T.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α) (x : H₁) :
    HasSum (fun i ↦ ((σ i ^ 2 * G.filter α (σ i ^ 2)) * ⟪v i, x⟫_ℝ) • v i)
      (spectralFilterSolution G hS hα (T x)) := by
  rw [spectralFilterSolution_def, spectralFilterRegOp_def]
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using
    hS.hasSum_spectralFilterOp_apply_self (fun s ↦ s ^ 2 * G.filter α (s ^ 2))
      (Real.sqrt (G.stabConst * G.filtBound) / Real.sqrt α) (by positivity)
      (fun i ↦ spectralFilter_singular_bound G hS hα i) x

/-- Equivalence between `spectralFilterRegOp` and `cfc (G.filter α) (normalOp T) ∘L T.adjoint`
for continuous filters on `spectrum ℝ (normalOp T)`. -/
theorem spectralFilterOp_eq_cfc_comp_adjoint (G : SpectralFilterFamily)
    (hS : T.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α)
    (hcont : ContinuousOn (G.filter α) (spectrum ℝ (normalOp T))) :
    spectralFilterRegOp G hS hα = cfc (G.filter α) (normalOp T) ∘L T.adjoint := by
  ext1 y; rw [ContinuousLinearMap.comp_apply]
  have h1 := hasSum_spectralFilter_coord G hS hα y
  let L : H₁ →L[ℝ] H₁ := cfc (G.filter α) (normalOp T)
  have h2 : HasSum (fun i ↦ L ((σ i * ⟪u i, y⟫_ℝ) • v i)) (L (T.adjoint y)) := by
    have hm := (hS.hasSum_adjoint_apply y).map L.toAddMonoidHom L.continuous
    change HasSum (fun i ↦ L (((σ i : ℝ) * ⟪u i, y⟫_ℝ) • v i)) (L (T.adjoint y)) at hm
    exact hm
  have hfg : (fun i ↦ L ((σ i * ⟪u i, y⟫_ℝ) • v i)) =
      fun i ↦ (σ i * G.filter α (σ i ^ 2) * ⟪u i, y⟫_ℝ) • v i := by
    ext i
    have hv_ne : v i ≠ 0 := fun h0 ↦ by
      have hn := hS.orthonormal_right.norm_eq_one i; rw [h0, norm_zero] at hn; norm_num at hn
    have heig : normalOp T (v i) = (σ i ^ 2) • v i := by
      rw [normalOp_def]; simpa only [RCLike.ofReal_real_eq_id, id_eq] using hS.gram_right i
    change cfc (G.filter α) (normalOp T) ((σ i * ⟪u i, y⟫_ℝ) • v i) = _
    rw [map_smul, cfc_apply_of_eigenvector (isSelfAdjoint_normalOp T) hcont hv_ne heig, smul_smul]
    congr 1; ring
  rw [hfg] at h2; exact h1.unique h2

/-- Pointwise `cfc` evaluation identity for continuous spectral filters. -/
theorem spectralFilterSolution_eq_cfc (G : SpectralFilterFamily)
    (hS : T.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α)
    (hcont : ContinuousOn (G.filter α) (spectrum ℝ (normalOp T))) (y : H₂) :
    spectralFilterSolution G hS hα y = cfc (G.filter α) (normalOp T) (T.adjoint y) := by
  rw [spectralFilterSolution_def, spectralFilterOp_eq_cfc_comp_adjoint G hS hα hcont]; rfl

end SingularFilterOp

section Lavrentiev

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Lavrentiev spectral regularization operator `cfc (G.filter α) A : H₁ →L[ℝ] H₁`. -/
noncomputable def lavrentievRegOp (G : SpectralFilterFamily)
    (A : H₁ →L[ℝ] H₁) (α : ℝ) : H₁ →L[ℝ] H₁ := cfc (G.filter α) A

/-- Definitional equation for `lavrentievRegOp`. -/
theorem lavrentievRegOp_def (G : SpectralFilterFamily) (A : H₁ →L[ℝ] H₁) (α : ℝ) :
    lavrentievRegOp G A α = cfc (G.filter α) A := by rfl

/-- Regularized Lavrentiev solution `lavrentievRegOp G A α y` for datum `y : H₁`. -/
noncomputable def lavrentievSolution (G : SpectralFilterFamily)
    (A : H₁ →L[ℝ] H₁) (α : ℝ) (y : H₁) : H₁ := lavrentievRegOp G A α y

/-- Definitional equation for `lavrentievSolution`. -/
theorem lavrentievSolution_def (G : SpectralFilterFamily) (A : H₁ →L[ℝ] H₁) (α : ℝ) (y : H₁) :
    lavrentievSolution G A α y = lavrentievRegOp G A α y := by rfl

@[simp, grind =]
theorem lavrentievSolution_apply (G : SpectralFilterFamily) (A : H₁ →L[ℝ] H₁) (α : ℝ) (y : H₁) :
    lavrentievSolution G A α y = cfc (G.filter α) A y := by rfl

/-- Operator norm bound `‖lavrentievRegOp G A α‖ ≤ G.stabConst / α` when `0 ≤ A` and `α > 0`. -/
theorem lavrentiev_opNorm_le (G : SpectralFilterFamily) {A : H₁ →L[ℝ] H₁} (hA : 0 ≤ A)
    {α : ℝ} (hα : 0 < α) : ‖lavrentievRegOp G A α‖ ≤ G.stabConst / α := by
  refine norm_cfc_le (div_nonneg G.stabConst_nonneg hα.le) fun t ht ↦ ?_
  rw [Real.norm_eq_abs]; exact G.abs_filter_le hα (spectrum_nonneg_of_nonneg hA ht)

/-- Exact-data Lavrentiev bias bound under source condition `x_exact = (A ^ ν) w` (`‖w‖ ≤ ρ`)
for `0 < ν ≤ G.qual` and continuous filter `G.filter α` on `spectrum ℝ A`. -/
theorem lavrentiev_exact_sub_norm_le (G : SpectralFilterFamily) {A : H₁ →L[ℝ] H₁} (hA : 0 ≤ A)
    {α ν ρ : ℝ} (hα : 0 < α) (hν₀ : 0 < ν) (hνq : ν ≤ G.qual)
    (hcont : ContinuousOn (G.filter α) (spectrum ℝ A))
    {w x_exact : H₁} (hw : ‖w‖ ≤ ρ) (hsrc : x_exact = (A ^ ν) w) :
    ‖lavrentievSolution G A α (A x_exact) - x_exact‖ ≤
      (G.qualConst ^ (ν / G.qual) * G.resBound ^ (1 - ν / G.qual)) * α ^ ν * ρ := by
  have hsaA := hA.isSelfAdjoint
  have h1mθ : 0 ≤ 1 - ν / G.qual := sub_nonneg.mpr ((div_le_one G.qual_pos).mpr hνq)
  have hC_nn : 0 ≤ G.qualConst ^ (ν / G.qual) * G.resBound ^ (1 - ν / G.qual) * α ^ ν :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg G.qualConst_nonneg _)
      (Real.rpow_nonneg G.resBound_nonneg _)) (Real.rpow_nonneg hα.le _)
  have hsub : lavrentievRegOp G A α ∘L A - (1 : H₁ →L[ℝ] H₁) =
      -cfc (fun t : ℝ ↦ 1 - t * G.filter α t) A := by
    have hmul : lavrentievRegOp G A α ∘L A = cfc (fun t : ℝ ↦ t * G.filter α t) A := by
      change cfc (G.filter α) A * A = _; nth_rw 2 [← cfc_id' ℝ A hsaA]
      rw [← cfc_mul (G.filter α) (fun t : ℝ ↦ t) A hcont (by fun_prop)]
      exact cfc_congr fun t _ ↦ mul_comm _ _
    rw [hmul, ← cfc_const_one ℝ A hsaA, ← cfc_sub (fun t : ℝ ↦ t * G.filter α t)
      (fun _ : ℝ ↦ (1 : ℝ)) A (continuousOn_id.mul hcont) continuousOn_const, ← cfc_neg]
    exact cfc_congr fun t _ ↦ by ring
  have hdiff : lavrentievSolution G A α (A x_exact) - x_exact =
      -cfc (fun t : ℝ ↦ (1 - t * G.filter α t) * t ^ ν) A w := by
    change (lavrentievRegOp G A α ∘L A - (1 : H₁ →L[ℝ] H₁)) x_exact = _
    rw [hsub, neg_apply, hsrc, CFC.rpow_eq_cfc_real hA, ← mul_apply_eq_comp,
      ← cfc_mul (fun t : ℝ ↦ 1 - t * G.filter α t) (fun t : ℝ ↦ t ^ ν) A
        (continuousOn_const.sub (continuousOn_id.mul hcont))
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hν₀.le)]
  have hop : ‖cfc (fun t : ℝ ↦ (1 - t * G.filter α t) * t ^ ν) A‖ ≤
      (G.qualConst ^ (ν / G.qual) * G.resBound ^ (1 - ν / G.qual)) * α ^ ν :=
    norm_cfc_le hC_nn fun t ht ↦ by
      have ht0 := spectrum_nonneg_of_nonneg hA ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0 ν), mul_comm]
      exact G.rpow_mul_abs_residual_le_of_le hα ht0 hν₀ hνq
  rw [hdiff, norm_neg]
  exact (ContinuousLinearMap.le_opNorm _ w).trans
    ((mul_le_mul hop hw (norm_nonneg w) hC_nn).trans_eq (by rw [mul_assoc]))

/-- Iterated Lavrentiev regularization of order `m` on `A ≥ 0`. -/
noncomputable def iteratedLavrentiev (A : H₁ →L[ℝ] H₁) (α : ℝ) (y : H₁) : ℕ → H₁
  | 0 => 0
  | k + 1 => cfc (fun t : ℝ ↦ (t + α)⁻¹) A (y + α • iteratedLavrentiev A α y k)

@[simp, grind =] theorem iteratedLavrentiev_zero (A : H₁ →L[ℝ] H₁) (α : ℝ) (y : H₁) :
    iteratedLavrentiev A α y 0 = 0 := by rfl

@[simp, grind =] theorem iteratedLavrentiev_succ (A : H₁ →L[ℝ] H₁) (α : ℝ) (y : H₁) (k : ℕ) :
    iteratedLavrentiev A α y (k + 1) =
      cfc (fun t : ℝ ↦ (t + α)⁻¹) A (y + α • iteratedLavrentiev A α y k) := by rfl

/-- Iterated Tikhonov regularization of order `m`:
`x_0 = 0`, `x_{k+1} = x_k + tikhonovSolution T α (y - T x_k)`. -/
noncomputable def iteratedTikhonov (T : H₁ →L[ℝ] H₂) (α : ℝ) (y : H₂) : ℕ → H₁
  | 0 => 0
  | k + 1 => iteratedTikhonov T α y k + tikhonovSolution T α (y - T (iteratedTikhonov T α y k))

@[simp, grind =] theorem iteratedTikhonov_zero (T : H₁ →L[ℝ] H₂) (α : ℝ) (y : H₂) :
    iteratedTikhonov T α y 0 = 0 := by rfl

@[simp, grind =] theorem iteratedTikhonov_succ (T : H₁ →L[ℝ] H₂) (α : ℝ) (y : H₂) (k : ℕ) :
    iteratedTikhonov T α y (k + 1) =
      iteratedTikhonov T α y k + tikhonovSolution T α (y - T (iteratedTikhonov T α y k)) := by rfl

/-- Equivalence between `iteratedTikhonov` and `iteratedLavrentiev (normalOp T) α (T.adjoint y)`
for every `α > 0`. -/
theorem iteratedTikhonov_eq_iteratedLavrentiev (T : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α)
    (y : H₂) (k : ℕ) :
    iteratedTikhonov T α y k = iteratedLavrentiev (normalOp T) α (T.adjoint y) k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [iteratedTikhonov_succ, iteratedLavrentiev_succ, ih]
      set xk := iteratedLavrentiev (normalOp T) α (T.adjoint y) k
      rw [← tikhonovResolvent_def T α, tikhonovSolution_eq, map_sub, map_sub, ← normalOp_apply T xk]
      have hid : xk = tikhonovResolvent T α ((normalOp T + α • (1 : H₁ →L[ℝ] H₁)) xk) := by
        rw [← mul_apply_eq_comp, tikhonovResolvent_mul_eq_one T hα, one_apply_eq_self]
      nth_rw 1 [hid]; rw [← map_sub, ← map_add]; congr 1
      simp only [add_apply, smul_apply, one_apply_eq_self]; abel

/-- First-order iterated Tikhonov coincides with standard `tikhonovSolution`. -/
theorem iteratedTikhonov_one_eq_tikhonovSolution (T : H₁ →L[ℝ] H₂) (α : ℝ) (y : H₂) :
    iteratedTikhonov T α y 1 = tikhonovSolution T α y := by simp

end Lavrentiev

/-! ### 2. Unified Instantiations: Truncated SVD, Iterated Tikhonov, and Showalter -/

section TruncatedSVD

/-- Spectral cutoff / truncated SVD filter `g_α(λ) = λ⁻¹` if `λ ≥ α` and `0` if `λ < α`. -/
noncomputable def truncatedSvdFilter (α lam : ℝ) : ℝ := if α ≤ lam then lam⁻¹ else 0

/-- Definitional equation for `truncatedSvdFilter`. -/
theorem truncatedSvdFilter_def (α lam : ℝ) :
    truncatedSvdFilter α lam = if α ≤ lam then lam⁻¹ else 0 := by rfl

@[simp] theorem truncatedSvdFilter_of_le {α lam : ℝ} (h : α ≤ lam) :
    truncatedSvdFilter α lam = lam⁻¹ := ite_eq_left_iff.mpr fun hc ↦ absurd h hc

@[simp] theorem truncatedSvdFilter_of_lt {α lam : ℝ} (h : lam < α) :
    truncatedSvdFilter α lam = 0 := ite_eq_right_iff.mpr fun hc ↦ absurd hc (not_le_of_gt h)

/-- Truncated SVD instantiated as a `SpectralFilterFamily` of arbitrary qualification `ν₀ > 0`. -/
noncomputable def truncatedSvdFilterFamily (ν₀ : ℝ) (hν₀ : 0 < ν₀) : SpectralFilterFamily where
  filter := truncatedSvdFilter; qual := ν₀; qual_pos := hν₀
  stabConst := 1; stabConst_nonneg := zero_le_one; filtBound := 1; filtBound_nonneg := zero_le_one
  resBound := 1; resBound_nonneg := zero_le_one; qualConst := 1; qualConst_nonneg := zero_le_one
  abs_filter_le := fun {α lam} hα _ ↦ by
    by_cases hle : α ≤ lam
    · rw [truncatedSvdFilter_of_le hle, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hα hle)), one_div]
      exact inv_anti₀ hα hle
    · rw [truncatedSvdFilter_of_lt (lt_of_not_ge hle), abs_zero]; positivity
  abs_mul_filter_le := fun {α lam} hα _ ↦ by
    by_cases hle : α ≤ lam
    · rw [truncatedSvdFilter_of_le hle, mul_inv_cancel₀ (lt_of_lt_of_le hα hle).ne', abs_one]
    · rw [truncatedSvdFilter_of_lt (lt_of_not_ge hle), mul_zero, abs_zero]; exact zero_le_one
  abs_residual_le := fun {α lam} hα _ ↦ by
    by_cases hle : α ≤ lam
    · rw [truncatedSvdFilter_of_le hle, mul_inv_cancel₀ (lt_of_lt_of_le hα hle).ne', sub_self,
        abs_zero]; exact zero_le_one
    · rw [truncatedSvdFilter_of_lt (lt_of_not_ge hle), mul_zero, sub_zero, abs_one]
  rpow_mul_abs_residual_le := fun {α lam} hα hlam ↦ by
    by_cases hle : α ≤ lam
    · rw [truncatedSvdFilter_of_le hle, mul_inv_cancel₀ (lt_of_lt_of_le hα hle).ne', sub_self,
        abs_zero, mul_zero]; positivity
    · have hlt := lt_of_not_ge hle
      rw [truncatedSvdFilter_of_lt hlt, mul_zero, sub_zero, abs_one, mul_one, one_mul]
      exact Real.rpow_le_rpow hlam hlt.le hν₀.le

@[simp] theorem truncatedSvdFilterFamily_filter (ν₀ : ℝ) (hν₀ : 0 < ν₀) :
    (truncatedSvdFilterFamily ν₀ hν₀).filter = truncatedSvdFilter := by rfl

@[simp] theorem truncatedSvdFilterFamily_qual (ν₀ : ℝ) (hν₀ : 0 < ν₀) :
    (truncatedSvdFilterFamily ν₀ hν₀).qual = ν₀ := by rfl

@[simp] theorem truncatedSvdFilterFamily_stabConst (ν₀ : ℝ) (hν₀ : 0 < ν₀) :
    (truncatedSvdFilterFamily ν₀ hν₀).stabConst = 1 := by rfl

@[simp] theorem truncatedSvdFilterFamily_filtBound (ν₀ : ℝ) (hν₀ : 0 < ν₀) :
    (truncatedSvdFilterFamily ν₀ hν₀).filtBound = 1 := by rfl

@[simp] theorem truncatedSvdFilterFamily_resBound (ν₀ : ℝ) (hν₀ : 0 < ν₀) :
    (truncatedSvdFilterFamily ν₀ hν₀).resBound = 1 := by rfl

@[simp] theorem truncatedSvdFilterFamily_qualConst (ν₀ : ℝ) (hν₀ : 0 < ν₀) :
    (truncatedSvdFilterFamily ν₀ hν₀).qualConst = 1 := by rfl

end TruncatedSVD

section IteratedTikhonovFilter

/-- Order-`m` iterated Tikhonov filter `g_{m,α}(λ) = ∑_{j=0}^{m-1} α^j / (λ + α)^{j+1}`. -/
noncomputable def iteratedTikhonovFilter (m : ℕ) (α lam : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, α ^ j / (lam + α) ^ (j + 1)

/-- Definitional equation for `iteratedTikhonovFilter`. -/
theorem iteratedTikhonovFilter_def (m : ℕ) (α lam : ℝ) :
    iteratedTikhonovFilter m α lam = ∑ j ∈ Finset.range m, α ^ j / (lam + α) ^ (j + 1) := by rfl

@[simp] theorem iteratedTikhonovFilter_zero (α lam : ℝ) : iteratedTikhonovFilter 0 α lam = 0 := by
  rw [iteratedTikhonovFilter_def, Finset.range_zero, Finset.sum_empty]

@[simp] theorem iteratedTikhonovFilter_succ (m : ℕ) (α lam : ℝ) :
    iteratedTikhonovFilter (m + 1) α lam =
      iteratedTikhonovFilter m α lam + α ^ m / (lam + α) ^ (m + 1) := by
  rw [iteratedTikhonovFilter_def, Finset.sum_range_succ, iteratedTikhonovFilter_def]

theorem iteratedTikhonovFilter_one (α lam : ℝ) :
    iteratedTikhonovFilter 1 α lam = (lam + α)⁻¹ := by simp [iteratedTikhonovFilter_def]

/-- Exact telescoping residual identity `1 - λ g_{m,α}(λ) = (α / (λ + α)) ^ m`. -/
theorem iteratedTikhonovFilter_residual (m : ℕ) {α lam : ℝ} (hne : lam + α ≠ 0) :
    1 - lam * iteratedTikhonovFilter m α lam = (α / (lam + α)) ^ m := by
  have htel : ∑ j ∈ Finset.range m, ((α / (lam + α)) ^ j - (α / (lam + α)) ^ (j + 1)) =
      1 - (α / (lam + α)) ^ m := by
    simpa [pow_zero] using Finset.sum_range_sub' (fun j ↦ (α / (lam + α)) ^ j) m
  have hterm : ∀ j : ℕ, (α / (lam + α)) ^ j - (α / (lam + α)) ^ (j + 1) =
      lam * (α ^ j / (lam + α) ^ (j + 1)) := fun j ↦ by
    rw [div_pow, div_pow, pow_succ, pow_succ]; field_simp [hne]; ring
  simp_rw [hterm, ← Finset.mul_sum] at htel
  change lam * iteratedTikhonovFilter m α lam = 1 - (α / (lam + α)) ^ m at htel
  linarith

/-- Continuity of `λ ↦ iteratedTikhonovFilter m α λ` on `[0, ∞)` for `α > 0`. -/
theorem continuousOn_iteratedTikhonovFilter_left (m : ℕ) {α : ℝ} (hα : 0 < α) :
    ContinuousOn (iteratedTikhonovFilter m α) (Set.Ici 0) := by
  induction m with
  | zero =>
      rw [show iteratedTikhonovFilter 0 α = fun _ ↦ (0 : ℝ) from
        funext (iteratedTikhonovFilter_zero α)]
      exact continuousOn_const
  | succ m ih =>
      rw [show iteratedTikhonovFilter (m + 1) α =
          fun t ↦ iteratedTikhonovFilter m α t + α ^ m / (t + α) ^ (m + 1) from
        funext fun t ↦ iteratedTikhonovFilter_succ m α t]
      exact ih.add (ContinuousOn.div₀ continuousOn_const (by fun_prop) fun t ht ↦
        pow_ne_zero _ (by linarith [Set.mem_Ici.mp ht]))

/-- Continuity of `α ↦ iteratedTikhonovFilter m α λ` on `(0, ∞)` for `λ ≥ 0`. -/
theorem continuousOn_iteratedTikhonovFilter_right (m : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ContinuousOn (fun α : ℝ ↦ iteratedTikhonovFilter m α lam) (Set.Ioi 0) := by
  induction m with
  | zero => simpa using continuousOn_const
  | succ m ih =>
      rw [show (fun α ↦ iteratedTikhonovFilter (m + 1) α lam) =
          fun α ↦ iteratedTikhonovFilter m α lam + α ^ m / (lam + α) ^ (m + 1) from
        funext fun α ↦ iteratedTikhonovFilter_succ m α lam]
      exact ih.add (ContinuousOn.div₀ (by fun_prop) (by fun_prop) fun α hα ↦
        pow_ne_zero _ (by linarith [Set.mem_Ioi.mp hα]))

/-- Order-`m` iterated Tikhonov instantiated as a `SpectralFilterFamily` of qualification `m`. -/
noncomputable def iteratedTikhonovFilterFamily (m : ℕ) (hm : 1 ≤ m) : SpectralFilterFamily where
  filter := iteratedTikhonovFilter m; qual := m; qual_pos := Nat.cast_pos.mpr hm
  stabConst := m; stabConst_nonneg := Nat.cast_nonneg m
  filtBound := 1; filtBound_nonneg := zero_le_one; resBound := 1; resBound_nonneg := zero_le_one
  qualConst := 1; qualConst_nonneg := zero_le_one
  abs_filter_le := fun {α lam} hα hlam ↦ by
    rw [iteratedTikhonovFilter_def, abs_of_nonneg (Finset.sum_nonneg fun j _ ↦
      div_nonneg (pow_nonneg hα.le j) (pow_nonneg (by linarith) _))]
    calc ∑ j ∈ Finset.range m, α ^ j / (lam + α) ^ (j + 1)
        ≤ ∑ _j ∈ Finset.range m, α⁻¹ := Finset.sum_le_sum fun j _ ↦
          (div_le_div_of_nonneg_left (pow_nonneg hα.le j) (pow_pos hα _)
            (pow_le_pow_left₀ hα.le (le_add_of_nonneg_left hlam) _)).trans_eq
            (by rw [pow_succ]; field_simp [hα.ne'])
      _ = (m : ℝ) / α := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  abs_mul_filter_le := fun {α lam} hα hlam ↦ by
    have hres := iteratedTikhonovFilter_residual m (by linarith : lam + α ≠ 0)
    have h0 : 0 ≤ (α / (lam + α)) ^ m := pow_nonneg (div_nonneg hα.le (by linarith)) m
    have h1 : (α / (lam + α)) ^ m ≤ 1 :=
      pow_le_one₀ (div_nonneg hα.le (by linarith)) ((div_le_one (by linarith)).mpr (by linarith))
    rw [show lam * iteratedTikhonovFilter m α lam = 1 - (α / (lam + α)) ^ m by linarith,
      abs_of_nonneg (by linarith)]; linarith
  abs_residual_le := fun {α lam} hα hlam ↦ by
    rw [iteratedTikhonovFilter_residual m (by linarith : lam + α ≠ 0), abs_of_nonneg
      (pow_nonneg (div_nonneg hα.le (by linarith)) m)]
    exact pow_le_one₀ (div_nonneg hα.le (by linarith))
      ((div_le_one (by linarith)).mpr (by linarith))
  rpow_mul_abs_residual_le := fun {α lam} hα hlam ↦ by
    rw [iteratedTikhonovFilter_residual m (by linarith : lam + α ≠ 0), abs_of_nonneg
      (pow_nonneg (div_nonneg hα.le (by linarith)) m), Real.rpow_natCast, Real.rpow_natCast,
      one_mul, div_pow, ← mul_div_assoc, mul_comm (lam ^ m) (α ^ m), mul_div_assoc, ← div_pow]
    exact mul_le_of_le_one_right (pow_nonneg hα.le m)
      (pow_le_one₀ (div_nonneg hlam (by linarith)) ((div_le_one (by linarith)).mpr (by linarith)))

@[simp] theorem iteratedTikhonovFilterFamily_filter (m : ℕ) (hm : 1 ≤ m) :
    (iteratedTikhonovFilterFamily m hm).filter = iteratedTikhonovFilter m := by rfl

@[simp] theorem iteratedTikhonovFilterFamily_qual (m : ℕ) (hm : 1 ≤ m) :
    (iteratedTikhonovFilterFamily m hm).qual = m := by rfl

@[simp] theorem iteratedTikhonovFilterFamily_stabConst (m : ℕ) (hm : 1 ≤ m) :
    (iteratedTikhonovFilterFamily m hm).stabConst = m := by rfl

@[simp] theorem iteratedTikhonovFilterFamily_filtBound (m : ℕ) (hm : 1 ≤ m) :
    (iteratedTikhonovFilterFamily m hm).filtBound = 1 := by rfl

@[simp] theorem iteratedTikhonovFilterFamily_resBound (m : ℕ) (hm : 1 ≤ m) :
    (iteratedTikhonovFilterFamily m hm).resBound = 1 := by rfl

@[simp] theorem iteratedTikhonovFilterFamily_qualConst (m : ℕ) (hm : 1 ≤ m) :
    (iteratedTikhonovFilterFamily m hm).qualConst = 1 := by rfl

section IteratedEquiv

variable {H₁ : Type u} {H₂ : Type v} {ι : Type w}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Closed-form `cfc` representation of `iteratedLavrentiev` for positive self-adjoint `A`. -/
theorem iteratedLavrentiev_eq_cfc {A : H₁ →L[ℝ] H₁} (hA : 0 ≤ A) {α : ℝ} (hα : 0 < α)
    (y : H₁) (m : ℕ) :
    iteratedLavrentiev A α y m = cfc (iteratedTikhonovFilter m α) A y := by
  have hsa := hA.isSelfAdjoint
  induction m with
  | zero => simp
  | succ m ih =>
      have hc_inv : ContinuousOn (fun t : ℝ ↦ (t + α)⁻¹) (spectrum ℝ A) :=
        ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ by linarith [spectrum_nonneg_of_nonneg hA ht]
      have hc_m : ContinuousOn (iteratedTikhonovFilter m α) (spectrum ℝ A) :=
        (continuousOn_iteratedTikhonovFilter_left m hα).mono
          fun t ht ↦ spectrum_nonneg_of_nonneg hA ht
      have hy1 : y + α • cfc (iteratedTikhonovFilter m α) A y =
          cfc (fun t : ℝ ↦ 1 + α * iteratedTikhonovFilter m α t) A y := by
        nth_rw 1 [show y = cfc (fun _ : ℝ ↦ (1 : ℝ)) A y by
          rw [cfc_const_one ℝ A hsa, one_apply_eq_self]]
        rw [← smul_apply, ← cfc_const_mul α (iteratedTikhonovFilter m α) A hc_m, ← add_apply,
          ← cfc_add A (fun _ : ℝ ↦ (1 : ℝ)) (fun t : ℝ ↦ α * iteratedTikhonovFilter m α t)
            continuousOn_const (continuousOn_const.mul hc_m)]
      rw [iteratedLavrentiev_succ, ih, hy1, ← mul_apply_eq_comp,
        ← cfc_mul (fun t : ℝ ↦ (t + α)⁻¹) (fun t : ℝ ↦ 1 + α * iteratedTikhonovFilter m α t) A
          hc_inv (continuousOn_const.add (continuousOn_const.mul hc_m))]
      congr 1; refine cfc_congr fun t ht ↦ ?_
      have hne : t + α ≠ 0 := by linarith [spectrum_nonneg_of_nonneg hA ht]
      calc (t + α)⁻¹ * (1 + α * iteratedTikhonovFilter m α t)
          = (t + α)⁻¹ + ∑ j ∈ Finset.range m, (t + α)⁻¹ * (α * (α ^ j / (t + α) ^ (j + 1))) := by
            rw [mul_add, mul_one, iteratedTikhonovFilter_def, Finset.mul_sum, Finset.mul_sum]
        _ = (t + α)⁻¹ + ∑ j ∈ Finset.range m, α ^ (j + 1) / (t + α) ^ (j + 2) := by
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [pow_succ, pow_succ]; field_simp [hne]; ring
        _ = iteratedTikhonovFilter (m + 1) α t := by
            rw [iteratedTikhonovFilter_def, Finset.sum_range_succ']
            simp only [pow_zero, zero_add, pow_one, one_div]
            rw [add_comm _ (t + α)⁻¹]

/-- `iteratedLavrentiev A α y m` agrees with `lavrentievSolution` for
`iteratedTikhonovFilterFamily`. -/
theorem iteratedLavrentiev_eq_lavrentievSolution {A : H₁ →L[ℝ] H₁} (hA : 0 ≤ A) {α : ℝ}
    (hα : 0 < α) (y : H₁) {m : ℕ} (hm : 1 ≤ m) :
    iteratedLavrentiev A α y m = lavrentievSolution (iteratedTikhonovFilterFamily m hm) A α y :=
  iteratedLavrentiev_eq_cfc hA hα y m

/-- Spectral `cfc` representation of `iteratedTikhonov T α y m`. -/
theorem iteratedTikhonov_eq_cfc (T : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) (y : H₂) (m : ℕ) :
    iteratedTikhonov T α y m = cfc (iteratedTikhonovFilter m α) (normalOp T) (T.adjoint y) := by
  rw [iteratedTikhonov_eq_iteratedLavrentiev T hα y m,
    iteratedLavrentiev_eq_cfc (nonneg_normalOp T) hα (T.adjoint y) m]

/-- Equivalence of `iteratedTikhonov` and `spectralFilterSolution` along any singular system. -/
theorem iteratedTikhonov_eq_spectralFilterSolution {T : H₁ →L[ℝ] H₂} {σ : ι → ℝ}
    {v : ι → H₁} {u : ι → H₂} (hS : T.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α)
    (y : H₂) {m : ℕ} (hm : 1 ≤ m) :
    iteratedTikhonov T α y m =
      spectralFilterSolution (iteratedTikhonovFilterFamily m hm) hS hα y := by
  have hc : ContinuousOn (iteratedTikhonovFilter m α) (spectrum ℝ (normalOp T)) :=
    (continuousOn_iteratedTikhonovFilter_left m hα).mono fun t ht ↦ spectrum_normalOp_nonneg T ht
  rw [iteratedTikhonov_eq_cfc T hα y m,
    spectralFilterSolution_eq_cfc (iteratedTikhonovFilterFamily m hm) hS hα hc y,
    iteratedTikhonovFilterFamily_filter]

/-- Order-1 `spectralFilterSolution` equals standard `tikhonovSolution`. -/
theorem spectralFilterSolution_tikhonov_eq_tikhonovSolution {T : H₁ →L[ℝ] H₂} {σ : ι → ℝ}
    {v : ι → H₁} {u : ι → H₂} (hS : T.IsSingularSystem σ v u) {α : ℝ} (hα : 0 < α) (y : H₂) :
    spectralFilterSolution (iteratedTikhonovFilterFamily 1 le_rfl) hS hα y =
      tikhonovSolution T α y := by
  rw [← iteratedTikhonov_eq_spectralFilterSolution hS hα y le_rfl,
    iteratedTikhonov_one_eq_tikhonovSolution]

end IteratedEquiv

end IteratedTikhonovFilter

section Showalter

/-- Showalter asymptotic regularization filter `g_α(λ) = (1 - e^{-λ/α}) / λ` (`α⁻¹` at `λ = 0`).
-/
noncomputable def showalterFilter (α lam : ℝ) : ℝ :=
  if lam = 0 then α⁻¹ else (1 - Real.exp (-lam / α)) / lam

/-- Definitional equation for `showalterFilter`. -/
theorem showalterFilter_def (α lam : ℝ) :
    showalterFilter α lam = if lam = 0 then α⁻¹ else (1 - Real.exp (-lam / α)) / lam := by rfl

@[simp] theorem showalterFilter_zero (α : ℝ) : showalterFilter α 0 = α⁻¹ :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp] theorem showalterFilter_of_ne_zero (α : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    showalterFilter α lam = (1 - Real.exp (-lam / α)) / lam :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hlam

private theorem hasDerivAt_neg_div_exp (α x : ℝ) :
    HasDerivAt (fun lam : ℝ ↦ Real.exp (-lam / α)) (-α⁻¹ * Real.exp (-x / α)) x := by
  have hlin : HasDerivAt (fun lam : ℝ ↦ -lam / α) (-α⁻¹) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).neg.div_const α
  simpa only [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (-x / α)).comp x hlin

/-- Continuity of `λ ↦ showalterFilter α λ` on all of `ℝ` for every `α : ℝ`. -/
theorem continuous_showalterFilter_left (α : ℝ) :
    Continuous (showalterFilter α) := by
  rw [continuous_iff_continuousAt]; intro lam
  by_cases h0 : lam = 0
  · subst h0
    have hd := hasDerivAt_neg_div_exp α 0
    rw [neg_zero, zero_div, Real.exp_zero, mul_one] at hd
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hd).neg
    rw [neg_neg] at h1
    have hneg : Tendsto (fun s : ℝ ↦ (1 - Real.exp (-s / α)) / s) (𝓝[≠] 0) (𝓝 α⁻¹) :=
      h1.congr' (by filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
                    simp only [slope_def_field, sub_zero, neg_zero, zero_div, Real.exp_zero]
                    field_simp [hs]; ring)
    have ht : Tendsto (showalterFilter α) (𝓝[≠] 0) (𝓝 α⁻¹) :=
      hneg.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs
                      exact (showalterFilter_of_ne_zero α hs).symm)
    rw [ContinuousAt, showalterFilter_zero, Metric.tendsto_nhds]; intro ε hε
    filter_upwards [eventually_nhdsWithin_iff.mp ((Metric.tendsto_nhds.mp ht) ε hε)] with s hs
    by_cases hs0 : s = 0
    · subst hs0; simp [hε]
    · exact hs hs0
  · have hcont : ContinuousAt (fun s : ℝ ↦ (1 - Real.exp (-s / α)) / s) lam :=
      ((continuous_const.sub ((continuous_id.neg.div_const α).rexp)).continuousAt).div
        continuousAt_id h0
    exact hcont.congr_of_eventuallyEq
      (by filter_upwards [eventually_ne_nhds h0] with s hs; exact showalterFilter_of_ne_zero α hs)

/-- Continuity of `α ↦ showalterFilter α λ` on `(0, ∞)` for every fixed `λ`. -/
theorem continuousOn_showalterFilter_right (lam : ℝ) :
    ContinuousOn (fun α : ℝ ↦ showalterFilter α lam) (Set.Ioi 0) := by
  by_cases h0 : lam = 0
  · subst h0; simp only [showalterFilter_zero]
    exact continuousOn_inv₀.mono fun α hα ↦ ne_of_gt (Set.mem_Ioi.mp hα)
  · simp only [showalterFilter_of_ne_zero _ h0]
    exact (continuousOn_const.sub (ContinuousOn.rexp (continuousOn_const.div continuousOn_id
      fun α hα ↦ ne_of_gt (Set.mem_Ioi.mp hα)))).div continuousOn_const (fun _ _ ↦ h0)

private lemma exp_neg_mul_rpow_le {u ν₀ : ℝ} (hu : 0 ≤ u) (hν₀ : 0 < ν₀) :
    u ^ ν₀ * Real.exp (-u) ≤ (ν₀ / Real.exp 1) ^ ν₀ := by
  have hrpow : (u / ν₀) ^ ν₀ ≤ Real.exp (u - ν₀) :=
    (Real.rpow_le_rpow (div_nonneg hu hν₀.le)
      (show u / ν₀ ≤ Real.exp (u / ν₀ - 1) by linarith [Real.add_one_le_exp (u / ν₀ - 1)])
      hν₀.le).trans_eq (by rw [← Real.exp_mul, show (u / ν₀ - 1) * ν₀ = u - ν₀ by field_simp])
  rw [Real.div_rpow hu hν₀.le, Real.exp_sub,
    div_le_div_iff₀ (Real.rpow_pos_of_pos hν₀ ν₀) (Real.exp_pos ν₀)] at hrpow
  rw [Real.exp_neg, Real.div_rpow hν₀.le (Real.exp_pos 1).le, ← Real.exp_mul, one_mul,
    ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos u) (Real.exp_pos ν₀)]
  exact hrpow.trans_eq (mul_comm _ _)

/-- Showalter asymptotic regularization instantiated as a `SpectralFilterFamily` of arbitrary
qualification `ν₀ > 0` with optimal qualification constant `(ν₀ / Real.exp 1) ^ ν₀`. -/
noncomputable def showalterFilterFamily (ν₀ : ℝ) (hν₀ : 0 < ν₀) : SpectralFilterFamily where
  filter := showalterFilter; qual := ν₀; qual_pos := hν₀
  stabConst := 1; stabConst_nonneg := zero_le_one; filtBound := 1; filtBound_nonneg := zero_le_one
  resBound := 1; resBound_nonneg := zero_le_one
  qualConst := (ν₀ / Real.exp 1) ^ ν₀; qualConst_nonneg := by positivity
  abs_filter_le := fun {α lam} hα hlam ↦ by
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · rw [showalterFilter_zero, abs_of_pos (inv_pos.mpr hα), one_div]
    · rw [showalterFilter_of_ne_zero α hlam_pos.ne']
      have hle : 1 - Real.exp (-lam / α) ≤ lam / α := by
        linarith [Real.add_one_le_exp (-lam / α), show -lam / α = -(lam / α) by ring]
      have hge : 0 ≤ 1 - Real.exp (-lam / α) := by
        linarith [Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) hα.le)]
      rw [abs_of_nonneg (div_nonneg hge hlam_pos.le), div_le_iff₀ hlam_pos]
      exact hle.trans_eq (by ring)
  abs_mul_filter_le := fun {α lam} hα hlam ↦ by
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · rw [zero_mul, abs_zero]; exact zero_le_one
    · rw [showalterFilter_of_ne_zero α hlam_pos.ne', mul_div_cancel₀ _ hlam_pos.ne']
      have h0 := Real.exp_pos (-lam / α)
      have h1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) hα.le)
      rw [abs_of_nonneg (by linarith)]; linarith
  abs_residual_le := fun {α lam} hα hlam ↦ by
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · rw [zero_mul, sub_zero, abs_one]
    · rw [showalterFilter_of_ne_zero α hlam_pos.ne', mul_div_cancel₀ _ hlam_pos.ne',
        sub_sub_cancel, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) hα.le)
  rpow_mul_abs_residual_le := fun {α lam} hα hlam ↦ by
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · rw [Real.zero_rpow hν₀.ne', zero_mul]
      exact mul_nonneg (Real.rpow_nonneg (div_nonneg hν₀.le (Real.exp_pos 1).le) _)
        (Real.rpow_nonneg hα.le _)
    · rw [showalterFilter_of_ne_zero α hlam_pos.ne', mul_div_cancel₀ _ hlam_pos.ne',
        sub_sub_cancel, abs_of_pos (Real.exp_pos _)]
      set u : ℝ := lam / α
      have hstep := exp_neg_mul_rpow_le (div_nonneg hlam hα.le) hν₀
      have hlam_eq : lam = α * u := (mul_div_cancel₀ lam hα.ne').symm
      rw [show -lam / α = -u by simp only [u]; ring]
      nth_rw 1 [hlam_eq]; rw [Real.mul_rpow hα.le (div_nonneg hlam hα.le)]
      calc α ^ ν₀ * u ^ ν₀ * Real.exp (-u) = α ^ ν₀ * (u ^ ν₀ * Real.exp (-u)) := by ring
        _ ≤ α ^ ν₀ * (ν₀ / Real.exp 1) ^ ν₀ := by gcongr
        _ = (ν₀ / Real.exp 1) ^ ν₀ * α ^ ν₀ := mul_comm _ _

@[simp] theorem showalterFilterFamily_filter (ν₀ : ℝ) (hν₀ : 0 < ν₀) :
    (showalterFilterFamily ν₀ hν₀).filter = showalterFilter := by rfl

@[simp] theorem showalterFilterFamily_qual (ν₀ : ℝ) (hν₀ : 0 < ν₀) :
    (showalterFilterFamily ν₀ hν₀).qual = ν₀ := by rfl

@[simp] theorem showalterFilterFamily_stabConst (ν₀ : ℝ) (hν₀ : 0 < ν₀) :
    (showalterFilterFamily ν₀ hν₀).stabConst = 1 := by rfl

@[simp] theorem showalterFilterFamily_filtBound (ν₀ : ℝ) (hν₀ : 0 < ν₀) :
    (showalterFilterFamily ν₀ hν₀).filtBound = 1 := by rfl

@[simp] theorem showalterFilterFamily_resBound (ν₀ : ℝ) (hν₀ : 0 < ν₀) :
    (showalterFilterFamily ν₀ hν₀).resBound = 1 := by rfl

@[simp] theorem showalterFilterFamily_qualConst (ν₀ : ℝ) (hν₀ : 0 < ν₀) :
    (showalterFilterFamily ν₀ hν₀).qualConst = (ν₀ / Real.exp 1) ^ ν₀ := by rfl

section ShowalterODE

variable {H₁ : Type u} {H₂ : Type v} {ι : Type w}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

private noncomputable def showalterKernel (t lam : ℝ) : ℝ :=
  if lam = 0 then t else (1 - Real.exp (-t * lam)) / lam

private theorem continuous_showalterKernel (t : ℝ) : Continuous (showalterKernel t) := by
  by_cases ht : t = 0
  · subst ht
    rw [show showalterKernel 0 = fun _ ↦ 0 from funext fun lam ↦ by
      dsimp [showalterKernel]; split_ifs <;> simp]
    exact continuous_zero
  · rw [show showalterKernel t = showalterFilter t⁻¹ from funext fun lam ↦ by
      dsimp [showalterKernel]; by_cases hlam : lam = 0 <;>
        simp [hlam, inv_inv, div_eq_mul_inv, mul_comm]]
    exact continuous_showalterFilter_left t⁻¹

private theorem hasDerivAt_neg_mul_exp (t lam : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-s * lam)) (-lam * Real.exp (-t * lam)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -s * lam) (-lam) t := by
    simpa using (hasDerivAt_id t).neg.mul_const lam
  simpa only [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (-t * lam)).comp t hlin

private theorem hasDerivAt_showalterKernel (t lam : ℝ) :
    HasDerivAt (fun s : ℝ ↦ showalterKernel s lam) (Real.exp (-t * lam)) t := by
  by_cases h0 : lam = 0
  · subst h0; simp only [showalterKernel, ite_true, mul_zero, Real.exp_zero]; exact hasDerivAt_id t
  · rw [show (fun s : ℝ ↦ showalterKernel s lam) = fun s : ℝ ↦ (1 - Real.exp (-s * lam)) / lam
        from funext fun s ↦ ite_eq_right_iff.mpr fun h ↦ absurd h h0]
    have hdiv := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_neg_mul_exp t lam)).div_const lam
    simpa only [Pi.sub_apply, zero_sub, neg_mul, neg_neg, mul_div_cancel_left₀ _ h0] using hdiv

/-- Showalter gradient-flow trajectory `x(t)` solving `x'(t) = T^*(y - T x(t))`. -/
noncomputable def showalterFlow (T : H₁ →L[ℝ] H₂) (y : H₂) (t : ℝ) : H₁ :=
  cfc (fun lam : ℝ ↦ if lam = 0 then t else (1 - Real.exp (-t * lam)) / lam)
    (normalOp T) (T.adjoint y)

/-- Definitional equation for `showalterFlow`. -/
theorem showalterFlow_def (T : H₁ →L[ℝ] H₂) (y : H₂) (t : ℝ) :
    showalterFlow T y t =
      cfc (fun lam : ℝ ↦ if lam = 0 then t else (1 - Real.exp (-t * lam)) / lam)
        (normalOp T) (T.adjoint y) := by rfl

/-- Evaluation at `t = α⁻¹` recovers the `cfc` Showalter filter solution. -/
theorem showalterFlow_inv_eq_cfc (T : H₁ →L[ℝ] H₂) (y : H₂) {α : ℝ} (_hα : 0 < α) :
    showalterFlow T y α⁻¹ = cfc (showalterFilter α) (normalOp T) (T.adjoint y) := by
  rw [showalterFlow_def]; congr 1; refine cfc_congr fun lam _ ↦ ?_
  by_cases h0 : lam = 0 <;> simp [h0, div_eq_mul_inv, mul_comm]

/-- Evaluation at `t = α⁻¹` equals `spectralFilterSolution` for `showalterFilterFamily`. -/
theorem showalterFlow_inv_eq_spectralFilterSolution {T : H₁ →L[ℝ] H₂} {σ : ι → ℝ}
    {v : ι → H₁} {u : ι → H₂} (hS : T.IsSingularSystem σ v u)
    (y : H₂) {α : ℝ} (hα : 0 < α) (ν₀ : ℝ) (hν₀ : 0 < ν₀) :
    showalterFlow T y α⁻¹ = spectralFilterSolution (showalterFilterFamily ν₀ hν₀) hS hα y := by
  rw [showalterFlow_inv_eq_cfc T y hα,
    spectralFilterSolution_eq_cfc (showalterFilterFamily ν₀ hν₀) hS hα
      (continuous_showalterFilter_left α).continuousOn y]; rfl

/-- Showalter gradient-flow ODE: for every `t : ℝ`,
`d/dt (showalterFlow T y t) = T.adjoint (y - T (showalterFlow T y t))`. -/
theorem hasDerivAt_showalterFlow (T : H₁ →L[ℝ] H₂) (y : H₂) (t : ℝ) :
    HasDerivAt (showalterFlow T y) (T.adjoint (y - T (showalterFlow T y t))) t := by
  have hsa := isSelfAdjoint_normalOp T
  have hflow_eq : ∀ s : ℝ, showalterFlow T y s =
    cfc (showalterKernel s) (normalOp T) (T.adjoint y) :=
    fun s ↦ showalterFlow_def T y s
  have hrhs : T.adjoint (y - T (showalterFlow T y t)) =
      cfc (fun lam : ℝ ↦ Real.exp (-t * lam)) (normalOp T) (T.adjoint y) := by
    have hmul : normalOp T * cfc (showalterKernel t) (normalOp T) =
        cfc (fun lam : ℝ ↦ lam * showalterKernel t lam) (normalOp T) := by
      nth_rw 1 [← cfc_id' ℝ (normalOp T) hsa]
      exact (cfc_mul (fun lam : ℝ ↦ lam) (showalterKernel t) (normalOp T) (by fun_prop)
        (continuous_showalterKernel t).continuousOn).symm
    rw [map_sub, hflow_eq t, ← normalOp_apply T, ← mul_apply_eq_comp, hmul]
    nth_rw 1 [show T.adjoint y = cfc (fun _ : ℝ ↦ (1 : ℝ)) (normalOp T) (T.adjoint y) by
      rw [cfc_const_one ℝ (normalOp T) hsa, one_apply_eq_self]]
    rw [← sub_apply, ← cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun lam : ℝ ↦ lam * showalterKernel t lam)
        (normalOp T) continuousOn_const
        (continuousOn_id.mul (continuous_showalterKernel t).continuousOn)]
    congr 1; refine cfc_congr fun lam _ ↦ ?_
    by_cases h0 : lam = 0 <;> simp [showalterKernel, h0, mul_div_cancel₀]
  rw [hrhs, hasDerivAt_iff_tendsto_slope_zero]
  set M : ℝ := ‖T‖ ^ 2 * Real.exp ((|t| + 1) * ‖T‖ ^ 2) * ‖T.adjoint y‖
  have hbound : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      ‖h⁻¹ • (showalterFlow T y (t + h) - showalterFlow T y t) -
        cfc (fun lam : ℝ ↦ Real.exp (-t * lam)) (normalOp T) (T.adjoint y)‖ ≤ M * |h| := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 zero_lt_one), self_mem_nhdsWithin]
      with h hh_ball (hh0 : h ≠ 0)
    have hh1 : |h| ≤ 1 := (mem_ball_zero_iff.mp hh_ball).le
    have hc_th : ContinuousOn (showalterKernel (t + h)) (spectrum ℝ (normalOp T)) :=
      (continuous_showalterKernel (t + h)).continuousOn
    have hc_t : ContinuousOn (showalterKernel t) (spectrum ℝ (normalOp T)) :=
      (continuous_showalterKernel t).continuousOn
    have hdiff_op : h⁻¹ • (showalterFlow T y (t + h) - showalterFlow T y t) -
        cfc (fun lam : ℝ ↦ Real.exp (-t * lam)) (normalOp T) (T.adjoint y) =
        cfc (fun lam : ℝ ↦ (showalterKernel (t + h) lam - showalterKernel t lam) / h -
          Real.exp (-t * lam)) (normalOp T) (T.adjoint y) := by
      rw [hflow_eq (t + h), hflow_eq t, ← sub_apply,
        ← cfc_sub (showalterKernel (t + h)) (showalterKernel t) (normalOp T) hc_th hc_t,
        ← smul_apply, ← cfc_const_mul h⁻¹
          (fun lam ↦ showalterKernel (t + h) lam - showalterKernel t lam) (normalOp T)
          (hc_th.sub hc_t),
        ← sub_apply, ← cfc_sub
          (fun lam ↦ h⁻¹ * (showalterKernel (t + h) lam - showalterKernel t lam))
          (fun lam ↦ Real.exp (-t * lam)) (normalOp T)
          (continuousOn_const.mul (hc_th.sub hc_t)) (by fun_prop)]
      congr 1; refine cfc_congr fun lam _ ↦ ?_; ring
    rw [hdiff_op]
    have hcfc_le : ‖cfc (fun lam : ℝ ↦ (showalterKernel (t + h) lam - showalterKernel t lam) / h -
        Real.exp (-t * lam)) (normalOp T)‖ ≤ ‖T‖ ^ 2 * Real.exp ((|t| + 1) * ‖T‖ ^ 2) * |h| := by
      refine norm_cfc_le (by positivity) fun lam hlam ↦ ?_
      have hlam0 := spectrum_normalOp_nonneg T hlam
      have hlam_le := spectrum_normalOp_le T hlam
      have huIcc : Convex ℝ (Set.uIcc t (t + h)) := convex_uIcc _ _
      have huIcc_sub : Set.uIcc t (t + h) ⊆ Set.Icc (t - 1) (t + 1) := by
        have hab := abs_le.mp hh1
        exact Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      have hderiv_diff : ∀ s ∈ Set.uIcc t (t + h), ‖Real.exp (-s * lam) - Real.exp (-t * lam)‖ ≤
          ‖T‖ ^ 2 * Real.exp ((|t| + 1) * ‖T‖ ^ 2) * |h| := fun s hs ↦ by
        have hmvt := huIcc.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun r _ ↦ (hasDerivAt_neg_mul_exp r lam).hasDerivWithinAt) (fun r hr ↦ by
            have hr_le : -r ≤ |t| + 1 := by linarith [(huIcc_sub hr).1, neg_le_abs t]
            have hexp : -r * lam ≤ (|t| + 1) * ‖T‖ ^ 2 :=
              mul_le_mul hr_le hlam_le hlam0 (by positivity)
            rw [norm_mul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hlam0,
              Real.norm_of_nonneg (Real.exp_pos _).le]
            exact mul_le_mul hlam_le (Real.exp_le_exp.mpr hexp)
              (Real.exp_pos _).le (sq_nonneg _)) Set.left_mem_uIcc hs
        have hst : ‖s - t‖ ≤ |h| := by
          rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [Real.norm_eq_abs, abs_le] <;>
            constructor <;> linarith [le_abs_self h, neg_le_abs h]
        exact hmvt.trans (mul_le_mul_of_nonneg_left hst (by positivity))
      have hmvt_k := huIcc.norm_image_sub_le_of_norm_hasDerivWithin_le'
        (fun s _ ↦ (hasDerivAt_showalterKernel s lam).hasDerivWithinAt)
        hderiv_diff Set.left_mem_uIcc Set.right_mem_uIcc
      simp_rw [show t + h - t = h by ring, smul_eq_mul, Real.norm_eq_abs] at hmvt_k
      have hdiv : |(showalterKernel (t + h) lam - showalterKernel t lam) / h -
          Real.exp (-t * lam)| =
          |(showalterKernel (t +
            h) lam - showalterKernel t lam - h * Real.exp (-t * lam)) / h| := by
        congr 1; field_simp [hh0]
      rw [Real.norm_eq_abs, hdiv, abs_div, div_le_iff₀ (abs_pos.mpr hh0)]
      exact hmvt_k.trans_eq (by ring)
    exact (ContinuousLinearMap.le_opNorm _ (T.adjoint y)).trans
      ((mul_le_mul_of_nonneg_right hcfc_le (norm_nonneg _)).trans_eq (by simp only [M]; ring))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero_norm' (by filter_upwards [hbound] with h hh; simpa [Real.norm_eq_abs] using hh)
    (by simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := {0}ᶜ)
      (continuous_abs.tendsto 0)).const_mul M)

/-- Showalter gradient-flow ODE specialized at `t = α⁻¹` (`0 < α`). -/
theorem hasDerivAt_showalterFlow_inv (T : H₁ →L[ℝ] H₂) (y : H₂) {α : ℝ} (_hα : 0 < α) :
    HasDerivAt (showalterFlow T y) (T.adjoint (y - T (showalterFlow T y α⁻¹))) α⁻¹ :=
  hasDerivAt_showalterFlow T y α⁻¹

end ShowalterODE

end Showalter

/-! ### 3. A Priori Optimal Hölder Convergence Rates -/

section APrioriRates

variable {H₁ : Type u} {H₂ : Type v} {ι : Type w}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Every source element `normalOpPow T ν w` with `ν > 0` lies in `(ker T)ᗮ`. -/
theorem normalOpPow_ker_orthogonal (T : H₁ →L[ℝ] H₂) {ν : ℝ} (hν : 0 < ν) (w : H₁) :
    normalOpPow T ν w ∈ (LinearMap.ker (T : H₁ →ₗ[ℝ] H₂))ᗮ := by
  rw [Submodule.mem_orthogonal]; intro z hz
  have hTz : T z = 0 := LinearMap.mem_ker.mp hz
  have hpow_z : normalOpPow T ν z = 0 := by
    rcases le_or_gt ν (1 / 2) with hle | hgt
    · have hi := norm_normalOpPow_le_interpolation T hν hle z
      rw [hTz, norm_zero, Real.zero_rpow (by positivity), zero_mul] at hi
      exact norm_eq_zero.mp (le_antisymm hi (norm_nonneg _))
    · have hhalf : normalOpPow T (1 / 2) z = 0 := by
        have hi := norm_normalOpPow_le_interpolation T (by norm_num) le_rfl z
        rw [hTz, norm_zero, Real.zero_rpow (by norm_num), zero_mul] at hi
        exact norm_eq_zero.mp (le_antisymm hi (norm_nonneg _))
      have hadd := normalOpPow_add T (sub_pos.mpr hgt) (by norm_num : (0 : ℝ) < 1 / 2)
      rw [sub_add_cancel] at hadd
      rw [← hadd, mul_apply_eq_comp, hhalf, map_zero]
  rw [← ContinuousLinearMap.adjoint_inner_left, (isSelfAdjoint_normalOpPow T ν).adjoint_eq,
    hpow_z, inner_zero_left]

private theorem inner_right_normalOpPow {T : H₁ →L[ℝ] H₂} {σ : ι → ℝ} {v : ι → H₁} {u : ι → H₂}
    (hS : T.IsSingularSystem σ v u) {ν : ℝ} (hν : 0 < ν) (w : H₁) (i : ι) :
    ⟪v i, normalOpPow T ν w⟫_ℝ = (σ i ^ 2) ^ ν * ⟪v i, w⟫_ℝ := by
  have hv_ne : v i ≠ 0 := fun h0 ↦ by
    have hn := hS.orthonormal_right.norm_eq_one i; rw [h0, norm_zero] at hn; norm_num at hn
  have heig : normalOp T (v i) = (σ i ^ 2) • v i := by
    rw [normalOp_def]; simpa only [RCLike.ofReal_real_eq_id, id_eq] using hS.gram_right i
  have hpow_v : normalOpPow T ν (v i) = ((σ i ^ 2) ^ ν) • v i := by
    rw [normalOpPow_eq_cfc]
    exact cfc_apply_of_eigenvector (isSelfAdjoint_normalOp T)
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hν.le) hv_ne heig
  rw [← ContinuousLinearMap.adjoint_inner_left, (isSelfAdjoint_normalOpPow T ν).adjoint_eq,
    hpow_v, real_inner_smul_left]

/-- Convergent right-singular series expansion of the exact-data regularization bias. -/
theorem hasSum_spectralFilter_bias {T : H₁ →L[ℝ] H₂} {σ : ι → ℝ}
    {v : ι → H₁} {u : ι → H₂} (G : SpectralFilterFamily) (hS : T.IsSingularSystem σ v u)
    {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) (w : H₁) :
    HasSum (fun i ↦ (-((1 - σ i ^ 2 * G.filter α (σ i ^ 2)) * (σ i ^ 2) ^ ν) * ⟪v i, w⟫_ℝ) •
      v i) (spectralFilterSolution G hS hα (T (normalOpPow T ν w)) - normalOpPow T ν w) := by
  have hsub := (hasSum_spectralFilterSolution_exact G hS hα (normalOpPow T ν w)).sub
    (hS.hasSum_of_mem_ker_orthogonal (normalOpPow_ker_orthogonal T hν w))
  have hfg : (fun i ↦ ((σ i ^ 2 * G.filter α (σ i ^ 2)) * ⟪v i, normalOpPow T ν w⟫_ℝ) • v i -
        ⟪v i, normalOpPow T ν w⟫_ℝ • v i) =
      fun i ↦ (-((1 - σ i ^ 2 * G.filter α (σ i ^ 2)) * (σ i ^ 2) ^ ν) * ⟪v i, w⟫_ℝ) • v i := by
    ext i; rw [← sub_smul, inner_right_normalOpPow hS hν w i]; congr 1; ring
  rwa [hfg] at hsub

/-- Exact-data bias bound for a qualification-`G.qual` spectral filter under the Hölder source
condition `x_exact = normalOpPow T ν w` (`‖w‖ ≤ ρ`, `0 < ν ≤ G.qual`). -/
theorem spectralFilter_exact_sub_norm_le (G : SpectralFilterFamily)
    {T : H₁ →L[ℝ] H₂} {σ : ι → ℝ} {v : ι → H₁} {u : ι → H₂}
    (hS : T.IsSingularSystem σ v u) {α ν ρ : ℝ}
    (hα : 0 < α) (hν₀ : 0 < ν) (hνq : ν ≤ G.qual)
    {w x_exact : H₁} (hw : ‖w‖ ≤ ρ) (hsrc : x_exact = normalOpPow T ν w) :
    ‖spectralFilterSolution G hS hα (T x_exact) - x_exact‖ ≤
      (G.qualConst ^ (ν / G.qual) * G.resBound ^ (1 - ν / G.qual)) * α ^ ν * ρ := by
  subst hsrc
  set Cq : ℝ := G.qualConst ^ (ν / G.qual) * G.resBound ^ (1 - ν / G.qual)
  have h1mθ : 0 ≤ 1 - ν / G.qual := sub_nonneg.mpr ((div_le_one G.qual_pos).mpr hνq)
  have hCq_nn : 0 ≤ Cq :=
    mul_nonneg (Real.rpow_nonneg G.qualConst_nonneg _) (Real.rpow_nonneg G.resBound_nonneg _)
  have hρ : 0 ≤ ρ := (norm_nonneg w).trans hw
  refine (norm_le_mul_of_hasSum_orthonormal hS.orthonormal_right (mul_nonneg hCq_nn
    (Real.rpow_nonneg hα.le _)) hρ (fun i ↦ ?_) (summable_sq_inner hS.orthonormal_right w)
    ((tsum_norm_sq_inner_right_le hS w).trans (pow_le_pow_left₀ (norm_nonneg w) hw 2))
    (hasSum_spectralFilter_bias G hS hα hν₀ w)).trans_eq (by ring)
  rw [abs_neg, abs_mul, abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _), mul_comm]
  exact G.rpow_mul_abs_residual_le_of_le hα (sq_nonneg _) hν₀ hνq

private theorem rpow_ratio_mul_eq' {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a / b) ^ p * b = b ^ (1 - p) * a ^ p := by
  rw [Real.div_rpow ha.le hb.le, div_eq_mul_inv, ← Real.rpow_neg hb.le, mul_assoc,
    show b ^ (-p) * b = b ^ (1 - p) by
      nth_rw 2 [← Real.rpow_one b]; rw [← Real.rpow_add hb, sub_eq_neg_add], mul_comm]

private theorem rpow_ratio_mul_rho' {δ ρ p : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (hp : 0 < p) :
    (δ / ρ) ^ (2 * p / (2 * p + 1)) * ρ =
      ρ ^ (1 / (2 * p + 1)) * δ ^ (2 * p / (2 * p + 1)) := by
  have hden : 2 * p + 1 ≠ 0 := by positivity
  rw [rpow_ratio_mul_eq' hδ hρ]; congr 2; field_simp; ring

private theorem rpow_inv_ratio_mul_delta' {ρ δ p : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hp : 0 < p) :
    (ρ / δ) ^ (1 / (2 * p + 1)) * δ =
      ρ ^ (1 / (2 * p + 1)) * δ ^ (2 * p / (2 * p + 1)) := by
  have hden : 2 * p + 1 ≠ 0 := by positivity
  rw [rpow_ratio_mul_eq' hρ hδ, mul_comm]; congr 2; field_simp; ring

/-- Optimal Hölder convergence rate for any `SpectralFilterFamily` under two-sided parameter
bounds `c₁ (δ/ρ)^{2/(2ν+1)} ≤ α ≤ c₂ (δ/ρ)^{2/(2ν+1)}` (`0 < ν ≤ G.qual`). -/
theorem spectralFilter_holderSource_optimalRate_of_bounds (G : SpectralFilterFamily)
    {T : H₁ →L[ℝ] H₂} {σ : ι → ℝ} {v : ι → H₁} {u : ι → H₂}
    (hS : T.IsSingularSystem σ v u) {ν ρ δ α c₁ c₂ : ℝ}
    (hν₀ : 0 < ν) (hνq : ν ≤ G.qual) (hρ : 0 < ρ) (hδ : 0 < δ) (hc₁ : 0 < c₁)
    (hα_lo : c₁ * (δ / ρ) ^ (2 / (2 * ν + 1)) ≤ α)
    (hα_hi : α ≤ c₂ * (δ / ρ) ^ (2 / (2 * ν + 1)))
    {w x_exact : H₁} (hw : ‖w‖ ≤ ρ) (hsrc : x_exact = normalOpPow T ν w)
    {yδ : H₂} (hyδ : ‖yδ - T x_exact‖ ≤ δ) :
    ‖spectralFilterSolution G hS
        (lt_of_lt_of_le (mul_pos hc₁ (Real.rpow_pos_of_pos (div_pos hδ hρ) _)) hα_lo) yδ -
        x_exact‖ ≤
      ((G.qualConst ^ (ν / G.qual) * G.resBound ^ (1 - ν / G.qual)) * c₂ ^ ν +
          Real.sqrt (G.stabConst * G.filtBound) / Real.sqrt c₁) *
        ρ ^ (1 / (2 * ν + 1)) * δ ^ (2 * ν / (2 * ν + 1)) := by
  have hpow_pos : 0 < (δ / ρ) ^ (2 / (2 * ν + 1)) := Real.rpow_pos_of_pos (div_pos hδ hρ) _
  have hα_pos : 0 < α := lt_of_lt_of_le (mul_pos hc₁ hpow_pos) hα_lo
  have hc₂ : 0 < c₂ := by nlinarith
  set Cq : ℝ := G.qualConst ^ (ν / G.qual) * G.resBound ^ (1 - ν / G.qual)
  set Cs : ℝ := Real.sqrt (G.stabConst * G.filtBound)
  have hCq_nn : 0 ≤ Cq :=
    mul_nonneg (Real.rpow_nonneg G.qualConst_nonneg _) (Real.rpow_nonneg G.resBound_nonneg _)
  have hdecomp : ‖spectralFilterSolution G hS hα_pos yδ - x_exact‖ ≤
      ‖spectralFilterSolution G hS hα_pos (T x_exact) - x_exact‖ +
        ‖spectralFilterRegOp G hS hα_pos (yδ - T x_exact)‖ :=
    (congrArg norm (by simp only [spectralFilterSolution_def, map_sub]; abel)).trans_le
      (norm_add_le _ _)
  have hbias_α : α ^ ν ≤ c₂ ^ ν * (δ / ρ) ^ (2 * ν / (2 * ν + 1)) :=
    (Real.rpow_le_rpow hα_pos.le hα_hi hν₀.le).trans_eq (by
      rw [Real.mul_rpow hc₂.le (Real.rpow_nonneg (div_pos hδ hρ).le _),
        ← Real.rpow_mul (div_pos hδ hρ).le, show (2 / (2 * ν + 1)) * ν = 2 * ν / (2 * ν + 1) by
          ring])
  have hbias : ‖spectralFilterSolution G hS hα_pos (T x_exact) - x_exact‖ ≤
      (Cq * c₂ ^ ν) * ρ ^ (1 / (2 * ν + 1)) * δ ^ (2 * ν / (2 * ν + 1)) := by
    calc ‖spectralFilterSolution G hS hα_pos (T x_exact) - x_exact‖
        ≤ Cq * α ^ ν * ρ := spectralFilter_exact_sub_norm_le G hS hα_pos hν₀ hνq hw hsrc
      _ ≤ Cq * (c₂ ^ ν * (δ / ρ) ^ (2 * ν / (2 * ν + 1))) * ρ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbias_α hCq_nn) hρ.le
      _ = (Cq * c₂ ^ ν) * ((δ / ρ) ^ (2 * ν / (2 * ν + 1)) * ρ) := by ring
      _ = (Cq * c₂ ^ ν) * ρ ^ (1 / (2 * ν + 1)) * δ ^ (2 * ν / (2 * ν + 1)) := by
          rw [rpow_ratio_mul_rho' hδ hρ hν₀]; ring
  have hsqrt_lo : Real.sqrt c₁ * (δ / ρ) ^ (1 / (2 * ν + 1)) ≤ Real.sqrt α :=
    (Real.sqrt_le_sqrt hα_lo).trans_eq' (by
      rw [Real.sqrt_mul hc₁.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (div_pos hδ hρ).le,
        show (2 / (2 * ν + 1)) * (1 / 2) = 1 / (2 * ν + 1) by ring])
  have hinv_le : Cs / Real.sqrt α ≤ (Cs / Real.sqrt c₁) * (ρ / δ) ^ (1 / (2 * ν + 1)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((inv_anti₀ (by positivity) hsqrt_lo).trans_eq ?_)
      (Real.sqrt_nonneg _)
    rw [mul_inv, ← Real.inv_rpow (div_pos hδ hρ).le, inv_div]
  have hnoise : ‖spectralFilterRegOp G hS hα_pos (yδ - T x_exact)‖ ≤
      (Cs / Real.sqrt c₁) * ρ ^ (1 / (2 * ν + 1)) * δ ^ (2 * ν / (2 * ν + 1)) :=
    ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (spectralFilter_opNorm_le G hS hα_pos) hyδ (norm_nonneg _) (by positivity))).trans
      ((mul_le_mul_of_nonneg_right hinv_le hδ.le).trans_eq
        (by rw [mul_assoc, rpow_inv_ratio_mul_delta' hρ hδ hν₀, mul_assoc]))
  linarith

/-- Optimal Hölder convergence rate `O(ρ^{1/(2ν+1)} δ^{2ν/(2ν+1)})` for any `SpectralFilterFamily`
under source condition `x_exact = normalOpPow T ν w` (`0 < ν ≤ G.qual`) with
`α = (δ / ρ) ^ (2 / (2 * ν + 1))`. -/
theorem spectralFilter_holderSource_optimalRate (G : SpectralFilterFamily)
    {T : H₁ →L[ℝ] H₂} {σ : ι → ℝ} {v : ι → H₁} {u : ι → H₂}
    (hS : T.IsSingularSystem σ v u) {ν ρ δ α : ℝ}
    (hν₀ : 0 < ν) (hνq : ν ≤ G.qual) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hα : α = (δ / ρ) ^ (2 / (2 * ν + 1)))
    {w x_exact : H₁} (hw : ‖w‖ ≤ ρ) (hsrc : x_exact = normalOpPow T ν w)
    {yδ : H₂} (hyδ : ‖yδ - T x_exact‖ ≤ δ) :
    ‖spectralFilterSolution G hS (hα ▸ Real.rpow_pos_of_pos (div_pos hδ hρ) _) yδ - x_exact‖ ≤
      ((G.qualConst ^ (ν / G.qual) * G.resBound ^ (1 - ν / G.qual)) +
          Real.sqrt (G.stabConst * G.filtBound)) *
        ρ ^ (1 / (2 * ν + 1)) * δ ^ (2 * ν / (2 * ν + 1)) := by
  subst hα
  simpa using spectralFilter_holderSource_optimalRate_of_bounds G hS (c₁ := 1) (c₂ := 1)
    hν₀ hνq hρ hδ zero_lt_one (by rw [one_mul]) (by rw [one_mul]) hw hsrc hyδ

end APrioriRates


end

end PaperLib.LinearAlgebra.CohnWeyrRegularization
