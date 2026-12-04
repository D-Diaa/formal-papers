module

public import PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse
public import PaperLib.NumericalAnalysis.PolyhedralFEM.Mesh

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Polyhedral $H^1$ Trace and Polynomial Inverse Inequalities

Establishes the Rellich--Payne $H^1(K)$ face trace inequality and scale-invariant polynomial
gradient and face trace inverse inequalities on shape-regular cells of a conforming polyhedral
mesh $\mathcal{T} = (\mathcal{M}, \mathcal{E})$ in $\mathbb{R}^d$ ($d \ge 1$) under standard Lean
axioms:

* **Polyhedral Rellich--Payne $H^1(K)$ face trace inequality**: for any cell $K \in \mathcal{M}$
  containing an open Euclidean ball $B(x_K, \rho h_K) \subseteq K$ ($\rho > 0$), any face
  $\sigma \in \mathcal{E}_K$, and any $\varphi \in C^1(\mathbb{R}^d; \mathbb{R})$,
  $$\int_\sigma |\varphi(y)|^2\,d\mathcal{H}^{d-1}(y)
    \le \frac{d + 1}{\rho}\, h_K^{-1} \int_K |\varphi(x)|^2\,dx
      + \frac{1}{\rho}\, h_K \int_K \|D\varphi(x)\|^2\,dx,$$
  together with the direct corollary under `PolyhedralMesh.IsShapeRegular`.
* **Scale-invariant polynomial gradient and face trace inverse inequalities**: for every spatial
  dimension $d \ge 1$, shape-regularity parameter $\rho > 0$, and polynomial degree
  $m \in \mathbb{N}$, there exist constants $C_{\mathrm{inv}}(d, \rho, m) > 0$ and
  $C_{\mathrm{tr}}(d, \rho, m) > 0$ independent of $K$ and $h_K$ such that for every
  $q \in \mathcal{P}_m(\mathbb{R}^d)$,
  $$\int_K \|Dq(x)\|^2\,dx \le C_{\mathrm{inv}}\, h_K^{-2} \int_K |q(x)|^2\,dx, \qquad
    \int_\sigma |q(y)|^2\,d\mathcal{H}^{d-1}(y)
      \le C_{\mathrm{tr}}\, h_K^{-1} \int_K |q(x)|^2\,dx.$$

## Main declarations

* `NumericalAnalysis.PolyhedralFEM.PolyhedralMesh.setIntegral_face_sq_le_of_contDiff`
* `NumericalAnalysis.PolyhedralFEM.PolyhedralMesh.setIntegral_face_sq_le_of_isShapeRegular`
* `NumericalAnalysis.PolyhedralFEM.PolyhedralMesh`
  `.setIntegral_cell_fderiv_norm_sq_le_of_mem_polyFunSubmodule`
* `NumericalAnalysis.PolyhedralFEM.PolyhedralMesh.setIntegral_face_sq_le_of_mem_polyFunSubmodule`
-/

public section

open Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace NumericalAnalysis.PolyhedralFEM

/-! ### 1. Rellich--Payne $H^1(K)$ Face Trace Inequality -/

section RellichPayneTrace

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

private lemma cone_height_ge_of_ball_subset (M : PolyhedralMesh d Ω)
    {K : M.Cell} {xK : EuclideanSpace ℝ (Fin d)} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K)
    {σ : M.Face} (hσ : σ ∈ M.cellFaces K)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ M.face σ) :
    ρ * M.cellDiam K ≤ ⟪y - xK, M.outNormal K σ⟫ := by
  have hxK : xK ∈ M.cell K :=
    hball (Metric.mem_ball_self (mul_pos hρ (M.cellDiam_pos K)))
  let s : ℝ := ⟪y - xK, M.outNormal K σ⟫
  have hs_pos : 0 < s := M.outNormal_strict_outward K σ hσ xK hxK y hy
  by_contra hlt
  have hxs : xK + s • M.outNormal K σ ∈ M.cell K := hball <| by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, M.outNormal_norm K σ hσ,
      mul_one, Real.norm_of_nonneg hs_pos.le]
    exact not_le.1 hlt
  have hout := M.outNormal_strict_outward K σ hσ (xK + s • M.outNormal K σ) hxs y hy
  rw [show y - (xK + s • M.outNormal K σ) = (y - xK) - s • M.outNormal K σ by abel,
    inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    M.outNormal_norm K σ hσ] at hout
  change 0 < s - s * 1 ^ 2 at hout
  linarith

private lemma trace_fderiv_sq_smul_sub
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (xK x : EuclideanSpace ℝ (Fin d)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ (fun z ↦ (φ z ^ 2) • (z - xK)) x :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      (d : ℝ) * (φ x) ^ 2 + 2 * φ x * fderiv ℝ φ x (x - xK) := by
  have hφx : DifferentiableAt ℝ φ x := hφ.differentiable one_ne_zero x
  have hsq : HasFDerivAt (fun z ↦ (φ z) ^ 2) ((2 * φ x) • fderiv ℝ φ x) x := by
    have hmul := hφx.hasFDerivAt.mul hφx.hasFDerivAt
    have hfun : φ * φ = fun z ↦ (φ z) ^ 2 := by
      ext z; dsimp; ring
    have hder : φ x • fderiv ℝ φ x + φ x • fderiv ℝ φ x = (2 * φ x) • fderiv ℝ φ x := by
      rw [← two_smul ℝ, smul_smul]
    rwa [hfun, hder] at hmul
  have hlin : HasFDerivAt (fun z ↦ z - xK)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_id x).sub_const xK
  have hprod : HasFDerivAt (fun z ↦ (φ z ^ 2) • (z - xK))
      (φ x ^ 2 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
        ((2 * φ x) • fderiv ℝ φ x).smulRight (x - xK)) x :=
    hsq.smul hlin
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [hprod.fderiv, LinearMap.trace_eq_sum_inner _ b]
  have hterm : ∀ i : Fin d,
      ⟪b i, ((φ x ^ 2 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
        ((2 * φ x) • fderiv ℝ φ x).smulRight (x - xK) :
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
            EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (b i)⟫ =
      (φ x) ^ 2 + (2 * φ x) * fderiv ℝ φ x (⟪b i, x - xK⟫ • b i) := fun i ↦ by
    change ⟪b i, (φ x ^ 2) • b i + ((2 * φ x * fderiv ℝ φ x (b i)) • (x - xK))⟫ = _
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one,
      map_smul, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, mul_comm (d : ℝ), ← Finset.mul_sum, ← map_sum,
    b.sum_repr' (x - xK)]

/-- **Polyhedral Rellich--Payne $H^1(K)$ face trace inequality**: on any cell `K` of a conforming
polyhedral mesh `M` containing an open ball `Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K`
(`ρ > 0`), every `φ ∈ C¹(ℝ^d; ℝ)` satisfies
$$\int_\sigma |\varphi(y)|^2\,d\mathcal{H}^{d-1}(y)
  \le \frac{d + 1}{\rho}\,h_K^{-1}\int_K |\varphi(x)|^2\,dx
    + \frac{1}{\rho}\,h_K\int_K \|D\varphi(x)\|^2\,dx$$
for every face `σ ∈ M.cellFaces K`. -/
theorem PolyhedralMesh.setIntegral_face_sq_le_of_contDiff (M : PolyhedralMesh d Ω)
    (K : M.Cell) {xK : EuclideanSpace ℝ (Fin d)} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K)
    {σ : M.Face} (hσ : σ ∈ M.cellFaces K)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ∫ y in M.face σ, (φ y) ^ 2 ∂μHE[d - 1] ≤
      ((d : ℝ) + 1) / ρ * (M.cellDiam K)⁻¹ * (∫ x in M.cell K, (φ x) ^ 2) +
      1 / ρ * (M.cellDiam K) * ∫ x in M.cell K, ‖fderiv ℝ φ x‖ ^ 2 := by
  have hK_pos : 0 < M.cellDiam K := M.cellDiam_pos K
  have hxK : xK ∈ M.cell K := hball (Metric.mem_ball_self (mul_pos hρ hK_pos))
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ (φ x ^ 2) • (x - xK)
  have hΦ : ContDiff ℝ 1 Φ := (hφ.pow 2).smul (contDiff_id.sub contDiff_const)
  have hgg := M.setIntegral_cell_trace_fderiv K hΦ
  simp_rw [Φ, trace_fderiv_sq_smul_sub hφ xK] at hgg
  have hcell_comp : IsCompact (closure (M.cell K)) := M.isCompact_closure_cell K
  have hφ_sq_int : IntegrableOn (fun x ↦ (φ x) ^ 2) (M.cell K) :=
    ((hφ.continuous.pow 2).continuousOn.integrableOn_compact hcell_comp).mono_set subset_closure
  have hdf_sq_int : IntegrableOn (fun x ↦ ‖fderiv ℝ φ x‖ ^ 2) (M.cell K) :=
    (((hφ.continuous_fderiv one_ne_zero).norm.pow 2).continuousOn.integrableOn_compact
      hcell_comp).mono_set subset_closure
  have hlhs_int : IntegrableOn
      (fun x ↦ (d : ℝ) * (φ x) ^ 2 + 2 * φ x * fderiv ℝ φ x (x - xK)) (M.cell K) := by
    refine (hφ_sq_int.const_mul (d : ℝ)).add ?_
    have hcont : Continuous
        (fun x : EuclideanSpace ℝ (Fin d) ↦ 2 * φ x * fderiv ℝ φ x (x - xK)) :=
      (continuous_const.mul hφ.continuous).mul
        ((hφ.continuous_fderiv one_ne_zero).clm_apply (continuous_id.sub continuous_const))
    exact (hcont.continuousOn.integrableOn_compact hcell_comp).mono_set subset_closure
  have hrhs_int : IntegrableOn
      (fun x ↦ ((d : ℝ) + 1) * (φ x) ^ 2 + (M.cellDiam K) ^ 2 * ‖fderiv ℝ φ x‖ ^ 2)
      (M.cell K) :=
    (hφ_sq_int.const_mul ((d : ℝ) + 1)).add (hdf_sq_int.const_mul ((M.cellDiam K) ^ 2))
  have hvol_le :
      ∫ x in M.cell K, ((d : ℝ) * (φ x) ^ 2 + 2 * φ x * fderiv ℝ φ x (x - xK)) ≤
        ((d : ℝ) + 1) * (∫ x in M.cell K, (φ x) ^ 2) +
        (M.cellDiam K) ^ 2 * ∫ x in M.cell K, ‖fderiv ℝ φ x‖ ^ 2 := by
    have hpt : ∀ x ∈ M.cell K,
        (d : ℝ) * (φ x) ^ 2 + 2 * φ x * fderiv ℝ φ x (x - xK) ≤
          ((d : ℝ) + 1) * (φ x) ^ 2 + (M.cellDiam K) ^ 2 * ‖fderiv ℝ φ x‖ ^ 2 := by
      intro x hx
      have hdist : ‖x - xK‖ ≤ M.cellDiam K :=
        dist_eq_norm x xK ▸ M.dist_le_cellDiam_of_mem_closure (subset_closure hx)
          (subset_closure hxK)
      have hgrad : |fderiv ℝ φ x (x - xK)| ≤ ‖fderiv ℝ φ x‖ * M.cellDiam K := by
        calc |fderiv ℝ φ x (x - xK)|
          _ = ‖fderiv ℝ φ x (x - xK)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ φ x‖ * ‖x - xK‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖fderiv ℝ φ x‖ * M.cellDiam K :=
              mul_le_mul_of_nonneg_left hdist (norm_nonneg _)
      have hyoung : 2 * φ x * fderiv ℝ φ x (x - xK) ≤
          (φ x) ^ 2 + (M.cellDiam K) ^ 2 * ‖fderiv ℝ φ x‖ ^ 2 := by
        have habs : 2 * φ x * fderiv ℝ φ x (x - xK) ≤
            2 * |φ x| * (‖fderiv ℝ φ x‖ * M.cellDiam K) := by
          calc 2 * φ x * fderiv ℝ φ x (x - xK)
            _ ≤ |2 * φ x * fderiv ℝ φ x (x - xK)| := le_abs_self _
            _ = 2 * |φ x| * |fderiv ℝ φ x (x - xK)| := by
                rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            _ ≤ 2 * |φ x| * (‖fderiv ℝ φ x‖ * M.cellDiam K) :=
                mul_le_mul_of_nonneg_left hgrad (by positivity)
        have hsq : 0 ≤ (|φ x| - M.cellDiam K * ‖fderiv ℝ φ x‖) ^ 2 := sq_nonneg _
        nlinarith [sq_abs (φ x)]
      linarith
    have hmono := setIntegral_mono_on hlhs_int hrhs_int (M.measurableSet_cell K) hpt
    rw [integral_add (hφ_sq_int.const_mul _) (hdf_sq_int.const_mul _),
      integral_const_mul, integral_const_mul] at hmono
    exact hmono
  have hbdry_nonneg : ∀ σ' ∈ M.cellFaces K,
      0 ≤ ∫ y in M.face σ', ⟪(φ y ^ 2) • (y - xK), M.outNormal K σ'⟫ ∂μHE[d - 1] := by
    intro σ' hσ'
    refine setIntegral_nonneg (M.measurableSet_face σ') fun y hy ↦ ?_
    rw [real_inner_smul_left]
    have hch := cone_height_ge_of_ball_subset M hρ hball hσ' hy
    exact mul_nonneg (sq_nonneg _) (le_trans (mul_nonneg hρ.le hK_pos.le) hch)
  have hsingle_le :
      ∫ y in M.face σ, ⟪(φ y ^ 2) • (y - xK), M.outNormal K σ⟫ ∂μHE[d - 1] ≤
        ∑ σ' ∈ M.cellFaces K,
          ∫ y in M.face σ', ⟪(φ y ^ 2) • (y - xK), M.outNormal K σ'⟫ ∂μHE[d - 1] :=
    Finset.single_le_sum hbdry_nonneg hσ
  have hface_low :
      (ρ * M.cellDiam K) * ∫ y in M.face σ, (φ y) ^ 2 ∂μHE[d - 1] ≤
        ∫ y in M.face σ, ⟪(φ y ^ 2) • (y - xK), M.outNormal K σ⟫ ∂μHE[d - 1] := by
    have hface_int : ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, Continuous f →
        IntegrableOn f (M.face σ) μHE[d - 1] := fun hf ↦
      let ⟨_, hC⟩ := (M.isCompact_face σ).exists_bound_of_continuousOn hf.continuousOn
      Measure.integrableOn_of_bounded (M.euclideanHausdorffMeasure_face_lt_top σ).ne
        hf.aestronglyMeasurable ((ae_restrict_mem (M.measurableSet_face σ)).mono hC)
    have hface_sq_int : IntegrableOn (fun y ↦ (φ y) ^ 2) (M.face σ) μHE[d - 1] :=
      hface_int (hφ.continuous.pow 2)
    have hface_rhs_int : IntegrableOn
        (fun y ↦ ⟪(φ y ^ 2) • (y - xK), M.outNormal K σ⟫) (M.face σ) μHE[d - 1] :=
      hface_int
        (((hφ.continuous.pow 2).smul (continuous_id.sub continuous_const)).inner continuous_const)
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hface_sq_int.const_mul _) hface_rhs_int
      (M.measurableSet_face σ) fun y hy ↦ ?_
    rw [real_inner_smul_left, mul_comm (ρ * M.cellDiam K)]
    exact mul_le_mul_of_nonneg_left (cone_height_ge_of_ball_subset M hρ hball hσ hy) (sq_nonneg _)
  have hcomb :
      (ρ * M.cellDiam K) * ∫ y in M.face σ, (φ y) ^ 2 ∂μHE[d - 1] ≤
        ((d : ℝ) + 1) * (∫ x in M.cell K, (φ x) ^ 2) +
        (M.cellDiam K) ^ 2 * ∫ x in M.cell K, ‖fderiv ℝ φ x‖ ^ 2 := by
    linarith [hgg, hvol_le, hsingle_le, hface_low]
  have hdiv := mul_le_mul_of_nonneg_left hcomb
    (inv_nonneg.mpr (mul_pos hρ hK_pos).le)
  have hlhs_simp : (ρ * M.cellDiam K)⁻¹ *
      ((ρ * M.cellDiam K) * ∫ y in M.face σ, (φ y) ^ 2 ∂μHE[d - 1]) =
      ∫ y in M.face σ, (φ y) ^ 2 ∂μHE[d - 1] := by
    rw [← mul_assoc, inv_mul_cancel₀ (mul_pos hρ hK_pos).ne', one_mul]
  have hrhs_simp : (ρ * M.cellDiam K)⁻¹ *
      (((d : ℝ) + 1) * (∫ x in M.cell K, (φ x) ^ 2) +
        (M.cellDiam K) ^ 2 * ∫ x in M.cell K, ‖fderiv ℝ φ x‖ ^ 2) =
      ((d : ℝ) + 1) / ρ * (M.cellDiam K)⁻¹ * (∫ x in M.cell K, (φ x) ^ 2) +
      1 / ρ * (M.cellDiam K) * ∫ x in M.cell K, ‖fderiv ℝ φ x‖ ^ 2 := by
    field_simp [hρ.ne', hK_pos.ne']
  rwa [hlhs_simp, hrhs_simp] at hdiv

/-- **Polyhedral Rellich--Payne $H^1(K)$ face trace inequality under `IsShapeRegular`**: on any
`(ρ, N_face)`-shape-regular conforming polyhedral mesh `M`, every cell `K`, face
`σ ∈ M.cellFaces K`, and `φ ∈ C¹(ℝ^d; ℝ)` satisfy the $H^1(K)$ face trace estimate with constant
depending only on `d` and `ρ`. -/
theorem PolyhedralMesh.setIntegral_face_sq_le_of_isShapeRegular (M : PolyhedralMesh d Ω)
    {ρ : ℝ} {N_face : ℕ} (hreg : M.IsShapeRegular ρ N_face)
    (K : M.Cell) {σ : M.Face} (hσ : σ ∈ M.cellFaces K)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ∫ y in M.face σ, (φ y) ^ 2 ∂μHE[d - 1] ≤
      ((d : ℝ) + 1) / ρ * (M.cellDiam K)⁻¹ * (∫ x in M.cell K, (φ x) ^ 2) +
      1 / ρ * (M.cellDiam K) * ∫ x in M.cell K, ‖fderiv ℝ φ x‖ ^ 2 := by
  obtain ⟨_, _, hball⟩ := hreg.2.2 K
  exact M.setIntegral_face_sq_le_of_contDiff K hreg.pos hball hσ hφ

end RellichPayneTrace

/-! ### 2. Scale-Invariant Polynomial Gradient and Face Trace Inverse Inequalities -/

section PolynomialInverseOnCell

private lemma exists_supNormOn_closedBall_one_le_closedBall_rho
    (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) :
    ∃ C_norm ≥ 0, ∀ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m,
      FiniteElement.supNormOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) p ≤
        C_norm *
          FiniteElement.supNormOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ) p := by
  let E := EuclideanSpace ℝ (Fin d)
  let B1 : Set E := Metric.closedBall 0 1
  let Bρ : Set E := Metric.closedBall 0 ρ
  have _ : CompactSpace B1 :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (x := (0 : E)) (r := 1))
  have _ : CompactSpace Bρ :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (x := (0 : E)) (r := ρ))
  let P := Module.polyFunSubmodule E m
  let b := Module.finBasis ℝ P
  let e : (Fin (Module.finrank ℝ P) → ℝ) ≃ₗ[ℝ] P := b.equivFun.symm
  let ι1 : (Fin (Module.finrank ℝ P) → ℝ) →ₗ[ℝ] C(B1, ℝ) :=
    (FiniteElement.polyFunRestrictLM m B1).comp e.toLinearMap
  let ιρ : (Fin (Module.finrank ℝ P) → ℝ) →ₗ[ℝ] C(Bρ, ℝ) :=
    (FiniteElement.polyFunRestrictLM m Bρ).comp e.toLinearMap
  have hBρ_int : (interior Bρ).Nonempty :=
    (Metric.nonempty_ball.2 hρ).mono Metric.ball_subset_interior_closedBall
  have hιρ_inj : Function.Injective ιρ := by
    intro v₁ v₂ hv
    apply e.injective
    have hsub : e v₁ - e v₂ = 0 := Subtype.ext <|
      FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero hBρ_int (e v₁ - e v₂).2 fun x hx ↦
        sub_eq_zero.mpr (DFunLike.congr_fun hv ⟨x, hx⟩)
    exact sub_eq_zero.mp hsub
  obtain ⟨c, _, hc_anti⟩ := ιρ.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hιρ_inj)
  obtain ⟨M₁, hM₁_pos, hM₁_bound⟩ := ι1.toContinuousLinearMap.bound
  refine ⟨M₁ * (c : ℝ), mul_nonneg hM₁_pos.le c.coe_nonneg, fun p hp ↦ ?_⟩
  let v := e.symm ⟨p, hp⟩
  have hev : e v = ⟨p, hp⟩ := e.apply_symm_apply ⟨p, hp⟩
  have h1_eq : FiniteElement.supNormOn B1 p = ‖ι1 v‖ := by
    have h := FiniteElement.supNormOn_eq_norm_continuousMap
      (FiniteElement.polyFunRestrictLM m B1 ⟨p, hp⟩) fun _ ↦ rfl
    simpa [ι1, hev] using h
  have hρ_eq : FiniteElement.supNormOn Bρ p = ‖ιρ v‖ := by
    have h := FiniteElement.supNormOn_eq_norm_continuousMap
      (FiniteElement.polyFunRestrictLM m Bρ ⟨p, hp⟩) fun _ ↦ rfl
    simpa [ιρ, hev] using h
  have hv_le : ‖v‖ ≤ (c : ℝ) * ‖ιρ v‖ := by
    have h := hc_anti.le_mul_dist v 0
    simpa [dist_zero_right, map_zero] using h
  calc FiniteElement.supNormOn B1 p
    _ = ‖ι1 v‖ := h1_eq
    _ ≤ M₁ * ‖v‖ := hM₁_bound v
    _ ≤ M₁ * ((c : ℝ) * ‖ιρ v‖) := mul_le_mul_of_nonneg_left hv_le hM₁_pos.le
    _ = M₁ * (c : ℝ) * FiniteElement.supNormOn Bρ p := by rw [hρ_eq]; ring

private lemma setIntegral_abs_le_sqrt_mul_sqrt_sq_of_compact
    {E : Type*} [TopologicalSpace E] [T2Space E] [MeasureSpace E] [BorelSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {K : Set E} (hK_meas : MeasurableSet K) (hK_comp : IsCompact K)
    {g : E → ℝ} (hg_cont : Continuous g) :
    ∫ u in K, |g u| ≤ Real.sqrt (volume.real K) * Real.sqrt (∫ u in K, (g u) ^ 2) := by
  have hK_fin : volume K ≠ ⊤ := hK_comp.measure_lt_top.ne
  have habs_int : IntegrableOn (fun u ↦ |g u|) K :=
    (continuous_abs.comp hg_cont).continuousOn.integrableOn_compact hK_comp
  have hsq_int : IntegrableOn (fun u ↦ (g u) ^ 2) K :=
    (hg_cont.pow 2).continuousOn.integrableOn_compact hK_comp
  have hmeas_nn : 0 ≤ volume.real K := measureReal_nonneg
  have hsq_nn : 0 ≤ ∫ u in K, (g u) ^ 2 := setIntegral_nonneg hK_meas fun _ _ ↦ sq_nonneg _
  have hsq_le : (∫ u in K, |g u|) ^ 2 ≤ volume.real K * ∫ u in K, (g u) ^ 2 := by
    by_cases hμ0 : volume.real K = 0
    · have h0 : volume K = 0 := by
        rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hμ0
        exact hμ0.resolve_right hK_fin
      simp [h0, hμ0]
    · have hμ_pos : 0 < volume.real K := lt_of_le_of_ne hmeas_nn (Ne.symm hμ0)
      let t : ℝ := (∫ u in K, |g u|) / volume.real K
      have hnonneg : 0 ≤ ∫ u in K, (t - |g u|) ^ 2 :=
        setIntegral_nonneg hK_meas fun _ _ ↦ sq_nonneg _
      have hexp : (fun u ↦ (t - |g u|) ^ 2) =
          fun u ↦ (t ^ 2 - 2 * t * |g u|) + (g u) ^ 2 := by
        ext u; rw [sub_sq, sq_abs]
      have hsub_int : IntegrableOn (fun u ↦ t ^ 2 - 2 * t * |g u|) K :=
        (integrableOn_const hK_fin).sub (habs_int.const_mul (2 * t))
      rw [hexp, integral_add hsub_int hsq_int,
        integral_sub (integrableOn_const hK_fin) (habs_int.const_mul (2 * t)),
        setIntegral_const, smul_eq_mul, integral_const_mul] at hnonneg
      have hmul := mul_nonneg hμ_pos.le hnonneg
      have hsimp : volume.real K *
          ((volume.real K * t ^ 2 - 2 * t * ∫ u in K, |g u|) + ∫ u in K, (g u) ^ 2) =
          volume.real K * (∫ u in K, (g u) ^ 2) - (∫ u in K, |g u|) ^ 2 := by
        dsimp only [t]
        field_simp [hμ_pos.ne']
        ring
      linarith
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hmeas_nn, Real.sq_sqrt hsq_nn]
  exact hsq_le

private lemma exists_fderiv_norm_sq_le_setIntegral_closedBall_rho
    (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) :
    ∃ C_ref ≥ 0, ∀ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m,
      ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖fderiv ℝ p u‖ ^ 2 ≤
          C_ref * ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ, (p v) ^ 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨C₁, hC₁_nn, hC₁⟩ :=
    FiniteElement.exists_fderiv_norm_le_supNormOn_polyFunSubmodule (E := E)
      (KHat := Metric.closedBall (0 : E) 1) m
      (isCompact_closedBall (x := (0 : E)) (r := 1))
      ((Metric.nonempty_ball.2 zero_lt_one).mono Metric.ball_subset_interior_closedBall)
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := exists_supNormOn_closedBall_one_le_closedBall_rho d hρ m
  obtain ⟨C₃, hC₃_nn, hC₃⟩ :=
    FiniteElement.exists_supNormOn_le_integral_abs_polyFunSubmodule (volume : Measure E) m
      measurableSet_closedBall (isCompact_closedBall (x := (0 : E)) (r := ρ))
      ((Metric.nonempty_ball.2 hρ).mono Metric.ball_subset_interior_closedBall)
  let Bρ : Set E := Metric.closedBall 0 ρ
  let K₀ : ℝ := C₁ * C₂ * C₃ * Real.sqrt (volume.real Bρ)
  refine ⟨K₀ ^ 2, sq_nonneg K₀, fun p hp u hu ↦ ?_⟩
  have hp_cont : Continuous p :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp).1.continuous
  have hcs : ∫ v in Bρ, |p v| ≤ Real.sqrt (volume.real Bρ) * Real.sqrt (∫ v in Bρ, (p v) ^ 2) :=
    setIntegral_abs_le_sqrt_mul_sqrt_sq_of_compact measurableSet_closedBall
      (isCompact_closedBall (x := (0 : E)) (r := ρ)) hp_cont
  have hlin : ‖fderiv ℝ p u‖ ≤ K₀ * Real.sqrt (∫ v in Bρ, (p v) ^ 2) := by
    calc ‖fderiv ℝ p u‖
      _ ≤ C₁ * FiniteElement.supNormOn (Metric.closedBall (0 : E) 1) p := hC₁ p hp u hu
      _ ≤ C₁ * (C₂ * FiniteElement.supNormOn Bρ p) :=
          mul_le_mul_of_nonneg_left (hC₂ p hp) hC₁_nn
      _ ≤ C₁ * (C₂ * (C₃ * ∫ v in Bρ, |p v|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC₃ p hp) hC₂_nn) hC₁_nn
      _ ≤ C₁ * (C₂ * (C₃ * (Real.sqrt (volume.real Bρ) *
            Real.sqrt (∫ v in Bρ, (p v) ^ 2)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs hC₃_nn) hC₂_nn) hC₁_nn
      _ = K₀ * Real.sqrt (∫ v in Bρ, (p v) ^ 2) := by dsimp only [K₀]; ring
  have hsq_nn : 0 ≤ ∫ v in Bρ, (p v) ^ 2 :=
    setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ sq_nonneg _
  have hpow := pow_le_pow_left₀ (norm_nonneg _) hlin 2
  rwa [mul_pow, Real.sq_sqrt hsq_nn] at hpow

private lemma det_homothetyAffineEquiv {d : ℕ}
    (xK : EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : h ≠ 0) :
    LinearMap.det ((FiniteElement.homothetyAffineEquiv xK hh).linear :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = h ^ d := by
  have hlin : ((FiniteElement.homothetyAffineEquiv xK hh).linear :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      h • (LinearMap.id : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
    refine LinearMap.ext fun u ↦ ?_
    have hv := (FiniteElement.homothetyAffineEquiv xK hh).map_vadd 0 u
    rw [vadd_eq_add, add_zero, vadd_eq_add, FiniteElement.homothetyAffineEquiv_apply,
      FiniteElement.homothetyAffineEquiv_apply, smul_zero, add_zero, add_comm _ xK] at hv
    change (FiniteElement.homothetyAffineEquiv xK hh).linear u = h • u
    exact (add_left_cancel hv).symm
  rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]

private lemma setIntegral_image_homothety {d : ℕ}
    (xK : EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : 0 < h)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x in FiniteElement.homothetyAffineEquiv xK hh.ne' '' s, g x =
      h ^ d * ∫ u in s, g (FiniteElement.homothetyAffineEquiv xK hh.ne' u) := by
  let T := FiniteElement.homothetyAffineEquiv xK hh.ne'
  let Tc := T.toContinuousAffineEquiv.toContinuousAffineMap
  have hf' : ∀ u ∈ s, HasFDerivWithinAt (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      Tc.contLinear s u := fun u _ ↦ Tc.hasFDerivWithinAt
  have hdet : Tc.contLinear.det = h ^ d := det_homothetyAffineEquiv xK hh.ne'
  change ∫ x in T '' s, g x = h ^ d * ∫ u in s, g (T u)
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hs hf'
    T.injective.injOn g]
  simp_rw [hdet, smul_eq_mul, abs_of_pos (pow_pos hh d), integral_const_mul]

/-- **Scale-invariant polynomial gradient inverse inequality**: for every dimension `d ≥ 1`,
shape-regularity parameter `ρ > 0`, and polynomial degree `m : ℕ`, there exists `C_inv > 0`
(depending only on `d`, `ρ`, and `m`) such that for every conforming polyhedral mesh `M`, every
cell `K` containing `Metric.ball xK (ρ * M.cellDiam K)`, and every polynomial
`q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m`,
$$\int_K \|Dq(x)\|^2\,dx \le C_{\mathrm{inv}}\, h_K^{-2} \int_K |q(x)|^2\,dx.$$ -/
theorem PolyhedralMesh.setIntegral_cell_fderiv_norm_sq_le_of_mem_polyFunSubmodule
    (d : ℕ) (hd : 0 < d) {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) :
    ∃ C_inv : ℝ, 0 < C_inv ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolyhedralMesh d Ω)
        (K : M.Cell) (xK : EuclideanSpace ℝ (Fin d)),
        Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K →
        ∀ q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m,
          ∫ x in M.cell K, ‖fderiv ℝ q x‖ ^ 2 ≤
            C_inv * (M.cellDiam K)⁻¹ ^ 2 * ∫ x in M.cell K, (q x) ^ 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  have _ : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [E, finrank_euclideanSpace_fin] using hd)
  obtain ⟨C_ref, hC_ref_nn, hC_ref⟩ :=
    exists_fderiv_norm_sq_le_setIntegral_closedBall_rho d hρ m
  let B1 : Set E := Metric.closedBall 0 1
  let Bρ : Set E := Metric.closedBall 0 ρ
  let C_inv : ℝ := volume.real B1 * C_ref + 1
  refine ⟨C_inv, by positivity, fun {Ω} M K xK hball q hq ↦ ?_⟩
  let hK : ℝ := M.cellDiam K
  have hhK : 0 < hK := M.cellDiam_pos K
  have hxK : xK ∈ M.cell K := hball (Metric.mem_ball_self (mul_pos hρ hhK))
  let T : E ≃ᵃ[ℝ] E := FiniteElement.homothetyAffineEquiv xK hhK.ne'
  let p : E → ℝ := q ∘ T
  have hp : p ∈ Module.polyFunSubmodule E m := by
    let e := (Module.finBasis ℝ E).equivFun.toAffineEquiv
    obtain ⟨r, hr, hqr⟩ := (Module.mem_polyFunSubmodule_iff_of_affineEquiv e).mp hq
    exact (Module.mem_polyFunSubmodule_iff_of_affineEquiv (T.trans e)).mpr
      ⟨r, hr, fun u ↦ hqr (T u)⟩
  have hK_sub_img : M.cell K ⊆ T '' B1 := by
    intro x hx
    refine ⟨T.symm x, ?_, T.apply_symm_apply x⟩
    rw [mem_closedBall, dist_zero_right, FiniteElement.homothetyAffineEquiv_symm_apply,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hhK.le)]
    have hdist : ‖x - xK‖ ≤ hK :=
      dist_eq_norm x xK ▸ M.dist_le_cellDiam_of_mem_closure (subset_closure hx)
        (subset_closure hxK)
    calc hK⁻¹ * ‖x - xK‖
      _ ≤ hK⁻¹ * hK := mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hhK.le)
      _ = 1 := inv_mul_cancel₀ hhK.ne'
  have hballρ_sub_K : T '' Metric.ball (0 : E) ρ ⊆ M.cell K := by
    rintro _ ⟨u, hu, rfl⟩
    refine hball ?_
    rw [mem_ball, dist_eq_norm, FiniteElement.homothetyAffineEquiv_apply, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg hhK.le, mul_comm ρ]
    rw [mem_ball, dist_zero_right] at hu
    exact mul_lt_mul_of_pos_left hu hhK
  have hlow_ball : hK ^ d * ∫ u in Bρ, (p u) ^ 2 ≤ ∫ x in M.cell K, (q x) ^ 2 := by
    have hq_sq_int : IntegrableOn (fun x ↦ (q x) ^ 2) (M.cell K) :=
      (((FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        hq).1.continuous.pow 2).continuousOn.integrableOn_compact
          (M.isCompact_closure_cell K)).mono_set subset_closure
    have hmono := setIntegral_mono_set hq_sq_int
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      hballρ_sub_K.eventuallySubset
    rw [setIntegral_image_homothety xK hhK measurableSet_ball] at hmono
    have hae : Metric.ball (0 : E) ρ =ᵐ[volume] Bρ := by
      rw [← Metric.closedBall_sdiff_sphere]
      exact sdiff_ae_eq_self.mpr
        (measure_mono_null Set.inter_subset_right (Measure.addHaar_sphere volume (0 : E) ρ))
    rw [setIntegral_congr_set hae] at hmono
    exact hmono
  have hgrad_pt : ∀ x ∈ M.cell K,
      ‖fderiv ℝ q x‖ ^ 2 ≤ C_ref * hK⁻¹ ^ 2 * ∫ v in Bρ, (p v) ^ 2 := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := hK_sub_img hx
    let Tc := T.toContinuousAffineEquiv
    have hq_eq : q = fun y ↦ p (Tc.symm y) := by
      ext y
      change q y = q (T (T.symm y))
      rw [T.apply_symm_apply]
    have hp_diff : DifferentiableAt ℝ p (Tc.symm (T u)) :=
      (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp).1 _
    have hTc_diff : HasFDerivAt (Tc.symm : E → E)
        Tc.symm.toContinuousAffineMap.contLinear (T u) :=
      Tc.symm.toContinuousAffineMap.hasFDerivAt
    have hfd : fderiv ℝ q (T u) =
        (fderiv ℝ p u).comp Tc.symm.toContinuousAffineMap.contLinear := by
      conv_lhs => rw [hq_eq]
      change fderiv ℝ (p ∘ ⇑Tc.symm) (T u) =
        (fderiv ℝ p u).comp Tc.symm.toContinuousAffineMap.contLinear
      have hcomp := (hp_diff.hasFDerivAt.comp (T u) hTc_diff).fderiv
      rw [hcomp]
      congr 1
      exact congrArg (fderiv ℝ p) (T.symm_apply_apply u)
    have hlin_op : ‖Tc.symm.toContinuousAffineMap.contLinear‖ ≤ hK⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hhK.le) fun w ↦ ?_
      have hw : Tc.symm.toContinuousAffineMap.contLinear w = hK⁻¹ • w := by
        change T.symm.linear w = hK⁻¹ • w
        have h0 := T.symm.map_vadd (0 : E) w
        rw [vadd_eq_add, add_zero, vadd_eq_add] at h0
        have h2 : T.symm.linear w = T.symm w - T.symm 0 := by
          rw [h0, add_sub_cancel_right]
        rw [h2, FiniteElement.homothetyAffineEquiv_symm_apply,
          FiniteElement.homothetyAffineEquiv_symm_apply, zero_sub,
          ← smul_sub, sub_neg_eq_add, sub_add_cancel]
      rw [hw, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hhK.le)]
    have hnorm : ‖fderiv ℝ q (T u)‖ ≤ ‖fderiv ℝ p u‖ * hK⁻¹ := by
      rw [hfd]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left hlin_op (norm_nonneg _))
    have hsq1 : ‖fderiv ℝ q (T u)‖ ^ 2 ≤ ‖fderiv ℝ p u‖ ^ 2 * hK⁻¹ ^ 2 := by
      calc ‖fderiv ℝ q (T u)‖ ^ 2
        _ ≤ (‖fderiv ℝ p u‖ * hK⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = ‖fderiv ℝ p u‖ ^ 2 * hK⁻¹ ^ 2 := by ring
    calc ‖fderiv ℝ q (T u)‖ ^ 2
      _ ≤ ‖fderiv ℝ p u‖ ^ 2 * hK⁻¹ ^ 2 := hsq1
      _ ≤ (C_ref * ∫ v in Bρ, (p v) ^ 2) * hK⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_right (hC_ref p hp u hu) (sq_nonneg _)
      _ = C_ref * hK⁻¹ ^ 2 * ∫ v in Bρ, (p v) ^ 2 := by ring
  have hcell_fin : volume (M.cell K) ≠ ⊤ :=
    ((M.isCompact_closure_cell K).measure_lt_top.trans_le' (measure_mono subset_closure)).ne
  have hgrad_int : IntegrableOn (fun x ↦ ‖fderiv ℝ q x‖ ^ 2) (M.cell K) :=
    (((FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      hq).2.norm.pow 2).continuousOn.integrableOn_compact
        (M.isCompact_closure_cell K)).mono_set subset_closure
  have hup_cell : ∫ x in M.cell K, ‖fderiv ℝ q x‖ ^ 2 ≤
      volume.real (M.cell K) * (C_ref * hK⁻¹ ^ 2 * ∫ v in Bρ, (p v) ^ 2) := by
    have hmono := setIntegral_mono_on hgrad_int (integrableOn_const hcell_fin)
      (M.measurableSet_cell K) hgrad_pt
    rwa [setIntegral_const, smul_eq_mul] at hmono
  have hvol_cell : volume.real (M.cell K) ≤ hK ^ d * volume.real B1 := by
    have hT_img_fin : volume (T '' B1) ≠ ⊤ :=
      ((isCompact_closedBall (x := (0 : E)) (r := 1)).image
        T.toContinuousAffineEquiv.continuous).measure_lt_top.ne
    have hmono := measureReal_mono hK_sub_img hT_img_fin
    have hmeas_img : volume.real (T '' B1) = hK ^ d * volume.real B1 := by
      have h1 := setIntegral_image_homothety xK hhK
        (measurableSet_closedBall (x := (0 : E)) (ε := 1)) (fun _ ↦ (1 : ℝ))
      simp only [setIntegral_const, smul_eq_mul, mul_one] at h1
      exact h1
    rwa [hmeas_img] at hmono
  have hnonneg_ref : 0 ≤ C_ref * hK⁻¹ ^ 2 * ∫ v in Bρ, (p v) ^ 2 := by
    have : 0 ≤ ∫ v in Bρ, (p v) ^ 2 :=
      setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ sq_nonneg _
    positivity
  have hq_sq_nn : 0 ≤ ∫ x in M.cell K, (q x) ^ 2 :=
    setIntegral_nonneg (M.measurableSet_cell K) fun _ _ ↦ sq_nonneg _
  calc ∫ x in M.cell K, ‖fderiv ℝ q x‖ ^ 2
    _ ≤ volume.real (M.cell K) * (C_ref * hK⁻¹ ^ 2 * ∫ v in Bρ, (p v) ^ 2) := hup_cell
    _ ≤ (hK ^ d * volume.real B1) * (C_ref * hK⁻¹ ^ 2 * ∫ v in Bρ, (p v) ^ 2) :=
        mul_le_mul_of_nonneg_right hvol_cell hnonneg_ref
    _ = (volume.real B1 * C_ref) * hK⁻¹ ^ 2 * (hK ^ d * ∫ v in Bρ, (p v) ^ 2) := by ring
    _ ≤ (volume.real B1 * C_ref) * hK⁻¹ ^ 2 * ∫ x in M.cell K, (q x) ^ 2 :=
        mul_le_mul_of_nonneg_left hlow_ball (by positivity)
    _ ≤ C_inv * hK⁻¹ ^ 2 * ∫ x in M.cell K, (q x) ^ 2 := by
        dsimp only [C_inv]
        nlinarith [mul_nonneg (sq_nonneg hK⁻¹) hq_sq_nn]

/-- **Scale-invariant polynomial face trace inverse inequality**: for every dimension `d ≥ 1`,
shape-regularity parameter `ρ > 0`, and polynomial degree `m : ℕ`, there exists `C_tr > 0`
(depending only on `d`, `ρ`, and `m`) such that for every conforming polyhedral mesh `M`, every
cell `K` containing `Metric.ball xK (ρ * M.cellDiam K)`, every face `σ ∈ M.cellFaces K`, and
every polynomial `q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m`,
$$\int_\sigma |q(y)|^2\,d\mathcal{H}^{d-1}(y)
  \le C_{\mathrm{tr}}\, h_K^{-1} \int_K |q(x)|^2\,dx.$$ -/
theorem PolyhedralMesh.setIntegral_face_sq_le_of_mem_polyFunSubmodule
    (d : ℕ) (hd : 0 < d) {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) :
    ∃ C_tr : ℝ, 0 < C_tr ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolyhedralMesh d Ω)
        (K : M.Cell) (xK : EuclideanSpace ℝ (Fin d)),
        Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K →
        ∀ {σ : M.Face}, σ ∈ M.cellFaces K →
          ∀ q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m,
            ∫ y in M.face σ, (q y) ^ 2 ∂μHE[d - 1] ≤
              C_tr * (M.cellDiam K)⁻¹ * ∫ x in M.cell K, (q x) ^ 2 := by
  obtain ⟨C_inv, hC_inv_pos, hC_inv⟩ :=
    PolyhedralMesh.setIntegral_cell_fderiv_norm_sq_le_of_mem_polyFunSubmodule d hd hρ m
  let C_tr : ℝ := ((d : ℝ) + 1) / ρ + 1 / ρ * C_inv
  refine ⟨C_tr, by positivity, fun {Ω} M K xK hball {σ} hσ q hq ↦ ?_⟩
  have hK_pos : 0 < M.cellDiam K := M.cellDiam_pos K
  have hq_cd : ContDiff ℝ 1 q :=
    (FiniteElement.analyticOnNhd_of_mem_polyFunSubmodule hq).contDiff
  have htr := M.setIntegral_face_sq_le_of_contDiff K hρ hball hσ hq_cd
  have hgrad := hC_inv M K xK hball q hq
  have hmul := mul_le_mul_of_nonneg_left hgrad (show 0 ≤ 1 / ρ * M.cellDiam K by positivity)
  have halg : 1 / ρ * M.cellDiam K *
      (C_inv * (M.cellDiam K)⁻¹ ^ 2 * ∫ x in M.cell K, (q x) ^ 2) =
      (1 / ρ * C_inv) * (M.cellDiam K)⁻¹ * ∫ x in M.cell K, (q x) ^ 2 := by
    field_simp [hK_pos.ne']
  have hsum : ((d : ℝ) + 1) / ρ * (M.cellDiam K)⁻¹ * (∫ x in M.cell K, (q x) ^ 2) +
      (1 / ρ * C_inv) * (M.cellDiam K)⁻¹ * (∫ x in M.cell K, (q x) ^ 2) =
      C_tr * (M.cellDiam K)⁻¹ * ∫ x in M.cell K, (q x) ^ 2 := by
    dsimp only [C_tr]
    ring
  linarith [htr, hmul, halg, hsum]

end PolynomialInverseOnCell

end NumericalAnalysis.PolyhedralFEM

end
