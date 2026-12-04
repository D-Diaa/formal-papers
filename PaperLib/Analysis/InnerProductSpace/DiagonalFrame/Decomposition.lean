module

public import PaperLib.Analysis.InnerProductSpace.DiagonalFrame.FrameConstants
public import PaperLib.Analysis.InnerProductSpace.MoorePenrose

import Mathlib.Analysis.PSeries

/-!
# Diagonal Frame Decomposition and Filtered Reconstruction Operators

Diagonal frame decompositions (DFD) `(u, v, κ)` for bounded linear operators `K : X →L[𝕜] Y`
between complete Hilbert spaces over `𝕜` (`[RCLike 𝕜]`), DFD filtered reconstruction operators
and continuous linear bounds, Picard inversion with closed-range and Moore–Penrose equivalence
under singular-value lower bounds, general source sets, worst-case error and modulus of
continuity, discrepancy thresholds and intervals, Tikhonov filter inequalities, and finite- and
infinite-dimensional DFD witnesses.

## Main declarations

* Diagonal frame decomposition (`PaperLib.DiagonalFrame`): `IsDiagonalFrameDecomp`,
  `isDiagonalFrameDecomp_def`, `isDiagonalFrameDecomp_iff`,
  `IsDiagonalFrameDecomp.u_frame`, `IsDiagonalFrameDecomp.v_frame`,
  `IsDiagonalFrameDecomp.kappa_pos`, `IsDiagonalFrameDecomp.adjoint_v`,
  `IsDiagonalFrameDecomp.u_mem`, `IsDiagonalFrameDecomp.v_mem`,
  `IsDiagonalFrameDecomp.inner_v_apply`, `IsDiagonalFrameDecomp.inner_v_apply_of_mem`,
  `IsDiagonalFrameDecomp.dualSynthesisU`, `IsDiagonalFrameDecomp.dual_u_inner_eq_ite`,
  `IsDiagonalFrameDecomp.inner_dual_u_eq_ite`.
* Filtered DFD operators (`PaperLib.DiagonalFrame`): `IsDiagonalFrameDecomp.dfdFilteredOp`,
  `IsDiagonalFrameDecomp.dfdFilteredOp_def`, `IsDiagonalFrameDecomp.dfdFilteredOp_apply`,
  `IsDiagonalFrameDecomp.summable_filteredOp_of_bdd`,
  `IsDiagonalFrameDecomp.hasSum_filteredOp_of_bdd`,
  `IsDiagonalFrameDecomp.dfdFilteredOp_mem`,
  `IsDiagonalFrameDecomp.dfdFilteredOp_apply_eq_dualSynthesis`,
  `IsDiagonalFrameDecomp.dfdFilteredCLM`, `IsDiagonalFrameDecomp.dfdFilteredCLM_apply`,
  `IsDiagonalFrameDecomp.norm_dfdFilteredCLM_apply_le`,
  `IsDiagonalFrameDecomp.norm_dfdFilteredCLM_apply_le_norm`.
* Picard pseudoinverse and Moore–Penrose (`PaperLib.DiagonalFrame`):
  `IsDiagonalFrameDecomp.dfdPicardOp`, `IsDiagonalFrameDecomp.dfdPicardOp_def`,
  `IsDiagonalFrameDecomp.dfdPicardOp_apply`, `IsDiagonalFrameDecomp.dfdPicardOp_mem`,
  `IsDiagonalFrameDecomp.dfdPicardCLM`, `IsDiagonalFrameDecomp.dfdPicardCLM_apply`,
  `IsDiagonalFrameDecomp.norm_apply_le_of_bddBelow`,
  `IsDiagonalFrameDecomp.range_isClosed_of_bddBelow`,
  `IsDiagonalFrameDecomp.dfdPicardCLM_comp_apply`,
  `IsDiagonalFrameDecomp.dfdPicardCLM_eq_moorePenrose`.
* Source sets, worst-case error, and modulus (`PaperLib.DiagonalFrame`): `dfdSourceSet`,
  `dfdSourceSet_def`, `mem_dfdSourceSet`, `zero_mem_dfdSourceSet`, `neg_mem_dfdSourceSet`,
  `worstCaseError`, `worstCaseError_def`, `modulusOfContinuity`, `modulusOfContinuity_def`,
  `le_worstCaseError_of_mem`, `worstCaseError_le_of_forall`, `le_modulusOfContinuity_of_mem`,
  `modulusOfContinuity_le_worstCaseError`, `modulusOfContinuity_le_iInf_worstCaseError`.
* Discrepancy threshold and Tikhonov filter (`PaperLib.DiagonalFrame`): `discrepancyThreshold`,
  `discrepancyThreshold_def`, `discrepancyThreshold_apply`, `discrepancyInterval`,
  `discrepancyInterval_def`, `mem_discrepancyInterval`, `tikhonovFilter`,
  `tikhonovFilter_def`, `tikhonovFilter_apply`, `tikhonovFilter_nonneg`,
  `one_sub_mul_tikhonovFilter`, `sqrt_mul_tikhonovFilter_le`,
  `one_sub_mul_tikhonovFilter_mul_rpow_le`.
* Finite- and infinite-dimensional witnesses (`PaperLib.DiagonalFrame`):
  `exists_isDiagonalFrameDecomp_finTwo`, `exists_isDiagonalFrameDecomp_l2`.

## References

* H. W. Engl, M. Hanke, and A. Neubauer, *Regularization of Inverse Problems*, Springer, 1996,
  `doi:10.1007/978-94-009-1740-8`.
* K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser, 2001,
  `doi:10.1007/978-1-4612-0003-1`.
* E. J. Candès and D. L. Donoho, *Recovering edges in ill-posed inverse problems: optimality of
  curvelet frames*, The Annals of Statistics (2002), `doi:10.1214/aos/1028674842`.
* P. Mathé and S. V. Pereverzev, *Geometry of linear ill-posed problems in variable Hilbert
  scales*, Inverse Problems **19** (2003), `doi:10.1088/0266-5611/19/3/319`.
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap _root_.InnerProductSpace PaperLib.InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace PaperLib.DiagonalFrame

/-! ### Diagonal frame decompositions -/

section Decomp

variable {𝕜 X Y ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]

/-- A **diagonal frame decomposition** (DFD) of a bounded linear operator `K : X →L[𝕜] Y`
consists of an `(Au, Bu)`-subspace frame `u : ι → X` for `(ker K)ᗮ`, an `(Av, Bv)`-subspace
frame `v : ι → Y` for `closure (range K)`, and positive singular values `κ : ι → ℝ` satisfying
`K† (v i) = (κ i : 𝕜) • u i` for all `i : ι`. -/
def IsDiagonalFrameDecomp (K : X →L[𝕜] Y) (u : ι → X) (v : ι → Y) (κ : ι → ℝ)
    (Au Bu Av Bv : ℝ) : Prop :=
  IsSubspaceFrame 𝕜 (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ u Au Bu ∧
    IsSubspaceFrame 𝕜 (LinearMap.range (K : X →ₗ[𝕜] Y)).topologicalClosure v Av Bv ∧
    (∀ i : ι, 0 < κ i) ∧
    (∀ i : ι, K.adjoint (v i) = (κ i : 𝕜) • u i)

/-- Definitional equation for `PaperLib.DiagonalFrame.IsDiagonalFrameDecomp`. -/
theorem isDiagonalFrameDecomp_def (K : X →L[𝕜] Y) (u : ι → X) (v : ι → Y) (κ : ι → ℝ)
    (Au Bu Av Bv : ℝ) :
    IsDiagonalFrameDecomp K u v κ Au Bu Av Bv =
      (IsSubspaceFrame 𝕜 (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ u Au Bu ∧
        IsSubspaceFrame 𝕜 (LinearMap.range (K : X →ₗ[𝕜] Y)).topologicalClosure v Av Bv ∧
        (∀ i : ι, 0 < κ i) ∧
        (∀ i : ι, K.adjoint (v i) = (κ i : 𝕜) • u i)) := by rfl

/-- Characterization of `PaperLib.DiagonalFrame.IsDiagonalFrameDecomp`. -/
@[grind =]
theorem isDiagonalFrameDecomp_iff {K : X →L[𝕜] Y} {u : ι → X} {v : ι → Y} {κ : ι → ℝ}
    {Au Bu Av Bv : ℝ} :
    IsDiagonalFrameDecomp K u v κ Au Bu Av Bv ↔
      IsSubspaceFrame 𝕜 (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ u Au Bu ∧
        IsSubspaceFrame 𝕜 (LinearMap.range (K : X →ₗ[𝕜] Y)).topologicalClosure v Av Bv ∧
        (∀ i : ι, 0 < κ i) ∧
        (∀ i : ι, K.adjoint (v i) = (κ i : 𝕜) • u i) := by rfl

variable {K : X →L[𝕜] Y} {u : ι → X} {v : ι → Y} {κ : ι → ℝ} {Au Bu Av Bv : ℝ}

/-- The domain subspace frame `u` on `(ker K)ᗮ`. -/
theorem IsDiagonalFrameDecomp.u_frame (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv) :
    IsSubspaceFrame 𝕜 (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ u Au Bu :=
  h.1

/-- The codomain subspace frame `v` on `closure (range K)`. -/
theorem IsDiagonalFrameDecomp.v_frame (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv) :
    IsSubspaceFrame 𝕜 (LinearMap.range (K : X →ₗ[𝕜] Y)).topologicalClosure v Av Bv :=
  h.2.1

/-- Positivity `0 < κ i` of the DFD singular values. -/
theorem IsDiagonalFrameDecomp.kappa_pos (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv)
    (i : ι) : 0 < κ i :=
  h.2.2.1 i

/-- Quasi-singular relation `K† (v i) = (κ i : 𝕜) • u i`. -/
theorem IsDiagonalFrameDecomp.adjoint_v (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv)
    (i : ι) : K.adjoint (v i) = (κ i : 𝕜) • u i :=
  h.2.2.2 i

/-- Membership `u i ∈ (ker K)ᗮ`. -/
theorem IsDiagonalFrameDecomp.u_mem (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv) (i : ι) :
    u i ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ :=
  h.u_frame.mem i

/-- Membership `v i ∈ closure (range K)`. -/
theorem IsDiagonalFrameDecomp.v_mem (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv) (i : ι) :
    v i ∈ (LinearMap.range (K : X →ₗ[𝕜] Y)).topologicalClosure :=
  h.v_frame.mem i

/-- Orthogonal vanishing `⟪u i, x⟫_𝕜 = 0` for kernel elements `x ∈ ker K`. -/
theorem IsDiagonalFrameDecomp.inner_u_eq_zero_of_mem_ker
    (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv) (i : ι)
    {x : X} (hx : x ∈ LinearMap.ker (K : X →ₗ[𝕜] Y)) :
    ⟪u i, x⟫_𝕜 = 0 := by
  have hu : u i ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ := h.u_mem i
  rw [Submodule.mem_orthogonal] at hu
  exact inner_eq_zero_symm.mp (hu x hx)

/-- Orthogonal vanishing `⟪v i, y⟫_𝕜 = 0` for `y ∈ (range K)ᗮ`. -/
theorem IsDiagonalFrameDecomp.inner_v_eq_zero_of_mem_orthogonal_range
    (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv) (i : ι)
    {y : Y} (hy : y ∈ (LinearMap.range (K : X →ₗ[𝕜] Y))ᗮ) :
    ⟪v i, y⟫_𝕜 = 0 := by
  have hv : v i ∈ (LinearMap.range (K : X →ₗ[𝕜] Y)).topologicalClosure := h.v_mem i
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal] at hv
  exact inner_eq_zero_symm.mp (hv y hy)

/-- Fundamental DFD inner-product relation `⟪v i, K x⟫_𝕜 = (κ i : 𝕜) * ⟪u i, x⟫_𝕜`. -/
theorem IsDiagonalFrameDecomp.inner_v_apply (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv)
    (i : ι) (x : X) : ⟪v i, K x⟫_𝕜 = (κ i : 𝕜) * ⟪u i, x⟫_𝕜 := by
  calc ⟪v i, K x⟫_𝕜 = ⟪K.adjoint (v i), x⟫_𝕜 := (K.adjoint_inner_left x (v i)).symm
    _ = ⟪(κ i : 𝕜) • u i, x⟫_𝕜 := by rw [h.adjoint_v i]
    _ = (κ i : 𝕜) * ⟪u i, x⟫_𝕜 := by rw [inner_smul_left, RCLike.conj_ofReal]

/-- Range-element inner-product representation: any `y ∈ range K` admits `x ∈ (ker K)ᗮ` with
`K x = y` and `⟪v i, y⟫_𝕜 = (κ i : 𝕜) * ⟪u i, x⟫_𝕜` for all `i : ι`. -/
theorem IsDiagonalFrameDecomp.inner_v_apply_of_mem
    (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv)
    {y : Y} (hy : y ∈ LinearMap.range (K : X →ₗ[𝕜] Y)) :
    ∃ x ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ, K x = y ∧
      ∀ i : ι, ⟪v i, y⟫_𝕜 = (κ i : 𝕜) * ⟪u i, x⟫_𝕜 := by
  obtain ⟨z, hz⟩ := hy
  let x : X := (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ.starProjection z
  have hxmem : x ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ := Submodule.starProjection_apply_mem _ z
  have hKx : K x = y := by
    have hsub : z - x ∈ LinearMap.ker (K : X →ₗ[𝕜] Y) := by
      have hkerClosed : IsClosed (LinearMap.ker (K : X →ₗ[𝕜] Y) : Set X) :=
        isClosed_singleton.preimage K.continuous
      have hmem : z - x ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮᗮ :=
        (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ.sub_starProjection_mem_orthogonal z
      rw [Submodule.orthogonal_orthogonal_eq_closure, ← SetLike.mem_coe,
        Submodule.topologicalClosure_coe, hkerClosed.closure_eq] at hmem
      exact hmem
    rw [LinearMap.mem_ker, coe_coe, map_sub, sub_eq_zero] at hsub
    exact hsub.symm.trans hz
  exact ⟨x, hxmem, hKx, fun i ↦ hKx ▸ h.inner_v_apply i x⟩

/-- Canonical dual synthesis operator `T_{\tilde{u}}^* : ℓ²(ι, 𝕜) →L[𝕜] X` of the domain frame
`u`. -/
def IsDiagonalFrameDecomp.dualSynthesisU (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv) :
    lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] X :=
  h.u_frame.dualSynthesisCLM

/-- Definitional equation for `IsDiagonalFrameDecomp.dualSynthesisU`. -/
theorem IsDiagonalFrameDecomp.dualSynthesisU_def
    (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv) :
    h.dualSynthesisU = h.u_frame.dualSynthesisCLM := by rfl

/-- Unconditional dual-frame synthesis expansion for elements `x ∈ (ker K)ᗮ`. -/
theorem IsDiagonalFrameDecomp.hasSum_inner_dual_u
    (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv)
    {x : X} (hx : x ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ) :
    HasSum (fun i : ι ↦ ⟪u i, x⟫_𝕜 • h.u_frame.dualFamily i) x :=
  h.u_frame.hasSum_inner_dualFamily hx

/-- DFD Picard reconstruction series `∑' i, (κ i)⁻¹ * ⟪v i, K x⟫_𝕜 • \tilde{u}_i = x` for
`x ∈ (ker K)ᗮ`. -/
theorem IsDiagonalFrameDecomp.hasSum_inv_kappa_inner_v_dual_u
    (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv)
    {x : X} (hx : x ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ) :
    HasSum (fun i : ι ↦ ((((κ i)⁻¹ : ℝ) : 𝕜) * ⟪v i, K x⟫_𝕜) • h.u_frame.dualFamily i) x := by
  have hterm :
      (fun i : ι ↦ ((((κ i)⁻¹ : ℝ) : 𝕜) * ⟪v i, K x⟫_𝕜) • h.u_frame.dualFamily i) =
      fun i : ι ↦ ⟪u i, x⟫_𝕜 • h.u_frame.dualFamily i := by
    ext i
    rw [h.inner_v_apply i x, ← mul_assoc, ← RCLike.ofReal_mul,
      inv_mul_cancel₀ (h.kappa_pos i).ne', RCLike.ofReal_one, one_mul]
  rw [hterm]
  exact h.hasSum_inner_dual_u hx

/-- Biorthogonality `⟪\tilde{u}_i, u_j⟫_𝕜 = δ_{ij}` when `u` is minimal. -/
theorem IsDiagonalFrameDecomp.dual_u_inner_eq_ite [DecidableEq ι]
    (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv) (hm : IsMinimalFamily 𝕜 u) (i j : ι) :
    ⟪h.u_frame.dualFamily i, u j⟫_𝕜 = if i = j then 1 else 0 :=
  h.u_frame.dualFamily_inner_eq_ite hm i j

/-- Transposed biorthogonality `⟪u_i, \tilde{u}_j⟫_𝕜 = δ_{ij}` when `u` is minimal. -/
theorem IsDiagonalFrameDecomp.inner_dual_u_eq_ite [DecidableEq ι]
    (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv) (hm : IsMinimalFamily 𝕜 u) (i j : ι) :
    ⟪u i, h.u_frame.dualFamily j⟫_𝕜 = if i = j then 1 else 0 :=
  h.u_frame.inner_dualFamily_eq_ite hm i j

omit [CompleteSpace Y] in
private lemma ker_orthogonal_ne_bot_of_ne_zero (hK : K ≠ 0) :
    (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ ≠ ⊥ := by
  intro hbot
  apply hK
  ext x
  have hkerClosed : IsClosed (LinearMap.ker (K : X →ₗ[𝕜] Y) : Set X) :=
    isClosed_singleton.preimage K.continuous
  have hx : x ∈ LinearMap.ker (K : X →ₗ[𝕜] Y) := by
    have hx' : x ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮᗮ := by
      rw [hbot, Submodule.bot_orthogonal_eq_top]
      trivial
    rw [Submodule.orthogonal_orthogonal_eq_closure, ← SetLike.mem_coe,
      Submodule.topologicalClosure_coe, hkerClosed.closure_eq] at hx'
    exact hx'
  rwa [LinearMap.mem_ker, coe_coe] at hx

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma closure_range_ne_bot_of_ne_zero (hK : K ≠ 0) :
    (LinearMap.range (K : X →ₗ[𝕜] Y)).topologicalClosure ≠ ⊥ := by
  intro hbot
  apply hK
  ext x
  have hx : K x ∈ (LinearMap.range (K : X →ₗ[𝕜] Y)).topologicalClosure :=
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ x)
  rw [hbot, Submodule.mem_bot] at hx
  exact hx

/-! ### Filtered DFD reconstruction operators and boundedness -/

/-- Filtered DFD reconstruction series
`R_g(y) = ∑' i, (κ i * g (κ i ^ 2)) * ⟪v i, y⟫_𝕜 • \tilde{u}_i` (totalized to `0` if
non-summable). -/
def IsDiagonalFrameDecomp.dfdFilteredOp (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv)
    (g : ℝ → ℝ) (y : Y) : X :=
  ∑' i : ι, ((((κ i * g (κ i ^ 2) : ℝ) : 𝕜) * ⟪v i, y⟫_𝕜) • h.u_frame.dualFamily i)

/-- Definitional equation for `IsDiagonalFrameDecomp.dfdFilteredOp`. -/
theorem IsDiagonalFrameDecomp.dfdFilteredOp_def (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv)
    (g : ℝ → ℝ) :
    h.dfdFilteredOp g = fun y : Y ↦
      ∑' i : ι, ((((κ i * g (κ i ^ 2) : ℝ) : 𝕜) * ⟪v i, y⟫_𝕜) • h.u_frame.dualFamily i) := by
  rfl

/-- Pointwise evaluation formula for `IsDiagonalFrameDecomp.dfdFilteredOp`. -/
@[grind =]
theorem IsDiagonalFrameDecomp.dfdFilteredOp_apply (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv)
    (g : ℝ → ℝ) (y : Y) :
    h.dfdFilteredOp g y =
      ∑' i : ι, ((((κ i * g (κ i ^ 2) : ℝ) : 𝕜) * ⟪v i, y⟫_𝕜) • h.u_frame.dualFamily i) := by
  rfl

private lemma IsDiagonalFrameDecomp.memℓp_filtered_coeff
    (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv) (g : ℝ → ℝ) {M : ℝ}
    (hM : ∀ i : ι, |κ i * g (κ i ^ 2)| ≤ M) (y : Y) :
    Memℓp (fun i : ι ↦ (((κ i * g (κ i ^ 2) : ℝ) : 𝕜) * ⟪v i, y⟫_𝕜)) 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hsum_v : Summable (fun i : ι ↦ ‖⟪v i, y⟫_𝕜‖ ^ 2) := h.v_frame.summable_ambient y
  have hsum_c : Summable (fun i : ι ↦ ‖(((κ i * g (κ i ^ 2) : ℝ) : 𝕜) * ⟪v i, y⟫_𝕜)‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_) (hsum_v.mul_left (M ^ 2))
    rw [norm_mul, RCLike.norm_ofReal, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (hM i) 2) (sq_nonneg _)
  exact memℓp_gen (by simpa [h2, Real.rpow_two] using hsum_c)

/-- If `i ↦ κ i * g (κ i ^ 2)` is uniformly bounded, the filtered DFD series for every `y : Y` is
unconditionally summable. -/
theorem IsDiagonalFrameDecomp.summable_filteredOp_of_bdd
    (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv) {g : ℝ → ℝ}
    (hM : ∃ M : ℝ, ∀ i : ι, |κ i * g (κ i ^ 2)| ≤ M) (y : Y) :
    Summable (fun i : ι ↦
      ((((κ i * g (κ i ^ 2) : ℝ) : 𝕜) * ⟪v i, y⟫_𝕜) • h.u_frame.dualFamily i)) := by
  obtain ⟨M, hM⟩ := hM
  let c : lp (fun _ : ι ↦ 𝕜) 2 := ⟨_, h.memℓp_filtered_coeff g hM y⟩
  exact (h.u_frame.hasSum_dualSynthesisCLM c).summable

/-- Exact dual-synthesis factorization `h.dfdFilteredOp g y = h.dualSynthesisU c` for any
`c : ℓ²(ι, 𝕜)` representing the filtered coefficients. -/
theorem IsDiagonalFrameDecomp.dfdFilteredOp_apply_eq_dualSynthesis
    (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv) (g : ℝ → ℝ) (y : Y)
    {c : lp (fun _ : ι ↦ 𝕜) 2}
    (hc : ∀ i : ι, (c : ι → 𝕜) i = ((κ i * g (κ i ^ 2) : ℝ) : 𝕜) * ⟪v i, y⟫_𝕜) :
    h.dfdFilteredOp g y = h.dualSynthesisU c := by
  have hsum := h.u_frame.hasSum_dualSynthesisCLM c
  have hterm : (fun i : ι ↦ (c : ι → 𝕜) i • h.u_frame.dualFamily i) =
      fun i : ι ↦ ((((κ i * g (κ i ^ 2) : ℝ) : 𝕜) * ⟪v i, y⟫_𝕜) • h.u_frame.dualFamily i) := by
    ext i
    rw [hc i]
  rw [hterm] at hsum
  exact hsum.tsum_eq

/-- Under uniform boundedness of `i ↦ κ i * g (κ i ^ 2)`, the filtered series has sum
`h.dfdFilteredOp g y`. -/
theorem IsDiagonalFrameDecomp.hasSum_filteredOp_of_bdd
    (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv) {g : ℝ → ℝ}
    (hM : ∃ M : ℝ, ∀ i : ι, |κ i * g (κ i ^ 2)| ≤ M) (y : Y) :
    HasSum (fun i : ι ↦
      ((((κ i * g (κ i ^ 2) : ℝ) : 𝕜) * ⟪v i, y⟫_𝕜) • h.u_frame.dualFamily i))
      (h.dfdFilteredOp g y) :=
  (h.summable_filteredOp_of_bdd hM y).hasSum

/-- Every filtered DFD value lies in `(ker K)ᗮ`. -/
theorem IsDiagonalFrameDecomp.dfdFilteredOp_mem
    (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv) (g : ℝ → ℝ) (y : Y) :
    h.dfdFilteredOp g y ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ := by
  by_cases hs : Summable
      (fun i : ι ↦ ((((κ i * g (κ i ^ 2) : ℝ) : 𝕜) * ⟪v i, y⟫_𝕜) • h.u_frame.dualFamily i))
  · have hsum : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s,
        ((((κ i * g (κ i ^ 2) : ℝ) : 𝕜) * ⟪v i, y⟫_𝕜) • h.u_frame.dualFamily i))
        atTop (𝓝 (h.dfdFilteredOp g y)) := hs.hasSum
    have hmem : ∀ s : Finset ι, (∑ i ∈ s,
        ((((κ i * g (κ i ^ 2) : ℝ) : 𝕜) * ⟪v i, y⟫_𝕜) • h.u_frame.dualFamily i)) ∈
        ((LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ : Set X) := fun s ↦
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (h.u_frame.dualFamily_mem i)
    have hcl := (LinearMap.ker (K : X →ₗ[𝕜] Y)).isClosed_orthogonal
    exact hcl.mem_of_tendsto hsum (Eventually.of_forall hmem)
  · rw [dfdFilteredOp_apply, tsum_eq_zero_of_not_summable hs]
    exact Submodule.zero_mem _

private lemma IsDiagonalFrameDecomp.nonempty_index_of_ne_zero
    (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv) (hK : K ≠ 0) :
    Nonempty ι := by
  have hSne : (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ ≠ ⊥ := ker_orthogonal_ne_bot_of_ne_zero hK
  by_contra hempty
  have : IsEmpty ι := not_nonempty_iff.mp hempty
  obtain ⟨x, hxmem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hSne
  have hlow := ((isSubspaceFrame_iff.mp h.u_frame).2.2.2 x hxmem).2.1
  simp only [tsum_empty] at hlow
  have hxnorm : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
  nlinarith [h.u_frame.pos]

private lemma IsDiagonalFrameDecomp.filter_bound_nonneg
    (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv) (hK : K ≠ 0)
    {g : ℝ → ℝ} {M : ℝ} (hM : ∀ i : ι, |κ i * g (κ i ^ 2)| ≤ M) : 0 ≤ M := by
  obtain ⟨i₀⟩ := h.nonempty_index_of_ne_zero hK
  exact (abs_nonneg _).trans (hM i₀)

private lemma IsDiagonalFrameDecomp.norm_dfdFilteredOp_le_frameSeminorm
    (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv) (g : ℝ → ℝ) {M : ℝ}
    (hM : ∀ i : ι, |κ i * g (κ i ^ 2)| ≤ M) (y : Y) :
    ‖h.dfdFilteredOp g y‖ ≤
      (subspaceFrameInf 𝕜 (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ u)⁻¹ * M * frameSeminorm 𝕜 v y := by
  by_cases hK : K = 0
  · subst hK
    have hv0 : ∀ i : ι, v i = 0 := fun i ↦ by
      have hm := h.v_mem i
      simpa using hm
    have hop0 : h.dfdFilteredOp g y = 0 := by simp [dfdFilteredOp_apply, hv0]
    have hfs0 : frameSeminorm 𝕜 v y = 0 := by
      rw [frameSeminorm_def]
      simp [hv0]
    rw [hop0, norm_zero, hfs0, mul_zero]
  · have hSne : (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ ≠ ⊥ := ker_orthogonal_ne_bot_of_ne_zero hK
    have hinf_pos : 0 < subspaceFrameInf 𝕜 (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ u :=
      h.u_frame.subspaceFrameInf_pos hSne
    have hM0 : 0 ≤ M := h.filter_bound_nonneg hK hM
    let c : lp (fun _ : ι ↦ 𝕜) 2 := ⟨_, h.memℓp_filtered_coeff g hM y⟩
    rw [h.dfdFilteredOp_apply_eq_dualSynthesis g y (c := c) (fun _ ↦ rfl),
      h.dualSynthesisU_def]
    have hsyn := h.u_frame.norm_dualSynthesisCLM_apply_le hSne c
    have hc_sq : ‖c‖ ^ 2 ≤ (M * frameSeminorm 𝕜 v y) ^ 2 := by
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      have hc_tsum : ‖c‖ ^ 2 = ∑' i : ι, ‖(c : ι → 𝕜) i‖ ^ 2 := by
        simpa [h2, Real.rpow_two] using lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) c
      have hsum_v : Summable (fun i : ι ↦ ‖⟪v i, y⟫_𝕜‖ ^ 2) := h.v_frame.summable_ambient y
      have hsum_c : Summable (fun i : ι ↦ ‖(c : ι → 𝕜) i‖ ^ 2) := by
        simpa [h2, Real.rpow_two] using (lp.memℓp c).summable (by rw [h2]; positivity)
      rw [hc_tsum, mul_pow, frameSeminorm_sq, ← tsum_mul_left]
      refine hsum_c.tsum_le_tsum (fun i ↦ ?_) (hsum_v.mul_left (M ^ 2))
      change ‖((κ i * g (κ i ^ 2) : ℝ) : 𝕜) * ⟪v i, y⟫_𝕜‖ ^ 2 ≤ M ^ 2 * ‖⟪v i, y⟫_𝕜‖ ^ 2
      rw [norm_mul, RCLike.norm_ofReal, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hM i) 2) (sq_nonneg _)
    have hc_le : ‖c‖ ≤ M * frameSeminorm 𝕜 v y :=
      (sq_le_sq₀ (norm_nonneg c) (mul_nonneg hM0 (frameSeminorm_nonneg v y))).mp hc_sq
    calc ‖h.u_frame.dualSynthesisCLM c‖
        ≤ (subspaceFrameInf 𝕜 (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ u)⁻¹ * ‖c‖ := hsyn
      _ ≤ (subspaceFrameInf 𝕜 (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ u)⁻¹ *
            (M * frameSeminorm 𝕜 v y) :=
          mul_le_mul_of_nonneg_left hc_le (inv_nonneg.mpr hinf_pos.le)
      _ = (subspaceFrameInf 𝕜 (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ u)⁻¹ * M * frameSeminorm 𝕜 v y := by
          ring

private lemma IsDiagonalFrameDecomp.norm_dfdFilteredOp_le_norm
    (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv) (g : ℝ → ℝ) {M : ℝ}
    (hM : ∀ i : ι, |κ i * g (κ i ^ 2)| ≤ M) (y : Y) :
    ‖h.dfdFilteredOp g y‖ ≤
      (subspaceFrameInf 𝕜 (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ u)⁻¹ * M *
        subspaceFrameSup 𝕜 (LinearMap.range (K : X →ₗ[𝕜] Y)).topologicalClosure v * ‖y‖ := by
  by_cases hK : K = 0
  · subst hK
    have hv0 : ∀ i : ι, v i = 0 := fun i ↦ by
      have hm := h.v_mem i
      simpa using hm
    have hop0 : h.dfdFilteredOp g y = 0 := by simp [dfdFilteredOp_apply, hv0]
    rw [hop0, norm_zero]
    simp [subspaceFrameInf_def]
  · have hSne_u : (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ ≠ ⊥ := ker_orthogonal_ne_bot_of_ne_zero hK
    have hSne_v : (LinearMap.range (K : X →ₗ[𝕜] Y)).topologicalClosure ≠ ⊥ :=
      closure_range_ne_bot_of_ne_zero hK
    have hinf_u : 0 < subspaceFrameInf 𝕜 (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ u :=
      h.u_frame.subspaceFrameInf_pos hSne_u
    have hsup_v : 0 ≤ subspaceFrameSup 𝕜 (LinearMap.range (K : X →ₗ[𝕜] Y)).topologicalClosure v :=
      (h.v_frame.subspaceFrameInf_pos hSne_v).le.trans (h.v_frame.subspaceFrameInf_le_sup hSne_v)
    have hM0 : 0 ≤ M := h.filter_bound_nonneg hK hM
    have hamb := h.v_frame.frameSeminorm_sq_le_ambient y
    have hfs_sq : frameSeminorm 𝕜 v y ^ 2 ≤
        (subspaceFrameSup 𝕜 (LinearMap.range (K : X →ₗ[𝕜] Y)).topologicalClosure v * ‖y‖) ^ 2 := by
      rw [mul_pow]
      exact hamb.1.trans hamb.2
    have hfs : frameSeminorm 𝕜 v y ≤
        subspaceFrameSup 𝕜 (LinearMap.range (K : X →ₗ[𝕜] Y)).topologicalClosure v * ‖y‖ :=
      (sq_le_sq₀ (frameSeminorm_nonneg v y) (mul_nonneg hsup_v (norm_nonneg y))).mp hfs_sq
    calc ‖h.dfdFilteredOp g y‖
        ≤ (subspaceFrameInf 𝕜 (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ u)⁻¹ * M * frameSeminorm 𝕜 v y :=
          h.norm_dfdFilteredOp_le_frameSeminorm g hM y
      _ ≤ (subspaceFrameInf 𝕜 (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ u)⁻¹ * M *
            (subspaceFrameSup 𝕜 (LinearMap.range (K : X →ₗ[𝕜] Y)).topologicalClosure v * ‖y‖) :=
          mul_le_mul_of_nonneg_left hfs (mul_nonneg (inv_nonneg.mpr hinf_u.le) hM0)
      _ = (subspaceFrameInf 𝕜 (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ u)⁻¹ * M *
            subspaceFrameSup 𝕜 (LinearMap.range (K : X →ₗ[𝕜] Y)).topologicalClosure v * ‖y‖ := by
          ring

/-- Bounded linear filtered DFD reconstruction operator `R_g : Y →L[𝕜] X` when
`∀ i, |κ i * g (κ i ^ 2)| ≤ M`. -/
def IsDiagonalFrameDecomp.dfdFilteredCLM (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv)
    (g : ℝ → ℝ) (M : ℝ) (hM : ∀ i : ι, |κ i * g (κ i ^ 2)| ≤ M) : Y →L[𝕜] X :=
  LinearMap.mkContinuous
    { toFun := h.dfdFilteredOp g
      map_add' y₁ y₂ := by
        have h1 := h.hasSum_filteredOp_of_bdd ⟨M, hM⟩ y₁
        have h2 := h.hasSum_filteredOp_of_bdd ⟨M, hM⟩ y₂
        have hsum : HasSum (fun i : ι ↦
            ((((κ i * g (κ i ^ 2) : ℝ) : 𝕜) * ⟪v i, y₁ + y₂⟫_𝕜) • h.u_frame.dualFamily i))
            (h.dfdFilteredOp g y₁ + h.dfdFilteredOp g y₂) := by
          have heq : (fun i : ι ↦
              ((((κ i * g (κ i ^ 2) : ℝ) : 𝕜) * ⟪v i, y₁ + y₂⟫_𝕜) • h.u_frame.dualFamily i)) =
              fun i : ι ↦
                ((((κ i * g (κ i ^ 2) : ℝ) : 𝕜) * ⟪v i, y₁⟫_𝕜) • h.u_frame.dualFamily i) +
                ((((κ i * g (κ i ^ 2) : ℝ) : 𝕜) * ⟪v i, y₂⟫_𝕜) • h.u_frame.dualFamily i) := by
            ext i
            rw [inner_add_right, mul_add, add_smul]
          rw [heq]
          exact h1.add h2
        exact hsum.tsum_eq
      map_smul' c y := by
        have hy := h.hasSum_filteredOp_of_bdd ⟨M, hM⟩ y
        have hsum : HasSum (fun i : ι ↦
            ((((κ i * g (κ i ^ 2) : ℝ) : 𝕜) * ⟪v i, c • y⟫_𝕜) • h.u_frame.dualFamily i))
            (c • h.dfdFilteredOp g y) := by
          have heq : (fun i : ι ↦
              ((((κ i * g (κ i ^ 2) : ℝ) : 𝕜) * ⟪v i, c • y⟫_𝕜) • h.u_frame.dualFamily i)) =
              fun i : ι ↦ c •
                ((((κ i * g (κ i ^ 2) : ℝ) : 𝕜) * ⟪v i, y⟫_𝕜) • h.u_frame.dualFamily i) := by
            ext i
            rw [inner_smul_right, mul_left_comm, smul_smul]
          rw [heq]
          exact (c • ContinuousLinearMap.id 𝕜 X).hasSum hy
        exact hsum.tsum_eq }
    ((subspaceFrameInf 𝕜 (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ u)⁻¹ * M *
      subspaceFrameSup 𝕜 (LinearMap.range (K : X →ₗ[𝕜] Y)).topologicalClosure v)
    (fun y ↦ h.norm_dfdFilteredOp_le_norm g hM y)

/-- Pointwise evaluation of `IsDiagonalFrameDecomp.dfdFilteredCLM` equals
`IsDiagonalFrameDecomp.dfdFilteredOp`. -/
@[simp, grind =]
theorem IsDiagonalFrameDecomp.dfdFilteredCLM_apply
    (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv)
    (g : ℝ → ℝ) (M : ℝ) (hM : ∀ i : ι, |κ i * g (κ i ^ 2)| ≤ M) (y : Y) :
    h.dfdFilteredCLM g M hM y = h.dfdFilteredOp g y := by
  rfl

/-- Range membership `h.dfdFilteredCLM g M hM y ∈ (ker K)ᗮ`. -/
theorem IsDiagonalFrameDecomp.dfdFilteredCLM_apply_mem
    (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv)
    (g : ℝ → ℝ) (M : ℝ) (hM : ∀ i : ι, |κ i * g (κ i ^ 2)| ≤ M) (y : Y) :
    h.dfdFilteredCLM g M hM y ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ :=
  h.dfdFilteredOp_mem g y

/-- Frame-seminorm bound
`‖h.dfdFilteredCLM g M hM y‖ ≤ |u|_inf⁻¹ * M * ‖y‖_v`. -/
theorem IsDiagonalFrameDecomp.norm_dfdFilteredCLM_apply_le
    (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv)
    (g : ℝ → ℝ) (M : ℝ) (hM : ∀ i : ι, |κ i * g (κ i ^ 2)| ≤ M) (y : Y) :
    ‖h.dfdFilteredCLM g M hM y‖ ≤
      (subspaceFrameInf 𝕜 (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ u)⁻¹ * M * frameSeminorm 𝕜 v y :=
  h.norm_dfdFilteredOp_le_frameSeminorm g hM y

/-- Ambient-norm bound
`‖h.dfdFilteredCLM g M hM y‖ ≤ |u|_inf⁻¹ * M * |v|_sup * ‖y‖`. -/
theorem IsDiagonalFrameDecomp.norm_dfdFilteredCLM_apply_le_norm
    (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv)
    (g : ℝ → ℝ) (M : ℝ) (hM : ∀ i : ι, |κ i * g (κ i ^ 2)| ≤ M) (y : Y) :
    ‖h.dfdFilteredCLM g M hM y‖ ≤
      (subspaceFrameInf 𝕜 (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ u)⁻¹ * M *
        subspaceFrameSup 𝕜 (LinearMap.range (K : X →ₗ[𝕜] Y)).topologicalClosure v * ‖y‖ :=
  h.norm_dfdFilteredOp_le_norm g hM y

/-- Operator-norm bound `‖h.dfdFilteredCLM g M hM‖ ≤ |u|_inf⁻¹ * M * |v|_sup`. -/
theorem IsDiagonalFrameDecomp.norm_dfdFilteredCLM_le
    (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv)
    (g : ℝ → ℝ) (M : ℝ) (hM : ∀ i : ι, |κ i * g (κ i ^ 2)| ≤ M) :
    ‖h.dfdFilteredCLM g M hM‖ ≤
      (subspaceFrameInf 𝕜 (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ u)⁻¹ * M *
        subspaceFrameSup 𝕜 (LinearMap.range (K : X →ₗ[𝕜] Y)).topologicalClosure v := by
  refine ContinuousLinearMap.opNorm_le_bound _ ?_ (fun y ↦ h.norm_dfdFilteredOp_le_norm g hM y)
  by_cases hK : K = 0
  · subst hK
    simp [subspaceFrameInf_def]
  · have hSne_u : (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ ≠ ⊥ := ker_orthogonal_ne_bot_of_ne_zero hK
    have hSne_v : (LinearMap.range (K : X →ₗ[𝕜] Y)).topologicalClosure ≠ ⊥ :=
      closure_range_ne_bot_of_ne_zero hK
    have hinf_u := h.u_frame.subspaceFrameInf_pos hSne_u
    have hsup_v :=
      (h.v_frame.subspaceFrameInf_pos hSne_v).le.trans (h.v_frame.subspaceFrameInf_le_sup hSne_v)
    have hM0 : 0 ≤ M := h.filter_bound_nonneg hK hM
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hinf_u.le) hM0) hsup_v

/-! ### Picard inversion, closed range, and Moore–Penrose equivalence -/

/-- DFD Picard inversion series `∑' i, (κ i)⁻¹ * ⟪v i, y⟫_𝕜 • \tilde{u}_i`, obtained from
`dfdFilteredOp` with filter `g(μ) = μ⁻¹` (totalized to `0` if non-summable). -/
def IsDiagonalFrameDecomp.dfdPicardOp (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv)
    (y : Y) : X :=
  h.dfdFilteredOp (fun μ ↦ μ⁻¹) y

/-- Definitional equation for `IsDiagonalFrameDecomp.dfdPicardOp`. -/
theorem IsDiagonalFrameDecomp.dfdPicardOp_def (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv) :
    h.dfdPicardOp = h.dfdFilteredOp (fun μ ↦ μ⁻¹) := by rfl

/-- Simplified pointwise series for `IsDiagonalFrameDecomp.dfdPicardOp` using `κ i > 0`. -/
@[grind =]
theorem IsDiagonalFrameDecomp.dfdPicardOp_apply (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv)
    (y : Y) :
    h.dfdPicardOp y =
      ∑' i : ι, ((((κ i)⁻¹ : ℝ) : 𝕜) * ⟪v i, y⟫_𝕜) • h.u_frame.dualFamily i := by
  have hterm : (fun i : ι ↦ (((κ i * (κ i ^ 2)⁻¹ : ℝ) : 𝕜) * ⟪v i, y⟫_𝕜) •
      h.u_frame.dualFamily i) =
      fun i : ι ↦ ((((κ i)⁻¹ : ℝ) : 𝕜) * ⟪v i, y⟫_𝕜) • h.u_frame.dualFamily i := by
    ext i
    have hki : κ i ≠ 0 := (h.kappa_pos i).ne'
    rw [show κ i * (κ i ^ 2)⁻¹ = (κ i)⁻¹ by field_simp [hki]]
  rw [dfdPicardOp, dfdFilteredOp_apply, hterm]

/-- Every Picard-inversion value lies in `(ker K)ᗮ`. -/
theorem IsDiagonalFrameDecomp.dfdPicardOp_mem (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv)
    (y : Y) :
    h.dfdPicardOp y ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ :=
  h.dfdFilteredOp_mem (fun μ ↦ μ⁻¹) y

private lemma IsDiagonalFrameDecomp.picard_filter_bound
    (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv) {κ₀ : ℝ}
    (hκ₀ : 0 < κ₀ ∧ ∀ i : ι, κ₀ ≤ κ i) (i : ι) :
    |κ i * (κ i ^ 2)⁻¹| ≤ κ₀⁻¹ := by
  have hki : 0 < κ i := h.kappa_pos i
  rw [show κ i * (κ i ^ 2)⁻¹ = (κ i)⁻¹ by field_simp [hki.ne'],
    abs_of_pos (inv_pos.mpr hki)]
  exact inv_anti₀ hκ₀.1 (hκ₀.2 i)

/-- Bounded linear Picard inverse operator `Y →L[𝕜] X` when the singular values satisfy a
uniform positive lower bound `0 < κ₀ ≤ κ i`. -/
def IsDiagonalFrameDecomp.dfdPicardCLM (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv)
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀ ∧ ∀ i : ι, κ₀ ≤ κ i) : Y →L[𝕜] X :=
  h.dfdFilteredCLM (fun μ ↦ μ⁻¹) κ₀⁻¹ (h.picard_filter_bound hκ₀)

/-- Pointwise evaluation of `IsDiagonalFrameDecomp.dfdPicardCLM` equals
`IsDiagonalFrameDecomp.dfdPicardOp`. -/
@[simp, grind =]
theorem IsDiagonalFrameDecomp.dfdPicardCLM_apply
    (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv)
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀ ∧ ∀ i : ι, κ₀ ≤ κ i) (y : Y) :
    h.dfdPicardCLM hκ₀ y = h.dfdPicardOp y := by
  rfl

/-- Frame-seminorm bound for `dfdPicardCLM` under `0 < κ₀ ≤ κ i`. -/
theorem IsDiagonalFrameDecomp.norm_dfdPicardCLM_apply_le_frameSeminorm
    (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv)
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀ ∧ ∀ i : ι, κ₀ ≤ κ i) (y : Y) :
    ‖h.dfdPicardCLM hκ₀ y‖ ≤
      (subspaceFrameInf 𝕜 (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ u)⁻¹ * κ₀⁻¹ * frameSeminorm 𝕜 v y :=
  h.norm_dfdFilteredCLM_apply_le _ _ _ y

/-- Norm bound `‖h.dfdPicardCLM hκ₀ y‖ ≤ |u|_inf⁻¹ * κ₀⁻¹ * |v|_sup * ‖y‖` under a uniform
singular-value lower bound `0 < κ₀ ≤ κ i`. -/
theorem IsDiagonalFrameDecomp.norm_apply_le_of_bddBelow
    (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv)
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀ ∧ ∀ i : ι, κ₀ ≤ κ i) (y : Y) :
    ‖h.dfdPicardCLM hκ₀ y‖ ≤
      (subspaceFrameInf 𝕜 (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ u)⁻¹ * κ₀⁻¹ *
        subspaceFrameSup 𝕜 (LinearMap.range (K : X →ₗ[𝕜] Y)).topologicalClosure v * ‖y‖ :=
  h.norm_dfdFilteredCLM_apply_le_norm _ _ _ y

/-- On `(ker K)ᗮ`, `h.dfdPicardCLM hκ₀` is a left inverse of `K`:
`h.dfdPicardCLM hκ₀ (K x) = x` for all `x ∈ (ker K)ᗮ`. -/
theorem IsDiagonalFrameDecomp.dfdPicardCLM_comp_apply
    (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv)
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀ ∧ ∀ i : ι, κ₀ ≤ κ i)
    {x : X} (hx : x ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ) :
    h.dfdPicardCLM hκ₀ (K x) = x := by
  rw [dfdPicardCLM_apply, dfdPicardOp_apply]
  exact (h.hasSum_inv_kappa_inner_v_dual_u hx).tsum_eq

/-- If `K` admits a DFD whose singular values are uniformly bounded below (`0 < κ₀ ≤ κ i`), then
`K` has closed range in `Y`. -/
theorem IsDiagonalFrameDecomp.range_isClosed_of_bddBelow
    (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv)
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀ ∧ ∀ i : ι, κ₀ ≤ κ i) :
    IsClosed (LinearMap.range (K : X →ₗ[𝕜] Y) : Set Y) := by
  have hset : (LinearMap.range (K : X →ₗ[𝕜] Y) : Set Y) =
      {y : Y | K (h.dfdPicardCLM hκ₀ y) = y} := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hxmem, hKx, _⟩ := h.inner_v_apply_of_mem hy
      change K (h.dfdPicardCLM hκ₀ y) = y
      rw [← hKx, h.dfdPicardCLM_comp_apply hκ₀ hxmem]
    · intro hy
      exact ⟨h.dfdPicardCLM hκ₀ y, hy⟩
  rw [hset]
  exact isClosed_eq (K.continuous.comp (h.dfdPicardCLM hκ₀).continuous) continuous_id

/-- Whenever the DFD singular values satisfy `0 < κ₀ ≤ κ i`, the bounded Picard operator
`h.dfdPicardCLM hκ₀` coincides with the bounded Moore–Penrose pseudoinverse `K.moorePenrose`. -/
theorem IsDiagonalFrameDecomp.dfdPicardCLM_eq_moorePenrose
    (h : IsDiagonalFrameDecomp K u v κ Au Bu Av Bv)
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀ ∧ ∀ i : ι, κ₀ ≤ κ i) :
    h.dfdPicardCLM hκ₀ = K.moorePenrose (h.range_isClosed_of_bddBelow hκ₀) := by
  have hclosed := h.range_isClosed_of_bddBelow hκ₀
  have : CompleteSpace (LinearMap.range (K : X →ₗ[𝕜] Y)) := hclosed.completeSpace_coe
  ext y
  have horth : y - (LinearMap.range (K : X →ₗ[𝕜] Y)).starProjection y ∈
      (LinearMap.range (K : X →ₗ[𝕜] Y))ᗮ :=
    (LinearMap.range (K : X →ₗ[𝕜] Y)).sub_starProjection_mem_orthogonal y
  have hv_eq : ∀ i : ι,
      ⟪v i, y⟫_𝕜 = ⟪v i, (LinearMap.range (K : X →ₗ[𝕜] Y)).starProjection y⟫_𝕜 := fun i ↦ by
    have hzero := h.inner_v_eq_zero_of_mem_orthogonal_range i horth
    rw [inner_sub_right, sub_eq_zero] at hzero
    exact hzero
  have hpic_proj : h.dfdPicardCLM hκ₀ y =
      h.dfdPicardCLM hκ₀ ((LinearMap.range (K : X →ₗ[𝕜] Y)).starProjection y) := by
    simp only [dfdPicardCLM_apply, dfdPicardOp_apply, hv_eq]
  rw [hpic_proj, ← K.apply_moorePenrose_eq_starProjection hclosed y]
  exact h.dfdPicardCLM_comp_apply hκ₀ (K.moorePenrose_apply_mem_ker_orthogonal hclosed y)

end Decomp

/-! ### Source sets, worst-case error, and modulus of continuity -/

section SourceSet

variable {𝕜 X Y ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]

/-- General DFD source set
`M_{φ, E} = {x ∈ (ker K)ᗮ | ∑' i, (φ (κ i ^ 2))⁻¹ * ‖⟪u i, x⟫_𝕜‖ ^ 2 ≤ E ^ 2}`. -/
def dfdSourceSet (K : X →L[𝕜] Y) (u : ι → X) (κ : ι → ℝ) (φ : ℝ → ℝ) (E : ℝ) : Set X :=
  {x : X | x ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ ∧
    Summable (fun i : ι ↦ (φ (κ i ^ 2))⁻¹ * ‖⟪u i, x⟫_𝕜‖ ^ 2) ∧
    (∑' i : ι, (φ (κ i ^ 2))⁻¹ * ‖⟪u i, x⟫_𝕜‖ ^ 2) ≤ E ^ 2}

/-- Definitional equation for `PaperLib.DiagonalFrame.dfdSourceSet`. -/
theorem dfdSourceSet_def (K : X →L[𝕜] Y) (u : ι → X) (κ : ι → ℝ) (φ : ℝ → ℝ) (E : ℝ) :
    dfdSourceSet K u κ φ E =
      {x : X | x ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ ∧
        Summable (fun i : ι ↦ (φ (κ i ^ 2))⁻¹ * ‖⟪u i, x⟫_𝕜‖ ^ 2) ∧
        (∑' i : ι, (φ (κ i ^ 2))⁻¹ * ‖⟪u i, x⟫_𝕜‖ ^ 2) ≤ E ^ 2} := by rfl

/-- Membership characterization for `PaperLib.DiagonalFrame.dfdSourceSet`. -/
@[grind =]
theorem mem_dfdSourceSet {K : X →L[𝕜] Y} {u : ι → X} {κ : ι → ℝ} {φ : ℝ → ℝ} {E : ℝ} {x : X} :
    x ∈ dfdSourceSet K u κ φ E ↔
      x ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ ∧
        Summable (fun i : ι ↦ (φ (κ i ^ 2))⁻¹ * ‖⟪u i, x⟫_𝕜‖ ^ 2) ∧
        (∑' i : ι, (φ (κ i ^ 2))⁻¹ * ‖⟪u i, x⟫_𝕜‖ ^ 2) ≤ E ^ 2 := by rfl

/-- Zero belongs to every `dfdSourceSet`. -/
theorem zero_mem_dfdSourceSet (K : X →L[𝕜] Y) (u : ι → X) (κ : ι → ℝ) (φ : ℝ → ℝ) (E : ℝ) :
    (0 : X) ∈ dfdSourceSet K u κ φ E := by
  refine ⟨Submodule.zero_mem _, ?_, ?_⟩
  · simp
  · simpa using sq_nonneg E

/-- Every `dfdSourceSet` is closed under negation. -/
theorem neg_mem_dfdSourceSet {K : X →L[𝕜] Y} {u : ι → X} {κ : ι → ℝ} {φ : ℝ → ℝ} {E : ℝ}
    {x : X} (hx : x ∈ dfdSourceSet K u κ φ E) :
    -x ∈ dfdSourceSet K u κ φ E := by
  rcases mem_dfdSourceSet.mp hx with ⟨hxker, hxsum, hxle⟩
  refine mem_dfdSourceSet.mpr ⟨Submodule.neg_mem _ hxker, ?_, ?_⟩
  · simpa [inner_neg_right, norm_neg] using hxsum
  · simpa [inner_neg_right, norm_neg] using hxle

end SourceSet

section ErrorAndModulus

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Worst-case reconstruction error
`Δ(M, δ, R) = ⨆ (x ∈ M) (y : Y) (‖K x - y‖ ≤ δ), ‖R y - x‖ₑ` in `ℝ≥0∞`. -/
def worstCaseError (K : X →L[𝕜] Y) (M : Set X) (δ : ℝ) (R : Y → X) : ℝ≥0∞ :=
  ⨆ (x : X) (_ : x ∈ M) (y : Y) (_ : ‖K x - y‖ ≤ δ), ‖R y - x‖ₑ

/-- Definitional equation for `PaperLib.DiagonalFrame.worstCaseError`. -/
theorem worstCaseError_def (K : X →L[𝕜] Y) (M : Set X) (δ : ℝ) (R : Y → X) :
    worstCaseError K M δ R =
      ⨆ (x : X) (_ : x ∈ M) (y : Y) (_ : ‖K x - y‖ ≤ δ), ‖R y - x‖ₑ := by rfl

/-- Modulus of continuity
`ω(M, δ) = ⨆ (x ∈ M) (‖K x‖ ≤ δ), ‖x‖ₑ` in `ℝ≥0∞`. -/
def modulusOfContinuity (K : X →L[𝕜] Y) (M : Set X) (δ : ℝ) : ℝ≥0∞ :=
  ⨆ (x : X) (_ : x ∈ M) (_ : ‖K x‖ ≤ δ), ‖x‖ₑ

/-- Definitional equation for `PaperLib.DiagonalFrame.modulusOfContinuity`. -/
theorem modulusOfContinuity_def (K : X →L[𝕜] Y) (M : Set X) (δ : ℝ) :
    modulusOfContinuity K M δ = ⨆ (x : X) (_ : x ∈ M) (_ : ‖K x‖ ≤ δ), ‖x‖ₑ := by rfl

/-- Pointwise lower bound `‖R y - x‖ₑ ≤ worstCaseError K M δ R` for `x ∈ M` and `‖K x - y‖ ≤ δ`. -/
theorem le_worstCaseError_of_mem {K : X →L[𝕜] Y} {M : Set X} {δ : ℝ} {R : Y → X}
    {x : X} (hx : x ∈ M) {y : Y} (hy : ‖K x - y‖ ≤ δ) :
    ‖R y - x‖ₑ ≤ worstCaseError K M δ R :=
  le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)

/-- Universal upper bound on `worstCaseError K M δ R`. -/
theorem worstCaseError_le_of_forall {K : X →L[𝕜] Y} {M : Set X} {δ : ℝ} {R : Y → X}
    {c : ℝ≥0∞} (hc : ∀ x ∈ M, ∀ y : Y, ‖K x - y‖ ≤ δ → ‖R y - x‖ₑ ≤ c) :
    worstCaseError K M δ R ≤ c :=
  iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ hc x hx y hy

/-- Pointwise lower bound `‖x‖ₑ ≤ modulusOfContinuity K M δ` for `x ∈ M` and `‖K x‖ ≤ δ`. -/
theorem le_modulusOfContinuity_of_mem {K : X →L[𝕜] Y} {M : Set X} {δ : ℝ}
    {x : X} (hx : x ∈ M) (hKx : ‖K x‖ ≤ δ) :
    ‖x‖ₑ ≤ modulusOfContinuity K M δ :=
  le_iSup₂_of_le x hx (le_iSup_of_le hKx le_rfl)

/-- Universal upper bound on `modulusOfContinuity K M δ`. -/
theorem modulusOfContinuity_le_of_forall {K : X →L[𝕜] Y} {M : Set X} {δ : ℝ}
    {c : ℝ≥0∞} (hc : ∀ x ∈ M, ‖K x‖ ≤ δ → ‖x‖ₑ ≤ c) :
    modulusOfContinuity K M δ ≤ c :=
  iSup₂_le fun x hx ↦ iSup_le fun hKx ↦ hc x hx hKx

/-- Minimax lower bound: for any symmetric set `M` (`∀ x ∈ M, -x ∈ M`) and ANY reconstruction
map `R : Y → X`, `modulusOfContinuity K M δ ≤ worstCaseError K M δ R`. -/
theorem modulusOfContinuity_le_worstCaseError (K : X →L[𝕜] Y) {M : Set X}
    (hM : ∀ x ∈ M, -x ∈ M) (δ : ℝ) (R : Y → X) :
    modulusOfContinuity K M δ ≤ worstCaseError K M δ R := by
  refine modulusOfContinuity_le_of_forall fun x hx hKx ↦ ?_
  have h1 : ‖R 0 - x‖ₑ ≤ worstCaseError K M δ R :=
    le_worstCaseError_of_mem hx (by simpa using hKx)
  have h2 : ‖R 0 - (-x)‖ₑ ≤ worstCaseError K M δ R :=
    le_worstCaseError_of_mem (hM x hx) (by simpa [norm_neg] using hKx)
  have htwo : 2 * ‖x‖ₑ = ‖(2 : 𝕜) • x‖ₑ := by
    rw [eNorm_smul, show ‖(2 : 𝕜)‖ₑ = 2 from by
      rw [eNorm_eq_nnNorm]; simp]
  have hdiff : (2 : 𝕜) • x = (R 0 - (-x)) - (R 0 - x) := by
    rw [two_smul, sub_sub_sub_cancel_left, sub_neg_eq_add]
  have hbound : 2 * ‖x‖ₑ ≤ 2 * worstCaseError K M δ R := by
    calc 2 * ‖x‖ₑ = ‖(R 0 - (-x)) - (R 0 - x)‖ₑ := by rw [htwo, hdiff]
      _ ≤ ‖R 0 - (-x)‖ₑ + ‖R 0 - x‖ₑ := eNorm_sub_le
      _ ≤ worstCaseError K M δ R + worstCaseError K M δ R := add_le_add h2 h1
      _ = 2 * worstCaseError K M δ R := (two_mul _).symm
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp hbound

/-- Universal minimax bound `ω(M, δ) ≤ ⨅ R : Y → X, Δ(M, δ, R)` over all reconstruction maps
`R : Y → X` when `M` is closed under negation. -/
theorem modulusOfContinuity_le_iInf_worstCaseError (K : X →L[𝕜] Y) {M : Set X}
    (hM : ∀ x ∈ M, -x ∈ M) (δ : ℝ) :
    modulusOfContinuity K M δ ≤ ⨅ R : Y → X, worstCaseError K M δ R :=
  le_iInf fun R ↦ modulusOfContinuity_le_worstCaseError K hM δ R

end ErrorAndModulus

/-! ### Discrepancy thresholds, intervals, and Tikhonov filter inequalities -/

section Discrepancy

variable {𝕜 X Y ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]

/-- Discrepancy threshold
`δ^*_i = |v|_inf⁻¹ * E * √(κ i ^ 2 * φ (κ i ^ 2))`. -/
def discrepancyThreshold (K : X →L[𝕜] Y) (v : ι → Y) (κ : ι → ℝ) (φ : ℝ → ℝ)
    (E : ℝ) (i : ι) : ℝ :=
  (subspaceFrameInf 𝕜 (LinearMap.range (K : X →ₗ[𝕜] Y)).topologicalClosure v)⁻¹ *
    E * √(κ i ^ 2 * φ (κ i ^ 2))

/-- Definitional equation for `PaperLib.DiagonalFrame.discrepancyThreshold`. -/
theorem discrepancyThreshold_def (K : X →L[𝕜] Y) (v : ι → Y) (κ : ι → ℝ) (φ : ℝ → ℝ)
    (E : ℝ) :
    discrepancyThreshold K v κ φ E = fun i ↦
      (subspaceFrameInf 𝕜 (LinearMap.range (K : X →ₗ[𝕜] Y)).topologicalClosure v)⁻¹ *
        E * √(κ i ^ 2 * φ (κ i ^ 2)) := by rfl

/-- Pointwise evaluation of `PaperLib.DiagonalFrame.discrepancyThreshold`. -/
@[grind =]
theorem discrepancyThreshold_apply (K : X →L[𝕜] Y) (v : ι → Y) (κ : ι → ℝ) (φ : ℝ → ℝ)
    (E : ℝ) (i : ι) :
    discrepancyThreshold K v κ φ E i =
      (subspaceFrameInf 𝕜 (LinearMap.range (K : X →ₗ[𝕜] Y)).topologicalClosure v)⁻¹ *
        E * √(κ i ^ 2 * φ (κ i ^ 2)) := by rfl

/-- Nonnegativity of `discrepancyThreshold` for `0 ≤ E`. -/
theorem discrepancyThreshold_nonneg (K : X →L[𝕜] Y) (v : ι → Y) (κ : ι → ℝ) (φ : ℝ → ℝ)
    {E : ℝ} (hE : 0 ≤ E) (i : ι) :
    0 ≤ discrepancyThreshold K v κ φ E i := by
  have hinf : 0 ≤ subspaceFrameInf 𝕜 (LinearMap.range (K : X →ₗ[𝕜] Y)).topologicalClosure v := by
    rw [subspaceFrameInf_def]
    exact Real.sInf_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ frameSeminorm_nonneg v _
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hinf) hE) (Real.sqrt_nonneg _)

/-- Discrepancy scaling interval `[δ^*_i, β⁻¹ * δ^*_i]`. -/
def discrepancyInterval (K : X →L[𝕜] Y) (v : ι → Y) (κ : ι → ℝ) (φ : ℝ → ℝ)
    (E β : ℝ) (i : ι) : Set ℝ :=
  Icc (discrepancyThreshold K v κ φ E i) (β⁻¹ * discrepancyThreshold K v κ φ E i)

/-- Definitional equation for `PaperLib.DiagonalFrame.discrepancyInterval`. -/
theorem discrepancyInterval_def (K : X →L[𝕜] Y) (v : ι → Y) (κ : ι → ℝ) (φ : ℝ → ℝ)
    (E β : ℝ) (i : ι) :
    discrepancyInterval K v κ φ E β i =
      Icc (discrepancyThreshold K v κ φ E i) (β⁻¹ * discrepancyThreshold K v κ φ E i) := by rfl

/-- Membership characterization for `PaperLib.DiagonalFrame.discrepancyInterval`. -/
@[simp, grind =]
theorem mem_discrepancyInterval {K : X →L[𝕜] Y} {v : ι → Y} {κ : ι → ℝ} {φ : ℝ → ℝ}
    {E β : ℝ} {i : ι} {δ : ℝ} :
    δ ∈ discrepancyInterval K v κ φ E β i ↔
      discrepancyThreshold K v κ φ E i ≤ δ ∧ δ ≤ β⁻¹ * discrepancyThreshold K v κ φ E i := by
  rfl

/-- `discrepancyThreshold K v κ φ E i` belongs to `discrepancyInterval K v κ φ E β i` whenever
`0 ≤ E` and `0 < β ≤ 1`. -/
theorem discrepancyThreshold_mem_discrepancyInterval (K : X →L[𝕜] Y) (v : ι → Y) (κ : ι → ℝ)
    (φ : ℝ → ℝ) {E β : ℝ} (hE : 0 ≤ E) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (i : ι) :
    discrepancyThreshold K v κ φ E i ∈ discrepancyInterval K v κ φ E β i := by
  refine ⟨le_rfl, ?_⟩
  have h1 : 1 ≤ β⁻¹ := one_le_inv₀ hβ0 |>.mpr hβ1
  exact le_mul_of_one_le_left (discrepancyThreshold_nonneg K v κ φ hE i) h1

end Discrepancy

section TikhonovFilter

/-- Tikhonov spectral filter function `g_α(μ) = (α + μ)⁻¹`. -/
def tikhonovFilter (α μ : ℝ) : ℝ :=
  (α + μ)⁻¹

/-- Definitional equation for `PaperLib.DiagonalFrame.tikhonovFilter`. -/
theorem tikhonovFilter_def (α : ℝ) :
    tikhonovFilter α = fun μ ↦ (α + μ)⁻¹ := by rfl

/-- Pointwise evaluation of `PaperLib.DiagonalFrame.tikhonovFilter`. -/
@[grind =]
theorem tikhonovFilter_apply (α μ : ℝ) :
    tikhonovFilter α μ = (α + μ)⁻¹ := by rfl

/-- Nonnegativity `0 ≤ tikhonovFilter α μ` for `0 ≤ α` and `0 ≤ μ`. -/
theorem tikhonovFilter_nonneg {α μ : ℝ} (hα : 0 ≤ α) (hμ : 0 ≤ μ) :
    0 ≤ tikhonovFilter α μ :=
  inv_nonneg.mpr (add_nonneg hα hμ)

/-- Residual filter identity `1 - μ * tikhonovFilter α μ = α * (α + μ)⁻¹` when `α + μ ≠ 0`. -/
theorem one_sub_mul_tikhonovFilter {α μ : ℝ} (hαμ : α + μ ≠ 0) :
    1 - μ * tikhonovFilter α μ = α * (α + μ)⁻¹ := by
  rw [tikhonovFilter_apply]
  field_simp [hαμ]
  ring

/-- Tikhonov noise-amplification bound `√μ * (α + μ)⁻¹ ≤ (2 * √α)⁻¹` for `0 < α` and
`0 ≤ μ`. -/
theorem sqrt_mul_tikhonovFilter_le {α μ : ℝ} (hα : 0 < α) (hμ : 0 ≤ μ) :
    √μ * tikhonovFilter α μ ≤ (2 * √α)⁻¹ := by
  rw [tikhonovFilter_apply]
  have hpos_sum : 0 < α + μ := add_pos_of_pos_of_nonneg hα hμ
  have hpos_rt : 0 < 2 * √α := mul_pos two_pos (Real.sqrt_pos.mpr hα)
  have hamgm : √μ * (2 * √α) ≤ α + μ := by
    nlinarith [sq_nonneg (√α - √μ), Real.sq_sqrt hα.le, Real.sq_sqrt hμ]
  exact (mul_inv_le_iff₀ hpos_sum).mpr
    ((le_inv_mul_iff₀ hpos_rt).mpr (by simpa [mul_comm, mul_assoc] using hamgm))

/-- Tikhonov approximation-error bound `|1 - μ * (α + μ)⁻¹| * μ ^ r ≤ α ^ r` for `0 < α`,
`0 ≤ μ`, and `0 ≤ r ≤ 1`. -/
theorem one_sub_mul_tikhonovFilter_mul_rpow_le {α μ r : ℝ} (hα : 0 < α) (hμ : 0 ≤ μ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    |1 - μ * tikhonovFilter α μ| * μ ^ r ≤ α ^ r := by
  have hsum : 0 < α + μ := add_pos_of_pos_of_nonneg hα hμ
  have hres : 1 - μ * tikhonovFilter α μ = α * (α + μ)⁻¹ :=
    one_sub_mul_tikhonovFilter hsum.ne'
  rw [hres, abs_of_pos (mul_pos hα (inv_pos.mpr hsum))]
  rcases eq_or_lt_of_le hμ with rfl | hμpos
  · simp only [add_zero, mul_inv_cancel₀ hα.ne']
    by_cases hr : r = 0
    · subst hr; simp
    · simp [Real.zero_rpow hr, (Real.rpow_pos_of_pos hα r).le]
  · have h1 : μ ^ r ≤ (α + μ) ^ r := Real.rpow_le_rpow hμ (by linarith) hr0
    have h2 : α ^ (1 - r) ≤ (α + μ) ^ (1 - r) :=
      Real.rpow_le_rpow hα.le (by linarith) (sub_nonneg.mpr hr1)
    have hmul : α ^ (1 - r) * μ ^ r ≤ (α + μ) ^ (1 - r) * (α + μ) ^ r :=
      mul_le_mul h2 h1 (Real.rpow_nonneg hμ _) (Real.rpow_nonneg hsum.le _)
    have hα_split : α = α ^ r * α ^ (1 - r) := by
      rw [← Real.rpow_add hα, add_sub_cancel, Real.rpow_one]
    have hsum_split : (α + μ) ^ (1 - r) * (α + μ) ^ r = α + μ := by
      rw [← Real.rpow_add hsum, sub_add_cancel, Real.rpow_one]
    rw [hsum_split] at hmul
    calc α * (α + μ)⁻¹ * μ ^ r = (α ^ r * (α ^ (1 - r) * μ ^ r)) * (α + μ)⁻¹ := by
          nth_rw 1 [hα_split]; ring
      _ ≤ (α ^ r * (α + μ)) * (α + μ)⁻¹ := by gcongr
      _ = α ^ r := by
          rw [mul_assoc, mul_inv_cancel₀ hsum.ne', mul_one]

end TikhonovFilter

/-! ### Finite- and infinite-dimensional DFD witnesses -/

section Witnesses

private def finTwoRankOneMap :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![0, 2 * x 0]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }

private lemma finTwoRankOneMap_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    finTwoRankOneMap x i = if i = 0 then 0 else 2 * x 0 := by
  fin_cases i <;> rfl

/-- Finite-dimensional non-self-adjoint DFD witness on `EuclideanSpace ℝ (Fin 2)`: the rank-1
operator `x ↦ (0, 2 x₀)` admits a DFD with `κ 0 = 2`, nontrivial kernel, proper range, and
`K.adjoint ≠ K`. -/
theorem exists_isDiagonalFrameDecomp_finTwo :
    ∃ (K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (u v : Fin 1 → EuclideanSpace ℝ (Fin 2)) (κ : Fin 1 → ℝ),
      IsDiagonalFrameDecomp K u v κ 1 1 1 1 ∧
        K ≠ 0 ∧
        LinearMap.ker (K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ≠ ⊥ ∧
        LinearMap.range (K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ≠ ⊤ ∧
        K.adjoint ≠ K := by
  let K := finTwoRankOneMap
  let u : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
  let v : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![0, 1]
  let κ : Fin 1 → ℝ := fun _ ↦ 2
  have hker_iff : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ LinearMap.ker (K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ↔
        x 0 = 0 := fun x ↦ by
    rw [LinearMap.mem_ker, coe_coe]
    refine ⟨fun hx ↦ ?_, fun hx0 ↦ ?_⟩
    · have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hx
      simpa [K, finTwoRankOneMap_apply] using h1
    · ext i
      fin_cases i <;> simp [K, finTwoRankOneMap_apply, hx0]
  have hker_orth_iff : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ (LinearMap.ker (K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))ᗮ ↔
        x 1 = 0 := fun x ↦ by
    rw [Submodule.mem_orthogonal]
    refine ⟨fun hx ↦ ?_, fun hx1 z hz ↦ ?_⟩
    · have h0 := hx (WithLp.toLp 2 ![0, 1]) ((hker_iff _).mpr rfl)
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] using h0
    · have hz0 := (hker_iff z).mp hz
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, hz0, hx1]
  have hrange_iff : ∀ y : EuclideanSpace ℝ (Fin 2),
      y ∈ (LinearMap.range
        (K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))).topologicalClosure ↔
        y 0 = 0 := fun y ↦ by
    have hcl : (LinearMap.range
        (K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))).topologicalClosure =
        LinearMap.range (K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      SetLike.ext' ((Submodule.topologicalClosure_coe _).trans
        (Submodule.isClosed_of_finiteDimensional _).closure_eq)
    rw [hcl]
    refine ⟨?_, fun hy0 ↦ ?_⟩
    · rintro ⟨x, rfl⟩
      rfl
    · refine ⟨WithLp.toLp 2 ![y 1 / 2, 0], ?_⟩
      ext i
      fin_cases i
      · exact hy0.symm
      · simp [K, finTwoRankOneMap_apply]; ring
  have hu_frame : IsSubspaceFrame ℝ
      (LinearMap.ker (K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))ᗮ u 1 1 := by
    refine isSubspaceFrame_iff.mpr
      ⟨fun _ ↦ (hker_orth_iff _).mpr rfl, zero_lt_one, le_rfl, fun x hx ↦ ?_⟩
    have hx1 := (hker_orth_iff x).mp hx
    have hsum : (∑' i : Fin 1, ‖⟪u i, x⟫_ℝ‖ ^ 2) = ‖x‖ ^ 2 := by
      rw [tsum_fintype, Fin.sum_univ_one]
      have hin : ⟪u 0, x⟫_ℝ = x 0 := by
        simp [u, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      rw [hin, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hx1]
      simp
    exact ⟨Summable.of_finite, by linarith, by linarith⟩
  have hv_frame : IsSubspaceFrame ℝ
      (LinearMap.range
        (K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))).topologicalClosure
      v 1 1 := by
    refine isSubspaceFrame_iff.mpr
      ⟨fun _ ↦ (hrange_iff _).mpr rfl, zero_lt_one, le_rfl, fun y hy ↦ ?_⟩
    have hy0 := (hrange_iff y).mp hy
    have hsum : (∑' i : Fin 1, ‖⟪v i, y⟫_ℝ‖ ^ 2) = ‖y‖ ^ 2 := by
      rw [tsum_fintype, Fin.sum_univ_one]
      have hin : ⟪v 0, y⟫_ℝ = y 1 := by
        simp [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      rw [hin, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hy0]
      simp
    exact ⟨Summable.of_finite, by linarith, by linarith⟩
  have hadj : ∀ i : Fin 1, K.adjoint (v i) = (κ i : ℝ) • u i := fun i ↦ by
    fin_cases i
    refine ext_inner_right ℝ fun x ↦ ?_
    rw [K.adjoint_inner_left]
    have h1 : ⟪v 0, K x⟫_ℝ = 2 * x 0 := by
      simp [v, K, finTwoRankOneMap_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two]
    have h2 : ⟪(κ 0 : ℝ) • u 0, x⟫_ℝ = 2 * x 0 := by
      simp [κ, u, inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two]
    exact h1.trans h2.symm
  have hKne : K ≠ 0 := fun h0 ↦ by
    have hv := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      T (WithLp.toLp 2 ![1, 0]) 1) h0
    simp [K, finTwoRankOneMap_apply] at hv
  have hker_ne :
      LinearMap.ker (K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ≠ ⊥ := by
    intro hbot
    have hmem : WithLp.toLp 2 ![0, (1 : ℝ)] ∈
        LinearMap.ker (K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      (hker_iff _).mpr rfl
    rw [hbot, Submodule.mem_bot] at hmem
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hmem
    simp at h1
  have hrange_ne :
      LinearMap.range (K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ≠ ⊤ := by
    intro htop
    have hmem : WithLp.toLp 2 ![1, (0 : ℝ)] ∈
        LinearMap.range (K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      htop.symm ▸ trivial
    rcases hmem with ⟨x, hx⟩
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hx
    simp [K, finTwoRankOneMap_apply] at h0
  have hadj_ne : K.adjoint ≠ K := fun heq ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
      (DFunLike.congr_fun heq (WithLp.toLp 2 ![0, 1]))
    have hlhs : (K.adjoint (WithLp.toLp 2 ![0, 1])) 0 = 2 := by
      have hin := K.adjoint_inner_left (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![0, 1])
      have hL : ⟪K.adjoint (WithLp.toLp 2 ![0, 1]), WithLp.toLp 2 ![1, 0]⟫_ℝ =
          (K.adjoint (WithLp.toLp 2 ![0, 1])) 0 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      have hR : ⟪WithLp.toLp 2 ![0, 1], K (WithLp.toLp 2 ![1, 0])⟫_ℝ = 2 := by
        simp [K, finTwoRankOneMap_apply, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct, Fin.sum_univ_two]
      exact hL.symm.trans (hin.trans hR)
    have hrhs : (K (WithLp.toLp 2 ![0, 1])) 0 = 0 := by simp [K, finTwoRankOneMap_apply]
    linarith
  exact ⟨K, u, v, κ, ⟨hu_frame, hv_frame, fun _ ↦ by norm_num, hadj⟩,
    hKne, hker_ne, hrange_ne, hadj_ne⟩

private def l2CompactDiagFun (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) : ℂ :=
  if n = 0 then 0 else (((n : ℝ)⁻¹ : ℝ) : ℂ) * x n

private lemma norm_l2CompactDiagFun_sq_le (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    ‖l2CompactDiagFun x n‖ ^ 2 ≤ ‖x n‖ ^ 2 := by
  by_cases hn : n = 0
  · simp [l2CompactDiagFun, hn]
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hinv : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
    simp only [l2CompactDiagFun, hn, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < n)), mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg ‖x n‖) (pow_le_one₀ (by positivity) hinv)

private lemma l2CompactDiagFun_memℓp (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (l2CompactDiagFun x) 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hx : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)
  have hf : Summable (fun n : ℕ ↦ ‖l2CompactDiagFun x n‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (norm_l2CompactDiagFun_sq_le x) hx
  exact memℓp_gen (by simpa [h2, Real.rpow_two] using hf)

private def l2CompactDiag :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨l2CompactDiagFun x, l2CompactDiagFun_memℓp x⟩
      map_add' x y := by
        ext n
        rw [lp.coeFn_add, Pi.add_apply]
        by_cases hn : n = 0 <;> simp [l2CompactDiagFun, hn, mul_add]
      map_smul' c x := by
        ext n
        rw [lp.coeFn_smul, Pi.smul_apply]
        by_cases hn : n = 0 <;> simp [l2CompactDiagFun, hn]; ring }
    1
    (fun x ↦ by
      rw [one_mul]
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg x) ?_
      rw [h2]
      simp_rw [Real.rpow_two]
      have hx : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
        simpa [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)
      have hnorm : ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := by
        simpa [h2, Real.rpow_two] using lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) x
      rw [hnorm]
      have hf : Summable (fun n : ℕ ↦ ‖l2CompactDiagFun x n‖ ^ 2) := by
        simpa [h2, Real.rpow_two] using (l2CompactDiagFun_memℓp x).summable (by rw [h2]; positivity)
      exact hf.tsum_le_tsum (norm_l2CompactDiagFun_sq_le x) hx)

/-- Infinite-dimensional `ℓ²(ℕ, ℂ)` DFD witness: the compact self-adjoint diagonal operator
`(K x) 0 = 0`, `(K x) (n + 1) = (n + 1)⁻¹ x (n + 1)` admits a DFD with singular values
`κ n = (n + 1)⁻¹ → 0`, nontrivial kernel, and non-closed range, showing the lower bound
`κ₀ ≤ κ i` in `range_isClosed_of_bddBelow` is indispensable. -/
theorem exists_isDiagonalFrameDecomp_l2 :
    ∃ (K : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (u v : ℕ → lp (fun _ : ℕ ↦ ℂ) 2) (κ : ℕ → ℝ),
      IsDiagonalFrameDecomp K u v κ 1 1 1 1 ∧
        K ≠ 0 ∧
        LinearMap.ker (K : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ≠ ⊥ ∧
        Tendsto κ atTop (𝓝 0) ∧
        ¬ IsClosed (LinearMap.range (K : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :
          Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
  let K := l2CompactDiag
  let u : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun n ↦ lp.single 2 (n + 1) (1 : ℂ)
  let κ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hK_apply : ∀ (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ),
      K x n = if n = 0 then 0 else (((n : ℝ)⁻¹ : ℝ) : ℂ) * x n := fun _ _ ↦ rfl
  have hK_adj : K.adjoint = K := by
    refine ((ContinuousLinearMap.eq_adjoint_iff K K).mpr fun x y ↦ ?_).symm
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    congr 1
    ext n
    by_cases hn : n = 0
    · simp [hK_apply, hn]
    · simp [hK_apply, hn]; ring
  have hker_iff : ∀ x : lp (fun _ : ℕ ↦ ℂ) 2,
      x ∈ LinearMap.ker (K : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ↔
        ∀ n : ℕ, x (n + 1) = 0 := fun x ↦ by
    rw [LinearMap.mem_ker, coe_coe]
    refine ⟨fun hx n ↦ ?_, fun hx ↦ ?_⟩
    · have hn := congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) 2 ↦ z (n + 1)) hx
      rw [hK_apply] at hn
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        lp.coeFn_zero, Pi.zero_apply] at hn
      have hne : (((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) ≠ 0 := by
        exact_mod_cast (inv_pos.mpr (by positivity : (0 : ℝ) < n + 1)).ne'
      exact (mul_eq_zero.mp hn).resolve_left hne
    · ext n
      cases n with
      | zero => simp [hK_apply]
      | succ k => simp [hK_apply, hx k]
  have hker_orth_iff : ∀ x : lp (fun _ : ℕ ↦ ℂ) 2,
      x ∈ (LinearMap.ker (K : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2))ᗮ ↔
        x 0 = 0 := fun x ↦ by
    rw [Submodule.mem_orthogonal]
    refine ⟨fun hx ↦ ?_, fun hx0 z hz ↦ ?_⟩
    · have h0 := hx (lp.single 2 0 1) ((hker_iff _).mpr fun n ↦ by simp)
      simpa [lp.inner_single_left] using h0
    · rw [lp.inner_eq_tsum]
      have h0 : ∀ n : ℕ, ⟪z n, x n⟫_ℂ = 0 := fun n ↦ by
        cases n with
        | zero => simp [hx0]
        | succ k => simp [(hker_iff z).mp hz k]
      simp_rw [h0, tsum_zero]
  have hrange_eq : (LinearMap.range
      (K : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)).topologicalClosure =
      (LinearMap.ker (K : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2))ᗮ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, K.orthogonal_range, hK_adj]
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hframe : IsSubspaceFrame ℂ
      (LinearMap.ker (K : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2))ᗮ u 1 1 := by
    refine isSubspaceFrame_iff.mpr
      ⟨fun n ↦ (hker_orth_iff _).mpr (by simp [u]), zero_lt_one, le_rfl, fun x hx ↦ ?_⟩
    have hx0 := (hker_orth_iff x).mp hx
    have hs : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
      simpa [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)
    have hnorm : ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := by
      simpa [h2, Real.rpow_two] using lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) x
    have hshift : Summable (fun n : ℕ ↦ ‖⟪u n, x⟫_ℂ‖ ^ 2) := by
      have hin : (fun n : ℕ ↦ ‖⟪u n, x⟫_ℂ‖ ^ 2) = fun n : ℕ ↦ ‖x (n + 1)‖ ^ 2 := by
        ext n; simp [u, lp.inner_single_left]
      rw [hin]
      exact hs.comp_injective Nat.succ_injective
    have htsum : (∑' n : ℕ, ‖⟪u n, x⟫_ℂ‖ ^ 2) = ‖x‖ ^ 2 := by
      have hin : (fun n : ℕ ↦ ‖⟪u n, x⟫_ℂ‖ ^ 2) = fun n : ℕ ↦ ‖x (n + 1)‖ ^ 2 := by
        ext n; simp [u, lp.inner_single_left]
      rw [hin, hnorm, hs.tsum_eq_zero_add, hx0, norm_zero, zero_pow two_ne_zero, zero_add]
    exact ⟨hshift, by linarith, by linarith⟩
  have hv_frame : IsSubspaceFrame ℂ
      (LinearMap.range
        (K : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)).topologicalClosure
      u 1 1 := hrange_eq ▸ hframe
  have hadj : ∀ n : ℕ, K.adjoint (u n) = (κ n : ℂ) • u n := fun n ↦ by
    rw [hK_adj]
    ext m
    by_cases hm : m = n + 1
    · subst hm
      simp [u, κ, hK_apply]
    · rw [lp.coeFn_smul, Pi.smul_apply]
      simp [u, hK_apply, hm]
  have hKne : K ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) 2 ↦ z 1) (DFunLike.congr_fun h0 (u 0))
    simp [u, hK_apply] at h1
  have hker_ne :
      LinearMap.ker (K : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ≠ ⊥ := by
    intro hbot
    have hmem : lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) ∈
        LinearMap.ker (K : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
      (hker_iff _).mpr fun _ ↦ by simp
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 := congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) 2 ↦ z 0) hmem
    simp at h0
  have htend : Tendsto κ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hnot_closed :
      ¬ IsClosed (LinearMap.range
        (K : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :
        Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
    intro hcl
    let yfun : ℕ → ℂ := fun n ↦ if n = 0 then 0 else (((n : ℝ)⁻¹ : ℝ) : ℂ)
    have hsum_y : Summable (fun n : ℕ ↦ ‖yfun n‖ ^ 2) := by
      have hp2 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹) :=
        Real.summable_nat_pow_inv.mpr (by norm_num)
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hp2
      by_cases hn : n = 0
      · simp [yfun, hn]
      · simp [yfun, hn, inv_pow]
    let y : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨yfun, memℓp_gen (by simpa [h2, Real.rpow_two] using hsum_y)⟩
    have hy_cl : y ∈ (LinearMap.range
        (K : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)).topologicalClosure := by
      rw [hrange_eq, hker_orth_iff]
      simp [y, yfun]
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, hcl.closure_eq] at hy_cl
    rcases hy_cl with ⟨x, hx⟩
    have hx_one : ∀ n : ℕ, ‖x (n + 1)‖ = 1 := fun n ↦ by
      have hval := congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) 2 ↦ z (n + 1)) hx
      rw [coe_coe, hK_apply] at hval
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, y, yfun] at hval
      have hne : ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (inv_pos.mpr (by positivity : (0 : ℝ) < n + 1)).ne'
      have hx1 : x (n + 1) = 1 := mul_left_cancel₀ hne (by simpa using hval)
      simp [hx1]
    have hx_sum : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
      simpa [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)
    have h1_sum : Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
      have hshift := hx_sum.comp_injective Nat.succ_injective
      simpa [Function.comp_def, hx_one] using hshift
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1_sum.tendsto_atTop_zero)
  exact ⟨K, u, u, κ, ⟨hframe, hv_frame, fun n ↦ inv_pos.mpr (by positivity), hadj⟩,
    hKne, hker_ne, htend, hnot_closed⟩

end Witnesses

end PaperLib.DiagonalFrame
