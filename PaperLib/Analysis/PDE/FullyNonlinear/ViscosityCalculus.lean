module

public import PaperLib.Analysis.PDE.FullyNonlinear.ConvexOperator
public import PaperLib.Analysis.NonlinearParabolicRegularity.FullyNonlinear.EllipticLiouville
public import PaperLib.Analysis.ParabolicViscosity.Semijet
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

import PaperLib.Analysis.ParabolicViscosity.SemijetCalculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Viscosity Calculus, Strong Minimum Principle, and Compactness for Fully Nonlinear Elliptic PDEs

Foundational tools for viscosity solutions of uniformly elliptic fully nonlinear second-order
partial differential equations `F(D² u) = 0` on finite-dimensional Euclidean spaces:

1. **Quadratic touching and matrix semijet bridges**: equivalence between `C²` test-function
   touching (`TouchesFromAbove`, `TouchesFromBelow`) and the second-order matrix semijets
   `ellipticSuperjet` and `ellipticSubjet`, together with explicit `C^∞` strict quadratic
   realizations `(p, X ± δ • 1)`.
2. **Viscosity strong minimum principle**: explicit positive lower bound for `pucciMin` on the
   Hopf exponential barrier, and the Hopf-barrier proof of the strong minimum principle for lower
   semicontinuous viscosity supersolutions of `pucciMin lam Lam (D² u) ≤ 0` and
   `F(D² u) ≤ 0` (`F` uniformly elliptic with `F 0 = 0`), even when tested only at points with
   nonvanishing gradient `∇ φ x₀ ≠ 0`.
3. **Arzelà–Ascoli compactness**: quantitative Lipschitz continuity of `(λ, Λ)`-uniformly
   elliptic operators on symmetric matrices in the `ℓ²` operator norm, subsequential locally
   uniform compactness on symmetric matrices for sequences of uniformly elliptic operators, and
   subsequential locally uniform compactness on open balls for locally uniformly bounded, locally
   equi-Lipschitz function sequences.
4. **Nontrivial positive and sharpness witnesses** on `EuclideanSpace ℝ (Fin 2)` illustrating the
   trace operator and showing sharpness of the normalization `F 0 = 0`.

## Main declarations

* `PaperLib.FullyNonlinearElliptic.mem_ellipticSuperjet_of_touchesFromAbove`,
  `PaperLib.FullyNonlinearElliptic.mem_ellipticSubjet_of_touchesFromBelow`,
  `PaperLib.FullyNonlinearElliptic.exists_strictTouchesFromAbove_quadratic_of_mem_ellipticSuperjet`,
  `PaperLib.FullyNonlinearElliptic.exists_strictTouchesFromBelow_quadratic_of_mem_ellipticSubjet`.
* `PaperLib.FullyNonlinearElliptic.pucciMin_ellipticHessianMatrix_hopfBarrier_ge`,
  `PaperLib.FullyNonlinearElliptic.isConst_of_isMinOn_of_pucciMin_viscositySupersol_ne_grad`,
  `isConst_of_isMinOn_of_isUniformlyElliptic_viscositySupersol_ne_grad`,
  `PaperLib.FullyNonlinearElliptic.isConst_of_isMinOn_of_isUniformlyElliptic_viscositySupersol`.
* `PaperLib.FullyNonlinearElliptic.abs_sub_le_of_isUniformlyElliptic`,
  `exists_subseq_tendstoLocallyUniformly_of_isUniformlyElliptic_bound`,
  `PaperLib.FullyNonlinearElliptic.exists_subseq_tendstoLocallyUniformly_of_isUniformlyElliptic`,
  `PaperLib.FullyNonlinearElliptic.exists_subseq_tendstoLocallyUniformlyOn_ball`.
-/

public section

noncomputable section

namespace PaperLib.FullyNonlinearElliptic

open Filter Matrix Metric Set TauCeti.PDE
open scoped Gradient MatrixOrder NNReal RealInnerProductSpace Topology

/-! ### Part 1: Quadratic touching and matrix semijet bridges -/

section TouchingSemijetBridges

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma quadraticForm_smooth_and_derivs (c : ℝ) (x₀ p : EuclideanSpace ℝ ι)
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    let φ : EuclideanSpace ℝ ι → ℝ := fun y ↦
      c + ⟪p, y - x₀⟫ + (1 / 2 : ℝ) * ((y - x₀).ofLp ⬝ᵥ (A *ᵥ (y - x₀).ofLp))
    ContDiff ℝ ⊤ φ ∧ ∇ φ x₀ = p ∧ ellipticHessianMatrix φ x₀ = A := by
  intro φ
  set B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ := matrixBilinearForm A
  have hφ_eq : φ = fun y ↦ c + ⟪p, y - x₀⟫ + (1 / 2 : ℝ) * B (y - x₀) (y - x₀) := by
    ext y; simp [φ, B, matrixBilinearForm_apply]
  have hsub : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ ι ↦ y - x₀) := contDiff_id.sub contDiff_const
  have hcd : ContDiff ℝ ⊤ φ := by
    rw [hφ_eq]
    exact (contDiff_const.add ((innerSL ℝ p).contDiff.comp hsub)).add
      (contDiff_const.mul ((B.contDiff.comp hsub).clm_apply hsub))
  have hB_symm (v w : EuclideanSpace ℝ ι) : B v w = B w v := by
    simpa [B, hA.eq] using (matrixBilinearForm_transpose_apply A w v).symm
  have hderiv (y : EuclideanSpace ℝ ι) :
      HasFDerivAt φ (innerSL ℝ p + B (y - x₀)) y := by
    rw [hφ_eq]
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ c + ⟪p, z - x₀⟫) (innerSL ℝ p) y := by
      have h := ((innerSL ℝ p).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x₀)).const_add c
      rwa [ContinuousLinearMap.comp_id] at h
    have hB1 : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ B (z - x₀)) B y := by
      have h := B.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x₀)
      rwa [ContinuousLinearMap.comp_id] at h
    have hB2 : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ B (z - x₀) (z - x₀))
        ((2 : ℝ) • B (y - x₀)) y := by
      refine (hB1.clm_apply ((hasFDerivAt_id y).sub_const x₀)).congr_fderiv ?_
      ext v
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.flip_apply, smul_apply, smul_eq_mul, id_eq]
      rw [hB_symm v (y - x₀)]; ring
    have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * B (z - x₀) (z - x₀))
        (B (y - x₀)) y := by
      refine (hB2.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      ext v; simp only [smul_apply, smul_eq_mul]; ring
    exact h1.add h2
  have hfd_fun : fderiv ℝ φ = fun y ↦ innerSL ℝ p + B (y - x₀) := funext fun y ↦ (hderiv y).fderiv
  have hgrad : ∇ φ x₀ = p := by
    simp only [gradient, hfd_fun, sub_self, map_zero, add_zero]
    rw [LinearIsometryEquiv.symm_apply_eq]; rfl
  have hhess : ellipticHessianMatrix φ x₀ = A := by
    have hfd2 : HasFDerivAt (fderiv ℝ φ) B x₀ := by
      rw [hfd_fun]
      have h := B.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).sub_const x₀)
      rw [ContinuousLinearMap.comp_id] at h
      exact h.const_add (innerSL ℝ p)
    ext i j; rw [ellipticHessianMatrix_apply, hfd2.fderiv]; simp [B, matrixBilinearForm_apply]
  exact ⟨hcd, hgrad, hhess⟩

/-- If `φ` is `C²` at `x₀` and touches `u` from above on `Ω` at `x₀`, then
`(∇ φ x₀, ellipticHessianMatrix φ x₀)` belongs to `ellipticSuperjet Ω u x₀`. -/
theorem mem_ellipticSuperjet_of_touchesFromAbove
    {Ω : Set (EuclideanSpace ℝ ι)} {u φ : EuclideanSpace ℝ ι → ℝ} {x₀ : EuclideanSpace ℝ ι}
    (hφ : ContDiffAt ℝ 2 φ x₀) (htouch : TouchesFromAbove Ω u φ x₀) :
    (∇ φ x₀, ellipticHessianMatrix φ x₀) ∈ ellipticSuperjet Ω u x₀ := by
  obtain ⟨heq, δ, hδ, hle⟩ := touchesFromAbove_iff.mp htouch
  have hmax : IsLocalMaxOn (fun x ↦ u x - φ x) Ω x₀ := by
    change {x | u x - φ x ≤ u x₀ - φ x₀} ∈ 𝓝[Ω] x₀
    rw [Metric.mem_nhdsWithin_iff]
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    have hyB : ‖y - x₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hy.1
    dsimp only [Set.mem_ofPred_eq]
    linarith [hle hy.2 hyB, heq]
  rw [ellipticHessianMatrix_eq_spatialHessianMatrix (fun _ ↦ φ) 0 x₀]
  exact mem_ellipticSuperjet_of_contDiffAt_isLocalMaxOn_sub hφ hmax

/-- If `φ` is `C²` at `x₀` and touches `u` from below on `Ω` at `x₀`, then
`(∇ φ x₀, ellipticHessianMatrix φ x₀)` belongs to `ellipticSubjet Ω u x₀`. -/
theorem mem_ellipticSubjet_of_touchesFromBelow
    {Ω : Set (EuclideanSpace ℝ ι)} {u φ : EuclideanSpace ℝ ι → ℝ} {x₀ : EuclideanSpace ℝ ι}
    (hφ : ContDiffAt ℝ 2 φ x₀) (htouch : TouchesFromBelow Ω u φ x₀) :
    (∇ φ x₀, ellipticHessianMatrix φ x₀) ∈ ellipticSubjet Ω u x₀ := by
  rw [mem_ellipticSubjet_iff_neg]
  have hgrad : -∇ φ x₀ = ∇ (-φ) x₀ := by simp only [gradient, fderiv_neg, map_neg]
  have hhess : -ellipticHessianMatrix φ x₀ = ellipticHessianMatrix (-φ) x₀ :=
    (ellipticHessianMatrix_neg φ x₀).symm
  rw [hgrad, hhess]
  exact mem_ellipticSuperjet_of_touchesFromAbove hφ.neg (touchesFromAbove_neg_iff.mpr htouch)

/-- Explicit `C^∞` strict quadratic test function touching `u` from above for any element
`(p, X) ∈ ellipticSuperjet Ω u x₀` and `δ > 0`. -/
theorem exists_strictTouchesFromAbove_quadratic_of_mem_ellipticSuperjet
    {Ω : Set (EuclideanSpace ℝ ι)} {u : EuclideanSpace ℝ ι → ℝ}
    {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ}
    (hpX : (p, X) ∈ ellipticSuperjet Ω u x₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : EuclideanSpace ℝ ι → ℝ,
      (∀ y, φ y = u x₀ + ⟪p, y - x₀⟫ +
        (1 / 2 : ℝ) * ((y - x₀).ofLp ⬝ᵥ ((X + δ • 1) *ᵥ (y - x₀).ofLp))) ∧
      ContDiff ℝ ⊤ φ ∧ TouchesFromAbove Ω u φ x₀ ∧
      (∃ r > 0, ∀ ⦃y⦄, y ∈ Ω → y ≠ x₀ → ‖y - x₀‖ < r → u y < φ y) ∧
      ∇ φ x₀ = p ∧ ellipticHessianMatrix φ x₀ = X + δ • 1 := by
  obtain ⟨hX, hjet⟩ := mem_ellipticSuperjet_iff.mp hpX
  let A : Matrix ι ι ℝ := X + δ • 1
  have hA : A.IsSymm := hX.add (isSymm_one.smul δ)
  let φ : EuclideanSpace ℝ ι → ℝ := fun y ↦
    u x₀ + ⟪p, y - x₀⟫ + (1 / 2 : ℝ) * ((y - x₀).ofLp ⬝ᵥ (A *ᵥ (y - x₀).ofLp))
  obtain ⟨hcd, hgrad, hhess⟩ := quadraticForm_smooth_and_derivs (u x₀) x₀ p hA
  obtain ⟨r, hr_pos, hr_le⟩ := hjet (δ / 4) (by positivity)
  have hquad (y : EuclideanSpace ℝ ι) :
      (y - x₀).ofLp ⬝ᵥ (A *ᵥ (y - x₀).ofLp) =
        (y - x₀).ofLp ⬝ᵥ (X *ᵥ (y - x₀).ofLp) + δ * ‖y - x₀‖ ^ 2 := by
    have hnorm : (y - x₀).ofLp ⬝ᵥ ((1 : Matrix ι ι ℝ) *ᵥ (y - x₀).ofLp) = ‖y - x₀‖ ^ 2 := by
      rw [Matrix.one_mulVec, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial]
    simp only [A, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, hnorm]
  have hgap : ∀ ⦃y⦄, y ∈ Ω → ‖y - x₀‖ < r →
      u y + (δ / 4) * ‖y - x₀‖ ^ 2 ≤ φ y := fun y hyΩ hyr ↦ by
    have h1 := hr_le y hyΩ hyr
    have hphi : φ y = u x₀ + ⟪p, y - x₀⟫ +
        (1 / 2 : ℝ) * ((y - x₀).ofLp ⬝ᵥ (A *ᵥ (y - x₀).ofLp)) := rfl
    rw [hphi, hquad y]
    linarith
  have hφ0 : u x₀ = φ x₀ := by simp [φ]
  have htouch : TouchesFromAbove Ω u φ x₀ :=
    touchesFromAbove_iff.mpr ⟨hφ0, r, hr_pos, fun y hyΩ hyr ↦ by
      have hnonneg : 0 ≤ (δ / 4) * ‖y - x₀‖ ^ 2 := by positivity
      linarith [hgap hyΩ hyr]⟩
  have hstrict : ∃ r' > 0, ∀ ⦃y⦄, y ∈ Ω → y ≠ x₀ → ‖y - x₀‖ < r' → u y < φ y :=
    ⟨r, hr_pos, fun y hyΩ hyne hyr ↦ by
      have hpos : 0 < (δ / 4) * ‖y - x₀‖ ^ 2 :=
        mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hyne)))
      linarith [hgap hyΩ hyr]⟩
  exact ⟨φ, fun _ ↦ rfl, hcd, htouch, hstrict, hgrad, hhess⟩

/-- Explicit `C^∞` strict quadratic test function touching `u` from below for any element
`(p, X) ∈ ellipticSubjet Ω u x₀` and `δ > 0`. -/
theorem exists_strictTouchesFromBelow_quadratic_of_mem_ellipticSubjet
    {Ω : Set (EuclideanSpace ℝ ι)} {u : EuclideanSpace ℝ ι → ℝ}
    {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ}
    (hpX : (p, X) ∈ ellipticSubjet Ω u x₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : EuclideanSpace ℝ ι → ℝ,
      (∀ y, φ y = u x₀ + ⟪p, y - x₀⟫ +
        (1 / 2 : ℝ) * ((y - x₀).ofLp ⬝ᵥ ((X - δ • 1) *ᵥ (y - x₀).ofLp))) ∧
      ContDiff ℝ ⊤ φ ∧ TouchesFromBelow Ω u φ x₀ ∧
      (∃ r > 0, ∀ ⦃y⦄, y ∈ Ω → y ≠ x₀ → ‖y - x₀‖ < r → φ y < u y) ∧
      ∇ φ x₀ = p ∧ ellipticHessianMatrix φ x₀ = X - δ • 1 := by
  obtain ⟨ψ, hψ_eq, hψ_cd, hψ_touch, ⟨r, hr_pos, hψ_strict⟩, hψ_grad, hψ_hess⟩ :=
    exists_strictTouchesFromAbove_quadratic_of_mem_ellipticSuperjet
      (mem_ellipticSubjet_iff_neg.mp hpX) hδ
  refine ⟨-ψ, fun y ↦ ?_, hψ_cd.neg, touchesFromAbove_neg_iff.mp (by simpa using hψ_touch),
    ⟨r, hr_pos, fun y hyΩ hyne hyr ↦ by
      have hlt := hψ_strict hyΩ hyne hyr
      simp only [Pi.neg_apply] at hlt ⊢
      linarith⟩,
    ?_, ?_⟩
  · have h := hψ_eq y
    simp only [Pi.neg_apply, inner_neg_left, Matrix.add_mulVec, Matrix.neg_mulVec, dotProduct_add,
      dotProduct_neg, Matrix.sub_mulVec, dotProduct_sub] at h ⊢
    linarith
  · have hgrad : ∇ (-ψ) x₀ = -∇ ψ x₀ := by simp only [gradient, fderiv_neg, map_neg]
    rw [hgrad, hψ_grad, neg_neg]
  · rw [ellipticHessianMatrix_neg, hψ_hess, neg_add_rev, neg_neg, add_comm, ← sub_eq_add_neg]

end TouchingSemijetBridges

/-! ### Part 2: Viscosity strong minimum principle for uniformly elliptic operators -/

section ViscosityStrongMinimumPrinciple

private lemma inner_toEuclideanLin_eq_toQuadraticForm' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    ⟪v, A.toEuclideanLin v⟫ = A.toQuadraticForm' v := by
  rw [PiLp.inner_apply, Matrix.toQuadraticForm'_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (A *ᵥ v.ofLp) i * v i = v i * (A *ᵥ v.ofLp) i
  ring

/-- Lower bound for `pucciMin` on the coordinate Hessian of the Hopf exponential barrier
`w(x) = exp (-α ‖x - z‖²) - exp (-α r²)`. -/
theorem pucciMin_ellipticHessianMatrix_hopfBarrier_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam Lam α r : ℝ} (hlamLam : lam ≤ Lam) (hα : 0 ≤ α) (z y : EuclideanSpace ℝ ι) :
    2 * α * Real.exp (-α * ‖y - z‖ ^ 2) *
        (2 * α * lam * ‖y - z‖ ^ 2 - (Fintype.card ι : ℝ) * Lam) ≤
      pucciMin lam Lam (ellipticHessianMatrix
        (fun x ↦ Real.exp (-α * ‖x - z‖ ^ 2) - Real.exp (-α * r ^ 2)) y) := by
  let w : EuclideanSpace ℝ ι → ℝ :=
    fun x ↦ Real.exp (-α * ‖x - z‖ ^ 2) - Real.exp (-α * r ^ 2)
  obtain ⟨A, hA_mem, hA_tr⟩ := exists_mem_pucciAdmissibleSet_trace_eq_pucciMin hlamLam
    (ellipticHessianMatrix w y)
  rw [← hA_tr]
  have htr_hopf : (A * ellipticHessianMatrix w y).trace =
      2 * α * Real.exp (-α * ‖y - z‖ ^ 2) *
        (2 * α * ⟪y - z, A.toEuclideanLin (y - z)⟫ - A.trace) := by
    have hL := linearEllipticOp_hopfBarrier (fun _ ↦ A) (fun _ ↦ 0) α r z y
    dsimp only at hL
    simpa [w, linearEllipticOp_apply] using hL
  rw [htr_hopf, inner_toEuclideanLin_eq_toQuadraticForm']
  have hquad : lam * ‖y - z‖ ^ 2 ≤ A.toQuadraticForm' (y - z) :=
    ((mem_pucciAdmissibleSet_iff_toQuadraticForm'.mp hA_mem).2 (y - z)).1
  have htr_le : A.trace ≤ (Fintype.card ι : ℝ) * Lam := by
    have hpsd : (Lam • (1 : Matrix ι ι ℝ) - A).PosSemidef :=
      Matrix.le_iff.mp (mem_pucciAdmissibleSet_iff.mp hA_mem).2.2
    have hnonneg := hpsd.trace_nonneg
    rw [trace_sub, trace_smul, trace_one, smul_eq_mul, mul_comm Lam] at hnonneg
    linarith
  have hinner_le : 2 * α * lam * ‖y - z‖ ^ 2 - (Fintype.card ι : ℝ) * Lam ≤
      2 * α * A.toQuadraticForm' (y - z) - A.trace := by
    nlinarith
  have hpref : 0 ≤ 2 * α * Real.exp (-α * ‖y - z‖ ^ 2) := by positivity
  exact mul_le_mul_of_nonneg_left hinner_le hpref

private lemma exists_interior_hopf_config {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {V : EuclideanSpace ℝ ι → ℝ} (hV_usc : UpperSemicontinuousOn V Ω)
    {y₀ : EuclideanSpace ℝ ι} (hy₀ : y₀ ∈ Ω) (hmax : IsMaxOn V Ω y₀)
    (hnot : ∃ y ∈ Ω, V y ≠ V y₀) :
    ∃ z y₁ : EuclideanSpace ℝ ι, ∃ r : ℝ,
      0 < r ∧ r = dist z y₁ ∧ closedBall y₁ (r / 4) ⊆ Ω ∧
        V y₁ = V y₀ ∧ ∀ y ∈ closedBall (midpoint ℝ z y₁) (r / 2), y ≠ y₁ → V y < V y₀ := by
  set M := V y₀
  set U : Set (EuclideanSpace ℝ ι) := {y ∈ Ω | V y < M}
  set K_set : Set (EuclideanSpace ℝ ι) := {y ∈ Ω | V y = M}
  obtain ⟨y_ne, hy_neΩ, hVne⟩ := hnot
  have hU_open : IsOpen U := by
    obtain ⟨W, hW_open, hW_eq⟩ := upperSemicontinuousOn_iff_preimage_Iio.mp hV_usc M
    exact (show U = Ω ∩ W from hW_eq) ▸ hΩ_open.inter hW_open
  have hK_not_open : ¬IsOpen K_set := fun hK_open ↦ by
    have hcov : Ω ⊆ U ∪ K_set := fun y hy ↦
      (lt_or_eq_of_le (hmax hy)).elim (fun h ↦ Or.inl ⟨hy, h⟩) (fun h ↦ Or.inr ⟨hy, h⟩)
    obtain ⟨_, _, ⟨_, hlt⟩, ⟨_, heq⟩⟩ := hΩ_conn.isPreconnected U K_set hU_open hK_open hcov
      ⟨y_ne, hy_neΩ, hy_neΩ, lt_of_le_of_ne (hmax hy_neΩ) hVne⟩ ⟨y₀, hy₀, hy₀, rfl⟩
    exact hlt.ne heq
  rw [Metric.isOpen_iff] at hK_not_open; push Not at hK_not_open
  obtain ⟨y_b, hy_bK, hnot_ball⟩ := hK_not_open
  obtain ⟨ρ, hρ_pos, hball_ρ⟩ := Metric.isOpen_iff.mp hΩ_open y_b hy_bK.1
  have hnot_sub : ¬ball y_b (ρ / 3) ⊆ K_set := hnot_ball (ρ / 3) (by positivity)
  rw [Set.not_subset] at hnot_sub
  obtain ⟨z, hz_ball, hz_notK⟩ := hnot_sub
  have hzΩ : z ∈ Ω := hball_ρ (ball_subset_ball (by linarith) hz_ball)
  have hzU : z ∈ U := ⟨hzΩ, lt_of_le_of_ne (hmax hzΩ) (fun h ↦ hz_notK ⟨hzΩ, h⟩)⟩
  have hcb_sub : closedBall y_b (2 * ρ / 3) ⊆ Ω :=
    (closedBall_subset_ball (by linarith)).trans hball_ρ
  set K_loc : Set (EuclideanSpace ℝ ι) := closedBall y_b (2 * ρ / 3) ∩ V ⁻¹' Ici M
  have hK_loc_comp : IsCompact K_loc :=
    (hV_usc.mono hcb_sub).isCompact_inter_preimage_Ici (isCompact_closedBall _ _) M
  have hy_b_loc : y_b ∈ K_loc := ⟨mem_closedBall_self (by positivity), hy_bK.2.ge⟩
  obtain ⟨y₁, hy₁_loc, hy₁_dist⟩ := hK_loc_comp.exists_infDist_eq_dist ⟨y_b, hy_b_loc⟩ z
  set r := dist z y₁
  have hr_pos : 0 < r := by
    rw [← hy₁_dist]
    exact (hK_loc_comp.isClosed.notMem_iff_infDist_pos ⟨y_b, hy_b_loc⟩).mp fun h ↦ hzU.2.not_ge h.2
  have hr_lt : r < ρ / 3 :=
    hy₁_dist ▸ (infDist_le_dist_of_mem hy_b_loc).trans_lt (mem_ball.mp hz_ball)
  have hball_U : ∀ y ∈ ball z r, V y < M := fun y hy ↦ by
    have hy_cb : y ∈ closedBall y_b (2 * ρ / 3) := by
      rw [mem_closedBall]
      linarith [dist_triangle y z y_b, mem_ball.mp hy, mem_ball.mp hz_ball]
    by_contra hge; push Not at hge
    have hle : r ≤ dist z y := hy₁_dist ▸ infDist_le_dist_of_mem ⟨hy_cb, hge⟩
    rw [dist_comm] at hle; exact (mem_ball.mp hy).not_ge hle
  refine ⟨z, y₁, r, hr_pos, rfl, fun y hy ↦ hball_ρ ?_,
    le_antisymm (hmax (hcb_sub hy₁_loc.1)) hy₁_loc.2, fun y hy hne ↦ ?_⟩
  · rw [mem_ball]
    have hyb1 : dist y₁ y_b ≤ dist z y₁ + dist z y_b := by
      rw [dist_comm z y₁]; exact dist_triangle y₁ z y_b
    linarith [mem_closedBall.mp hy, mem_ball.mp hz_ball, dist_triangle y y₁ y_b]
  · have h := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq
      y z y₁
    have hdist_pos : 0 < dist y y₁ := dist_pos.mpr hne
    have hsq_z' : dist y (midpoint ℝ z y₁) ^ 2 ≤ (dist z y₁ / 2) ^ 2 :=
      sq_le_sq' (by linarith [dist_nonneg (x := y) (y := midpoint ℝ z y₁)]) (mem_closedBall.mp hy)
    exact hball_U y (mem_ball.mpr ((sq_lt_sq₀ dist_nonneg hr_pos.le).mp
      (by nlinarith [sq_pos_of_pos hdist_pos])))

private lemma gradient_const_mul_add_const {ι : Type*} [Fintype ι] (c d : ℝ)
    {w : EuclideanSpace ℝ ι → ℝ} {y : EuclideanSpace ℝ ι} (hw : DifferentiableAt ℝ w y) :
    ∇ (fun z ↦ c * w z + d) y = c • ∇ w y := by
  have h1 : fderiv ℝ (fun z ↦ c * w z + d) y = c • fderiv ℝ w y := by
    change fderiv ℝ (fun z ↦ (c • w) z + d) y = _; rw [fderiv_add_const, fderiv_const_smul hw]
  simp only [gradient, h1, map_smul]

/-- **Viscosity strong minimum principle for `pucciMin` with nonvanishing gradient testing**:
on a connected open set `Ω ⊆ ℝ^n` (`[NeZero n]`), any lower semicontinuous function `u`
attaining a global minimum on `Ω` at `y₀ ∈ Ω` and satisfying `pucciMin lam Lam (D² φ(x₀)) ≤ 0`
whenever a `C²` test function `φ` with `∇ φ(x₀) ≠ 0` touches `u` from below at `x₀ ∈ Ω` must be
constant on `Ω`. -/
theorem isConst_of_isMinOn_of_pucciMin_viscositySupersol_ne_grad {n : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_lsc : LowerSemicontinuousOn u Ω)
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ Ω) (hmin : IsMinOn u Ω y₀)
    (hsup : ∀ ⦃x₀⦄, x₀ ∈ Ω → ∀ ⦃φ : EuclideanSpace ℝ (Fin n) → ℝ⦄,
      ContDiffAt ℝ 2 φ x₀ → TouchesFromBelow Ω u φ x₀ → ∇ φ x₀ ≠ 0 →
        pucciMin lam Lam (ellipticHessianMatrix φ x₀) ≤ 0) :
    ∀ y ∈ Ω, u y = u y₀ := by
  by_contra hnot; push Not at hnot
  set V : EuclideanSpace ℝ (Fin n) → ℝ := -u
  have hV_usc : UpperSemicontinuousOn V Ω := upperSemicontinuousOn_neg_iff.mpr hu_lsc
  have hmax : IsMaxOn V Ω y₀ := fun y hy ↦ neg_le_neg (hmin hy)
  have hVnot : ∃ y ∈ Ω, V y ≠ V y₀ :=
    let ⟨y, hy, hne⟩ := hnot; ⟨y, hy, fun heq ↦ hne (neg_inj.mp heq)⟩
  obtain ⟨z, y₁, r, hr_pos, hr_eq, hS_sub, hVy₁, hApollonius⟩ :=
    exists_interior_hopf_config hΩ_open hΩ_conn hV_usc hy₀ hmax hVnot
  set M := V y₀
  set z' : EuclideanSpace ℝ (Fin n) := midpoint ℝ z y₁
  set r' : ℝ := r / 2
  set S : Set (EuclideanSpace ℝ (Fin n)) := closedBall y₁ (r' / 2)
  have hr'_pos : 0 < r' := by positivity
  have hS_sub' : S ⊆ Ω := by
    simpa [S, r', div_div, show (2 : ℝ) * 2 = 4 by norm_num] using hS_sub
  have hy₁z' : dist y₁ z' = r' := by
    rw [dist_comm, dist_midpoint_right, Real.norm_two, ← hr_eq]; ring
  have hS_lower : ∀ y ∈ S, r' / 2 ≤ ‖y - z'‖ := fun y hy ↦ by
    have hyy₁ : dist y y₁ ≤ r' / 2 := mem_closedBall.mp hy
    rw [← dist_eq_norm]; linarith [dist_triangle y₁ y z', dist_comm y₁ y, hy₁z']
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hLam_pos : 0 < Lam := hlam.trans_le hlamLam
  set α : ℝ := ((n : ℝ) * Lam + 1) / (2 * lam * (r' / 2) ^ 2)
  have hα_pos : 0 < α := by positivity
  set w : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ Real.exp (-α * ‖x - z'‖ ^ 2) - Real.exp (-α * r' ^ 2)
  have hw_cd : ContDiff ℝ 2 w :=
    ((contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).exp).sub contDiff_const
  have hw_grad_ne : ∀ y ∈ S, ∇ w y ≠ 0 := fun y hy ↦ by
    rw [gradient_hopfBarrier]
    have hcoeff : -2 * α * Real.exp (-α * ‖y - z'‖ ^ 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hα_pos.ne') (Real.exp_pos _).ne'
    have hvec : y - z' ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hS_lower y hy))
    exact smul_ne_zero hcoeff hvec
  have hw_pucci_pos : ∀ y ∈ S, 0 < pucciMin lam Lam (ellipticHessianMatrix w y) := fun y hy ↦ by
    have hsq : (r' / 2) ^ 2 ≤ ‖y - z'‖ ^ 2 := pow_le_pow_left₀ (by positivity) (hS_lower y hy) 2
    have hmul : 2 * α * lam * (r' / 2) ^ 2 = (n : ℝ) * Lam + 1 := by
      have hden : 2 * lam * (r' / 2) ^ 2 ≠ 0 := by positivity
      calc 2 * α * lam * (r' / 2) ^ 2 = α * (2 * lam * (r' / 2) ^ 2) := by ring
        _ = (n : ℝ) * Lam + 1 := div_mul_cancel₀ _ hden
    have hinner : 0 < 2 * α * lam * ‖y - z'‖ ^ 2 - (Fintype.card (Fin n) : ℝ) * Lam := by
      rw [Fintype.card_fin]
      nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * α * lam)]
    have hge := pucciMin_ellipticHessianMatrix_hopfBarrier_ge (r := r') hlamLam hα_pos.le z' y
    exact (mul_pos (by positivity) hinner).trans_le hge
  set K_in : Set (EuclideanSpace ℝ (Fin n)) := sphere y₁ (r' / 2) ∩ closedBall z' r'
  have hmargin : ∃ η > 0, ∀ y ∈ K_in, V y ≤ M - η := by
    by_cases hne : K_in.Nonempty
    · have hK_in_sub : K_in ⊆ Ω := fun y hy ↦ hS_sub' (sphere_subset_closedBall hy.1)
      obtain ⟨y_in, hy_in, hmax_in⟩ := (hV_usc.mono hK_in_sub).exists_isMaxOn
        hne ((isCompact_sphere y₁ (r' / 2)).inter_right isClosed_closedBall)
      have hne1 : y_in ≠ y₁ := fun h ↦ by
        have hd := mem_sphere.mp hy_in.1; rw [h, dist_self] at hd; linarith
      refine ⟨M - V y_in, sub_pos.mpr (hApollonius y_in hy_in.2 hne1), fun y hy ↦ ?_⟩
      have hle : V y ≤ V y_in := hmax_in hy
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun y hy ↦ (hne ▸ hy).elim⟩
  obtain ⟨η, hη_pos, hV_Kin⟩ := hmargin
  set ε : ℝ := η / 2
  have hε_pos : 0 < ε := by positivity
  have hbdry_lt : ∀ y ∈ sphere y₁ (r' / 2), V y + ε * w y < M := fun y hy ↦ by
    by_cases hyz' : y ∈ closedBall z' r'
    · have h1 : Real.exp (-α * ‖y - z'‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖y - z'‖])
      have hw1 : w y ≤ 1 := by linarith [Real.exp_pos (-α * r' ^ 2)]
      have hmul : ε * w y ≤ ε := mul_le_of_le_one_right hε_pos.le hw1
      have hhalf : ε < η := by change η / 2 < η; linarith
      linarith [hV_Kin y ⟨hy, hyz'⟩]
    · rw [mem_closedBall, not_le, dist_eq_norm] at hyz'
      have hsq : r' ^ 2 < ‖y - z'‖ ^ 2 := by nlinarith
      have hw_neg : w y < 0 := sub_neg.mpr (Real.exp_lt_exp.mpr (by nlinarith))
      have hVy : V y ≤ M := hmax (hS_sub' (sphere_subset_closedBall hy))
      nlinarith
  have hVε_usc : UpperSemicontinuousOn (fun y ↦ V y + ε * w y) S :=
    (hV_usc.mono hS_sub').add
      (continuousOn_const.mul hw_cd.continuous.continuousOn).upperSemicontinuousOn
  obtain ⟨y_star, hy_starS, hy_star_max⟩ := hVε_usc.exists_isMaxOn
    ⟨y₁, mem_closedBall_self (by positivity)⟩ (isCompact_closedBall _ _)
  have hw_y₁ : w y₁ = 0 := by simp only [w, ← dist_eq_norm, hy₁z', sub_self]
  have hmax_ge : M ≤ V y_star + ε * w y_star := by
    simpa [hw_y₁, hVy₁] using hy_star_max (mem_closedBall_self (by positivity))
  have hy_star_ball : y_star ∈ ball y₁ (r' / 2) :=
    mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp hy_starS)
      fun heq ↦ (hbdry_lt y_star (mem_sphere.mpr heq)).not_ge hmax_ge)
  set φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ε * w y + (u y_star - ε * w y_star)
  have htouch : TouchesFromBelow Ω u φ y_star := by
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_ball y_star hy_star_ball
    refine touchesFromBelow_iff.mpr ⟨by simp [φ], δ, hδ_pos, fun y _ hy ↦ ?_⟩
    have hyS : y ∈ S := ball_subset_closedBall (hδ_sub (by rwa [mem_ball, dist_eq_norm]))
    have hle : V y + ε * w y ≤ V y_star + ε * w y_star := hy_star_max hyS
    simp only [V, Pi.neg_apply, φ] at hle ⊢; linarith
  have hφ_cd : ContDiffAt ℝ 2 φ y_star :=
    (contDiffAt_const.mul hw_cd.contDiffAt).add contDiffAt_const
  have hφ_grad_ne : ∇ φ y_star ≠ 0 := by
    have hφ_grad : ∇ φ y_star = ε • ∇ w y_star :=
      gradient_const_mul_add_const ε _ (hw_cd.differentiable (by norm_num) y_star)
    rw [hφ_grad]; exact smul_ne_zero hε_pos.ne' (hw_grad_ne y_star hy_starS)
  have hφ_hess : ellipticHessianMatrix φ y_star = ε • ellipticHessianMatrix w y_star := by
    change ellipticHessianMatrix (fun y ↦ (ε • w) y + (u y_star - ε * w y_star)) y_star = _
    rw [ellipticHessianMatrix_add_const, ellipticHessianMatrix_smul]
  have hvisc := hsup (hS_sub' hy_starS) hφ_cd htouch hφ_grad_ne
  rw [hφ_hess, pucciMin_smul_of_nonneg hlamLam hε_pos.le] at hvisc
  nlinarith [hw_pucci_pos y_star hy_starS]

/-- **Viscosity strong minimum principle for uniformly elliptic operators** (with nonvanishing
gradient testing): if `F` is `(λ, Λ)`-uniformly elliptic with `F 0 = 0`, `Ω ⊆ ℝ^n` (`[NeZero n]`)
is connected and open, and `u` is lower semicontinuous on `Ω`, attains a minimum on `Ω` at
`y₀ ∈ Ω`, and satisfies `F(D² φ(x₀)) ≤ 0` for all `C²` test functions `φ` touching `u` from below
at `x₀ ∈ Ω` with `∇ φ(x₀) ≠ 0`, then `u` is constant on `Ω`. -/
theorem isConst_of_isMinOn_of_isUniformlyElliptic_viscositySupersol_ne_grad {n : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {lam Lam : ℝ} {F : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hF : IsUniformlyElliptic lam Lam F) (hF0 : F 0 = 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_lsc : LowerSemicontinuousOn u Ω)
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ Ω) (hmin : IsMinOn u Ω y₀)
    (hsup : ∀ ⦃x₀⦄, x₀ ∈ Ω → ∀ ⦃φ : EuclideanSpace ℝ (Fin n) → ℝ⦄,
      ContDiffAt ℝ 2 φ x₀ → TouchesFromBelow Ω u φ x₀ → ∇ φ x₀ ≠ 0 →
        F (ellipticHessianMatrix φ x₀) ≤ 0) :
    ∀ y ∈ Ω, u y = u y₀ := by
  refine isConst_of_isMinOn_of_pucciMin_viscositySupersol_ne_grad hΩ_open hΩ_conn hF.pos hF.le
    hu_lsc hy₀ hmin (fun x₀ hx₀ φ hφ htouch hgrad ↦ ?_)
  have hlo := hF.lower_bound (ellipticHessianMatrix_isSymm hφ) isSymm_zero
  rw [sub_zero, hF0, sub_zero] at hlo
  exact hlo.trans (hsup hx₀ hφ htouch hgrad)

/-- **Viscosity strong minimum principle for uniformly elliptic operators**: standard form without
gradient restriction on touching test functions. -/
theorem isConst_of_isMinOn_of_isUniformlyElliptic_viscositySupersol {n : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {lam Lam : ℝ} {F : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hF : IsUniformlyElliptic lam Lam F) (hF0 : F 0 = 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_lsc : LowerSemicontinuousOn u Ω)
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ Ω) (hmin : IsMinOn u Ω y₀)
    (hsup : ∀ ⦃x₀⦄, x₀ ∈ Ω → ∀ ⦃φ : EuclideanSpace ℝ (Fin n) → ℝ⦄,
      ContDiffAt ℝ 2 φ x₀ → TouchesFromBelow Ω u φ x₀ →
        F (ellipticHessianMatrix φ x₀) ≤ 0) :
    ∀ y ∈ Ω, u y = u y₀ :=
  isConst_of_isMinOn_of_isUniformlyElliptic_viscositySupersol_ne_grad hΩ_open hΩ_conn hF hF0
    hu_lsc hy₀ hmin (fun _ hx₀ _ hφ htouch _ ↦ hsup hx₀ hφ htouch)

end ViscosityStrongMinimumPrinciple

/-! ### Part 3: Arzelà–Ascoli compactness for elliptic operators and equi-Lipschitz sequences -/

section AscoliCompactness

section OperatorCompactness

open scoped Matrix.Norms.L2Operator

private lemma l2OpNorm_coefficientSymmetricPart_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) : ‖coefficientSymmetricPart D‖ ≤ ‖D‖ := by
  have hsplit : coefficientSymmetricPart D = (1 / 2 : ℝ) • (D + Dᵀ) := by
    ext i j; simp only [coefficientSymmetricPart_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, smul_eq_mul]; ring
  have hDt : ‖Dᵀ‖ = ‖D‖ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose D
  rw [hsplit, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (1 / 2 : ℝ) * ‖D + Dᵀ‖
      ≤ (1 / 2 : ℝ) * (‖D‖ + ‖Dᵀ‖) := by gcongr; exact norm_add_le D Dᵀ
    _ = ‖D‖ := by rw [hDt]; ring

private lemma isUniformlyElliptic_abs_pucci_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (D : Matrix ι ι ℝ) :
    -pucciMin lam Lam D ≤ (Fintype.card ι : ℝ) * Lam * ‖D‖ ∧
      pucciMax lam Lam D ≤ (Fintype.card ι : ℝ) * Lam * ‖D‖ := by
  have hDsym : (coefficientSymmetricPart D).IsHermitian := isHermitian_coefficientSymmetricPart D
  have heig_le (k : ι) : |hDsym.eigenvalues k| ≤ ‖D‖ := by
    have hk := norm_le_pi_norm hDsym.eigenvalues k
    rw [Real.norm_eq_abs, ← hDsym.l2_opNorm_eq_norm_eigenvalues] at hk
    exact hk.trans (l2OpNorm_coefficientSymmetricPart_le D)
  have hnuc_le : matrixPosPartTrace D + matrixNegPartTrace D ≤ (Fintype.card ι : ℝ) * ‖D‖ := by
    rw [matrixPosPartTrace_add_matrixNegPartTrace]
    calc ∑ k, |hDsym.eigenvalues k| ≤ ∑ _k : ι, ‖D‖ := Finset.sum_le_sum fun k _ ↦ heig_le k
      _ = (Fintype.card ι : ℝ) * ‖D‖ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hLam : 0 ≤ Lam := (hlam.trans_le hlamLam).le
  have hpos_nn : 0 ≤ matrixPosPartTrace D := matrixPosPartTrace_nonneg D
  have hneg_nn : 0 ≤ matrixNegPartTrace D := matrixNegPartTrace_nonneg D
  rw [pucciMin_eq_mul_matrixPosPartTrace_sub, pucciMax_eq_mul_matrixPosPartTrace_sub]
  refine ⟨?_, ?_⟩
  · calc -(lam * matrixPosPartTrace D - Lam * matrixNegPartTrace D)
        = Lam * matrixNegPartTrace D - lam * matrixPosPartTrace D := by ring
      _ ≤ Lam * (matrixPosPartTrace D + matrixNegPartTrace D) := by nlinarith
      _ ≤ Lam * ((Fintype.card ι : ℝ) * ‖D‖) := mul_le_mul_of_nonneg_left hnuc_le hLam
      _ = (Fintype.card ι : ℝ) * Lam * ‖D‖ := by ring
  · calc Lam * matrixPosPartTrace D - lam * matrixNegPartTrace D
        ≤ Lam * (matrixPosPartTrace D + matrixNegPartTrace D) := by nlinarith
      _ ≤ Lam * ((Fintype.card ι : ℝ) * ‖D‖) := mul_le_mul_of_nonneg_left hnuc_le hLam
      _ = (Fintype.card ι : ℝ) * Lam * ‖D‖ := by ring

/-- Quantitative Lipschitz bound on symmetric matrices for `(λ, Λ)`-uniformly elliptic
operators in the `ℓ²` operator norm (`Matrix.Norms.L2Operator`):
`|F M - F N| ≤ (Fintype.card ι : ℝ) * Λ * ‖M - N‖`. -/
theorem abs_sub_le_of_isUniformlyElliptic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam Lam : ℝ} {F : Matrix ι ι ℝ → ℝ} (hF : IsUniformlyElliptic lam Lam F)
    {M N : Matrix ι ι ℝ} (hM : M.IsSymm) (hN : N.IsSymm) :
    |F M - F N| ≤ (Fintype.card ι : ℝ) * Lam * ‖M - N‖ := by
  obtain ⟨hlo, hhi⟩ := isUniformlyElliptic_abs_pucci_le hF.pos hF.le (M - N)
  obtain ⟨hb1, hb2⟩ := hF.bounds hM hN
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma finiteDimensional_matrix_l2Op {ι : Type*} [Finite ι] :
    FiniteDimensional ℝ (Matrix ι ι ℝ) := by
  let e : Matrix ι ι ℝ ≃ₗ[ℝ] (ι → ι → ℝ) :=
    { toFun := fun M i j ↦ M i j, invFun := Matrix.of, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact e.symm.finiteDimensional

private lemma exists_subseq_tendstoLocallyUniformly_of_isUniformlyElliptic_bound_aux
    {ι : Type*} [Fintype ι] [DecidableEq ι] {lam Lam M₀ : ℝ}
    {FSeq : ℕ → Matrix ι ι ℝ → ℝ}
    (hF : ∀ k, IsUniformlyElliptic lam Lam (FSeq k))
    (h0 : ∀ k, |FSeq k 0| ≤ M₀) :
    ∃ (φ : ℕ → ℕ) (Flim : Matrix ι ι ℝ → ℝ),
      StrictMono φ ∧ IsUniformlyElliptic lam Lam Flim ∧ |Flim 0| ≤ M₀ ∧
      (∀ K : Set (Matrix ι ι ℝ), IsCompact K → K ⊆ {M | M.IsSymm} →
        TendstoUniformlyOn (fun k ↦ FSeq (φ k)) Flim atTop K) ∧
      TendstoLocallyUniformlyOn (fun k ↦ FSeq (φ k)) Flim atTop {M | M.IsSymm} ∧
      ∀ M : Matrix ι ι ℝ, M.IsSymm → Tendsto (fun k ↦ FSeq (φ k) M) atTop (𝓝 (Flim M)) := by
  have : FiniteDimensional ℝ (Matrix ι ι ℝ) := finiteDimensional_matrix_l2Op
  have : ProperSpace (Matrix ι ι ℝ) := FiniteDimensional.proper ℝ (Matrix ι ι ℝ)
  let L_real : ℝ := (Fintype.card ι : ℝ) * Lam
  have hLam_nn : 0 ≤ Lam := ((hF 0).pos.trans_le (hF 0).le).le
  have hL_nn : 0 ≤ L_real := mul_nonneg (Nat.cast_nonneg _) hLam_nn
  let L : NNReal := ⟨L_real, hL_nn⟩
  have hsymm_cont : Continuous (coefficientSymmetricPart : Matrix ι ι ℝ → Matrix ι ι ℝ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      have h1 : Continuous fun M : Matrix ι ι ℝ ↦ M i j :=
        (continuous_apply j).comp (continuous_apply i)
      have h2 : Continuous fun M : Matrix ι ι ℝ ↦ M j i :=
        (continuous_apply i).comp (continuous_apply j)
      simpa [coefficientSymmetricPart_apply] using (h1.add h2).div_const 2
  let G : ℕ → C(Matrix ι ι ℝ, ℝ) := fun k ↦
    ⟨fun M ↦ FSeq k (coefficientSymmetricPart M),
      continuousOn_univ.mp ((hF k).continuousOn_symm.comp hsymm_cont.continuousOn
        fun M _ ↦ coefficientSymmetricPart_isSymm M)⟩
  have hcoeff_lip (k : ℕ) : LipschitzWith L (fun M ↦ G k M) := by
    refine LipschitzWith.of_dist_le_mul fun M N ↦ ?_
    rw [Real.dist_eq, dist_eq_norm]
    have hlip := abs_sub_le_of_isUniformlyElliptic (hF k)
      (coefficientSymmetricPart_isSymm M) (coefficientSymmetricPart_isSymm N)
    have hdiff : coefficientSymmetricPart M - coefficientSymmetricPart N =
        coefficientSymmetricPart (M - N) := by
      ext i j; simp only [Matrix.sub_apply, coefficientSymmetricPart_apply]; ring
    exact hlip.trans (by
      rw [hdiff]
      exact mul_le_mul_of_nonneg_left (l2OpNorm_coefficientSymmetricPart_le (M - N)) hL_nn)
  have hG_eq : Equicontinuous (fun k ↦ ⇑(G k)) :=
    (LipschitzWith.uniformEquicontinuous (fun k ↦ ⇑(G k)) L hcoeff_lip).equicontinuous
  have hG_pt (M : Matrix ι ι ℝ) : ∃ Q : Set ℝ, IsCompact Q ∧ ∀ k, G k M ∈ Q := by
    refine ⟨Icc (-(L_real * ‖M‖ + M₀)) (L_real * ‖M‖ + M₀), isCompact_Icc, fun k ↦ ?_⟩
    have h1 := (hcoeff_lip k).dist_le_mul M 0
    rw [Real.dist_eq, dist_eq_norm] at h1
    have hcs0 : coefficientSymmetricPart (0 : Matrix ι ι ℝ) = 0 := by
      ext i j; simp [coefficientSymmetricPart_apply]
    change |G k M - FSeq k (coefficientSymmetricPart 0)| ≤ L_real * ‖M - 0‖ at h1
    rw [hcs0, sub_zero] at h1
    have hbd : |G k M| ≤ L_real * ‖M‖ + M₀ := by
      calc |G k M| = |G k M - 0| := by simp
        _ ≤ |G k M - FSeq k 0| + |FSeq k 0 - 0| := abs_sub_le _ _ _
        _ = |G k M - FSeq k 0| + |FSeq k 0| := by simp
        _ ≤ L_real * ‖M‖ + M₀ := add_le_add h1 (h0 k)
    exact abs_le.mp hbd
  have hcomp_range := ArzelaAscoli.isCompact_closure_range_of_equicontinuous hG_eq hG_pt
  obtain ⟨g, -, φ, hφ, hlim⟩ := hcomp_range.tendsto_subseq
    (fun k ↦ subset_closure (mem_range_self k))
  have hlim_unif : ∀ K : Set (Matrix ι ι ℝ), IsCompact K →
      TendstoUniformlyOn (fun k ↦ ⇑(G (φ k))) ⇑g atTop K :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hlim
  have hlim_loc : TendstoLocallyUniformly (fun k ↦ ⇑(G (φ k))) ⇑g atTop :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hlim
  have hlim_pt (M : Matrix ι ι ℝ) (hM : M.IsSymm) :
      Tendsto (fun k ↦ FSeq (φ k) M) atTop (𝓝 (g M)) := by
    have hpt := hlim_loc.tendstoLocallyUniformlyOn.tendsto_at (mem_univ M)
    simpa [G, coefficientSymmetricPart_eq_self_of_isSymm hM] using hpt
  have hg_ell : IsUniformlyElliptic lam Lam g := by
    rw [isUniformlyElliptic_iff]
    refine ⟨(hF 0).pos, (hF 0).le, fun {M N} hM hN ↦ ?_⟩
    have hdiff_lim : Tendsto (fun k ↦ FSeq (φ k) M - FSeq (φ k) N) atTop (𝓝 (g M - g N)) :=
      (hlim_pt M hM).sub (hlim_pt N hN)
    refine ⟨ge_of_tendsto hdiff_lim (Eventually.of_forall fun k ↦ (hF (φ k)).lower_bound hM hN),
      le_of_tendsto hdiff_lim (Eventually.of_forall fun k ↦ (hF (φ k)).upper_bound hM hN)⟩
  have hg0 : |g 0| ≤ M₀ := by
    have h0lim := hlim_pt 0 isSymm_zero
    exact le_of_tendsto h0lim.abs (Eventually.of_forall fun k ↦ h0 (φ k))
  have hK_unif : ∀ K : Set (Matrix ι ι ℝ), IsCompact K → K ⊆ {M | M.IsSymm} →
      TendstoUniformlyOn (fun k ↦ FSeq (φ k)) ⇑g atTop K := fun K hK hKs ↦ by
    refine (hlim_unif K hK).congr (Eventually.of_forall fun k M hMK ↦ ?_)
    simp [G, coefficientSymmetricPart_eq_self_of_isSymm (hKs hMK)]
  have hS_loc : TendstoLocallyUniformlyOn (fun k ↦ FSeq (φ k)) ⇑g atTop {M | M.IsSymm} := by
    refine hlim_loc.tendstoLocallyUniformlyOn.congr fun k M hM ↦ ?_
    simp [G, coefficientSymmetricPart_eq_self_of_isSymm hM]
  exact ⟨φ, g, hφ, hg_ell, hg0, hK_unif, hS_loc, hlim_pt⟩

end OperatorCompactness

/-- **Arzelà–Ascoli compactness for uniformly elliptic operators** (with bounded value at `0`):
any sequence `FSeq` of `(λ, Λ)`-uniformly elliptic operators satisfying `|FSeq k 0| ≤ M₀` has a
subsequence converging uniformly on compact subsets of symmetric matrices (and locally uniformly on
all symmetric matrices) to a `(λ, Λ)`-uniformly elliptic operator `Flim` with `|Flim 0| ≤ M₀`. -/
theorem exists_subseq_tendstoLocallyUniformly_of_isUniformlyElliptic_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι] {lam Lam M₀ : ℝ}
    {FSeq : ℕ → Matrix ι ι ℝ → ℝ}
    (hF : ∀ k, IsUniformlyElliptic lam Lam (FSeq k))
    (h0 : ∀ k, |FSeq k 0| ≤ M₀) :
    ∃ (φ : ℕ → ℕ) (Flim : Matrix ι ι ℝ → ℝ),
      StrictMono φ ∧ IsUniformlyElliptic lam Lam Flim ∧ |Flim 0| ≤ M₀ ∧
      (∀ K : Set (Matrix ι ι ℝ), IsCompact K → K ⊆ {M | M.IsSymm} →
        TendstoUniformlyOn (fun k ↦ FSeq (φ k)) Flim atTop K) ∧
      TendstoLocallyUniformlyOn (fun k ↦ FSeq (φ k)) Flim atTop {M | M.IsSymm} ∧
      ∀ M : Matrix ι ι ℝ, M.IsSymm → Tendsto (fun k ↦ FSeq (φ k) M) atTop (𝓝 (Flim M)) :=
  exists_subseq_tendstoLocallyUniformly_of_isUniformlyElliptic_bound_aux hF h0

/-- **Arzelà–Ascoli compactness for normalized uniformly elliptic operators** (`F_k(0) = 0`). -/
theorem exists_subseq_tendstoLocallyUniformly_of_isUniformlyElliptic
    {ι : Type*} [Fintype ι] [DecidableEq ι] {lam Lam : ℝ}
    {FSeq : ℕ → Matrix ι ι ℝ → ℝ}
    (hF : ∀ k, IsUniformlyElliptic lam Lam (FSeq k))
    (h0 : ∀ k, FSeq k 0 = 0) :
    ∃ (φ : ℕ → ℕ) (Flim : Matrix ι ι ℝ → ℝ),
      StrictMono φ ∧ IsUniformlyElliptic lam Lam Flim ∧ Flim 0 = 0 ∧
      (∀ K : Set (Matrix ι ι ℝ), IsCompact K → K ⊆ {M | M.IsSymm} →
        TendstoUniformlyOn (fun k ↦ FSeq (φ k)) Flim atTop K) ∧
      TendstoLocallyUniformlyOn (fun k ↦ FSeq (φ k)) Flim atTop {M | M.IsSymm} ∧
      ∀ M : Matrix ι ι ℝ, M.IsSymm → Tendsto (fun k ↦ FSeq (φ k) M) atTop (𝓝 (Flim M)) := by
  obtain ⟨φ, Flim, hφ, hFlim, hF_0, hK, hloc, hpt⟩ :=
    exists_subseq_tendstoLocallyUniformly_of_isUniformlyElliptic_bound (M₀ := 0) hF
      (fun k ↦ by simp [h0 k])
  exact ⟨φ, Flim, hφ, hFlim, abs_nonpos_iff.mp hF_0, hK, hloc, hpt⟩

/-- **Arzelà–Ascoli compactness on open balls** for uniformly bounded, locally equi-Lipschitz
sequences on a proper pseudometric space (in particular `EuclideanSpace ℝ (Fin n)`). -/
theorem exists_subseq_tendstoLocallyUniformlyOn_ball
    {E : Type*} [PseudoMetricSpace E] [ProperSpace E]
    {uSeq : ℕ → E → ℝ} {x₀ : E} {R M : ℝ}
    (hR : 0 < R) (hbdd : ∀ k, ∀ x ∈ ball x₀ R, |uSeq k x| ≤ M)
    (hLip : ∀ r ∈ Ioo 0 R, ∃ L : ℝ≥0, ∀ k, LipschitzOnWith L (uSeq k) (closedBall x₀ r)) :
    ∃ (φ : ℕ → ℕ) (ulim : E → ℝ),
      StrictMono φ ∧ ContinuousOn ulim (ball x₀ R) ∧
      (∀ r ∈ Ioo 0 R, TendstoUniformlyOn (fun k ↦ uSeq (φ k)) ulim atTop (closedBall x₀ r)) ∧
      TendstoLocallyUniformlyOn (fun k ↦ uSeq (φ k)) ulim atTop (ball x₀ R) := by
  classical
  let B := ball x₀ R
  have hEqui_pt : ∀ x : B, ∃ L : ℝ≥0, ∃ U ∈ 𝓝 x, ∀ k,
      LipschitzOnWith L (fun y : B ↦ uSeq k y.1) U := by
    intro ⟨x, hx⟩
    have hx_dist : dist x x₀ < R := mem_ball.mp hx
    let r : ℝ := max (R / 2) ((dist x x₀ + R) / 2)
    have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hr_lt : r < R := max_lt (by linarith) (by linarith)
    have hxr : dist x x₀ < r := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    obtain ⟨L, hL⟩ := hLip r ⟨hr_pos, hr_lt⟩
    let U : Set B := Subtype.val ⁻¹' ball x₀ r
    have hU_open : IsOpen U := isOpen_ball.preimage continuous_subtype_val
    have hxU : (⟨x, hx⟩ : B) ∈ U := mem_ball.mpr hxr
    refine ⟨L, U, hU_open.mem_nhds hxU, fun k a ha b hb ↦
      (hL k) (ball_subset_closedBall ha) (ball_subset_closedBall hb)⟩
  have hCont (k : ℕ) : Continuous (fun y : B ↦ uSeq k y.1) := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨L, U, hU, hLU⟩ := hEqui_pt x
    exact (hLU k).continuousOn.continuousAt hU
  let G : ℕ → C(B, ℝ) := fun k ↦ ⟨fun y ↦ uSeq k y.1, hCont k⟩
  have hEqui : Equicontinuous (fun k ↦ ⇑(G k)) := by
    intro x
    obtain ⟨L, U, hU, hLU⟩ := hEqui_pt x
    obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp hU
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    by_cases hL0 : L = 0
    · refine ⟨δ₀, hδ₀_pos, fun y hy k ↦ ?_⟩
      have hd := (hLU k).dist_le_mul x (mem_of_mem_nhds hU) y (hδ₀_sub (mem_ball.mpr hy))
      simp only [hL0, NNReal.coe_zero, zero_mul] at hd
      exact lt_of_le_of_lt hd hε
    · have hLpos : (0 : ℝ) < L := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hL0)
      refine ⟨min δ₀ (ε / L), lt_min hδ₀_pos (div_pos hε hLpos), fun y hy k ↦ ?_⟩
      have hyU : y ∈ U := hδ₀_sub (mem_ball.mpr (lt_of_lt_of_le hy (min_le_left _ _)))
      have hd := (hLU k).dist_le_mul x (mem_of_mem_nhds hU) y hyU
      have hdist : dist x y < ε / L := by
        rw [dist_comm]; exact lt_of_lt_of_le hy (min_le_right _ _)
      have hmul : (L : ℝ) * dist x y < (L : ℝ) * (ε / L) := mul_lt_mul_of_pos_left hdist hLpos
      rw [mul_div_cancel₀ _ hLpos.ne'] at hmul
      exact hd.trans_lt hmul
  have hPt (x : B) : ∃ Q : Set ℝ, IsCompact Q ∧ ∀ k, G k x ∈ Q :=
    ⟨Icc (-M) M, isCompact_Icc, fun k ↦ abs_le.mp (hbdd k x.1 x.2)⟩
  have hcomp_range := ArzelaAscoli.isCompact_closure_range_of_equicontinuous hEqui hPt
  have : LocallyCompactSpace B := isOpen_ball.locallyCompactSpace
  have : SigmaCompactSpace B := by
    refine ⟨⟨fun m ↦ Subtype.val ⁻¹' closedBall x₀ (R * ((m + 1 : ℝ) / (m + 2))),
      fun m ↦ ?_, ?_⟩⟩
    · have hsub : closedBall x₀ (R * ((m + 1 : ℝ) / (m + 2))) ⊆ ball x₀ R := by
        refine closedBall_subset_ball ?_
        have hlt1 : ((m + 1 : ℝ) / (m + 2)) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        nlinarith
      rw [Topology.IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
        inter_eq_self_of_subset_right hsub]
      exact isCompact_closedBall _ _
    · rw [eq_univ_iff_forall]
      rintro ⟨x, hx⟩
      have hx_lt : dist x x₀ < R := mem_ball.mp hx
      obtain ⟨m, hm⟩ := exists_nat_gt (R / (R - dist x x₀))
      refine mem_iUnion.mpr ⟨m, ?_⟩
      rw [mem_preimage, mem_closedBall]
      have hden : 0 < R - dist x x₀ := sub_pos.mpr hx_lt
      have hm1 : R < (m : ℝ) * (R - dist x x₀) := (div_lt_iff₀ hden).mp hm
      have hdiv : R / ((m : ℝ) + 2) < R - dist x x₀ :=
        (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
      have heq : R * ((m + 1 : ℝ) / (m + 2)) = R - R / ((m : ℝ) + 2) := by
        field_simp; ring
      linarith
  obtain ⟨g, -, φ, hφ, hlim⟩ := hcomp_range.tendsto_subseq
    (fun k ↦ subset_closure (mem_range_self k))
  let ulim : E → ℝ := fun x ↦ if hx : x ∈ ball x₀ R then g ⟨x, hx⟩ else 0
  have hu_eq : ∀ y : B, ulim y.1 = g y := fun ⟨y, hy⟩ ↦
    dite_eq_left_of_eq_true (eq_true (by exact hy))
  have hu_cont : ContinuousOn ulim (ball x₀ R) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact g.continuous.congr fun y ↦ (hu_eq y).symm
  have hu_unif : ∀ r ∈ Ioo 0 R,
      TendstoUniformlyOn (fun k ↦ uSeq (φ k)) ulim atTop (closedBall x₀ r) := by
    intro r ⟨_, hrR⟩
    have hsub : closedBall x₀ r ⊆ ball x₀ R := closedBall_subset_ball hrR
    let K : Set B := Subtype.val ⁻¹' closedBall x₀ r
    have hK : IsCompact K := by
      rw [Topology.IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
        inter_eq_self_of_subset_right hsub]
      exact isCompact_closedBall x₀ r
    have hunifK := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hlim) K hK
    let incl : closedBall x₀ r → B := fun y ↦ ⟨y.1, hsub y.2⟩
    have hcomp := (hunifK.comp incl).congr_right fun y _ ↦ (hu_eq (incl y)).symm
    have hpre : incl ⁻¹' K = univ := by ext y; simp [incl, K, y.2]
    rw [hpre, tendstoUniformlyOn_univ] at hcomp
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    exact hcomp
  have hu_loc : TendstoLocallyUniformlyOn (fun k ↦ uSeq (φ k)) ulim atTop (ball x₀ R) := by
    have hlocB := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hlim
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    refine (hlocB.congr fun k y ↦ rfl).congr_right fun y ↦ ?_
    exact (hu_eq y).symm
  exact ⟨φ, ulim, hφ, hu_cont, hu_unif, hu_loc⟩

end AscoliCompactness

/-! ### Part 4: Nontrivial positive and sharpness witnesses on `Fin 2` -/

section Witnesses

private lemma half_norm_sq_eq_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ y : EuclideanSpace ℝ ι) :
    (1 / 2 : ℝ) * ‖y‖ ^ 2 =
      (1 / 2 : ℝ) * ‖x₀‖ ^ 2 + ⟪x₀, y - x₀⟫ +
        (1 / 2 : ℝ) * ((y - x₀).ofLp ⬝ᵥ ((1 : Matrix ι ι ℝ) *ᵥ (y - x₀).ofLp)) := by
  have h1 : ‖y‖ ^ 2 = ‖x₀‖ ^ 2 + 2 * ⟪x₀, y - x₀⟫ + ‖y - x₀‖ ^ 2 := by
    simpa [add_sub_cancel] using norm_add_sq_real x₀ (y - x₀)
  have h2 : (y - x₀).ofLp ⬝ᵥ ((1 : Matrix ι ι ℝ) *ᵥ (y - x₀).ofLp) = ‖y - x₀‖ ^ 2 := by
    rw [Matrix.one_mulVec, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial]
  rw [h1, h2]
  ring

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)` for
`isConst_of_isMinOn_of_isUniformlyElliptic_viscositySupersol_ne_grad`:
1. `Matrix.trace` is `(1, 1)`-uniformly elliptic with `trace 0 = 0`, and the nonzero constant
   `u ≡ 3` satisfies all hypotheses of the strong minimum principle on `Set.univ`;
2. the nonconstant function `v(x) = ‖x‖²` attains a global minimum at `0` yet violates the
   nonvanishing-gradient viscosity supersolution test for `Matrix.trace` at `e₀`. -/
private theorem fin2_trace_viscositySupersol_witness :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 3
    let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    IsUniformlyElliptic 1 1 (Matrix.trace (n := Fin 2) (R := ℝ)) ∧
      Matrix.trace (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 ∧
      (LowerSemicontinuousOn u Set.univ ∧ IsMinOn u Set.univ 0 ∧
        (∀ ⦃x₀⦄, x₀ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) →
          ∀ ⦃φ : EuclideanSpace ℝ (Fin 2) → ℝ⦄,
            ContDiffAt ℝ 2 φ x₀ → TouchesFromBelow Set.univ u φ x₀ → ∇ φ x₀ ≠ 0 →
              Matrix.trace (ellipticHessianMatrix φ x₀) ≤ 0) ∧
        (∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))), u y = u 0)) ∧
      (IsMinOn v Set.univ 0 ∧
        ∃ x₀ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
          ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
            ContDiffAt ℝ 2 φ x₀ ∧ TouchesFromBelow Set.univ v φ x₀ ∧ ∇ φ x₀ ≠ 0 ∧
              0 < Matrix.trace (ellipticHessianMatrix φ x₀)) := by
  intro u v
  have htr_ell : IsUniformlyElliptic 1 1 (Matrix.trace (n := Fin 2) (R := ℝ)) :=
    isUniformlyElliptic_trace zero_lt_one le_rfl le_rfl
  have htr0 : Matrix.trace (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := trace_zero _ _
  have hu_lsc : LowerSemicontinuousOn u Set.univ := continuousOn_const.lowerSemicontinuousOn
  have hu_min : IsMinOn u Set.univ 0 := fun _ _ ↦ le_rfl
  have hu_sup : ∀ ⦃x₀⦄, x₀ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) →
      ∀ ⦃φ : EuclideanSpace ℝ (Fin 2) → ℝ⦄,
        ContDiffAt ℝ 2 φ x₀ → TouchesFromBelow Set.univ u φ x₀ → ∇ φ x₀ ≠ 0 →
          Matrix.trace (ellipticHessianMatrix φ x₀) ≤ 0 := by
    intro x₀ _ φ _ htouch hgrad
    obtain ⟨heq, δ, hδ, hle⟩ := touchesFromBelow_iff.mp htouch
    have hloc : IsLocalMax φ x₀ := by
      rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff]
      refine ⟨δ, hδ, fun y hy ↦ ?_⟩
      have hy' : ‖y - x₀‖ < δ := by simpa [dist_eq_norm] using hy
      have hle' := hle (mem_univ y) hy'
      change φ y ≤ u x₀ at hle'
      rwa [heq] at hle'
    have hf0 : fderiv ℝ φ x₀ = 0 := IsLocalMax.fderiv_eq_zero hloc
    have h0 : ∇ φ x₀ = 0 := by simp [gradient, hf0]
    exact absurd h0 hgrad
  have hu_const : ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))), u y = u 0 :=
    isConst_of_isMinOn_of_isUniformlyElliptic_viscositySupersol_ne_grad
      isOpen_univ isConnected_univ htr_ell htr0 hu_lsc (mem_univ 0) hu_min hu_sup
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hv_min : IsMinOn v Set.univ 0 := fun y _ ↦ by
    change ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ ‖y‖ ^ 2
    simp
  have hv_eq : v = (2 : ℝ) • fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
    ext y; simp [v]
  have hv_fun : v = fun y : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) * ((1 / 2 : ℝ) * ‖y‖ ^ 2) + 0 := by
    ext y; simp [v]
  have hhalf_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) =
      fun y ↦ (1 / 2 : ℝ) * ‖e₀‖ ^ 2 + ⟪e₀, y - e₀⟫ +
        (1 / 2 : ℝ) * ((y - e₀).ofLp ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (y - e₀).ofLp)) :=
    funext (half_norm_sq_eq_quad e₀)
  obtain ⟨hhalf_cd, hhalf_grad, hhalf_hess⟩ :=
    quadraticForm_smooth_and_derivs ((1 / 2 : ℝ) * ‖e₀‖ ^ 2) e₀ e₀ isSymm_one
  rw [← hhalf_eq] at hhalf_cd hhalf_grad hhalf_hess
  have hv_cd : ContDiffAt ℝ 2 v e₀ := by
    rw [hv_eq]
    exact (hhalf_cd.contDiffAt.const_smul (2 : ℝ)).of_le (by simp)
  have hv_touch : TouchesFromBelow Set.univ v v e₀ :=
    touchesFromBelow_iff.mpr ⟨rfl, 1, zero_lt_one, fun _ _ _ ↦ le_rfl⟩
  have hv_grad_ne : ∇ v e₀ ≠ 0 := by
    have hgrad : ∇ v e₀ = (2 : ℝ) • e₀ := by
      rw [hv_fun, gradient_const_mul_add_const (2 : ℝ) 0 (hhalf_cd.differentiable (by simp) e₀),
        hhalf_grad]
    rw [hgrad]
    exact smul_ne_zero two_ne_zero (by
      intro h0
      have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
      simp [e₀] at h1)
  have hv_tr : 0 < Matrix.trace (ellipticHessianMatrix v e₀) := by
    have hhess : ellipticHessianMatrix v e₀ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hv_eq, ellipticHessianMatrix_smul, hhalf_hess]
    rw [hhess, trace_smul, trace_one, smul_eq_mul]
    norm_num
  exact ⟨htr_ell, htr0, ⟨hu_lsc, hu_min, hu_sup, hu_const⟩,
    ⟨hv_min, e₀, mem_univ e₀, v, hv_cd, hv_touch, hv_grad_ne, hv_tr⟩⟩

/-- Sharpness witness showing `F 0 = 0` cannot be dropped in
`isConst_of_isMinOn_of_isUniformlyElliptic_viscositySupersol_ne_grad`:
for `F(M) = tr(M) - 2` on `EuclideanSpace ℝ (Fin 2)`, `F` is `(1, 1)`-uniformly elliptic with
`F 0 = -2 ≠ 0`, and `u(x) = ½ ‖x‖²` satisfies `F(D² φ(x₀)) ≤ 0` for all `C²` test functions
touching `u` from below on `Set.univ` and attains a global minimum at `0`, yet is nonconstant. -/
private theorem fin2_viscositySupersol_f_zero_sharpness_witness :
    let F : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun M ↦ M.trace - 2
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    IsUniformlyElliptic 1 1 F ∧ F 0 ≠ 0 ∧
      LowerSemicontinuousOn u Set.univ ∧ IsMinOn u Set.univ 0 ∧
      (∀ ⦃x₀⦄, x₀ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) →
        ∀ ⦃φ : EuclideanSpace ℝ (Fin 2) → ℝ⦄,
          ContDiffAt ℝ 2 φ x₀ → TouchesFromBelow Set.univ u φ x₀ →
            F (ellipticHessianMatrix φ x₀) ≤ 0) ∧
      ¬ ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))), u y = u 0 := by
  intro F u
  have hF_ell : IsUniformlyElliptic 1 1 F :=
    (isUniformlyElliptic_trace zero_lt_one le_rfl le_rfl).add_const (-2)
  have hF0 : F 0 ≠ 0 := by simp [F]
  have hu_lsc : LowerSemicontinuousOn u Set.univ :=
    (continuous_const.mul (continuous_norm.pow 2)).continuousOn.lowerSemicontinuousOn
  have hu_min : IsMinOn u Set.univ 0 := fun y _ ↦ by
    change (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2
    simp
  have hu_sup : ∀ ⦃x₀⦄, x₀ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) →
      ∀ ⦃φ : EuclideanSpace ℝ (Fin 2) → ℝ⦄,
        ContDiffAt ℝ 2 φ x₀ → TouchesFromBelow Set.univ u φ x₀ →
          F (ellipticHessianMatrix φ x₀) ≤ 0 := by
    intro x₀ _ φ hφ htouch
    obtain ⟨heq, δ, hδ, hge⟩ := touchesFromBelow_iff.mp htouch
    have hloc : IsLocalMax (fun y ↦ φ y - u y) x₀ := by
      filter_upwards [ball_mem_nhds x₀ hδ] with y hy
      have hy' : ‖y - x₀‖ < δ := by simpa [mem_ball, dist_eq_norm] using hy
      linarith [hge (mem_univ y) hy', heq]
    have hu_eq : u = fun y ↦ (1 / 2 : ℝ) * ‖x₀‖ ^ 2 + ⟪x₀, y - x₀⟫ +
        (1 / 2 : ℝ) * ((y - x₀).ofLp ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (y - x₀).ofLp)) :=
      funext (half_norm_sq_eq_quad x₀)
    obtain ⟨hu_cd_top, _, hu_hess⟩ :=
      quadraticForm_smooth_and_derivs ((1 / 2 : ℝ) * ‖x₀‖ ^ 2) x₀ x₀ isSymm_one
    rw [← hu_eq] at hu_cd_top hu_hess
    have hu_cd : ContDiffAt ℝ 2 u x₀ := hu_cd_top.contDiffAt.of_le (by simp)
    obtain ⟨_, hhess⟩ := grad_eq_and_spatialHessianMatrix_le_of_isLocalMax_sub
      (u := fun _ ↦ φ) (φ := fun _ ↦ u) (t₀ := 0) hφ hu_cd hloc
    rw [← ellipticHessianMatrix_eq_spatialHessianMatrix,
      ← ellipticHessianMatrix_eq_spatialHessianMatrix, hu_hess] at hhess
    have hpsd : (1 - ellipticHessianMatrix φ x₀).PosSemidef := Matrix.le_iff.mp hhess
    have htr_nonneg := hpsd.trace_nonneg
    rw [trace_sub, trace_one, Fintype.card_fin] at htr_nonneg
    norm_num at htr_nonneg
    change (ellipticHessianMatrix φ x₀).trace - 2 ≤ 0
    linarith
  have hu_nonconst : ¬ ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))), u y = u 0 := by
    intro hconst
    have h1 := hconst (EuclideanSpace.single 0 1) (mem_univ _)
    have hnorm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp
    simp only [u, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      hnorm, one_pow, mul_one] at h1
    norm_num at h1
  exact ⟨hF_ell, hF0, hu_lsc, hu_min, hu_sup, hu_nonconst⟩

end Witnesses

end PaperLib.FullyNonlinearElliptic
