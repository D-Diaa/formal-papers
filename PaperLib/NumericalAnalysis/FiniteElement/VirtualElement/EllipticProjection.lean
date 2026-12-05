module

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetGaussGreen
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.VirtualElement.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.VirtualElement.Stability

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace

/-!
# Scaled Affine Monomials, Polyhedral Gauss–Green, and Matrix VEM Elliptic Projectors

Concrete geometry-to-matrix bridge for lowest-order Virtual Element Methods (VEM) in dimension `d`:
scaled affine monomials of degree `≤ 1` on `EuclideanSpace ℝ (Fin d)`, gradients and harmonicity,
centroids and first-moment vanishing, gradient Gram matrices, polyhedral facet Gauss–Green
integration by parts, constrained matrix elliptic projectors `Π^∇_*` and `Π^∇` with explicit
inverse, two-part algebraic characterization, polynomial reproduction, idempotence, DOF-average
preservation, and reindexing equivariance, and local VEM stiffness matrices `A_K` with Galerkin
bridge to `PaperLib.VirtualElement.vemBilin` and `PaperLib.VirtualElement.dofStabForm`, polynomial
consistency, exact constant-vector kernel, and unit-square (`d = 2`, `I = Fin 4`) positive and
`w = 0` sharpness witnesses.

All results are proved under standard Lean axioms.

## Main definitions

* Monomials, centroids & gradient Gram matrix: `PaperLib.VirtualElement.scaledMonomial`,
  `PaperLib.VirtualElement.setCentroid`, `PaperLib.VirtualElement.monomialGradGram`.
* Matrix elliptic projectors & constrained Gram inverse: `PaperLib.VirtualElement.dofAverage`,
  `PaperLib.VirtualElement.vemTransitionMatrix`, `PaperLib.VirtualElement.withConstConstraint`,
  `PaperLib.VirtualElement.vemConstrainedGramInv`, `PaperLib.VirtualElement.vemEllipticProjStar`,
  `PaperLib.VirtualElement.vemEllipticProj`.
* Local VEM stiffness & unit-square witness data: `PaperLib.VirtualElement.vemLocalStiffness`,
  `PaperLib.VirtualElement.unitSquareDomain`, `PaperLib.VirtualElement.unitSquareVertex`,
  `PaperLib.VirtualElement.unitSquareCenter`, `PaperLib.VirtualElement.unitSquareBoundaryMatrix`,
  `PaperLib.VirtualElement.unitSquareEllipticProjStar`,
  `PaperLib.VirtualElement.unitSquareEllipticProj`, `PaperLib.VirtualElement.unitSquareHourglass`.

## Main results

* Monomials, centroids, Gram matrix & Gauss–Green:
  `PaperLib.VirtualElement.affine_eq_sum_scaledMonomial`,
  `PaperLib.VirtualElement.contDiff_scaledMonomial`,
  `PaperLib.VirtualElement.gradient_scaledMonomial_zero`,
  `PaperLib.VirtualElement.gradient_scaledMonomial_succ`,
  `PaperLib.VirtualElement.laplacian_scaledMonomial`,
  `PaperLib.VirtualElement.setIntegral_scaledMonomial_succ_setCentroid`,
  `PaperLib.VirtualElement.isSymm_monomialGradGram`,
  `PaperLib.VirtualElement.posSemidef_monomialGradGram`,
  `PaperLib.VirtualElement.dotProduct_monomialGradGram_mulVec`,
  `PaperLib.VirtualElement.setIntegral_openPolyhedron_inner_gradient_scaledMonomial`.
* Matrix elliptic projectors & equivariance:
  `PaperLib.VirtualElement.isUnit_withConstConstraint_mul_transition`,
  `PaperLib.VirtualElement.inv_withConstConstraint_mul_transition`,
  `PaperLib.VirtualElement.monomialGradGram_mul_vemEllipticProjStar`,
  `PaperLib.VirtualElement.eq_vemEllipticProjStar_iff`,
  `PaperLib.VirtualElement.vemEllipticProjStar_mul_transition`,
  `PaperLib.VirtualElement.vemEllipticProj_mul_transition`,
  `PaperLib.VirtualElement.vemEllipticProj_mul_self`,
  `PaperLib.VirtualElement.dofAverage_vemEllipticProj_mulVec`,
  `PaperLib.VirtualElement.vemEllipticProjStar_comp_equiv`,
  `PaperLib.VirtualElement.vemEllipticProj_comp_equiv`.
* Local stiffness, Galerkin bridge, exact kernel & unit-square witnesses:
  `PaperLib.VirtualElement.vemLocalStiffness_eq_galerkinStiffness_vemBilin`,
  `PaperLib.VirtualElement.isSymm_vemLocalStiffness`,
  `PaperLib.VirtualElement.posSemidef_vemLocalStiffness`,
  `PaperLib.VirtualElement.vemLocalStiffness_mul_transition`,
  `PaperLib.VirtualElement.transition_transpose_mul_vemLocalStiffness_mul_transition`,
  `PaperLib.VirtualElement.vemLocalStiffness_mulVec_eq_zero_iff`,
  `PaperLib.VirtualElement.unitSquareBoundaryMatrix_mul_transition`,
  `PaperLib.VirtualElement.unitSquareEllipticProj_ne_one`,
  `PaperLib.VirtualElement.unitSquareEllipticProj_mulVec_hourglass`,
  `PaperLib.VirtualElement.unitSquareLocalStiffness_one_mulVec_eq_zero_iff`,
  `PaperLib.VirtualElement.unitSquareLocalStiffness_zero_mulVec_hourglass`,
  `PaperLib.VirtualElement.not_exists_const_eq_unitSquareHourglass`.

## Implementation notes

* Scaled monomials, centroids, gradient Gram matrices, and constrained elliptic projectors are
  formulated on `EuclideanSpace ℝ (Fin d)` with universe-polymorphic finite DOF index types `I`,
  connecting directly to `TauCeti.openPolyhedron` and `Matrix.galerkinStiffness`.
* Definitional `*_def` lemmas remain untagged while entrywise evaluation lemmas carry
  `@[simp, grind =]`; the unit-square (`d = 2`, `I = Fin 4`) witnesses inhabit all standing
  hypotheses unconditionally and certify hourglass rank-deficiency at `w = 0`.

## References

* L. Beirão da Veiga, F. Brezzi, A. Cangiani, G. Manzini, L. D. Marini, and A. Russo,
  *Basic principles of virtual element methods*, Math. Models Methods Appl. Sci. 23 (2013),
  no. 1, 199–214. `doi:10.1142/s0218202512500492`.
* B. Ahmad, A. Alsaedi, F. Brezzi, L. D. Marini, and A. Russo,
  *Equivalent projectors for virtual element methods*, Comput. Math. Appl. 66 (2013), no. 3,
  376–391. `doi:10.1016/j.camwa.2013.05.015`.
* L. Beirão da Veiga, F. Brezzi, L. D. Marini, and A. Russo,
  *The Hitchhiker's Guide to the Virtual Element Method*, Math. Models Methods Appl. Sci. 24
  (2014), no. 8, 1541–1573. `doi:10.1142/s021820251440003x`.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Texts in Applied Mathematics 15, Springer, 2007. `doi:10.1007/978-0-387-75934-0`.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed.,
  Johns Hopkins University Press, 2013. `doi:10.56021/9781421407944`.
-/

public section
noncomputable section

open Bornology InnerProductSpace Laplacian MeasureTheory Matrix Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PaperLib.VirtualElement

/-! ### 1. Scaled Affine Monomials, Centroids, Gram Matrices, and Polyhedral Gauss–Green -/

section ScaledMonomials
variable {d : ℕ}

section ScaledMonomialBasic
variable (c : EuclideanSpace ℝ (Fin d)) (h : ℝ)

/-- Scaled affine monomials of degree `≤ 1` on `EuclideanSpace ℝ (Fin d)`: `1` and `(x_j-c_j)/h`. -/
def scaledMonomial (α : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Fin.cases 1 (fun j ↦ (x j - c j) / h) α

/-- Definitional unfolding of `PaperLib.VirtualElement.scaledMonomial`. -/
theorem scaledMonomial_def (α : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin d)) :
    scaledMonomial c h α x = Fin.cases 1 (fun j ↦ (x j - c j) / h) α := by rfl

@[simp, grind =] theorem scaledMonomial_zero (x : EuclideanSpace ℝ (Fin d)) :
    scaledMonomial c h 0 x = 1 := by rfl

@[simp, grind =] theorem scaledMonomial_succ (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    scaledMonomial c h j.succ x = (x j - c j) / h := by rfl

/-- At the center `x = c`, the zeroth scaled monomial evaluates to `1`. -/
theorem scaledMonomial_self_zero : scaledMonomial c h 0 c = 1 := by rfl

/-- At the center `x = c`, every first-degree scaled monomial `j.succ` vanishes. -/
theorem scaledMonomial_self_succ (j : Fin d) : scaledMonomial c h j.succ c = 0 := by simp

/-- Real-analytic (`ContDiff ℝ ⊤`) regularity of `scaledMonomial c h α`. -/
theorem contDiff_scaledMonomial (α : Fin (d + 1)) : ContDiff ℝ ⊤ (scaledMonomial c h α) :=
  Fin.cases contDiff_const
    (fun j ↦ ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.sub contDiff_const).div_const h) α

/-- The gradient of `scaledMonomial c h 0` vanishes identically. -/
theorem gradient_scaledMonomial_zero (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (scaledMonomial c h 0) x = 0 := by
  have heq : scaledMonomial c h 0 = fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ) := by rfl
  rw [heq, gradient_fun_const]

/-- The gradient of `scaledMonomial c h j.succ` equals `h⁻¹ • EuclideanSpace.single j 1`. -/
theorem gradient_scaledMonomial_succ (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (scaledMonomial c h j.succ) x = h⁻¹ • EuclideanSpace.single j 1 := by
  have h1 : HasFDerivAt (scaledMonomial c h j.succ) (h⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) j) x := by
    have hsub := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := x) |>.sub_const (c j)
    have hfun : scaledMonomial c h j.succ = fun y ↦ h⁻¹ • (y j - c j) := by
      ext y; simp [scaledMonomial_succ, div_eq_inv_mul]
    rw [hfun]; exact hsub.const_smul h⁻¹
  have hdual : toDual ℝ (EuclideanSpace ℝ (Fin d)) (h⁻¹ • EuclideanSpace.single j 1) =
      h⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) j := by
    ext v; rw [smul_apply, toDual_apply_apply, real_inner_smul_left,
      EuclideanSpace.inner_single_left, map_one, one_mul, smul_eq_mul]; rfl
  exact (hasGradientAt_iff_hasFDerivAt.mpr (h1.congr_fderiv hdual.symm)).gradient

private lemma gradient_scaledMonomial_eq_at_zero (α : Fin (d + 1))
    (x : EuclideanSpace ℝ (Fin d)) : ∇ (scaledMonomial c h α) x = ∇ (scaledMonomial c h α) 0 :=
  Fin.cases (by rw [gradient_scaledMonomial_zero, gradient_scaledMonomial_zero])
    (fun j ↦ by rw [gradient_scaledMonomial_succ, gradient_scaledMonomial_succ]) α

/-- Every scaled affine monomial is harmonic: `Δ (scaledMonomial c h α) x = 0`. -/
theorem laplacian_scaledMonomial (α : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (scaledMonomial c h α) x = 0 := by
  rw [TauCeti.laplacian_eq_trace_iteratedGradientChain_one]
  have hchain : TauCeti.iteratedGradientChain (scaledMonomial c h α) 1 x = 0 := by
    rw [TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero,
      funext (gradient_scaledMonomial_eq_at_zero c h α), fderiv_const_apply]
  rw [hchain]; simp
end ScaledMonomialBasic

/-- Expansion of any affine function `x ↦ q₀ + ⟪g, x - c⟫` in `scaledMonomial` when `h ≠ 0`. -/
theorem affine_eq_sum_scaledMonomial {h : ℝ} (hh : h ≠ 0)
    (c : EuclideanSpace ℝ (Fin d)) (q₀ : ℝ) (g x : EuclideanSpace ℝ (Fin d)) :
    q₀ + ⟪g, x - c⟫ =
      ∑ α : Fin (d + 1), (Fin.cases q₀ (fun j ↦ h * g j) α) * scaledMonomial c h α x := by
  rw [Fin.sum_univ_succ, Fin.cases_zero, scaledMonomial_zero, mul_one]; congr 1
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.cases_succ, scaledMonomial_succ, RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
  field_simp [hh]

/-- The `μ`-centroid `(μ.real E)⁻¹ • ∫ x in E, x ∂μ` of `E ⊆ EuclideanSpace ℝ (Fin d)`. -/
def setCentroid (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (E : Set (EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) := (μ.real E)⁻¹ • ∫ x in E, x ∂μ

/-- Definitional unfolding of `PaperLib.VirtualElement.setCentroid`. -/
theorem setCentroid_def (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (E : Set (EuclideanSpace ℝ (Fin d))) : setCentroid μ E = (μ.real E)⁻¹ • ∫ x in E, x ∂μ := by rfl

/-- Coordinate evaluation of `setCentroid` when `id` is `μ`-integrable on `E`. -/
theorem setCentroid_apply {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hint : IntegrableOn id E μ) (j : Fin d) :
    setCentroid μ E j = (μ.real E)⁻¹ * ∫ x in E, x j ∂μ := by
  rw [setCentroid_def, PiLp.smul_apply, smul_eq_mul]
  exact congrArg (_ * ·) ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hint).symm

/-- Integral of `scaledMonomial c h 0` over `E` equals `μ.real E`. -/
theorem setIntegral_scaledMonomial_zero (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (E : Set (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    ∫ x in E, scaledMonomial c h 0 x ∂μ = μ.real E := by simp

/-- **First-moment vanishing at the centroid** when `μ E ≠ 0`, `μ E ≠ ⊤`, and `IntegrableOn id`. -/
theorem setIntegral_scaledMonomial_succ_setCentroid
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hμ0 : μ E ≠ 0) (hμtop : μ E ≠ ⊤) (hint : IntegrableOn id E μ) (h : ℝ) (j : Fin d) :
    ∫ x in E, scaledMonomial (setCentroid μ E) h j.succ x ∂μ = 0 := by
  have hreal_ne : μ.real E ≠ 0 := (ENNReal.toReal_pos hμ0 hμtop).ne'
  have hint_j : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) E μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hint
  have hint_c : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ setCentroid μ E j) E μ :=
    integrableOn_const hμtop
  simp only [scaledMonomial_succ, div_eq_mul_inv]
  rw [integral_mul_const, integral_sub hint_j hint_c, setIntegral_const, smul_eq_mul,
    setCentroid_apply hint j, ← mul_assoc, mul_inv_cancel₀ hreal_ne, one_mul, sub_self, zero_mul]

section MonomialGram
variable (μ : Measure (EuclideanSpace ℝ (Fin d))) (E : Set (EuclideanSpace ℝ (Fin d)))
  (c : EuclideanSpace ℝ (Fin d)) (h : ℝ)

/-- The `(d + 1) × (d + 1)` **monomial gradient Gram matrix** on `E` with respect to `μ`. -/
def monomialGradGram : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun α β ↦ ∫ x in E, ⟪∇ (scaledMonomial c h α) x, ∇ (scaledMonomial c h β) x⟫ ∂μ

/-- Definitional unfolding of `PaperLib.VirtualElement.monomialGradGram`. -/
theorem monomialGradGram_def : monomialGradGram μ E c h = Matrix.of fun α β ↦
    ∫ x in E, ⟪∇ (scaledMonomial c h α) x, ∇ (scaledMonomial c h β) x⟫ ∂μ := by rfl

@[simp, grind =] theorem monomialGradGram_apply (α β : Fin (d + 1)) :
    monomialGradGram μ E c h α β =
      ∫ x in E, ⟪∇ (scaledMonomial c h α) x, ∇ (scaledMonomial c h β) x⟫ ∂μ := by rfl

/-- Row `0` of `monomialGradGram` vanishes identically. -/
theorem monomialGradGram_zero_left (β : Fin (d + 1)) : monomialGradGram μ E c h 0 β = 0 := by
  rw [monomialGradGram_apply]; simp [gradient_scaledMonomial_zero]

/-- Column `0` of `monomialGradGram` vanishes identically. -/
theorem monomialGradGram_zero_right (α : Fin (d + 1)) : monomialGradGram μ E c h α 0 = 0 := by
  rw [monomialGradGram_apply]; simp [gradient_scaledMonomial_zero]

/-- Explicit `(j.succ, l.succ)` block of `monomialGradGram`: diagonal with `μ.real E / h ^ 2`. -/
theorem monomialGradGram_succ_succ (j l : Fin d) :
    monomialGradGram μ E c h j.succ l.succ = if j = l then μ.real E / h ^ 2 else 0 := by
  rw [monomialGradGram_apply]
  simp only [gradient_scaledMonomial_succ, real_inner_smul_left, real_inner_smul_right,
    EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply]
  split_ifs with hjl
  · subst hjl; simp only [setIntegral_const, smul_eq_mul]; ring
  · simp

/-- Symmetry of `PaperLib.VirtualElement.monomialGradGram`. -/
theorem isSymm_monomialGradGram : (monomialGradGram μ E c h).IsSymm :=
  IsSymm.ext fun _ _ ↦ by
    simp only [monomialGradGram_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ real_inner_comm _ _)

private lemma mulVec_monomialGradGram_zero (v : Fin (d + 1) → ℝ) :
    (monomialGradGram μ E c h *ᵥ v) 0 = 0 := by
  simp only [mulVec, dotProduct, monomialGradGram_zero_left, zero_mul, Finset.sum_const_zero]

private lemma mulVec_monomialGradGram_succ (v : Fin (d + 1) → ℝ) (j : Fin d) :
    (monomialGradGram μ E c h *ᵥ v) j.succ = (μ.real E / h ^ 2) * v j.succ := by
  rw [mulVec, dotProduct, Fin.sum_univ_succ, monomialGradGram_zero_right, zero_mul, zero_add]
  simp only [monomialGradGram_succ_succ, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

/-- Quadratic form identity: `v ⬝ᵥ (G *ᵥ v) = (μ.real E / h ^ 2) * ∑ j : Fin d, (v j.succ) ^ 2`. -/
theorem dotProduct_monomialGradGram_mulVec (v : Fin (d + 1) → ℝ) :
    v ⬝ᵥ (monomialGradGram μ E c h *ᵥ v) =
      (μ.real E / h ^ 2) * ∑ j : Fin d, (v j.succ) ^ 2 := by
  rw [dotProduct, Fin.sum_univ_succ, mulVec_monomialGradGram_zero, mul_zero, zero_add]
  simp only [mulVec_monomialGradGram_succ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Positive semidefiniteness of `PaperLib.VirtualElement.monomialGradGram`. -/
theorem posSemidef_monomialGradGram : (monomialGradGram μ E c h).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_monomialGradGram μ E c h)) fun v ↦ ?_
  rw [star_trivial, dotProduct_monomialGradGram_mulVec]
  exact mul_nonneg (div_nonneg MeasureTheory.measureReal_nonneg (sq_nonneg h))
    (Finset.sum_nonneg fun j _ ↦ sq_nonneg (v j.succ))
end MonomialGram

/-- **Polyhedral facet Gauss–Green formula for scaled affine monomials** on any bounded open convex
polyhedron `TauCeti.openPolyhedron ν cPoly` with pairwise distinct unit outer normals `ν`. -/
theorem setIntegral_openPolyhedron_inner_gradient_scaledMonomial {ι : Type*} [Fintype ι]
    {ν : ι → EuclideanSpace ℝ (Fin d)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (cPoly : ι → ℝ)
    (hbdd : IsBounded (TauCeti.openPolyhedron ν cPoly))
    (c : EuclideanSpace ℝ (Fin d)) (h : ℝ) (α : Fin (d + 1))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ∫ x in TauCeti.openPolyhedron ν cPoly, ⟪∇ (scaledMonomial c h α) x, ∇ φ x⟫ =
      ∑ f : ι, ⟪∇ (scaledMonomial c h α) 0, ν f⟫ *
        ∫ x in TauCeti.polyhedronFacet ν cPoly f, φ x ∂μHE[d - 1] := by
  have hgreen := TauCeti.setIntegral_openPolyhedron_green_first hν hdist cPoly hbdd
    ((contDiff_scaledMonomial c h α).of_le le_top) hφ
  simp only [laplacian_scaledMonomial, mul_zero, zero_add, finrank_euclideanSpace_fin] at hgreen
  rw [hgreen]; refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hcongr := setIntegral_congr_fun (μ := μHE[d - 1])
    (TauCeti.measurableSet_polyhedronFacet ν cPoly f) fun x _ ↦
      show φ x * ⟪∇ (scaledMonomial c h α) x, ν f⟫ =
        ⟪∇ (scaledMonomial c h α) 0, ν f⟫ * φ x by
        rw [gradient_scaledMonomial_eq_at_zero c h α x, mul_comm]
  rw [hcongr, integral_const_mul]
end ScaledMonomials

/-! ### 2. Matrix VEM Elliptic Projectors, Consistency, Reproduction, and Equivariance -/

section DofAverage
variable {I : Type*} [Fintype I]

/-- Arithmetic **DOF average** `(|I|)⁻¹ * ∑ i : I, v i` of `v : I → ℝ`. -/
def dofAverage (v : I → ℝ) : ℝ := (Fintype.card I : ℝ)⁻¹ * ∑ i : I, v i

/-- Definitional unfolding of `PaperLib.VirtualElement.dofAverage`. -/
theorem dofAverage_def (v : I → ℝ) : dofAverage v = (Fintype.card I : ℝ)⁻¹ * ∑ i : I, v i := by rfl

@[simp, grind =] theorem dofAverage_zero : dofAverage (0 : I → ℝ) = 0 := by simp [dofAverage]

/-- On a nonempty finite DOF index set `I`, the DOF average of `(fun _ ↦ r)` equals `r`. -/
@[simp] theorem dofAverage_const [Nonempty I] (r : ℝ) :
    dofAverage (I := I) (fun _ ↦ r) = r := by
  have hcard : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [dofAverage_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hcard, one_mul]

/-- Additivity of `PaperLib.VirtualElement.dofAverage`. -/
theorem dofAverage_add (u v : I → ℝ) : dofAverage (u + v) = dofAverage u + dofAverage v := by
  simp only [dofAverage_def, Pi.add_apply, Finset.sum_add_distrib, mul_add]

/-- Subtraction linearity of `PaperLib.VirtualElement.dofAverage`. -/
theorem dofAverage_sub (u v : I → ℝ) : dofAverage (u - v) = dofAverage u - dofAverage v := by
  simp only [dofAverage_def, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]

/-- Scalar homogeneity of `PaperLib.VirtualElement.dofAverage`. -/
theorem dofAverage_smul (a : ℝ) (v : I → ℝ) : dofAverage (a • v) = a * dofAverage v := by
  simp only [dofAverage_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

/-- Finite-sum linearity of `PaperLib.VirtualElement.dofAverage`. -/
theorem dofAverage_sum {α : Type*} (s : Finset α) (f : α → I → ℝ) :
    dofAverage (fun i ↦ ∑ a ∈ s, f a i) = ∑ a ∈ s, dofAverage (f a) := by
  simp only [dofAverage_def, Finset.mul_sum]; rw [Finset.sum_comm]
end DofAverage

section EllipticProjectorDefs
variable {d : ℕ} {I : Type*}

/-- The `|I| × (d + 1)` **VEM monomial transition matrix** `D_{i, α} = m_α(p_i)`. -/
def vemTransitionMatrix (c : EuclideanSpace ℝ (Fin d)) (h : ℝ)
    (p : I → EuclideanSpace ℝ (Fin d)) : Matrix I (Fin (d + 1)) ℝ :=
  Matrix.of fun i α ↦ scaledMonomial c h α (p i)

/-- Definitional unfolding of `PaperLib.VirtualElement.vemTransitionMatrix`. -/
theorem vemTransitionMatrix_def (c : EuclideanSpace ℝ (Fin d)) (h : ℝ)
    (p : I → EuclideanSpace ℝ (Fin d)) :
    vemTransitionMatrix c h p = Matrix.of fun i α ↦ scaledMonomial c h α (p i) := by rfl

@[simp, grind =] theorem vemTransitionMatrix_apply (c : EuclideanSpace ℝ (Fin d)) (h : ℝ)
    (p : I → EuclideanSpace ℝ (Fin d)) (i : I) (α : Fin (d + 1)) :
    vemTransitionMatrix c h p i α = scaledMonomial c h α (p i) := by rfl

/-- Column `0` of `vemTransitionMatrix` is identically `1`. -/
theorem vemTransitionMatrix_col_zero (c : EuclideanSpace ℝ (Fin d)) (h : ℝ)
    (p : I → EuclideanSpace ℝ (Fin d)) (i : I) : vemTransitionMatrix c h p i 0 = 1 := by rfl

private lemma transition_mulVec_single_zero
    (c : EuclideanSpace ℝ (Fin d)) (h : ℝ) (p : I → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    vemTransitionMatrix c h p *ᵥ Pi.single 0 r = fun _ ↦ r := by
  ext i; rw [mulVec, dotProduct, Fintype.sum_eq_single (0 : Fin (d + 1))]
  · simp
  · intro α hα; simp [Pi.single_eq_of_ne hα]

/-- The **polynomial-basis VEM elliptic projector** `Π^∇_* = G̃⁻¹ * B̃`. -/
def vemEllipticProjStar (Gtilde : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (Btilde : Matrix (Fin (d + 1)) I ℝ) : Matrix (Fin (d + 1)) I ℝ := Gtilde⁻¹ * Btilde

/-- Definitional unfolding of `PaperLib.VirtualElement.vemEllipticProjStar`. -/
theorem vemEllipticProjStar_def (Gtilde : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (Btilde : Matrix (Fin (d + 1)) I ℝ) :
    vemEllipticProjStar Gtilde Btilde = Gtilde⁻¹ * Btilde := by rfl

/-- The **DOF-basis VEM elliptic projector** `Π^∇ = D * Π^∇_* : Matrix I I ℝ`. -/
def vemEllipticProj (D : Matrix I (Fin (d + 1)) ℝ) (Ps : Matrix (Fin (d + 1)) I ℝ) :
    Matrix I I ℝ := D * Ps

/-- Definitional unfolding of `PaperLib.VirtualElement.vemEllipticProj`. -/
theorem vemEllipticProj_def (D : Matrix I (Fin (d + 1)) ℝ) (Ps : Matrix (Fin (d + 1)) I ℝ) :
    vemEllipticProj D Ps = D * Ps := by rfl

/-- Column-submatrix naturality of `vemEllipticProjStar` along any map `f : I' → I`. -/
theorem vemEllipticProjStar_submatrix_right {I' : Type*}
    (Gtilde : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (Btilde : Matrix (Fin (d + 1)) I ℝ)
    (f : I' → I) : vemEllipticProjStar Gtilde (Btilde.submatrix id f) =
      (vemEllipticProjStar Gtilde Btilde).submatrix id f := by
  ext α i'; simp [vemEllipticProjStar_def, Matrix.mul_apply]

/-- Row-and-column submatrix naturality of `vemEllipticProj` along any map `f : I' → I`. -/
theorem vemEllipticProj_submatrix {I' : Type*}
    (D : Matrix I (Fin (d + 1)) ℝ) (Ps : Matrix (Fin (d + 1)) I ℝ) (f : I' → I) :
    vemEllipticProj (D.submatrix f id) (Ps.submatrix id f) =
      (vemEllipticProj D Ps).submatrix f f := by
  ext i' j'; simp [vemEllipticProj_def, Matrix.mul_apply]
end EllipticProjectorDefs

section EllipticProjectorFintype
variable {d : ℕ} {I : Type*} [Fintype I]

/-- Constant-constrained right-hand side `B̃` replacing row `0` of `B` with `i ↦ (|I|)⁻¹`. -/
def withConstConstraint (B : Matrix (Fin (d + 1)) I ℝ) : Matrix (Fin (d + 1)) I ℝ :=
  Matrix.of fun α i ↦ Fin.cases ((Fintype.card I : ℝ)⁻¹) (fun j ↦ B j.succ i) α

/-- Definitional unfolding of `PaperLib.VirtualElement.withConstConstraint`. -/
theorem withConstConstraint_def (B : Matrix (Fin (d + 1)) I ℝ) : withConstConstraint B =
    Matrix.of fun α i ↦ Fin.cases ((Fintype.card I : ℝ)⁻¹) (fun j ↦ B j.succ i) α := by rfl

@[simp, grind =] theorem withConstConstraint_zero (B : Matrix (Fin (d + 1)) I ℝ) (i : I) :
    withConstConstraint B 0 i = (Fintype.card I : ℝ)⁻¹ := by rfl

@[simp, grind =] theorem withConstConstraint_succ (B : Matrix (Fin (d + 1)) I ℝ) (j : Fin d)
    (i : I) : withConstConstraint B j.succ i = B j.succ i := by rfl

private lemma withConstConstraint_mul_transition_zero_apply
    (B : Matrix (Fin (d + 1)) I ℝ) (c : EuclideanSpace ℝ (Fin d)) (h : ℝ)
    (p : I → EuclideanSpace ℝ (Fin d)) (β : Fin (d + 1)) :
    (withConstConstraint B * vemTransitionMatrix c h p) 0 β =
      dofAverage (fun i ↦ vemTransitionMatrix c h p i β) := by
  simp [Matrix.mul_apply, dofAverage_def, Finset.mul_sum]

/-- Entry `(0, 0)` of `withConstConstraint B * D` equals `1` when `[Nonempty I]`. -/
theorem withConstConstraint_mul_transition_zero_zero [Nonempty I]
    (B : Matrix (Fin (d + 1)) I ℝ) (c : EuclideanSpace ℝ (Fin d)) (h : ℝ)
    (p : I → EuclideanSpace ℝ (Fin d)) :
    (withConstConstraint B * vemTransitionMatrix c h p) 0 0 = 1 := by
  rw [withConstConstraint_mul_transition_zero_apply]; exact dofAverage_const 1

/-- Entry `(0, j.succ)` of `withConstConstraint B * D` equals `dofAverage (D_{•, j.succ})`. -/
theorem withConstConstraint_mul_transition_zero_succ
    (B : Matrix (Fin (d + 1)) I ℝ) (c : EuclideanSpace ℝ (Fin d)) (h : ℝ)
    (p : I → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (withConstConstraint B * vemTransitionMatrix c h p) 0 j.succ =
      dofAverage (fun i ↦ vemTransitionMatrix c h p i j.succ) :=
  withConstConstraint_mul_transition_zero_apply B c h p j.succ

section ConstrainedGramSucc
variable {μ : Measure (EuclideanSpace ℝ (Fin d))} {E : Set (EuclideanSpace ℝ (Fin d))}
  {c : EuclideanSpace ℝ (Fin d)} {h : ℝ} {p : I → EuclideanSpace ℝ (Fin d)}
  {B : Matrix (Fin (d + 1)) I ℝ}

private lemma withConstConstraint_mul_transition_succ_eq
    (hBD : B * vemTransitionMatrix c h p = monomialGradGram μ E c h) (j : Fin d)
    (β : Fin (d + 1)) : (withConstConstraint B * vemTransitionMatrix c h p) j.succ β =
      monomialGradGram μ E c h j.succ β := by
  rw [← hBD]; simp only [Matrix.mul_apply, withConstConstraint_succ]

/-- Entry `(j.succ, 0)` of `withConstConstraint B * D` vanishes under `B * D = G`. -/
theorem withConstConstraint_mul_transition_succ_zero
    (hBD : B * vemTransitionMatrix c h p = monomialGradGram μ E c h) (j : Fin d) :
    (withConstConstraint B * vemTransitionMatrix c h p) j.succ 0 = 0 := by
  rw [withConstConstraint_mul_transition_succ_eq hBD, monomialGradGram_zero_right]

/-- Entry `(j.succ, l.succ)` of `withConstConstraint B * D` equals `δ_{jl} * μ.real E / h ^ 2`
under `B * D = G`. -/
theorem withConstConstraint_mul_transition_succ_succ
    (hBD : B * vemTransitionMatrix c h p = monomialGradGram μ E c h) (j l : Fin d) :
    (withConstConstraint B * vemTransitionMatrix c h p) j.succ l.succ =
      if j = l then μ.real E / h ^ 2 else 0 := by
  rw [withConstConstraint_mul_transition_succ_eq hBD, monomialGradGram_succ_succ]
end ConstrainedGramSucc

section ConstrainedGramInv
variable (μ : Measure (EuclideanSpace ℝ (Fin d))) (E : Set (EuclideanSpace ℝ (Fin d)))
  (c : EuclideanSpace ℝ (Fin d)) (h : ℝ) (p : I → EuclideanSpace ℝ (Fin d))

/-- Explicit upper-triangular block inverse of `G̃ = withConstConstraint B * D`. -/
def vemConstrainedGramInv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun α β ↦ Fin.cases
    (Fin.cases 1 (fun k ↦ -(h ^ 2 / μ.real E) *
      dofAverage (fun i ↦ vemTransitionMatrix c h p i k.succ)) β)
    (fun j ↦ Fin.cases 0 (fun k ↦ if j = k then h ^ 2 / μ.real E else 0) β) α

/-- Definitional unfolding of `PaperLib.VirtualElement.vemConstrainedGramInv`. -/
theorem vemConstrainedGramInv_def : vemConstrainedGramInv μ E c h p = Matrix.of fun α β ↦
    Fin.cases (Fin.cases 1 (fun k ↦ -(h ^ 2 / μ.real E) *
      dofAverage (fun i ↦ vemTransitionMatrix c h p i k.succ)) β)
    (fun j ↦ Fin.cases 0 (fun k ↦ if j = k then h ^ 2 / μ.real E else 0) β) α := by rfl

@[simp, grind =] theorem vemConstrainedGramInv_zero_zero :
    vemConstrainedGramInv μ E c h p 0 0 = 1 := by rfl

@[simp, grind =] theorem vemConstrainedGramInv_zero_succ (k : Fin d) :
    vemConstrainedGramInv μ E c h p 0 k.succ =
      -(h ^ 2 / μ.real E) * dofAverage (fun i ↦ vemTransitionMatrix c h p i k.succ) := by rfl

@[simp, grind =] theorem vemConstrainedGramInv_succ_zero (j : Fin d) :
    vemConstrainedGramInv μ E c h p j.succ 0 = 0 := by rfl

@[simp, grind =] theorem vemConstrainedGramInv_succ_succ (j k : Fin d) :
    vemConstrainedGramInv μ E c h p j.succ k.succ =
      if j = k then h ^ 2 / μ.real E else 0 := by rfl
end ConstrainedGramInv

private lemma withConstConstraint_submatrix_equiv {I' : Type*} [Fintype I']
    (B : Matrix (Fin (d + 1)) I ℝ) (σ : I' ≃ I) :
    withConstConstraint (B.submatrix id σ) = (withConstConstraint B).submatrix id σ := by
  ext α i'; refine Fin.cases ?_ (fun _ ↦ rfl) α; simp [Fintype.card_congr σ]

private lemma withConstConstraint_mul_transition_comp_equiv {I' : Type*} [Fintype I']
    (B : Matrix (Fin (d + 1)) I ℝ) (c : EuclideanSpace ℝ (Fin d)) (h : ℝ)
    (p : I → EuclideanSpace ℝ (Fin d)) (σ : I' ≃ I) :
    withConstConstraint (B.submatrix id σ) * vemTransitionMatrix c h (p ∘ σ) =
      withConstConstraint B * vemTransitionMatrix c h p := by
  rw [withConstConstraint_submatrix_equiv]; ext α β
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, vemTransitionMatrix_apply,
    Function.comp_apply]
  exact σ.sum_comp fun i ↦ withConstConstraint B α i * scaledMonomial c h β (p i)

/-- **DOF-reindexing equivariance of `Π^∇_*`** under any bijection `σ : I' ≃ I`. -/
theorem vemEllipticProjStar_comp_equiv {I' : Type*} [Fintype I']
    (B : Matrix (Fin (d + 1)) I ℝ) (c : EuclideanSpace ℝ (Fin d)) (h : ℝ)
    (p : I → EuclideanSpace ℝ (Fin d)) (σ : I' ≃ I) :
    vemEllipticProjStar
        (withConstConstraint (B.submatrix id σ) * vemTransitionMatrix c h (p ∘ σ))
        (withConstConstraint (B.submatrix id σ)) =
      (vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
        (withConstConstraint B)).submatrix id σ := by
  rw [withConstConstraint_mul_transition_comp_equiv B c h p σ,
    withConstConstraint_submatrix_equiv B σ, vemEllipticProjStar_submatrix_right]

/-- **DOF-reindexing equivariance of `Π^∇`** under any bijection `σ : I' ≃ I`. -/
theorem vemEllipticProj_comp_equiv {I' : Type*} [Fintype I']
    (B : Matrix (Fin (d + 1)) I ℝ) (c : EuclideanSpace ℝ (Fin d)) (h : ℝ)
    (p : I → EuclideanSpace ℝ (Fin d)) (σ : I' ≃ I) :
    vemEllipticProj (vemTransitionMatrix c h (p ∘ σ))
        (vemEllipticProjStar
          (withConstConstraint (B.submatrix id σ) * vemTransitionMatrix c h (p ∘ σ))
          (withConstConstraint (B.submatrix id σ))) =
      (vemEllipticProj (vemTransitionMatrix c h p)
        (vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
          (withConstConstraint B))).submatrix σ σ := by
  have hD : vemTransitionMatrix c h (p ∘ σ) = (vemTransitionMatrix c h p).submatrix σ id := by rfl
  rw [vemEllipticProjStar_comp_equiv B c h p σ, hD, vemEllipticProj_submatrix]
end EllipticProjectorFintype

section EllipticProjectorConsistent
variable {d : ℕ} {I : Type*} [Fintype I] [Nonempty I]
  {μ : Measure (EuclideanSpace ℝ (Fin d))} {E : Set (EuclideanSpace ℝ (Fin d))}
  {c : EuclideanSpace ℝ (Fin d)} {h : ℝ} {p : I → EuclideanSpace ℝ (Fin d)}
  {B : Matrix (Fin (d + 1)) I ℝ}

private lemma mul_vemConstrainedGramInv
    (hBD : B * vemTransitionMatrix c h p = monomialGradGram μ E c h)
    (hE : 0 < μ.real E) (hh : h ≠ 0) :
    (withConstConstraint B * vemTransitionMatrix c h p) * vemConstrainedGramInv μ E c h p = 1 := by
  have hμne : μ.real E ≠ 0 := hE.ne'; have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  ext α β; rw [Matrix.mul_apply, Fin.sum_univ_succ]; refine Fin.cases ?_ (fun j ↦ ?_) α
  · refine Fin.cases (by simp [withConstConstraint_mul_transition_zero_zero]) (fun k ↦ ?_) β
    rw [Matrix.one_apply_ne (Fin.succ_ne_zero k).symm]
    simp only [withConstConstraint_mul_transition_zero_zero,
      withConstConstraint_mul_transition_zero_succ, vemConstrainedGramInv_zero_succ,
      vemConstrainedGramInv_succ_succ, one_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]; ring
  · refine Fin.cases (by simp [withConstConstraint_mul_transition_succ_zero hBD]) (fun k ↦ ?_) β
    rw [withConstConstraint_mul_transition_succ_zero hBD, zero_mul, zero_add]
    simp only [withConstConstraint_mul_transition_succ_succ hBD,
      vemConstrainedGramInv_succ_succ, Matrix.one_apply, Fin.succ_inj]
    split_ifs with hjk
    · subst hjk; rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]; field_simp [hμne, hh2]
      · intro l _ hlj; simp [Ne.symm hlj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hjl : j = l
      · subst hjl; simp [hjk]
      · simp [hjl]

private lemma vemConstrainedGramInv_mul
    (hBD : B * vemTransitionMatrix c h p = monomialGradGram μ E c h)
    (hE : 0 < μ.real E) (hh : h ≠ 0) :
    vemConstrainedGramInv μ E c h p * (withConstConstraint B * vemTransitionMatrix c h p) = 1 :=
  mul_eq_one_comm.mpr (mul_vemConstrainedGramInv hBD hE hh)

/-- **Invertibility of `G̃ = withConstConstraint B * D`** under `B * D = G`, `0 < μ.real E`,
`h ≠ 0`. -/
theorem isUnit_withConstConstraint_mul_transition
    (hBD : B * vemTransitionMatrix c h p = monomialGradGram μ E c h) (hE : 0 < μ.real E)
    (hh : h ≠ 0) : IsUnit (withConstConstraint B * vemTransitionMatrix c h p) :=
  ⟨⟨withConstConstraint B * vemTransitionMatrix c h p, vemConstrainedGramInv μ E c h p,
    mul_vemConstrainedGramInv hBD hE hh, vemConstrainedGramInv_mul hBD hE hh⟩, rfl⟩

/-- **Explicit inverse formula** `(withConstConstraint B * D)⁻¹ = vemConstrainedGramInv μ E c h p`.
-/
theorem inv_withConstConstraint_mul_transition
    (hBD : B * vemTransitionMatrix c h p = monomialGradGram μ E c h) (hE : 0 < μ.real E)
    (hh : h ≠ 0) :
    (withConstConstraint B * vemTransitionMatrix c h p)⁻¹ = vemConstrainedGramInv μ E c h p :=
  Matrix.inv_eq_right_inv (mul_vemConstrainedGramInv hBD hE hh)

/-- **Constrained elliptic system identity**: `(withConstConstraint B * D) * Π^∇_* = B̃`. -/
theorem withConstConstraint_mul_transition_mul_vemEllipticProjStar
    (hBD : B * vemTransitionMatrix c h p = monomialGradGram μ E c h) (hE : 0 < μ.real E)
    (hh : h ≠ 0) : (withConstConstraint B * vemTransitionMatrix c h p) *
      vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
        (withConstConstraint B) = withConstConstraint B := by
  rw [vemEllipticProjStar_def, inv_withConstConstraint_mul_transition hBD hE hh,
    ← Matrix.mul_assoc, mul_vemConstrainedGramInv hBD hE hh, Matrix.one_mul]

/-- **Gradient Gram consistency** `G * Π^∇_* = B` under `∀ i, B 0 i = 0`, `B * D = G`,
`0 < μ.real E`, and `h ≠ 0`. -/
theorem monomialGradGram_mul_vemEllipticProjStar (hB0 : ∀ i : I, B 0 i = 0)
    (hBD : B * vemTransitionMatrix c h p = monomialGradGram μ E c h) (hE : 0 < μ.real E)
    (hh : h ≠ 0) : monomialGradGram μ E c h *
      vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
        (withConstConstraint B) = B := by
  have hsys := withConstConstraint_mul_transition_mul_vemEllipticProjStar hBD hE hh
  ext α i; refine Fin.cases ?_ (fun j ↦ ?_) α
  · rw [hB0 i, Matrix.mul_apply]
    simp only [monomialGradGram_zero_left, zero_mul, Finset.sum_const_zero]
  · have hrow : ∀ β : Fin (d + 1), monomialGradGram μ E c h j.succ β =
        (withConstConstraint B * vemTransitionMatrix c h p) j.succ β :=
      fun β ↦ (withConstConstraint_mul_transition_succ_eq hBD j β).symm
    calc (monomialGradGram μ E c h *
            vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
              (withConstConstraint B)) j.succ i
        = ((withConstConstraint B * vemTransitionMatrix c h p) *
            vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
              (withConstConstraint B)) j.succ i := by simp only [Matrix.mul_apply, hrow]
      _ = B j.succ i := congrArg (fun M ↦ M j.succ i) hsys

/-- **Zero-order DOF-average constraint row identity** for `Π^∇_*`. -/
theorem sum_dofAverage_transition_mul_vemEllipticProjStar
    (hBD : B * vemTransitionMatrix c h p = monomialGradGram μ E c h) (hE : 0 < μ.real E)
    (hh : h ≠ 0) (i : I) : ∑ α : Fin (d + 1), dofAverage (fun k ↦ vemTransitionMatrix c h p k α) *
      vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
        (withConstConstraint B) α i = (Fintype.card I : ℝ)⁻¹ := by
  have h0 := congrArg (fun M ↦ M 0 i)
    (withConstConstraint_mul_transition_mul_vemEllipticProjStar hBD hE hh)
  rw [Matrix.mul_apply, withConstConstraint_zero] at h0
  simpa only [withConstConstraint_mul_transition_zero_apply] using h0

/-- **Unique characterization of `Π^∇_*` by the two-part elliptic projection system**. -/
theorem eq_vemEllipticProjStar_iff (hB0 : ∀ i : I, B 0 i = 0)
    (hBD : B * vemTransitionMatrix c h p = monomialGradGram μ E c h) (hE : 0 < μ.real E)
    (hh : h ≠ 0) (X : Matrix (Fin (d + 1)) I ℝ) :
    X = vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
          (withConstConstraint B) ↔
      monomialGradGram μ E c h * X = B ∧ ∀ i : I, ∑ α : Fin (d + 1),
        dofAverage (fun k ↦ vemTransitionMatrix c h p k α) * X α i = (Fintype.card I : ℝ)⁻¹ := by
  refine ⟨?_, fun ⟨hGX, havg⟩ ↦ ?_⟩
  · rintro rfl; exact ⟨monomialGradGram_mul_vemEllipticProjStar hB0 hBD hE hh,
      sum_dofAverage_transition_mul_vemEllipticProjStar hBD hE hh⟩
  · have hGtildeX :
        (withConstConstraint B * vemTransitionMatrix c h p) * X = withConstConstraint B := by
      ext α i; refine Fin.cases ?_ (fun j ↦ ?_) α
      · rw [Matrix.mul_apply, withConstConstraint_zero]
        simpa only [withConstConstraint_mul_transition_zero_apply] using havg i
      · rw [Matrix.mul_apply, withConstConstraint_succ]
        simp_rw [withConstConstraint_mul_transition_succ_eq hBD j]
        exact congrArg (fun M ↦ M j.succ i) hGX
    calc X = (vemConstrainedGramInv μ E c h p *
            (withConstConstraint B * vemTransitionMatrix c h p)) * X := by
            rw [vemConstrainedGramInv_mul hBD hE hh, Matrix.one_mul]
      _ = vemConstrainedGramInv μ E c h p * withConstConstraint B := by
            rw [Matrix.mul_assoc, hGtildeX]
      _ = vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
            (withConstConstraint B) := by
            rw [vemEllipticProjStar_def, inv_withConstConstraint_mul_transition hBD hE hh]

/-- **Polynomial reproduction in monomial coordinates**: `Π^∇_* * D = 1`. -/
theorem vemEllipticProjStar_mul_transition
    (hBD : B * vemTransitionMatrix c h p = monomialGradGram μ E c h) (hE : 0 < μ.real E)
    (hh : h ≠ 0) : vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
        (withConstConstraint B) * vemTransitionMatrix c h p = 1 := by
  rw [vemEllipticProjStar_def, Matrix.mul_assoc,
    inv_withConstConstraint_mul_transition hBD hE hh, vemConstrainedGramInv_mul hBD hE hh]

/-- **Polynomial reproduction in DOF coordinates**: `Π^∇ * D = D`. -/
theorem vemEllipticProj_mul_transition
    (hBD : B * vemTransitionMatrix c h p = monomialGradGram μ E c h) (hE : 0 < μ.real E)
    (hh : h ≠ 0) : vemEllipticProj (vemTransitionMatrix c h p)
      (vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
        (withConstConstraint B)) * vemTransitionMatrix c h p = vemTransitionMatrix c h p := by
  rw [vemEllipticProj_def, Matrix.mul_assoc, vemEllipticProjStar_mul_transition hBD hE hh,
    Matrix.mul_one]

/-- **Idempotence of the DOF-basis elliptic projector**: `Π^∇ * Π^∇ = Π^∇`. -/
theorem vemEllipticProj_mul_self
    (hBD : B * vemTransitionMatrix c h p = monomialGradGram μ E c h) (hE : 0 < μ.real E)
    (hh : h ≠ 0) : vemEllipticProj (vemTransitionMatrix c h p)
        (vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
          (withConstConstraint B)) *
      vemEllipticProj (vemTransitionMatrix c h p)
        (vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
          (withConstConstraint B)) =
      vemEllipticProj (vemTransitionMatrix c h p)
        (vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
          (withConstConstraint B)) := by
  set D := vemTransitionMatrix c h p
  set Ps := vemEllipticProjStar (withConstConstraint B * D) (withConstConstraint B)
  calc vemEllipticProj D Ps * vemEllipticProj D Ps
      = (vemEllipticProj D Ps * D) * Ps := by rw [vemEllipticProj_def, ← Matrix.mul_assoc]
    _ = vemEllipticProj D Ps := by rw [vemEllipticProj_mul_transition hBD hE hh]; rfl

/-- Constant DOF vectors `(fun _ ↦ r)` are fixed by `Π^∇`. -/
theorem vemEllipticProj_mulVec_const
    (hBD : B * vemTransitionMatrix c h p = monomialGradGram μ E c h) (hE : 0 < μ.real E)
    (hh : h ≠ 0) (r : ℝ) : vemEllipticProj (vemTransitionMatrix c h p)
      (vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
        (withConstConstraint B)) *ᵥ (fun _ ↦ r) = fun _ ↦ r := by
  rw [← transition_mulVec_single_zero c h p r, mulVec_mulVec,
    vemEllipticProj_mul_transition hBD hE hh]

/-- **DOF-average preservation** of `Π^∇`: `dofAverage (Π^∇ *ᵥ v) = dofAverage v`. -/
theorem dofAverage_vemEllipticProj_mulVec
    (hBD : B * vemTransitionMatrix c h p = monomialGradGram μ E c h) (hE : 0 < μ.real E)
    (hh : h ≠ 0) (v : I → ℝ) : dofAverage (vemEllipticProj (vemTransitionMatrix c h p)
      (vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
        (withConstConstraint B)) *ᵥ v) = dofAverage v := by
  set D := vemTransitionMatrix c h p
  set Ps := vemEllipticProjStar (withConstConstraint B * D) (withConstConstraint B)
  rw [vemEllipticProj_def, ← mulVec_mulVec]
  have hexp : D *ᵥ (Ps *ᵥ v) = fun k : I ↦ ∑ α : Fin (d + 1), (Ps *ᵥ v) α • D k α := by
    ext k; simp [mulVec, dotProduct, mul_comm]
  rw [hexp, dofAverage_sum]
  have hterm : ∀ α : Fin (d + 1), dofAverage (fun k : I ↦ (Ps *ᵥ v) α • D k α) =
      dofAverage (fun k : I ↦ D k α) * ∑ i : I, Ps α i * v i := fun α ↦ by
    change dofAverage ((Ps *ᵥ v) α • fun k : I ↦ D k α) = _
    rw [dofAverage_smul, mul_comm, mulVec, dotProduct]
  simp_rw [hterm, Finset.mul_sum]; rw [Finset.sum_comm]
  have hcol : ∀ i : I, ∑ x : Fin (d + 1), dofAverage (fun k : I ↦ D k x) * (Ps x i * v i) =
      (Fintype.card I : ℝ)⁻¹ * v i := fun i ↦ by
    calc ∑ x : Fin (d + 1), dofAverage (fun k : I ↦ D k x) * (Ps x i * v i)
        = (∑ x : Fin (d + 1), dofAverage (fun k : I ↦ D k x) * Ps x i) * v i := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
      _ = (Fintype.card I : ℝ)⁻¹ * v i := by
            rw [sum_dofAverage_transition_mul_vemEllipticProjStar hBD hE hh i]
  simp_rw [hcol, ← Finset.mul_sum]; rfl
end EllipticProjectorConsistent

/-! ### 3. Local VEM Stiffness Matrix, Galerkin Bridge, Consistency, and Exact Kernel -/

section LocalStiffness
variable {d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

/-- The **local VEM stiffness matrix** `A_K = Π^∇_*ᵀ * G * Π^∇_* + w • ((1 - Π^∇)ᵀ * (1 - Π^∇))`. -/
def vemLocalStiffness (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (Ps : Matrix (Fin (d + 1)) I ℝ) (P : Matrix I I ℝ) (w : ℝ) : Matrix I I ℝ :=
  Psᵀ * G * Ps + w • ((1 - P)ᵀ * (1 - P))

/-- Definitional unfolding of `PaperLib.VirtualElement.vemLocalStiffness`. -/
theorem vemLocalStiffness_def (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (Ps : Matrix (Fin (d + 1)) I ℝ) (P : Matrix I I ℝ) (w : ℝ) :
    vemLocalStiffness G Ps P w = Psᵀ * G * Ps + w • ((1 - P)ᵀ * (1 - P)) := by rfl

@[simp, grind =] theorem vemLocalStiffness_apply (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (Ps : Matrix (Fin (d + 1)) I ℝ) (P : Matrix I I ℝ) (w : ℝ) (i j : I) :
    vemLocalStiffness G Ps P w i j =
      (Psᵀ * G * Ps) i j + w * (((1 : Matrix I I ℝ) - P)ᵀ * (1 - P)) i j := by rfl

private lemma dotProduct_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    x ⬝ᵥ (Mᵀ *ᵥ y) = (M *ᵥ x) ⬝ᵥ y := by rw [dotProduct_mulVec, vecMul_transpose]

/-- Bilinear form identity for `PaperLib.VirtualElement.vemLocalStiffness`. -/
theorem dotProduct_vemLocalStiffness_mulVec (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (Ps : Matrix (Fin (d + 1)) I ℝ) (P : Matrix I I ℝ) (w : ℝ) (u v : I → ℝ) :
    u ⬝ᵥ (vemLocalStiffness G Ps P w *ᵥ v) =
      (Ps *ᵥ u) ⬝ᵥ (G *ᵥ (Ps *ᵥ v)) + w * ((u - P *ᵥ u) ⬝ᵥ (v - P *ᵥ v)) := by
  rw [vemLocalStiffness_def, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_transpose_mulVec Ps, ← mulVec_mulVec, dotProduct_transpose_mulVec (1 - P),
    sub_mulVec, sub_mulVec, one_mulVec, one_mulVec]

/-- **Bridge theorem connecting `vemLocalStiffness` to `Matrix.galerkinStiffness`,
`PaperLib.VirtualElement.vemBilin`,
  and `PaperLib.VirtualElement.dofStabForm`** on any real local VEM space `V`. -/
theorem vemLocalStiffness_eq_galerkinStiffness_vemBilin {V : Type*} [AddCommGroup V] [Module ℝ V]
    {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {pi : V →ₗ[ℝ] V} {m : Fin (d + 1) → V} {Φ : I → V}
    {χ : I → (V →ₗ[ℝ] ℝ)} {G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {Ps : Matrix (Fin (d + 1)) I ℝ} {P : Matrix I I ℝ} (w : ℝ)
    (hG : Matrix.galerkinStiffness a m = G)
    (hχΦ : ∀ i j : I, χ i (Φ j) = (1 : Matrix I I ℝ) i j)
    (hPs : ∀ j : I, pi (Φ j) = ∑ α : Fin (d + 1), Ps α j • m α)
    (hP : ∀ k j : I, χ k (pi (Φ j)) = P k j) :
    vemLocalStiffness G Ps P w =
      Matrix.galerkinStiffness (vemBilin a pi (dofStabForm w χ)) Φ := by
  ext i j; rw [vemLocalStiffness_apply, Matrix.galerkinStiffness_apply, vemBilin_apply]; congr 1
  · rw [hPs j, hPs i, Matrix.mul_assoc, Matrix.mul_apply]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Matrix.transpose_apply, Matrix.mul_apply, ← hG, Matrix.galerkinStiffness_apply]
    exact Finset.sum_congr rfl fun α _ ↦
      congrArg (Ps α i * ·) (Finset.sum_congr rfl fun β _ ↦ mul_comm _ _)
  · rw [dofStabForm_apply, Matrix.mul_apply]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_sub, map_sub, hχΦ k j, hχΦ k i, hP k j, hP k i, Matrix.transpose_apply,
      Matrix.sub_apply, Matrix.sub_apply]; ring

/-- Symmetry of `PaperLib.VirtualElement.vemLocalStiffness` when `G` is symmetric. -/
theorem isSymm_vemLocalStiffness {G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hG : G.IsSymm)
    (Ps : Matrix (Fin (d + 1)) I ℝ) (P : Matrix I I ℝ) (w : ℝ) :
    (vemLocalStiffness G Ps P w).IsSymm := by
  rw [IsSymm, vemLocalStiffness_def, transpose_add, transpose_smul, transpose_mul, transpose_mul,
    transpose_transpose, hG.eq, transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- Positive semidefiniteness of `vemLocalStiffness` when `G` is PSD and `0 ≤ w`. -/
theorem posSemidef_vemLocalStiffness {G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hG : G.PosSemidef)
    (Ps : Matrix (Fin (d + 1)) I ℝ) (P : Matrix I I ℝ) {w : ℝ} (hw : 0 ≤ w) :
    (vemLocalStiffness G Ps P w).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_vemLocalStiffness hG.isHermitian.isSymm Ps P w)) fun v ↦ ?_
  rw [star_trivial, dotProduct_vemLocalStiffness_mulVec]
  exact add_nonneg (by simpa only [star_trivial] using hG.dotProduct_mulVec_nonneg (Ps *ᵥ v))
    (mul_nonneg hw (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _))

section ConsistentStiffness
variable [Nonempty I] {μ : Measure (EuclideanSpace ℝ (Fin d))}
  {E : Set (EuclideanSpace ℝ (Fin d))} {c : EuclideanSpace ℝ (Fin d)} {h : ℝ}
  {p : I → EuclideanSpace ℝ (Fin d)} {B : Matrix (Fin (d + 1)) I ℝ}

/-- **One-sided polynomial consistency of `vemLocalStiffness`**: `A_K * D = Bᵀ`. -/
theorem vemLocalStiffness_mul_transition (hB0 : ∀ i : I, B 0 i = 0)
    (hBD : B * vemTransitionMatrix c h p = monomialGradGram μ E c h) (hE : 0 < μ.real E)
    (hh : h ≠ 0) (w : ℝ) :
    vemLocalStiffness (monomialGradGram μ E c h)
      (vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
        (withConstConstraint B))
      (vemEllipticProj (vemTransitionMatrix c h p)
        (vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
          (withConstConstraint B))) w * vemTransitionMatrix c h p = Bᵀ := by
  rw [vemLocalStiffness_def, Matrix.add_mul, Matrix.smul_mul]
  have hstab : (1 - vemEllipticProj (vemTransitionMatrix c h p)
      (vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
        (withConstConstraint B)))ᵀ * (1 - vemEllipticProj (vemTransitionMatrix c h p)
      (vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
        (withConstConstraint B))) * vemTransitionMatrix c h p = 0 := by
    rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul,
      vemEllipticProj_mul_transition hBD hE hh, sub_self, Matrix.mul_zero]
  have hcons : (vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
      (withConstConstraint B))ᵀ * monomialGradGram μ E c h *
      (vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
        (withConstConstraint B)) * vemTransitionMatrix c h p = Bᵀ := by
    rw [Matrix.mul_assoc, vemEllipticProjStar_mul_transition hBD hE hh, Matrix.mul_one,
      ← (isSymm_monomialGradGram μ E c h).eq, ← transpose_mul,
      monomialGradGram_mul_vemEllipticProjStar hB0 hBD hE hh]
  rw [hcons, hstab, smul_zero, add_zero]

/-- **Two-sided polynomial consistency of `vemLocalStiffness`**: `Dᵀ * A_K * D = G`. -/
theorem transition_transpose_mul_vemLocalStiffness_mul_transition (hB0 : ∀ i : I, B 0 i = 0)
    (hBD : B * vemTransitionMatrix c h p = monomialGradGram μ E c h) (hE : 0 < μ.real E)
    (hh : h ≠ 0) (w : ℝ) : (vemTransitionMatrix c h p)ᵀ *
      vemLocalStiffness (monomialGradGram μ E c h)
        (vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
          (withConstConstraint B))
        (vemEllipticProj (vemTransitionMatrix c h p)
          (vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
            (withConstConstraint B))) w * vemTransitionMatrix c h p =
      monomialGradGram μ E c h := by
  rw [Matrix.mul_assoc, vemLocalStiffness_mul_transition hB0 hBD hE hh w, ← transpose_mul, hBD,
    (isSymm_monomialGradGram μ E c h).eq]

private lemma vemLocalStiffness_mulVec_const
    (hBD : B * vemTransitionMatrix c h p = monomialGradGram μ E c h) (hE : 0 < μ.real E)
    (hh : h ≠ 0) (w c₀ : ℝ) : vemLocalStiffness (monomialGradGram μ E c h)
      (vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
        (withConstConstraint B))
      (vemEllipticProj (vemTransitionMatrix c h p)
        (vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
          (withConstConstraint B))) w *ᵥ (fun _ ↦ c₀) = 0 := by
  have hPv := vemEllipticProj_mulVec_const hBD hE hh c₀
  have hPsv : vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
      (withConstConstraint B) *ᵥ (fun _ ↦ c₀) = Pi.single 0 c₀ := by
    rw [← transition_mulVec_single_zero c h p c₀, mulVec_mulVec,
      vemEllipticProjStar_mul_transition hBD hE hh, one_mulVec]
  have hG0 : monomialGradGram μ E c h *ᵥ Pi.single 0 c₀ = 0 := by
    ext α; rw [mulVec, dotProduct, Fintype.sum_eq_single (0 : Fin (d + 1))]
    · rw [monomialGradGram_zero_right, zero_mul, Pi.zero_apply]
    · intro β hβ; simp [Pi.single_eq_of_ne hβ]
  rw [vemLocalStiffness_def, add_mulVec, smul_mulVec, Matrix.mul_assoc, ← mulVec_mulVec,
    ← mulVec_mulVec, hPsv, hG0, mulVec_zero, ← mulVec_mulVec, sub_mulVec, one_mulVec, hPv,
    sub_self, mulVec_zero, smul_zero, add_zero]

/-- **Exact quadratic kernel characterization of `vemLocalStiffness`**: when `[Nonempty I]`,
`B * D = G`, `0 < μ.real E`, `h ≠ 0`, and `0 < w`, `v ⬝ᵥ (A_K *ᵥ v) = 0` iff `v` is constant. -/
theorem dotProduct_vemLocalStiffness_mulVec_eq_zero_iff
    (hBD : B * vemTransitionMatrix c h p = monomialGradGram μ E c h) (hE : 0 < μ.real E)
    (hh : h ≠ 0) {w : ℝ} (hw : 0 < w) (v : I → ℝ) :
    v ⬝ᵥ (vemLocalStiffness (monomialGradGram μ E c h)
      (vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
        (withConstConstraint B))
      (vemEllipticProj (vemTransitionMatrix c h p)
        (vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
          (withConstConstraint B))) w *ᵥ v) = 0 ↔ ∃ c₀ : ℝ, v = fun _ ↦ c₀ := by
  refine ⟨fun hquad ↦ ?_, fun ⟨c₀, hv⟩ ↦ by
    rw [hv, vemLocalStiffness_mulVec_const hBD hE hh w c₀, dotProduct_zero]⟩
  rw [dotProduct_vemLocalStiffness_mulVec, dotProduct_monomialGradGram_mulVec] at hquad
  set Ps := vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
    (withConstConstraint B)
  set P := vemEllipticProj (vemTransitionMatrix c h p) Ps
  have hγ : 0 < μ.real E / h ^ 2 := div_pos hE (sq_pos_of_ne_zero hh)
  have hsum1 : 0 ≤ ∑ j : Fin d, ((Ps *ᵥ v) j.succ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum2 : 0 ≤ (v - P *ᵥ v) ⬝ᵥ (v - P *ᵥ v) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hterm1 : (μ.real E / h ^ 2) * ∑ j : Fin d, ((Ps *ᵥ v) j.succ) ^ 2 = 0 := by nlinarith
  have hterm2 : w * ((v - P *ᵥ v) ⬝ᵥ (v - P *ᵥ v)) = 0 := by nlinarith
  have hsucc0 : ∀ j : Fin d, (Ps *ᵥ v) j.succ = 0 := fun j ↦
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      ((mul_eq_zero.mp hterm1).resolve_left hγ.ne') j (Finset.mem_univ j))
  have hvP : v = P *ᵥ v := funext fun i ↦ sub_eq_zero.mp (mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp
      ((mul_eq_zero.mp hterm2).resolve_left hw.ne') i (Finset.mem_univ i)))
  refine ⟨(Ps *ᵥ v) 0, funext fun i ↦ ?_⟩
  have hvi : v i = (vemTransitionMatrix c h p *ᵥ (Ps *ᵥ v)) i := by
    have hp : P *ᵥ v = vemTransitionMatrix c h p *ᵥ (Ps *ᵥ v) := by
      dsimp only [P]; rw [vemEllipticProj_def, ← mulVec_mulVec]
    exact (congr_fun hvP i).trans (congr_fun hp i)
  rw [hvi, mulVec, dotProduct, Fin.sum_univ_succ, vemTransitionMatrix_col_zero, one_mul]
  simp [hsucc0]

/-- Equivalence `A_K *ᵥ v = 0 ↔ v ⬝ᵥ (A_K *ᵥ v) = 0` under `[Nonempty I]`, `B * D = G`,
`0 < μ.real E`, `h ≠ 0`, and `0 < w`. -/
theorem vemLocalStiffness_mulVec_eq_zero_iff_dotProduct_eq_zero
    (hBD : B * vemTransitionMatrix c h p = monomialGradGram μ E c h) (hE : 0 < μ.real E)
    (hh : h ≠ 0) {w : ℝ} (hw : 0 < w) (v : I → ℝ) :
    vemLocalStiffness (monomialGradGram μ E c h)
      (vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
        (withConstConstraint B))
      (vemEllipticProj (vemTransitionMatrix c h p)
        (vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
          (withConstConstraint B))) w *ᵥ v = 0 ↔
      v ⬝ᵥ (vemLocalStiffness (monomialGradGram μ E c h)
        (vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
          (withConstConstraint B))
        (vemEllipticProj (vemTransitionMatrix c h p)
          (vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
            (withConstConstraint B))) w *ᵥ v) = 0 := by
  refine ⟨fun hv ↦ by rw [hv, dotProduct_zero], fun hq ↦ ?_⟩
  obtain ⟨c₀, rfl⟩ := (dotProduct_vemLocalStiffness_mulVec_eq_zero_iff hBD hE hh hw v).mp hq
  exact vemLocalStiffness_mulVec_const hBD hE hh w c₀

/-- **Exact kernel theorem for `vemLocalStiffness`**: when `[Nonempty I]`, `B * D = G`,
`0 < μ.real E`, `h ≠ 0`, and `0 < w`, `A_K *ᵥ v = 0` iff `v` is constant. -/
theorem vemLocalStiffness_mulVec_eq_zero_iff
    (hBD : B * vemTransitionMatrix c h p = monomialGradGram μ E c h) (hE : 0 < μ.real E)
    (hh : h ≠ 0) {w : ℝ} (hw : 0 < w) (v : I → ℝ) :
    vemLocalStiffness (monomialGradGram μ E c h)
      (vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
        (withConstConstraint B))
      (vemEllipticProj (vemTransitionMatrix c h p)
        (vemEllipticProjStar (withConstConstraint B * vemTransitionMatrix c h p)
          (withConstConstraint B))) w *ᵥ v = 0 ↔ ∃ c₀ : ℝ, v = fun _ ↦ c₀ :=
  (vemLocalStiffness_mulVec_eq_zero_iff_dotProduct_eq_zero hBD hE hh hw v).trans
    (dotProduct_vemLocalStiffness_mulVec_eq_zero_iff hBD hE hh hw v)
end ConsistentStiffness
end LocalStiffness

/-! ### 4. Concrete Lowest-Order Unit-Square (`d = 2`, `I = Fin 4`) Witnesses and Sharpness -/

section UnitSquareWitness
/-- The open unit square `(0, 1)² ⊆ EuclideanSpace ℝ (Fin 2)` presented as an open polyhedron. -/
def unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.openPolyhedron (TauCeti.unitCubeNormal 2) (TauCeti.unitCubeThreshold 2)

/-- Definitional unfolding of `PaperLib.VirtualElement.unitSquareDomain`. -/
theorem unitSquareDomain_def : unitSquareDomain =
    TauCeti.openPolyhedron (TauCeti.unitCubeNormal 2) (TauCeti.unitCubeThreshold 2) := by rfl

/-- Real Lebesgue area of `unitSquareDomain` equals `1`. -/
theorem volume_real_unitSquareDomain : volume.real unitSquareDomain = 1 := by
  have hvol : volume unitSquareDomain = 1 := by
    rw [unitSquareDomain_def, TauCeti.openPolyhedron_unitCube]
    have hpi : {x : EuclideanSpace ℝ (Fin 2) | ∀ k, 0 < x k ∧ x k < 1} =
        (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
          (Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ioo]
    rw [hpi, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet, volume_pi_pi]; simp
  rw [Measure.real, hvol, ENNReal.toReal_one]

/-- Counterclockwise vertices `(0, 0), (1, 0), (1, 1), (0, 1)` of `(0, 1)²`. -/
def unitSquareVertex : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0] | 1 => WithLp.toLp 2 ![1, 0]
  | 2 => WithLp.toLp 2 ![1, 1] | 3 => WithLp.toLp 2 ![0, 1]

/-- Definitional unfolding of `PaperLib.VirtualElement.unitSquareVertex`. -/
theorem unitSquareVertex_def : unitSquareVertex = fun i : Fin 4 ↦ match i with
    | 0 => WithLp.toLp 2 ![0, 0] | 1 => WithLp.toLp 2 ![1, 0]
    | 2 => WithLp.toLp 2 ![1, 1] | 3 => WithLp.toLp 2 ![0, 1] := by rfl

/-- Centroid `(1 / 2, 1 / 2)` of the unit square in `EuclideanSpace ℝ (Fin 2)`. -/
def unitSquareCenter : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]

/-- Definitional unfolding of `PaperLib.VirtualElement.unitSquareCenter`. -/
theorem unitSquareCenter_def : unitSquareCenter = WithLp.toLp 2 ![1 / 2, 1 / 2] := by rfl

/-- Lowest-order (`k = 1`) boundary matrix `B : Matrix (Fin 3) (Fin 4) ℝ` on `(0, 1)²` (`h = 1`). -/
def unitSquareBoundaryMatrix : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of fun α i ↦
  Fin.cases 0 (fun j ↦ scaledMonomial unitSquareCenter 1 j.succ (unitSquareVertex i)) α

/-- Definitional unfolding of `PaperLib.VirtualElement.unitSquareBoundaryMatrix`. -/
theorem unitSquareBoundaryMatrix_def : unitSquareBoundaryMatrix = Matrix.of fun α i ↦
    Fin.cases 0 (fun j ↦ scaledMonomial unitSquareCenter 1 j.succ (unitSquareVertex i)) α := by rfl

@[simp, grind =] theorem unitSquareBoundaryMatrix_zero (i : Fin 4) :
    unitSquareBoundaryMatrix 0 i = 0 := by rfl

@[simp, grind =] theorem unitSquareBoundaryMatrix_succ (j : Fin 2) (i : Fin 4) :
    unitSquareBoundaryMatrix j.succ i =
      scaledMonomial unitSquareCenter 1 j.succ (unitSquareVertex i) := by rfl

/-- Polynomial-basis elliptic projector `Π^∇_*` on the unit square `(0, 1)²`. -/
def unitSquareEllipticProjStar : Matrix (Fin 3) (Fin 4) ℝ :=
  vemEllipticProjStar
    (withConstConstraint unitSquareBoundaryMatrix *
      vemTransitionMatrix unitSquareCenter 1 unitSquareVertex)
    (withConstConstraint unitSquareBoundaryMatrix)

/-- Definitional unfolding of `PaperLib.VirtualElement.unitSquareEllipticProjStar`. -/
theorem unitSquareEllipticProjStar_def : unitSquareEllipticProjStar =
    vemEllipticProjStar
      (withConstConstraint unitSquareBoundaryMatrix *
        vemTransitionMatrix unitSquareCenter 1 unitSquareVertex)
      (withConstConstraint unitSquareBoundaryMatrix) := by rfl

/-- DOF-basis elliptic projector `Π^∇` on the unit square `(0, 1)²`. -/
def unitSquareEllipticProj : Matrix (Fin 4) (Fin 4) ℝ :=
  vemEllipticProj (vemTransitionMatrix unitSquareCenter 1 unitSquareVertex)
    unitSquareEllipticProjStar

/-- Definitional unfolding of `PaperLib.VirtualElement.unitSquareEllipticProj`. -/
theorem unitSquareEllipticProj_def : unitSquareEllipticProj =
    vemEllipticProj (vemTransitionMatrix unitSquareCenter 1 unitSquareVertex)
      unitSquareEllipticProjStar := by rfl

/-- Hourglass (checkerboard) DOF mode `![1, -1, 1, -1]` on `Fin 4`. -/
def unitSquareHourglass : Fin 4 → ℝ := ![1, -1, 1, -1]

/-- Definitional unfolding of `PaperLib.VirtualElement.unitSquareHourglass`. -/
theorem unitSquareHourglass_def : unitSquareHourglass = ![1, -1, 1, -1] := by rfl

/-- Consistency identity `B * D = G` for the lowest-order VEM on `(0, 1)²`. -/
theorem unitSquareBoundaryMatrix_mul_transition :
    unitSquareBoundaryMatrix * vemTransitionMatrix unitSquareCenter 1 unitSquareVertex =
      monomialGradGram volume unitSquareDomain unitSquareCenter 1 := by
  ext α β; rw [Matrix.mul_apply, Fin.sum_univ_four]; refine Fin.cases ?_ (fun j ↦ ?_) α
  · rw [monomialGradGram_zero_left]; simp
  · refine Fin.cases ?_ (fun l ↦ ?_) β
    · rw [monomialGradGram_zero_right]
      simp only [unitSquareBoundaryMatrix_succ, vemTransitionMatrix_apply, scaledMonomial_zero,
        scaledMonomial_succ, div_one, mul_one]
      fin_cases j <;> simp [unitSquareVertex, unitSquareCenter] <;> norm_num
    · rw [monomialGradGram_succ_succ, volume_real_unitSquareDomain]
      simp only [unitSquareBoundaryMatrix_succ, vemTransitionMatrix_apply, scaledMonomial_succ,
        div_one]
      fin_cases j <;> fin_cases l <;> simp [unitSquareVertex, unitSquareCenter] <;> norm_num

private lemma unitSquareEllipticProjStar_mulVec_hourglass :
    unitSquareEllipticProjStar *ᵥ unitSquareHourglass = 0 := by
  have hB : withConstConstraint unitSquareBoundaryMatrix *ᵥ unitSquareHourglass = 0 := by
    ext α; rw [mulVec, dotProduct, Fin.sum_univ_four]; refine Fin.cases ?_ (fun j ↦ ?_) α
    · simp [unitSquareHourglass]
    · simp only [withConstConstraint_succ, unitSquareBoundaryMatrix_succ, scaledMonomial_succ,
        div_one]
      fin_cases j <;> simp [unitSquareVertex, unitSquareCenter, unitSquareHourglass]; ring
  rw [unitSquareEllipticProjStar_def, vemEllipticProjStar_def, ← mulVec_mulVec, hB, mulVec_zero]

/-- The hourglass vector `![1, -1, 1, -1]` lies in `ker Π^∇` on `(0, 1)²`. -/
theorem unitSquareEllipticProj_mulVec_hourglass :
    unitSquareEllipticProj *ᵥ unitSquareHourglass = 0 := by
  rw [unitSquareEllipticProj_def, vemEllipticProj_def, ← mulVec_mulVec,
    unitSquareEllipticProjStar_mulVec_hourglass, mulVec_zero]

/-- On the 4-vertex unit square, `Π^∇ ≠ 1`. -/
theorem unitSquareEllipticProj_ne_one : unitSquareEllipticProj ≠ 1 := by
  intro h1; have hhg := unitSquareEllipticProj_mulVec_hourglass
  rw [h1, one_mulVec] at hhg
  have h0 : unitSquareHourglass 0 = 0 := congr_fun hhg 0
  simp [unitSquareHourglass] at h0

/-- Positive concrete witness (`w = 1`): exact constant-vector kernel on `(0, 1)²`. -/
theorem unitSquareLocalStiffness_one_mulVec_eq_zero_iff (v : Fin 4 → ℝ) :
    vemLocalStiffness (monomialGradGram volume unitSquareDomain unitSquareCenter 1)
      unitSquareEllipticProjStar unitSquareEllipticProj 1 *ᵥ v = 0 ↔
      ∃ c₀ : ℝ, v = fun _ ↦ c₀ := by
  rw [unitSquareEllipticProj_def, unitSquareEllipticProjStar_def]
  exact vemLocalStiffness_mulVec_eq_zero_iff unitSquareBoundaryMatrix_mul_transition
    (by rw [volume_real_unitSquareDomain]; exact one_pos) one_ne_zero one_pos v

/-- Sharpness witness at `w = 0`: the unstabilized matrix annihilates `![1, -1, 1, -1]`. -/
theorem unitSquareLocalStiffness_zero_mulVec_hourglass :
    vemLocalStiffness (monomialGradGram volume unitSquareDomain unitSquareCenter 1)
      unitSquareEllipticProjStar unitSquareEllipticProj 0 *ᵥ unitSquareHourglass = 0 := by
  rw [vemLocalStiffness_def, zero_smul, add_zero, Matrix.mul_assoc, ← mulVec_mulVec,
    ← mulVec_mulVec, unitSquareEllipticProjStar_mulVec_hourglass, mulVec_zero, mulVec_zero]

/-- `unitSquareHourglass` is nonconstant, witnessing failure of the constant-vector kernel at
`w = 0`. -/
theorem not_exists_const_eq_unitSquareHourglass :
    ¬ ∃ c₀ : ℝ, unitSquareHourglass = fun _ ↦ c₀ := by
  rintro ⟨c₀, hc⟩
  have h0 : unitSquareHourglass 0 = c₀ := congr_fun hc 0
  have h1 : unitSquareHourglass 1 = c₀ := congr_fun hc 1
  simp [unitSquareHourglass] at h0 h1; linarith
end UnitSquareWitness
end PaperLib.VirtualElement
end
