/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteElement.HybridizableDG.BrokenSpace

/-!
# Local Elementwise Pressure Postprocessing and Skeleton Rigidity

Formalizes cellwise and global local pressure postprocessing ($p_h^* \in W_h^{k+1}$) together with
homogeneous-Dirichlet and mixed-Dirichlet skeleton rigidity on general conforming polyhedral meshes
(`PaperLib.HybridizableDG.PolyhedralMesh`):

* **Cellwise postprocessing bilinear form** (`cellPostprocessForm`): the symmetric positive-definite
  form $B_K(r, q) = \int_K \langle \nabla r, \nabla q \rangle\,dx + (\int_K r\,dx)(\int_K q\,dx)$ on
  $\mathcal{P}_{k+1}(\mathbb{R}^d)$, strict definiteness (`cellPostprocessForm_self_eq_zero_iff`),
  and linear isomorphism onto the algebraic dual space (`bijective_cellPostprocessForm`,
  `cellPostprocessFormEquiv`).
* **Local elementwise pressure postprocessing** (`existsUnique_cellPostprocessedPressure`,
  `cellPostprocessedPressure`, `existsUnique_postprocessedPressure`, `postprocessedPressure`):
  unique solvability for any cellwise integrable vector field $\bm{w} = (\bm{w}_K)_K$ and cellwise
  integrable scalar field $p = (p_K)_K$, together with gradient orthogonality, cell-mean
  preservation, uniqueness characterization, and exact reproduction of degree-$(k+1)$ polynomials
  (`cellPostprocessedPressure_eq_of_exact`, `postprocessedPressure_eq_of_exact`).
* **Skeleton rigidity for gradient-free fields** (`brokenScalar_const_eq_along_reflTransGen_adjInt`,
  `eq_zero_of_brokenGrad_eq_zero_and_dirichlet_reachable`,
  `eq_zero_of_brokenGrad_eq_zero_and_trace_eq_skeleton`): elimination of cellwise constant modes
  along interior-facet chains reaching Dirichlet boundary facets, without global connectedness
  assumptions on $\Omega$, plus pure-Neumann sharpness when the Dirichlet facet set is empty
  (`exists_nonzero_of_empty_dirFaces`).

## Main definitions

* `PaperLib.HybridizableDG.cellPostprocessForm`, `cellPostprocessFormEquiv`,
  `cellPostprocessedPressure`, `postprocessedPressure`

## Main results

* `PaperLib.HybridizableDG.cellPostprocessForm_symm`,
  `cellPostprocessForm_self_nonneg`, `cellPostprocessForm_self_eq_zero_iff`,
  `bijective_cellPostprocessForm`
* `PaperLib.HybridizableDG.existsUnique_cellPostprocessedPressure`,
  `cellPostprocessedPressure_grad_spec`, `cellPostprocessedPressure_mean_spec`,
  `cellPostprocessedPressure_eq_iff`, `cellPostprocessedPressure_zero`,
  `cellPostprocessedPressure_eq_of_exact`
* `PaperLib.HybridizableDG.existsUnique_postprocessedPressure`,
  `postprocessedPressure_grad_spec`, `postprocessedPressure_mean_spec`,
  `postprocessedPressure_eq_iff`, `postprocessedPressure_zero`,
  `postprocessedPressure_eq_of_exact`,
  `integrableOn_cell_evalBrokenScalar`, `integrableOn_cell_evalBrokenVelocity`
* `PaperLib.HybridizableDG.brokenScalar_const_eq_along_reflTransGen_adjInt`,
  `eq_zero_of_brokenGrad_eq_zero_and_dirichlet_reachable`,
  `eq_zero_of_brokenGrad_eq_zero_and_trace_eq_skeleton`, `exists_nonzero_of_empty_dirFaces`

## References

* Bernardo Cockburn, Bo Dong, and Johnny Guzmán, *A superconvergent LDG-hybridizable Galerkin
  method for second-order elliptic problems*, Math. Comp. 77 (2008), 1887–1916.
  DOI `10.1090/s0025-5718-08-02123-6`.
* Bernardo Cockburn, Jayadeep Gopalakrishnan, and Francisco-Javier Sayas, *A projection-based error
  analysis of HDG methods*, Math. Comp. 79 (2010), 1351–1367. DOI `10.1090/s0025-5718-10-02334-3`.
* Susanne C. Brenner and L. Ridgway Scott, *The Mathematical Theory of Finite Element Methods*,
  Springer, 2008. DOI `10.1007/978-0-387-75934-0`.
* Alexandre Ern and Jean-Luc Guermond, *Finite Elements I: Approximation and Interpolation*,
  Springer, 2021. DOI `10.1007/978-3-030-56341-7`.
-/

public section

noncomputable section

open MeasureTheory Module Set
open scoped RealInnerProductSpace

namespace PaperLib.HybridizableDG

/-! ### 1. Local Elementwise Pressure Postprocessing -/

section Postprocessing

private lemma polyGrad_add {d : ℕ} (p q : MvPolynomial (Fin d) ℝ) :
    polyGrad (p + q) = polyGrad p + polyGrad q := by
  ext i; simp

private lemma polyGrad_smul {d : ℕ} (c : ℝ) (p : MvPolynomial (Fin d) ℝ) :
    polyGrad (c • p) = c • polyGrad p := by
  ext i; simp

private lemma polyGrad_one {d : ℕ} : polyGrad (1 : MvPolynomial (Fin d) ℝ) = 0 := by
  ext i; simp

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

private lemma integrableOn_cell_polyGrad_inner (M : PolyhedralMesh d Ω) (K : M.Cell)
    (p q : MvPolynomial (Fin d) ℝ) :
    IntegrableOn (fun x ↦ ⟪polyEvalVec (polyGrad p) x, polyEvalVec (polyGrad q) x⟫)
      (M.cell K) volume :=
  ((((contDiff_polyEvalVec (n := 0) (polyGrad p)).continuous.inner
    (contDiff_polyEvalVec (n := 0) (polyGrad q)).continuous).continuousOn.integrableOn_compact
      (M.isCompact_closure_cell K)).mono_set subset_closure)

private lemma integrableOn_cell_inner_polyEvalVec (M : PolyhedralMesh d Ω) (K : M.Cell)
    {wK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hwK : IntegrableOn wK (M.cell K) volume) (v : Fin d → MvPolynomial (Fin d) ℝ) :
    IntegrableOn (fun x ↦ ⟪wK x, polyEvalVec v x⟫) (M.cell K) volume := by
  have hv_cont : Continuous (polyEvalVec v) := (contDiff_polyEvalVec (n := 0) v).continuous
  obtain ⟨C, hC⟩ :=
    (M.isCompact_closure_cell K).exists_bound_of_continuousOn hv_cont.continuousOn
  refine (hwK.norm.mul_const (max C 0)).mono'
    (continuous_inner.comp_aestronglyMeasurable
      (hwK.aestronglyMeasurable.prodMk hv_cont.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem (M.measurableSet_cell K)] with x hx
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ((hC x (subset_closure hx)).trans (le_max_left C 0))
      (norm_nonneg _))

/-- Broken scalar polynomial fields are integrable on every mesh cell. -/
theorem integrableOn_cell_evalBrokenScalar (M : PolyhedralMesh d Ω) {k : ℕ}
    (w : BrokenScalarSpace M k) (K : M.Cell) :
    IntegrableOn (evalBrokenScalar w K) (M.cell K) volume := by
  have heq : evalBrokenScalar w K = polyEval (w K).1 := funext (evalBrokenScalar_def w K)
  rw [heq]
  exact integrableOn_cell_polyEval M K (w K).1

/-- Broken polynomial velocity fields are integrable on every mesh cell. -/
theorem integrableOn_cell_evalBrokenVelocity (M : PolyhedralMesh d Ω) {k : ℕ}
    (v : BrokenVelocitySpace M k) (K : M.Cell) :
    IntegrableOn (evalBrokenVelocity v K) (M.cell K) volume := by
  have heq : evalBrokenVelocity v K = polyEvalVec (fun i ↦ (v K i).1) :=
    funext (evalBrokenVelocity_def v K)
  rw [heq]
  exact ((contDiff_polyEvalVec (n := 0) (fun i ↦ (v K i).1)).continuous.continuousOn
    |>.integrableOn_compact (M.isCompact_closure_cell K)).mono_set subset_closure

/-- Symmetric positive-definite cellwise postprocessing bilinear form
$B_K(r, q) = \int_K \langle \nabla r(x), \nabla q(x) \rangle\,dx
  + \left(\int_K r(x)\,dx\right)\left(\int_K q(x)\,dx\right)$
on `mvPolySpace d (k + 1)`. -/
def cellPostprocessForm (M : PolyhedralMesh d Ω) (k : ℕ) (K : M.Cell) :
    mvPolySpace d (k + 1) →ₗ[ℝ] mvPolySpace d (k + 1) →ₗ[ℝ] ℝ where
  toFun r :=
    { toFun := fun q ↦
        (∫ x in M.cell K, ⟪polyEvalVec (polyGrad r.1) x, polyEvalVec (polyGrad q.1) x⟫) +
          (∫ x in M.cell K, polyEval r.1 x) * (∫ x in M.cell K, polyEval q.1 x)
      map_add' := fun q₁ q₂ ↦ by
        have hgrad :
            (fun x ↦ ⟪polyEvalVec (polyGrad r.1) x, polyEvalVec (polyGrad (q₁ + q₂).1) x⟫) =
              fun x ↦ ⟪polyEvalVec (polyGrad r.1) x, polyEvalVec (polyGrad q₁.1) x⟫ +
                ⟪polyEvalVec (polyGrad r.1) x, polyEvalVec (polyGrad q₂.1) x⟫ := by
          ext x
          rw [Submodule.coe_add, polyGrad_add, polyEvalVec_add, inner_add_right]
        have hval : polyEval (q₁ + q₂).1 = fun x ↦ polyEval q₁.1 x + polyEval q₂.1 x := by
          ext x; simp
        rw [hgrad, integral_add (integrableOn_cell_polyGrad_inner M K r.1 q₁.1)
          (integrableOn_cell_polyGrad_inner M K r.1 q₂.1),
          hval, integral_add (integrableOn_cell_polyEval M K q₁.1)
          (integrableOn_cell_polyEval M K q₂.1)]
        ring
      map_smul' := fun c q ↦ by
        have hgrad :
            (fun x ↦ ⟪polyEvalVec (polyGrad r.1) x, polyEvalVec (polyGrad (c • q).1) x⟫) =
              fun x ↦ c * ⟪polyEvalVec (polyGrad r.1) x, polyEvalVec (polyGrad q.1) x⟫ := by
          ext x
          rw [Submodule.coe_smul_of_tower, polyGrad_smul, polyEvalVec_smul, real_inner_smul_right]
        have hval : polyEval (c • q).1 = fun x ↦ c * polyEval q.1 x := by
          ext x; simp
        rw [hgrad, integral_const_mul, hval, integral_const_mul, RingHom.id_apply, smul_eq_mul]
        ring }
  map_add' r₁ r₂ := LinearMap.ext fun q ↦ by
    have hgrad :
        (fun x ↦ ⟪polyEvalVec (polyGrad (r₁ + r₂).1) x, polyEvalVec (polyGrad q.1) x⟫) =
          fun x ↦ ⟪polyEvalVec (polyGrad r₁.1) x, polyEvalVec (polyGrad q.1) x⟫ +
            ⟪polyEvalVec (polyGrad r₂.1) x, polyEvalVec (polyGrad q.1) x⟫ := by
      ext x
      rw [Submodule.coe_add, polyGrad_add, polyEvalVec_add, inner_add_left]
    have hval : polyEval (r₁ + r₂).1 = fun x ↦ polyEval r₁.1 x + polyEval r₂.1 x := by
      ext x; simp
    change (∫ x in M.cell K, ⟪polyEvalVec (polyGrad (r₁ + r₂).1) x, polyEvalVec (polyGrad q.1) x⟫) +
        (∫ x in M.cell K, polyEval (r₁ + r₂).1 x) * (∫ x in M.cell K, polyEval q.1 x) =
      ((∫ x in M.cell K, ⟪polyEvalVec (polyGrad r₁.1) x, polyEvalVec (polyGrad q.1) x⟫) +
        (∫ x in M.cell K, polyEval r₁.1 x) * (∫ x in M.cell K, polyEval q.1 x)) +
      ((∫ x in M.cell K, ⟪polyEvalVec (polyGrad r₂.1) x, polyEvalVec (polyGrad q.1) x⟫) +
        (∫ x in M.cell K, polyEval r₂.1 x) * (∫ x in M.cell K, polyEval q.1 x))
    rw [hgrad, integral_add (integrableOn_cell_polyGrad_inner M K r₁.1 q.1)
      (integrableOn_cell_polyGrad_inner M K r₂.1 q.1),
      hval, integral_add (integrableOn_cell_polyEval M K r₁.1)
      (integrableOn_cell_polyEval M K r₂.1)]
    ring
  map_smul' c r := LinearMap.ext fun q ↦ by
    have hgrad :
        (fun x ↦ ⟪polyEvalVec (polyGrad (c • r).1) x, polyEvalVec (polyGrad q.1) x⟫) =
          fun x ↦ c * ⟪polyEvalVec (polyGrad r.1) x, polyEvalVec (polyGrad q.1) x⟫ := by
      ext x
      rw [Submodule.coe_smul_of_tower, polyGrad_smul, polyEvalVec_smul, real_inner_smul_left]
    have hval : polyEval (c • r).1 = fun x ↦ c * polyEval r.1 x := by
      ext x; simp
    change (∫ x in M.cell K, ⟪polyEvalVec (polyGrad (c • r).1) x, polyEvalVec (polyGrad q.1) x⟫) +
        (∫ x in M.cell K, polyEval (c • r).1 x) * (∫ x in M.cell K, polyEval q.1 x) =
      c * ((∫ x in M.cell K, ⟪polyEvalVec (polyGrad r.1) x, polyEvalVec (polyGrad q.1) x⟫) +
        (∫ x in M.cell K, polyEval r.1 x) * (∫ x in M.cell K, polyEval q.1 x))
    rw [hgrad, integral_const_mul, hval, integral_const_mul]
    ring

/-- Definitional unfolding of `cellPostprocessForm`. -/
theorem cellPostprocessForm_def (M : PolyhedralMesh d Ω) (k : ℕ) (K : M.Cell)
    (r q : mvPolySpace d (k + 1)) :
    cellPostprocessForm M k K r q =
      (∫ x in M.cell K, ⟪polyEvalVec (polyGrad r.1) x, polyEvalVec (polyGrad q.1) x⟫) +
        (∫ x in M.cell K, polyEval r.1 x) * (∫ x in M.cell K, polyEval q.1 x) := by rfl

/-- The cellwise postprocessing bilinear form `cellPostprocessForm` is symmetric. -/
theorem cellPostprocessForm_symm (M : PolyhedralMesh d Ω) (k : ℕ) (K : M.Cell)
    (r q : mvPolySpace d (k + 1)) :
    cellPostprocessForm M k K r q = cellPostprocessForm M k K q r := by
  rw [cellPostprocessForm_def, cellPostprocessForm_def,
    mul_comm (∫ x in M.cell K, polyEval r.1 x)]
  congr 1
  exact setIntegral_congr_fun (M.measurableSet_cell K) fun x _ ↦ real_inner_comm _ _

/-- The cellwise postprocessing bilinear form `cellPostprocessForm` is positive semidefinite. -/
theorem cellPostprocessForm_self_nonneg (M : PolyhedralMesh d Ω) (k : ℕ) (K : M.Cell)
    (r : mvPolySpace d (k + 1)) :
    0 ≤ cellPostprocessForm M k K r r := by
  rw [cellPostprocessForm_def]
  exact add_nonneg
    (setIntegral_nonneg (M.measurableSet_cell K) fun _ _ ↦ real_inner_self_nonneg)
    (mul_self_nonneg _)

/-- **Strict definiteness of `cellPostprocessForm`**: `cellPostprocessForm M k K r r = 0` holds if
and only if `r = 0`. -/
@[simp, grind =]
theorem cellPostprocessForm_self_eq_zero_iff (M : PolyhedralMesh d Ω) (k : ℕ) (K : M.Cell)
    (r : mvPolySpace d (k + 1)) :
    cellPostprocessForm M k K r r = 0 ↔ r = 0 := by
  refine ⟨fun h ↦ ?_, fun hr ↦ by subst hr; simp⟩
  rw [cellPostprocessForm_def] at h
  have h1_nn :
      0 ≤ ∫ x in M.cell K, ⟪polyEvalVec (polyGrad r.1) x, polyEvalVec (polyGrad r.1) x⟫ :=
    setIntegral_nonneg (M.measurableSet_cell K) fun _ _ ↦ real_inner_self_nonneg
  have h2_nn : 0 ≤ (∫ x in M.cell K, polyEval r.1 x) * (∫ x in M.cell K, polyEval r.1 x) :=
    mul_self_nonneg _
  have hgrad_int :
      ∫ x in M.cell K, ‖polyEvalVec (polyGrad r.1) x‖ ^ 2 = 0 := by
    have h0 :
        ∫ x in M.cell K, ⟪polyEvalVec (polyGrad r.1) x, polyEvalVec (polyGrad r.1) x⟫ = 0 := by
      linarith
    simpa only [real_inner_self_eq_norm_sq] using h0
  have hmean_sq :
      (∫ x in M.cell K, polyEval r.1 x) * (∫ x in M.cell K, polyEval r.1 x) = 0 := by
    linarith
  have hmean : ∫ x in M.cell K, polyEval r.1 x = 0 := mul_self_eq_zero.1 hmean_sq
  have hgrad0 : polyGrad r.1 = 0 :=
    eq_zero_of_setIntegral_cell_norm_sq_polyEvalVec_eq_zero M K hgrad_int
  obtain ⟨c, hc⟩ := (polyGrad_eq_zero_on_cell_iff_exists_const M K r.1).1 fun x _ ↦ by
    simp [hgrad0]
  rw [hc] at hmean
  simp only [polyEval_C, MeasureTheory.setIntegral_const, smul_eq_mul, ← M.cellMeasure_def K]
    at hmean
  have hc0 : c = 0 := (mul_eq_zero.1 hmean).resolve_left (M.cellMeasure_pos K).ne'
  exact Subtype.ext (by rw [hc, hc0, map_zero, Submodule.coe_zero])

/-- The Riesz-representation map `r ↦ cellPostprocessForm M k K r` from `mvPolySpace d (k + 1)`
into `Module.Dual ℝ (mvPolySpace d (k + 1))` is bijective. -/
theorem bijective_cellPostprocessForm (M : PolyhedralMesh d Ω) (k : ℕ) (K : M.Cell) :
    Function.Bijective
      (cellPostprocessForm M k K :
        mvPolySpace d (k + 1) →ₗ[ℝ] Module.Dual ℝ (mvPolySpace d (k + 1))) := by
  have hinj :
      Function.Injective
        (cellPostprocessForm M k K :
          mvPolySpace d (k + 1) →ₗ[ℝ] Module.Dual ℝ (mvPolySpace d (k + 1))) := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    exact (cellPostprocessForm_self_eq_zero_iff M k K r).1
      (congrArg (fun f : mvPolySpace d (k + 1) →ₗ[ℝ] ℝ ↦ f r) hr)
  have hfin :
      Module.finrank ℝ (mvPolySpace d (k + 1)) =
        Module.finrank ℝ (Module.Dual ℝ (mvPolySpace d (k + 1))) :=
    Subspace.dual_finrank_eq.symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj⟩

/-- Linear isomorphism identifying `mvPolySpace d (k + 1)` with its algebraic dual via
`cellPostprocessForm M k K`. -/
def cellPostprocessFormEquiv (M : PolyhedralMesh d Ω) (k : ℕ) (K : M.Cell) :
    mvPolySpace d (k + 1) ≃ₗ[ℝ] Module.Dual ℝ (mvPolySpace d (k + 1)) :=
  LinearEquiv.ofBijective (cellPostprocessForm M k K) (bijective_cellPostprocessForm M k K)

/-- Evaluation of `cellPostprocessFormEquiv` agrees with `cellPostprocessForm`. -/
@[simp, grind =]
theorem cellPostprocessFormEquiv_apply (M : PolyhedralMesh d Ω) (k : ℕ) (K : M.Cell)
    (r q : mvPolySpace d (k + 1)) :
    cellPostprocessFormEquiv M k K r q = cellPostprocessForm M k K r q :=
  congrArg (fun f : mvPolySpace d (k + 1) →ₗ[ℝ] ℝ ↦ f q)
    (LinearEquiv.ofBijective_apply (f := cellPostprocessForm M k K)
      (hf := bijective_cellPostprocessForm M k K) r)

private def cellPostprocessRHS (M : PolyhedralMesh d Ω) (k : ℕ) (K : M.Cell)
    {wK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {pK : EuclideanSpace ℝ (Fin d) → ℝ}
    (hwK : IntegrableOn wK (M.cell K) volume)
    (hpK : IntegrableOn pK (M.cell K) volume) :
    Module.Dual ℝ (mvPolySpace d (k + 1)) where
  toFun q :=
    ∫ x in M.cell K,
      (⟪wK x, polyEvalVec (polyGrad q.1) x⟫ + pK x * ∫ y in M.cell K, polyEval q.1 y)
  map_add' q₁ q₂ := by
    have hint (q : mvPolySpace d (k + 1)) :
        IntegrableOn
          (fun x ↦ ⟪wK x, polyEvalVec (polyGrad q.1) x⟫ +
            pK x * ∫ y in M.cell K, polyEval q.1 y)
          (M.cell K) volume :=
      (integrableOn_cell_inner_polyEvalVec M K hwK (polyGrad q.1)).add (hpK.mul_const _)
    have hpt :
        (fun x ↦ ⟪wK x, polyEvalVec (polyGrad (q₁ + q₂).1) x⟫ +
            pK x * ∫ y in M.cell K, polyEval (q₁ + q₂).1 y) =
          fun x ↦
            (⟪wK x, polyEvalVec (polyGrad q₁.1) x⟫ +
              pK x * ∫ y in M.cell K, polyEval q₁.1 y) +
            (⟪wK x, polyEvalVec (polyGrad q₂.1) x⟫ +
              pK x * ∫ y in M.cell K, polyEval q₂.1 y) := by
      have hval : polyEval (q₁.1 + q₂.1) = fun y ↦ polyEval q₁.1 y + polyEval q₂.1 y := by
        ext y; simp
      ext x
      rw [Submodule.coe_add, polyGrad_add, polyEvalVec_add, inner_add_right, hval,
        integral_add (integrableOn_cell_polyEval M K q₁.1) (integrableOn_cell_polyEval M K q₂.1)]
      ring
    rw [hpt, integral_add (hint q₁) (hint q₂)]
  map_smul' c q := by
    have hpt :
        (fun x ↦ ⟪wK x, polyEvalVec (polyGrad (c • q).1) x⟫ +
            pK x * ∫ y in M.cell K, polyEval (c • q).1 y) =
          fun x ↦ c * (⟪wK x, polyEvalVec (polyGrad q.1) x⟫ +
            pK x * ∫ y in M.cell K, polyEval q.1 y) := by
      have hval : polyEval (c • q.1) = fun y ↦ c * polyEval q.1 y := by
        ext y; simp
      ext x
      rw [Submodule.coe_smul_of_tower, polyGrad_smul, polyEvalVec_smul, real_inner_smul_right,
        hval, integral_const_mul]
      ring
    rw [hpt, integral_const_mul, RingHom.id_apply, smul_eq_mul]

private lemma cellPostprocessRHS_apply (M : PolyhedralMesh d Ω) (k : ℕ) (K : M.Cell)
    {wK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {pK : EuclideanSpace ℝ (Fin d) → ℝ}
    (hwK : IntegrableOn wK (M.cell K) volume)
    (hpK : IntegrableOn pK (M.cell K) volume) (q : mvPolySpace d (k + 1)) :
    cellPostprocessRHS M k K hwK hpK q =
      (∫ x in M.cell K, ⟪wK x, polyEvalVec (polyGrad q.1) x⟫) +
        (∫ x in M.cell K, pK x) * (∫ x in M.cell K, polyEval q.1 x) :=
  (integral_add (integrableOn_cell_inner_polyEvalVec M K hwK (polyGrad q.1))
    (hpK.mul_const _)).trans (by rw [integral_mul_const])

private lemma cellPostprocessForm_eq_rhs_iff (M : PolyhedralMesh d Ω) (k : ℕ) (K : M.Cell)
    {wK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {pK : EuclideanSpace ℝ (Fin d) → ℝ}
    (hwK : IntegrableOn wK (M.cell K) volume)
    (hpK : IntegrableOn pK (M.cell K) volume) (r : mvPolySpace d (k + 1)) :
    cellPostprocessForm M k K r = cellPostprocessRHS M k K hwK hpK ↔
      (∀ q : mvPolySpace d (k + 1),
        ∫ x in M.cell K, ⟪polyEvalVec (polyGrad r.1) x, polyEvalVec (polyGrad q.1) x⟫ =
          ∫ x in M.cell K, ⟪wK x, polyEvalVec (polyGrad q.1) x⟫) ∧
      ∫ x in M.cell K, polyEval r.1 x = ∫ x in M.cell K, pK x := by
  refine ⟨fun hform ↦ ?_, fun ⟨hgrad, hmean⟩ ↦ LinearMap.ext fun q ↦ ?_⟩
  · let oneP : mvPolySpace d (k + 1) := ⟨1, one_mem_mvPolySpace d (k + 1)⟩
    have hone := congrArg (fun f : mvPolySpace d (k + 1) →ₗ[ℝ] ℝ ↦ f oneP) hform
    rw [cellPostprocessForm_def, cellPostprocessRHS_apply] at hone
    simp only [oneP, polyGrad_one, polyEvalVec_zero, inner_zero_right, integral_zero, zero_add,
      polyEval_one, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
      ← M.cellMeasure_def K] at hone
    have hmean : ∫ x in M.cell K, polyEval r.1 x = ∫ x in M.cell K, pK x :=
      mul_right_cancel₀ (M.cellMeasure_pos K).ne' hone
    refine ⟨fun q ↦ ?_, hmean⟩
    have hq := congrArg (fun f : mvPolySpace d (k + 1) →ₗ[ℝ] ℝ ↦ f q) hform
    rw [cellPostprocessForm_def, cellPostprocessRHS_apply, hmean] at hq
    linarith
  · rw [cellPostprocessForm_def, cellPostprocessRHS_apply, hgrad q, hmean]

/-- **Single-cell pressure postprocessing existence and uniqueness**: for every cell `K : M.Cell`,
integrable vector field `wK` on `M.cell K`, and integrable scalar field `pK` on `M.cell K`, there
exists a unique polynomial `r ∈ mvPolySpace d (k + 1)` matching the gradient projection of `wK`
against all test gradients in `mvPolySpace d (k + 1)` and the cell integral of `pK`. -/
theorem existsUnique_cellPostprocessedPressure (M : PolyhedralMesh d Ω) (k : ℕ) (K : M.Cell)
    {wK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {pK : EuclideanSpace ℝ (Fin d) → ℝ}
    (hwK : IntegrableOn wK (M.cell K) volume)
    (hpK : IntegrableOn pK (M.cell K) volume) :
    ∃! r : mvPolySpace d (k + 1),
      (∀ q : mvPolySpace d (k + 1),
        ∫ x in M.cell K, ⟪polyEvalVec (polyGrad r.1) x, polyEvalVec (polyGrad q.1) x⟫ =
          ∫ x in M.cell K, ⟪wK x, polyEvalVec (polyGrad q.1) x⟫) ∧
      ∫ x in M.cell K, polyEval r.1 x = ∫ x in M.cell K, pK x := by
  simpa only [← cellPostprocessForm_eq_rhs_iff M k K hwK hpK] using
    (bijective_cellPostprocessForm M k K).existsUnique (cellPostprocessRHS M k K hwK hpK)

/-- Single-cell postprocessed scalar polynomial $p_{h,K}^* \in \mathcal{P}_{k+1}(\mathbb{R}^d)$
associated with cellwise integrable data `wK` and `pK`. -/
def cellPostprocessedPressure (M : PolyhedralMesh d Ω) (k : ℕ) (K : M.Cell)
    {wK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {pK : EuclideanSpace ℝ (Fin d) → ℝ}
    (hwK : IntegrableOn wK (M.cell K) volume)
    (hpK : IntegrableOn pK (M.cell K) volume) : mvPolySpace d (k + 1) :=
  (existsUnique_cellPostprocessedPressure M k K hwK hpK).choose

/-- Gradient orthogonality specification of `cellPostprocessedPressure`. -/
theorem cellPostprocessedPressure_grad_spec (M : PolyhedralMesh d Ω) (k : ℕ) (K : M.Cell)
    {wK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {pK : EuclideanSpace ℝ (Fin d) → ℝ}
    (hwK : IntegrableOn wK (M.cell K) volume)
    (hpK : IntegrableOn pK (M.cell K) volume) (q : mvPolySpace d (k + 1)) :
    ∫ x in M.cell K,
        ⟪polyEvalVec (polyGrad (cellPostprocessedPressure M k K hwK hpK).1) x,
          polyEvalVec (polyGrad q.1) x⟫ =
      ∫ x in M.cell K, ⟪wK x, polyEvalVec (polyGrad q.1) x⟫ :=
  (existsUnique_cellPostprocessedPressure M k K hwK hpK).choose_spec.1.1 q

/-- Cell-mean preservation specification of `cellPostprocessedPressure`. -/
@[simp, grind =]
theorem cellPostprocessedPressure_mean_spec (M : PolyhedralMesh d Ω) (k : ℕ) (K : M.Cell)
    {wK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {pK : EuclideanSpace ℝ (Fin d) → ℝ}
    (hwK : IntegrableOn wK (M.cell K) volume)
    (hpK : IntegrableOn pK (M.cell K) volume) :
    ∫ x in M.cell K, polyEval (cellPostprocessedPressure M k K hwK hpK).1 x =
      ∫ x in M.cell K, pK x :=
  (existsUnique_cellPostprocessedPressure M k K hwK hpK).choose_spec.1.2

/-- Uniqueness characterization of `cellPostprocessedPressure`. -/
theorem cellPostprocessedPressure_eq_iff (M : PolyhedralMesh d Ω) (k : ℕ) (K : M.Cell)
    {wK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {pK : EuclideanSpace ℝ (Fin d) → ℝ}
    (hwK : IntegrableOn wK (M.cell K) volume)
    (hpK : IntegrableOn pK (M.cell K) volume) (r : mvPolySpace d (k + 1)) :
    cellPostprocessedPressure M k K hwK hpK = r ↔
      (∀ q : mvPolySpace d (k + 1),
        ∫ x in M.cell K, ⟪polyEvalVec (polyGrad r.1) x, polyEvalVec (polyGrad q.1) x⟫ =
          ∫ x in M.cell K, ⟪wK x, polyEvalVec (polyGrad q.1) x⟫) ∧
      ∫ x in M.cell K, polyEval r.1 x = ∫ x in M.cell K, pK x := by
  refine ⟨?_, fun hr ↦
    ((existsUnique_cellPostprocessedPressure M k K hwK hpK).choose_spec.2 r hr).symm⟩
  rintro rfl
  exact ⟨cellPostprocessedPressure_grad_spec M k K hwK hpK,
    cellPostprocessedPressure_mean_spec M k K hwK hpK⟩

/-- Single-cell exact polynomial reproduction: if `wK` agrees with `∇rExact` on `M.cell K` and `pK`
has the same cell integral as `rExact` on `M.cell K`, then `cellPostprocessedPressure` recovers
`rExact` identically. -/
theorem cellPostprocessedPressure_eq_of_exact (M : PolyhedralMesh d Ω) (k : ℕ) (K : M.Cell)
    {wK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {pK : EuclideanSpace ℝ (Fin d) → ℝ}
    (hwK : IntegrableOn wK (M.cell K) volume)
    (hpK : IntegrableOn pK (M.cell K) volume)
    (rExact : mvPolySpace d (k + 1))
    (hw_eq : ∀ x ∈ M.cell K, wK x = polyEvalVec (polyGrad rExact.1) x)
    (hp_mean : ∫ x in M.cell K, pK x = ∫ x in M.cell K, polyEval rExact.1 x) :
    cellPostprocessedPressure M k K hwK hpK = rExact := by
  rw [cellPostprocessedPressure_eq_iff]
  refine ⟨fun q ↦ ?_, hp_mean.symm⟩
  exact setIntegral_congr_fun (M.measurableSet_cell K) fun x hx ↦ by rw [hw_eq x hx]

/-- Zero cellwise data postprocesses to the zero polynomial. -/
@[simp]
theorem cellPostprocessedPressure_zero (M : PolyhedralMesh d Ω) (k : ℕ) (K : M.Cell)
    (hwK : IntegrableOn (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (M.cell K) volume)
    (hpK : IntegrableOn (0 : EuclideanSpace ℝ (Fin d) → ℝ) (M.cell K) volume) :
    cellPostprocessedPressure M k K hwK hpK = 0 :=
  cellPostprocessedPressure_eq_of_exact M k K hwK hpK 0
    (fun x _ ↦ by simp [show polyGrad (0 : MvPolynomial (Fin d) ℝ) = 0 by ext i; simp])
    (by simp)

/-- Global elementwise postprocessed broken pressure $p_h^* \in W_h^{k+1}$ associated with cellwise
integrable data `w` and `p`. -/
def postprocessedPressure (M : PolyhedralMesh d Ω) (k : ℕ)
    {w : M.Cell → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : M.Cell → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ∀ K, IntegrableOn (w K) (M.cell K) volume)
    (hp : ∀ K, IntegrableOn (p K) (M.cell K) volume) : BrokenScalarSpace M (k + 1) :=
  fun K ↦ cellPostprocessedPressure M k K (hw K) (hp K)

/-- Definitional unfolding of `postprocessedPressure`. -/
theorem postprocessedPressure_def (M : PolyhedralMesh d Ω) (k : ℕ)
    {w : M.Cell → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : M.Cell → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ∀ K, IntegrableOn (w K) (M.cell K) volume)
    (hp : ∀ K, IntegrableOn (p K) (M.cell K) volume) (K : M.Cell) :
    postprocessedPressure M k hw hp K = cellPostprocessedPressure M k K (hw K) (hp K) := by rfl

/-- Cellwise evaluation of `postprocessedPressure` agrees with `cellPostprocessedPressure`. -/
@[simp, grind =]
theorem postprocessedPressure_apply (M : PolyhedralMesh d Ω) (k : ℕ)
    {w : M.Cell → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : M.Cell → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ∀ K, IntegrableOn (w K) (M.cell K) volume)
    (hp : ∀ K, IntegrableOn (p K) (M.cell K) volume) (K : M.Cell) :
    postprocessedPressure M k hw hp K = cellPostprocessedPressure M k K (hw K) (hp K) := by rfl

/-- Cellwise gradient orthogonality specification of `postprocessedPressure`. -/
theorem postprocessedPressure_grad_spec (M : PolyhedralMesh d Ω) (k : ℕ)
    {w : M.Cell → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : M.Cell → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ∀ K, IntegrableOn (w K) (M.cell K) volume)
    (hp : ∀ K, IntegrableOn (p K) (M.cell K) volume)
    (K : M.Cell) (q : mvPolySpace d (k + 1)) :
    ∫ x in M.cell K,
        ⟪evalBrokenVelocity (brokenGrad (postprocessedPressure M k hw hp)) K x,
          polyEvalVec (polyGrad q.1) x⟫ =
      ∫ x in M.cell K, ⟪w K x, polyEvalVec (polyGrad q.1) x⟫ := by
  simp_rw [evalBrokenVelocity_brokenGrad, postprocessedPressure_apply]
  exact cellPostprocessedPressure_grad_spec M k K (hw K) (hp K) q

/-- **Global elementwise pressure postprocessing well-posedness**: for every cellwise integrable
vector field `w` and cellwise integrable scalar field `p` on a conforming polyhedral mesh `M`,
there exists a unique broken polynomial field `pStar : BrokenScalarSpace M (k + 1)` satisfying
cellwise gradient projection orthogonality and cell-mean preservation on every cell `K : M.Cell`. -/
theorem existsUnique_postprocessedPressure (M : PolyhedralMesh d Ω) (k : ℕ)
    {w : M.Cell → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : M.Cell → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ∀ K, IntegrableOn (w K) (M.cell K) volume)
    (hp : ∀ K, IntegrableOn (p K) (M.cell K) volume) :
    ∃! pStar : BrokenScalarSpace M (k + 1), ∀ K : M.Cell,
      (∀ q : mvPolySpace d (k + 1),
        ∫ x in M.cell K,
            ⟪evalBrokenVelocity (brokenGrad pStar) K x, polyEvalVec (polyGrad q.1) x⟫ =
          ∫ x in M.cell K, ⟪w K x, polyEvalVec (polyGrad q.1) x⟫) ∧
      ∫ x in M.cell K, evalBrokenScalar pStar K x = ∫ x in M.cell K, p K x := by
  refine ⟨postprocessedPressure M k hw hp, fun K ↦ ?_, fun pStar hpStar ↦ ?_⟩
  · refine ⟨postprocessedPressure_grad_spec M k hw hp K, ?_⟩
    simp_rw [evalBrokenScalar_def, postprocessedPressure_apply]
    exact cellPostprocessedPressure_mean_spec M k K (hw K) (hp K)
  · refine BrokenScalarSpace.ext fun K ↦ ?_
    rw [postprocessedPressure_apply]
    exact ((cellPostprocessedPressure_eq_iff M k K (hw K) (hp K) (pStar K)).2
      (by simpa only [evalBrokenVelocity_brokenGrad, evalBrokenScalar_def] using hpStar K)).symm

/-- Cellwise mean preservation specification of `postprocessedPressure`. -/
@[simp, grind =]
theorem postprocessedPressure_mean_spec (M : PolyhedralMesh d Ω) (k : ℕ)
    {w : M.Cell → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : M.Cell → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ∀ K, IntegrableOn (w K) (M.cell K) volume)
    (hp : ∀ K, IntegrableOn (p K) (M.cell K) volume) (K : M.Cell) :
    ∫ x in M.cell K, evalBrokenScalar (postprocessedPressure M k hw hp) K x =
      ∫ x in M.cell K, p K x := by
  simp_rw [evalBrokenScalar_def, postprocessedPressure_apply]
  exact cellPostprocessedPressure_mean_spec M k K (hw K) (hp K)

/-- Uniqueness characterization of `postprocessedPressure`. -/
theorem postprocessedPressure_eq_iff (M : PolyhedralMesh d Ω) (k : ℕ)
    {w : M.Cell → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : M.Cell → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ∀ K, IntegrableOn (w K) (M.cell K) volume)
    (hp : ∀ K, IntegrableOn (p K) (M.cell K) volume)
    (pStar : BrokenScalarSpace M (k + 1)) :
    postprocessedPressure M k hw hp = pStar ↔
      ∀ K : M.Cell,
        (∀ q : mvPolySpace d (k + 1),
          ∫ x in M.cell K,
              ⟪evalBrokenVelocity (brokenGrad pStar) K x, polyEvalVec (polyGrad q.1) x⟫ =
            ∫ x in M.cell K, ⟪w K x, polyEvalVec (polyGrad q.1) x⟫) ∧
        ∫ x in M.cell K, evalBrokenScalar pStar K x = ∫ x in M.cell K, p K x := by
  refine ⟨?_, fun hpStar ↦ BrokenScalarSpace.ext fun K ↦ ?_⟩
  · rintro rfl K
    exact ⟨postprocessedPressure_grad_spec M k hw hp K,
      postprocessedPressure_mean_spec M k hw hp K⟩
  · rw [postprocessedPressure_apply, cellPostprocessedPressure_eq_iff]
    simpa only [evalBrokenVelocity_brokenGrad, evalBrokenScalar_def] using hpStar K

/-- **Exact reproduction of broken degree-$(k+1)$ polynomials**: if on every cell `K` the vector
field `w K` agrees with `evalBrokenVelocity (brokenGrad pExact) K` on `M.cell K` and `p K` has the
same cell integral as `evalBrokenScalar pExact K` on `M.cell K`, then `postprocessedPressure`
recovers `pExact` identically. -/
theorem postprocessedPressure_eq_of_exact (M : PolyhedralMesh d Ω) (k : ℕ)
    {w : M.Cell → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : M.Cell → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ∀ K, IntegrableOn (w K) (M.cell K) volume)
    (hp : ∀ K, IntegrableOn (p K) (M.cell K) volume)
    (pExact : BrokenScalarSpace M (k + 1))
    (hw_eq : ∀ K : M.Cell, ∀ x ∈ M.cell K,
      w K x = evalBrokenVelocity (brokenGrad pExact) K x)
    (hp_mean : ∀ K : M.Cell,
      ∫ x in M.cell K, p K x = ∫ x in M.cell K, evalBrokenScalar pExact K x) :
    postprocessedPressure M k hw hp = pExact := by
  refine BrokenScalarSpace.ext fun K ↦ ?_
  rw [postprocessedPressure_apply]
  exact cellPostprocessedPressure_eq_of_exact M k K (hw K) (hp K) (pExact K)
    (fun x hx ↦ by simpa only [evalBrokenVelocity_brokenGrad] using hw_eq K x hx)
    (by simpa only [evalBrokenScalar_def] using hp_mean K)

/-- Zero global data postprocesses to the zero broken scalar polynomial field. -/
@[simp]
theorem postprocessedPressure_zero (M : PolyhedralMesh d Ω) (k : ℕ)
    (hw : ∀ K, IntegrableOn
      ((0 : M.Cell → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) K) (M.cell K) volume)
    (hp : ∀ K, IntegrableOn ((0 : M.Cell → EuclideanSpace ℝ (Fin d) → ℝ) K) (M.cell K) volume) :
    postprocessedPressure M k hw hp = 0 :=
  postprocessedPressure_eq_of_exact M k hw hp 0 (fun _ _ _ ↦ by simp) (fun _ ↦ by simp)

end Postprocessing

/-! ### 2. Homogeneous-Dirichlet and Mixed-Dirichlet Skeleton Rigidity -/

section SkeletonRigidity

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- If a broken scalar field `ph` is cellwise constant with constants `c K` and its cellwise traces
match a single-valued facet field `phat` on every facet `F ∈ M.cellFaces K`, then `c K = c L`
whenever `L` is reachable from `K` along a finite chain of shared interior facets (`M.AdjInt`). -/
theorem brokenScalar_const_eq_along_reflTransGen_adjInt
    {M : PolyhedralMesh d Ω} {k : ℕ} {ph : BrokenScalarSpace M k}
    {c : M.Cell → ℝ} (hc : ∀ K : M.Cell, (ph K).1 = MvPolynomial.C (c K))
    {phat : M.Face → EuclideanSpace ℝ (Fin d) → ℝ}
    (htrace : ∀ K : M.Cell, ∀ F ∈ M.cellFaces K, ∀ y ∈ M.face F,
      evalBrokenScalar ph K y = phat F y)
    {K L : M.Cell} (hreach : Relation.ReflTransGen M.AdjInt K L) :
    c K = c L := by
  induction hreach with
  | refl => rfl
  | @tail A B _ hAB ih =>
    obtain ⟨_, F, _, hFA, hFB⟩ := M.adjInt_iff.1 hAB
    obtain ⟨y₀, hy₀⟩ := M.face_nonempty F
    have hA : c A = phat F y₀ := by
      have ht := htrace A F hFA y₀ hy₀
      rw [evalBrokenScalar_def, hc A, polyEval_C] at ht
      exact ht
    have hB : c B = phat F y₀ := by
      have ht := htrace B F hFB y₀ hy₀
      rw [evalBrokenScalar_def, hc B, polyEval_C] at ht
      exact ht
    exact ih.trans (hA.trans hB.symm)

/-- **Mixed-Dirichlet skeleton rigidity**: if `ph : BrokenScalarSpace M k` has vanishing broken
gradient on every cell, its cellwise facet traces agree with a single-valued facet polynomial
family `phat : ∀ F : M.Face, restrictedPolySpace d k (M.face F)`, `phat` vanishes on a set of
Dirichlet facets `dirFaces`, and every cell `K₀` reaches via interior-facet adjacency some cell
`Kb` incident to `dirFaces`, then `ph = 0` and `phat = 0`. -/
theorem eq_zero_of_brokenGrad_eq_zero_and_dirichlet_reachable
    {M : PolyhedralMesh d Ω} {k : ℕ}
    {ph : BrokenScalarSpace M k}
    {phat : ∀ F : M.Face, restrictedPolySpace d k (M.face F)}
    {dirFaces : Finset M.Face}
    (hdir : ∀ F ∈ dirFaces, phat F = 0)
    (hreach : ∀ K₀ : M.Cell, ∃ Kb : M.Cell,
      Relation.ReflTransGen M.AdjInt K₀ Kb ∧ ∃ F ∈ dirFaces, F ∈ M.cellFaces Kb)
    (hgrad : ∀ K : M.Cell, ∀ x ∈ M.cell K, evalBrokenVelocity (brokenGrad ph) K x = 0)
    (htrace : ∀ K : M.Cell, ∀ F ∈ M.cellFaces K, ∀ y ∈ M.face F,
      evalBrokenScalar ph K y = extendFaceFun (phat F).1 y) :
    ph = 0 ∧ phat = 0 := by
  have hex : ∀ K : M.Cell, ∃ c : ℝ, (ph K).1 = MvPolynomial.C c := fun K ↦
    (polyGrad_eq_zero_on_cell_iff_exists_const M K (ph K).1).1 fun x hx ↦ by
      simpa only [evalBrokenVelocity_brokenGrad] using hgrad K x hx
  choose c hc using hex
  have hc0 : ∀ K₀ : M.Cell, c K₀ = 0 := fun K₀ ↦ by
    obtain ⟨Kb, hchain, Fb, hFb_dir, hFb_Kb⟩ := hreach K₀
    have hK₀_eq : c K₀ = c Kb :=
      brokenScalar_const_eq_along_reflTransGen_adjInt hc htrace hchain
    obtain ⟨yb, hyb⟩ := M.face_nonempty Fb
    have hKb : c Kb = 0 := by
      have ht := htrace Kb Fb hFb_Kb yb hyb
      rw [evalBrokenScalar_def, hc Kb, polyEval_C, extendFaceFun_of_mem _ hyb, hdir Fb hFb_dir,
        Submodule.coe_zero, Pi.zero_apply] at ht
      exact ht
    exact hK₀_eq.trans hKb
  have hph0 : ph = 0 := BrokenScalarSpace.ext fun K ↦
    Subtype.ext (by rw [hc K, hc0 K, map_zero, BrokenScalarSpace.zero_apply, Submodule.coe_zero])
  refine ⟨hph0, funext fun F ↦ Subtype.ext (funext fun ⟨y, hy⟩ ↦ ?_)⟩
  have ht := htrace (M.faceCell F) F (M.mem_cellFaces_faceCell F) y hy
  rw [hph0, evalBrokenScalar_zero, extendFaceFun_of_mem _ hy] at ht
  exact ht.symm

/-- **Homogeneous-Dirichlet skeleton rigidity**: if `ph : BrokenScalarSpace M k` has vanishing
broken gradient on every cell and its cellwise facet traces agree with `phat : SkeletonSpace M k`
on every cell-facet pair, then `ph = 0` and `phat = 0`. -/
theorem eq_zero_of_brokenGrad_eq_zero_and_trace_eq_skeleton
    {M : PolyhedralMesh d Ω} {k : ℕ}
    {ph : BrokenScalarSpace M k} {phat : SkeletonSpace M k}
    (hgrad : ∀ K : M.Cell, ∀ x ∈ M.cell K, evalBrokenVelocity (brokenGrad ph) K x = 0)
    (htrace : ∀ K : M.Cell, ∀ F ∈ M.cellFaces K, ∀ y ∈ M.face F,
      evalBrokenScalar ph K y = evalSkeleton phat F y) :
    ph = 0 ∧ phat = 0 := by
  have hzero := eq_zero_of_brokenGrad_eq_zero_and_dirichlet_reachable
    (ph := ph) (phat := phat.1) (dirFaces := M.bdryFaces)
    (fun F hF ↦ apply_eq_zero_of_mem_bdryFaces phat hF)
    M.exists_bdryFace_reachable
    hgrad
    (fun K F hFK y hy ↦ (htrace K F hFK y hy).trans (evalSkeleton_def phat F y))
  exact ⟨hzero.1, Subtype.ext hzero.2⟩

/-- **Pure-Neumann sharpness of Dirichlet reachability**: when `dirFaces = ∅`, every conforming
polyhedral mesh admits a nonzero gradient-free broken scalar field `ph` and nonzero compatible
facet polynomial trace `phat` vanishing vacuously on `dirFaces`. -/
theorem exists_nonzero_of_empty_dirFaces (M : PolyhedralMesh d Ω) (k : ℕ) :
    ∃ (ph : BrokenScalarSpace M k) (phat : ∀ F : M.Face, restrictedPolySpace d k (M.face F)),
      (∀ F ∈ (∅ : Finset M.Face), phat F = 0) ∧
      (∀ K : M.Cell, ∀ x ∈ M.cell K, evalBrokenVelocity (brokenGrad ph) K x = 0) ∧
      (∀ K : M.Cell, ∀ F ∈ M.cellFaces K, ∀ y ∈ M.face F,
        evalBrokenScalar ph K y = extendFaceFun (phat F).1 y) ∧
      ph ≠ 0 ∧ phat ≠ 0 := by
  let oneP : mvPolySpace d k := ⟨1, one_mem_mvPolySpace d k⟩
  let ph : BrokenScalarSpace M k := fun _ ↦ oneP
  let phat : ∀ F : M.Face, restrictedPolySpace d k (M.face F) :=
    fun F ↦ polyRestrictTo d k (M.face F) oneP
  refine ⟨ph, phat, by simp, fun K x _ ↦ ?_, fun K F _ y hy ↦ ?_, ?_, ?_⟩
  · rw [evalBrokenVelocity_brokenGrad]
    simp [ph, oneP, polyGrad_one]
  · rw [evalBrokenScalar_def, extendFaceFun_of_mem _ hy, coe_polyRestrictTo_apply]
  · obtain ⟨K₀⟩ := M.cellNonempty
    obtain ⟨x₀, _⟩ := M.cell_nonempty K₀
    intro h0
    have heval := congrArg (fun w : BrokenScalarSpace M k ↦ evalBrokenScalar w K₀ x₀) h0
    rw [evalBrokenScalar_def, evalBrokenScalar_zero] at heval
    simp [ph, oneP] at heval
  · obtain ⟨F₀, _⟩ := M.bdryFaces_nonempty
    obtain ⟨y₀, hy₀⟩ := M.face_nonempty F₀
    intro h0
    have heval :=
      congrFun (congrArg Subtype.val (congrFun h0 F₀)) ⟨y₀, hy₀⟩
    simp [phat, oneP] at heval

end SkeletonRigidity

end PaperLib.HybridizableDG
