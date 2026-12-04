module

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.MixedSpaces
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Mixed-Poisson Equilibrated Flux Uniqueness and Weighted Energy Minimization

This module proves uniqueness and weighted $A^{-1}$-energy minimization for mixed Raviart–Thomas
equilibrated fluxes on $(\sigma, Q)$-conforming simplicial meshes `IsConformingMesh Ω mesh σ Q`
with symmetric uniformly elliptic tensor weights `A`:

1. **Divergence projection characterization (`mixedPoissonFlux_div_eq_brokenPolyL2Proj`)**: if
   `σh ∈ conformingRTSubmodule hmesh k` satisfies `(div σh, v) = (f, v)` on
   `brokenPolyL2Submodule hmesh k`, then `div σh = brokenPolyL2Proj hmesh k f`.
2. **Weighted $A^{-1}$-energy minimization (`mixedPoissonFlux_energy_min_of_div_eq`)**: any
   stationary equilibrated flux `σh` solving `(A⁻¹ σh, q) = (rh, div q)` minimizes
   `∫_Ω ‖A^{-1/2} q‖²` over all `q ∈ conformingRTSubmodule hmesh k` with `div q = div σh`.
3. **Flux uniqueness (`mixedPoissonFlux_unique`)**: the flux component `σh` of a mixed-Poisson
   solution on `conformingRTSubmodule hmesh k × brokenPolyL2Submodule hmesh k` is unique.
4. **Nondegenerate witness (`exists_mixedSpaces_nondegenerate_witness`)**: explicit mixed
   Raviart–Thomas equilibrated flux solution on `refSimplex 2` demonstrating nontrivial
   divergence, nonvanishing flux, uniqueness, and strict energy minimization.

## Main declarations

* `FiniteElement.mixedPoissonFlux_div_eq_brokenPolyL2Proj`,
  `FiniteElement.mixedPoissonFlux_energy_min_of_div_eq`,
  `FiniteElement.mixedPoissonFlux_unique`,
  `FiniteElement.exists_mixedSpaces_nondegenerate_witness`.
-/

public section

noncomputable section

namespace FiniteElement

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped Gradient InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

private lemma inner_toEuclideanLin_apply_eq_symm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hsymm : A.IsSymm) (y z : Euc[d]) :
    ⟪Matrix.toEuclideanLin A y, z⟫_ℝ = ⟪y, Matrix.toEuclideanLin A z⟫_ℝ := by
  calc ⟪Matrix.toEuclideanLin A y, z⟫_ℝ
      = ⟪(Matrix.toEuclideanCLM (𝕜 := ℝ) A) y, z⟫_ℝ := rfl
    _ = ⟪y, (Matrix.toEuclideanCLM (𝕜 := ℝ) A).adjoint z⟫_ℝ :=
      (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
    _ = ⟪y, Matrix.toEuclideanLin A z⟫_ℝ := by
      rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial, hsymm.eq]
      rfl

private lemma inner_toEuclideanLin_self_eq_toQuadraticForm' {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (u : Euc[d]) :
    ⟪Matrix.toEuclideanLin A u, u⟫_ℝ = A.toQuadraticForm' u := by
  simp [Matrix.toQuadraticForm'_apply, Matrix.toEuclideanLin, PiLp.inner_apply, dotProduct,
    Matrix.mulVec]

private lemma inner_toEuclideanLin_sqrt_inv {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (u v : Euc[d]) :
    ⟪Matrix.toEuclideanLin (CFC.sqrt A⁻¹) u,
        Matrix.toEuclideanLin (CFC.sqrt A⁻¹) v⟫_ℝ =
      ⟪Matrix.toEuclideanLin A⁻¹ u, v⟫_ℝ := by
  have hpos_inv : A⁻¹.PosDef := hA.inv
  have hsqrt_symm : (CFC.sqrt A⁻¹)ᵀ = CFC.sqrt A⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A⁻¹)).isHermitian.eq
  have hsq : CFC.sqrt A⁻¹ * CFC.sqrt A⁻¹ = A⁻¹ :=
    CFC.sqrt_mul_sqrt_self A⁻¹ hpos_inv.posSemidef.nonneg
  calc ⟪Matrix.toEuclideanLin (CFC.sqrt A⁻¹) u,
        Matrix.toEuclideanLin (CFC.sqrt A⁻¹) v⟫_ℝ
      = ⟪(Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A⁻¹)) u,
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A⁻¹)) v⟫_ℝ := rfl
    _ = ⟪(Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A⁻¹)).adjoint
          ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A⁻¹)) u), v⟫_ℝ :=
        (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    _ = ⟪Matrix.toEuclideanLin ((CFC.sqrt A⁻¹)ᵀ * CFC.sqrt A⁻¹) u, v⟫_ℝ := by
        rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply]
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    _ = ⟪Matrix.toEuclideanLin A⁻¹ u, v⟫_ℝ := by rw [hsqrt_symm, hsq]

private lemma norm_sq_toEuclideanLin_sqrt_inv {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (u : Euc[d]) :
    ‖Matrix.toEuclideanLin (CFC.sqrt A⁻¹) u‖ ^ 2 = ⟪Matrix.toEuclideanLin A⁻¹ u, u⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_sqrt_inv hA]

private lemma integrableOn_toEuclideanLin_inv_inner {d : ℕ} {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    {A : Euc[d] → Matrix (Fin d) (Fin d) ℝ} {κm κM : ℝ}
    (hA : TauCeti.PDE.UniformlyEllipticOn Ω A κm κM)
    (hsymm : ∀ x ∈ Ω, (A x).IsSymm)
    (hmeas : AEStronglyMeasurable A (volume.restrict Ω))
    (u v : Lp Euc[d] 2 (volume.restrict Ω)) :
    IntegrableOn (fun x ↦ ⟪Matrix.toEuclideanLin (A x)⁻¹ ((u : Euc[d] → Euc[d]) x),
      (v : Euc[d] → Euc[d]) x⟫_ℝ) Ω volume := by
  have hmeas_inv : AEStronglyMeasurable (fun x ↦ (A x)⁻¹) (volume.restrict Ω) := by
    have heq : (fun x ↦ (A x)⁻¹) = fun x ↦ (Ring.inverse (A x).det) • (A x).adjugate := by
      ext x; rw [Matrix.inv_def]
    rw [heq]
    have hdet : AEStronglyMeasurable (fun x ↦ Ring.inverse (A x).det) (volume.restrict Ω) := by
      simp_rw [Ring.inverse_eq_inv']
      have hdet0 : AEStronglyMeasurable (fun x ↦ (A x).det) (volume.restrict Ω) :=
        Continuous.comp_aestronglyMeasurable (by fun_prop) hmeas
      exact (measurable_inv.comp_aemeasurable hdet0.aemeasurable).aestronglyMeasurable
    have hadj : AEStronglyMeasurable (fun x ↦ (A x).adjugate) (volume.restrict Ω) :=
      Continuous.comp_aestronglyMeasurable (by fun_prop) hmeas
    exact hdet.smul hadj
  have haes : AEStronglyMeasurable
      (fun x ↦ ⟪Matrix.toEuclideanLin (A x)⁻¹ ((u : Euc[d] → Euc[d]) x),
        (v : Euc[d] → Euc[d]) x⟫_ℝ) (volume.restrict Ω) := by
    have hlin : AEStronglyMeasurable
        (fun x ↦ Matrix.toEuclideanLin (A x)⁻¹ ((u : Euc[d] → Euc[d]) x))
        (volume.restrict Ω) := by
      have hclm : AEStronglyMeasurable (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A x)⁻¹)
          (volume.restrict Ω) :=
        Matrix.continuous_toEuclideanCLM.comp_aestronglyMeasurable hmeas_inv
      have hpair : AEStronglyMeasurable
          (fun x ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) (A x)⁻¹, (u : Euc[d] → Euc[d]) x))
          (volume.restrict Ω) :=
        hclm.prodMk (Lp.memLp u).aestronglyMeasurable
      simpa [Matrix.toEuclideanCLM_apply] using
        (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable hpair
    exact hlin.inner (Lp.memLp v).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂volume.restrict Ω,
      ‖⟪Matrix.toEuclideanLin (A x)⁻¹ ((u : Euc[d] → Euc[d]) x),
          (v : Euc[d] → Euc[d]) x⟫_ℝ‖ ≤
        κm⁻¹ * (‖(u : Euc[d] → Euc[d]) x‖ * ‖(v : Euc[d] → Euc[d]) x‖) := by
    filter_upwards [ae_restrict_mem hmesh.isOpen.measurableSet] with x hx
    have hpos : (A x).PosDef := hA.posDef hx (hsymm x hx)
    let w : Euc[d] := Matrix.toEuclideanLin (A x)⁻¹ ((u : Euc[d] → Euc[d]) x)
    have hAw : Matrix.toEuclideanLin (A x) w = (u : Euc[d] → Euc[d]) x := by
      simpa [w, Matrix.toEuclideanCLM_apply] using
        Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hpos.det_pos.ne'
          ((u : Euc[d] → Euc[d]) x)
    have hlow : κm * ‖w‖ ^ 2 ≤ ‖w‖ * ‖(u : Euc[d] → Euc[d]) x‖ := by
      calc κm * ‖w‖ ^ 2 ≤ (A x).toQuadraticForm' w := hA.lower_bound hx w
        _ = ⟪Matrix.toEuclideanLin (A x) w, w⟫_ℝ :=
          (inner_toEuclideanLin_self_eq_toQuadraticForm' (A x) w).symm
        _ = ⟪(u : Euc[d] → Euc[d]) x, w⟫_ℝ := by rw [hAw]
        _ = ⟪w, (u : Euc[d] → Euc[d]) x⟫_ℝ := real_inner_comm _ _
        _ ≤ ‖w‖ * ‖(u : Euc[d] → Euc[d]) x‖ := real_inner_le_norm _ _
    have hw_le : ‖w‖ ≤ κm⁻¹ * ‖(u : Euc[d] → Euc[d]) x‖ := by
      by_cases hw0 : ‖w‖ = 0
      · have hκ := hA.pos; rw [hw0]; positivity
      · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
        have h1 : κm * ‖w‖ ≤ ‖(u : Euc[d] → Euc[d]) x‖ := by nlinarith
        exact (le_inv_mul_iff₀ hA.pos).mpr (by linarith)
    calc ‖⟪w, (v : Euc[d] → Euc[d]) x⟫_ℝ‖
        ≤ ‖w‖ * ‖(v : Euc[d] → Euc[d]) x‖ := abs_real_inner_le_norm _ _
      _ ≤ (κm⁻¹ * ‖(u : Euc[d] → Euc[d]) x‖) * ‖(v : Euc[d] → Euc[d]) x‖ :=
          mul_le_mul_of_nonneg_right hw_le (norm_nonneg _)
      _ = κm⁻¹ * (‖(u : Euc[d] → Euc[d]) x‖ * ‖(v : Euc[d] → Euc[d]) x‖) := by ring
  have hint_prod : Integrable (fun x ↦ κm⁻¹ * (‖(u : Euc[d] → Euc[d]) x‖ *
      ‖(v : Euc[d] → Euc[d]) x‖)) (volume.restrict Ω) :=
    ((Lp.memLp u).norm.integrable_mul (Lp.memLp v).norm).const_mul κm⁻¹
  exact hint_prod.mono haes (hbound.mono fun x hx ↦ by
    rwa [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hA.pos.le)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)))])

section MixedPoissonEquilibratedFlux

variable {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

/-- If `σh ∈ conformingRTSubmodule hmesh k` satisfies `(div σh, v) = (f, v)` for all broken
degree-`≤ k` polynomials `v`, then `div σh = brokenPolyL2Proj hmesh k f`. -/
theorem mixedPoissonFlux_div_eq_brokenPolyL2Proj [NeZero d]
    (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    {σh : SobolevDiv.HDiv volume ⟨Ω, hmesh.isOpen⟩}
    (hσ : σh ∈ conformingRTSubmodule hmesh k) (f : Lp ℝ 2 (volume.restrict Ω))
    (hdiv : ∀ v ∈ brokenPolyL2Submodule hmesh k, ⟪SobolevDiv.HDiv.div σh, v⟫_ℝ = ⟪f, v⟫_ℝ) :
    SobolevDiv.HDiv.div σh = brokenPolyL2Proj hmesh k f := by
  refine brokenPolyL2Proj_unique hmesh
    (div_mem_brokenPolyL2Submodule_of_mem_conformingRTSubmodule hmesh hσ) fun v hv ↦ ?_
  rw [inner_sub_left, hdiv v hv, sub_self]

/-- **Weighted $A^{-1}$-energy minimization**: any mixed-Poisson equilibrated flux `σh` satisfying
`(A⁻¹ σh, q) = (rh, div q)` minimizes `∫_Ω ‖A^{-1/2} q‖²` among all
`q ∈ conformingRTSubmodule hmesh k` having the same divergence `div q = div σh`. -/
theorem mixedPoissonFlux_energy_min_of_div_eq [NeZero d]
    (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    {A : Euc[d] → Matrix (Fin d) (Fin d) ℝ} {κm κM : ℝ}
    (hA : TauCeti.PDE.UniformlyEllipticOn Ω A κm κM)
    (hsymm : ∀ x ∈ Ω, (A x).IsSymm)
    (hmeas : AEStronglyMeasurable A (volume.restrict Ω))
    {σh : SobolevDiv.HDiv volume ⟨Ω, hmesh.isOpen⟩}
    (hσ : σh ∈ conformingRTSubmodule hmesh k)
    {rh : Lp ℝ 2 (volume.restrict Ω)}
    (hstat : ∀ q ∈ conformingRTSubmodule hmesh k,
      ∫ x in Ω, ⟪Matrix.toEuclideanLin (A x)⁻¹
          ((SobolevDiv.HDiv.field σh : Euc[d] → Euc[d]) x),
          (SobolevDiv.HDiv.field q : Euc[d] → Euc[d]) x⟫_ℝ =
        ⟪rh, SobolevDiv.HDiv.div q⟫_ℝ)
    {q : SobolevDiv.HDiv volume ⟨Ω, hmesh.isOpen⟩}
    (hq : q ∈ conformingRTSubmodule hmesh k)
    (hdiv_eq : SobolevDiv.HDiv.div q = SobolevDiv.HDiv.div σh) :
    ∫ x in Ω, ‖Matrix.toEuclideanLin (CFC.sqrt (A x)⁻¹)
        ((SobolevDiv.HDiv.field σh : Euc[d] → Euc[d]) x)‖ ^ 2 ≤
      ∫ x in Ω, ‖Matrix.toEuclideanLin (CFC.sqrt (A x)⁻¹)
        ((SobolevDiv.HDiv.field q : Euc[d] → Euc[d]) x)‖ ^ 2 := by
  let δ := q - σh
  have hδ : δ ∈ conformingRTSubmodule hmesh k := Submodule.sub_mem _ hq hσ
  have hδ_div : SobolevDiv.HDiv.div δ = 0 := by
    change SobolevDiv.HDiv.divL (q - σh) = 0
    rw [map_sub, sub_eq_zero]
    exact hdiv_eq
  have horth : ∫ x in Ω, ⟪Matrix.toEuclideanLin (A x)⁻¹
      ((SobolevDiv.HDiv.field σh : Euc[d] → Euc[d]) x),
      (SobolevDiv.HDiv.field δ : Euc[d] → Euc[d]) x⟫_ℝ = 0 := by
    rw [hstat δ hδ, hδ_div, inner_zero_right]
  have hfield_q : (SobolevDiv.HDiv.field q : Euc[d] → Euc[d]) =ᵐ[volume.restrict Ω]
      fun x ↦ (SobolevDiv.HDiv.field σh : Euc[d] → Euc[d]) x +
        (SobolevDiv.HDiv.field δ : Euc[d] → Euc[d]) x := by
    have heq : SobolevDiv.HDiv.field q =
        SobolevDiv.HDiv.field σh + SobolevDiv.HDiv.field δ := by
      change SobolevDiv.HDiv.fieldL q =
        SobolevDiv.HDiv.fieldL σh + SobolevDiv.HDiv.fieldL (q - σh)
      rw [map_sub]; abel
    rw [heq]
    exact Lp.coeFn_add _ _
  have hint_σ := integrableOn_toEuclideanLin_inv_inner hmesh hA hsymm hmeas
    (SobolevDiv.HDiv.field σh) (SobolevDiv.HDiv.field σh)
  have hint_δ := integrableOn_toEuclideanLin_inv_inner hmesh hA hsymm hmeas
    (SobolevDiv.HDiv.field δ) (SobolevDiv.HDiv.field δ)
  have hint_σδ := integrableOn_toEuclideanLin_inv_inner hmesh hA hsymm hmeas
    (SobolevDiv.HDiv.field σh) (SobolevDiv.HDiv.field δ)
  have hcongr_σ :
      ∫ x in Ω, ‖Matrix.toEuclideanLin (CFC.sqrt (A x)⁻¹)
          ((SobolevDiv.HDiv.field σh : Euc[d] → Euc[d]) x)‖ ^ 2 =
        ∫ x in Ω, ⟪Matrix.toEuclideanLin (A x)⁻¹
            ((SobolevDiv.HDiv.field σh : Euc[d] → Euc[d]) x),
            (SobolevDiv.HDiv.field σh : Euc[d] → Euc[d]) x⟫_ℝ :=
    setIntegral_congr_fun hmesh.isOpen.measurableSet fun x hx ↦
      norm_sq_toEuclideanLin_sqrt_inv (hA.posDef hx (hsymm x hx)) _
  have hcongr_q :
      ∫ x in Ω, ‖Matrix.toEuclideanLin (CFC.sqrt (A x)⁻¹)
          ((SobolevDiv.HDiv.field q : Euc[d] → Euc[d]) x)‖ ^ 2 =
        ∫ x in Ω, ⟪Matrix.toEuclideanLin (A x)⁻¹
            ((SobolevDiv.HDiv.field q : Euc[d] → Euc[d]) x),
            (SobolevDiv.HDiv.field q : Euc[d] → Euc[d]) x⟫_ℝ :=
    setIntegral_congr_fun hmesh.isOpen.measurableSet fun x hx ↦
      norm_sq_toEuclideanLin_sqrt_inv (hA.posDef hx (hsymm x hx)) _
  have hexp :
      ∫ x in Ω, ⟪Matrix.toEuclideanLin (A x)⁻¹
          ((SobolevDiv.HDiv.field q : Euc[d] → Euc[d]) x),
          (SobolevDiv.HDiv.field q : Euc[d] → Euc[d]) x⟫_ℝ =
        (∫ x in Ω, ⟪Matrix.toEuclideanLin (A x)⁻¹
            ((SobolevDiv.HDiv.field σh : Euc[d] → Euc[d]) x),
            (SobolevDiv.HDiv.field σh : Euc[d] → Euc[d]) x⟫_ℝ) +
        (2 : ℝ) * (∫ x in Ω, ⟪Matrix.toEuclideanLin (A x)⁻¹
            ((SobolevDiv.HDiv.field σh : Euc[d] → Euc[d]) x),
            (SobolevDiv.HDiv.field δ : Euc[d] → Euc[d]) x⟫_ℝ) +
        (∫ x in Ω, ⟪Matrix.toEuclideanLin (A x)⁻¹
            ((SobolevDiv.HDiv.field δ : Euc[d] → Euc[d]) x),
            (SobolevDiv.HDiv.field δ : Euc[d] → Euc[d]) x⟫_ℝ) := by
    have hsym_cross : ∀ x ∈ Ω,
        ⟪Matrix.toEuclideanLin (A x)⁻¹ ((SobolevDiv.HDiv.field δ : Euc[d] → Euc[d]) x),
          (SobolevDiv.HDiv.field σh : Euc[d] → Euc[d]) x⟫_ℝ =
        ⟪Matrix.toEuclideanLin (A x)⁻¹ ((SobolevDiv.HDiv.field σh : Euc[d] → Euc[d]) x),
          (SobolevDiv.HDiv.field δ : Euc[d] → Euc[d]) x⟫_ℝ := fun x hx ↦ by
      have hpos : (A x).PosDef := hA.posDef hx (hsymm x hx)
      rw [← inner_toEuclideanLin_sqrt_inv hpos, real_inner_comm, inner_toEuclideanLin_sqrt_inv hpos]
    have hpt :
        ∫ x in Ω, ⟪Matrix.toEuclideanLin (A x)⁻¹
            ((SobolevDiv.HDiv.field q : Euc[d] → Euc[d]) x),
            (SobolevDiv.HDiv.field q : Euc[d] → Euc[d]) x⟫_ℝ =
        ∫ x in Ω, (⟪Matrix.toEuclideanLin (A x)⁻¹
            ((SobolevDiv.HDiv.field σh : Euc[d] → Euc[d]) x),
            (SobolevDiv.HDiv.field σh : Euc[d] → Euc[d]) x⟫_ℝ +
          2 * ⟪Matrix.toEuclideanLin (A x)⁻¹
            ((SobolevDiv.HDiv.field σh : Euc[d] → Euc[d]) x),
            (SobolevDiv.HDiv.field δ : Euc[d] → Euc[d]) x⟫_ℝ +
          ⟪Matrix.toEuclideanLin (A x)⁻¹
            ((SobolevDiv.HDiv.field δ : Euc[d] → Euc[d]) x),
            (SobolevDiv.HDiv.field δ : Euc[d] → Euc[d]) x⟫_ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [hfield_q, ae_restrict_mem hmesh.isOpen.measurableSet] with x hqx hx
      rw [hqx, map_add, inner_add_left, inner_add_right, inner_add_right, hsym_cross x hx]
      ring
    have hint12 : Integrable (fun x ↦
        ⟪Matrix.toEuclideanLin (A x)⁻¹
            ((SobolevDiv.HDiv.field σh : Euc[d] → Euc[d]) x),
            (SobolevDiv.HDiv.field σh : Euc[d] → Euc[d]) x⟫_ℝ +
          2 * ⟪Matrix.toEuclideanLin (A x)⁻¹
            ((SobolevDiv.HDiv.field σh : Euc[d] → Euc[d]) x),
            (SobolevDiv.HDiv.field δ : Euc[d] → Euc[d]) x⟫_ℝ) (volume.restrict Ω) :=
      hint_σ.add (hint_σδ.const_mul 2)
    rw [hpt, integral_add hint12 hint_δ, integral_add hint_σ (hint_σδ.const_mul 2),
      integral_const_mul]
  have hnonneg : 0 ≤ ∫ x in Ω, ⟪Matrix.toEuclideanLin (A x)⁻¹
      ((SobolevDiv.HDiv.field δ : Euc[d] → Euc[d]) x),
      (SobolevDiv.HDiv.field δ : Euc[d] → Euc[d]) x⟫_ℝ := by
    refine setIntegral_nonneg hmesh.isOpen.measurableSet fun x hx ↦ ?_
    rw [← norm_sq_toEuclideanLin_sqrt_inv (hA.posDef hx (hsymm x hx))]
    exact sq_nonneg _
  rw [hcongr_σ, hcongr_q, hexp, horth, mul_zero, add_zero]
  linarith

/-- **Uniqueness of the mixed-Poisson equilibrated flux**: if `(σ₁, r₁)` and `(σ₂, r₂)` both
solve the mixed finite element problem on
`conformingRTSubmodule hmesh k × brokenPolyL2Submodule hmesh k`, then `σ₁ = σ₂`. -/
theorem mixedPoissonFlux_unique [NeZero d]
    (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    {A : Euc[d] → Matrix (Fin d) (Fin d) ℝ} {κm κM : ℝ}
    (hA : TauCeti.PDE.UniformlyEllipticOn Ω A κm κM)
    (hsymm : ∀ x ∈ Ω, (A x).IsSymm)
    (hmeas : AEStronglyMeasurable A (volume.restrict Ω))
    (f : Lp ℝ 2 (volume.restrict Ω))
    {σ₁ σ₂ : SobolevDiv.HDiv volume ⟨Ω, hmesh.isOpen⟩}
    (hσ₁ : σ₁ ∈ conformingRTSubmodule hmesh k) (hσ₂ : σ₂ ∈ conformingRTSubmodule hmesh k)
    {r₁ r₂ : Lp ℝ 2 (volume.restrict Ω)}
    (hstat₁ : ∀ q ∈ conformingRTSubmodule hmesh k,
      ∫ x in Ω, ⟪Matrix.toEuclideanLin (A x)⁻¹
          ((SobolevDiv.HDiv.field σ₁ : Euc[d] → Euc[d]) x),
          (SobolevDiv.HDiv.field q : Euc[d] → Euc[d]) x⟫_ℝ =
        ⟪r₁, SobolevDiv.HDiv.div q⟫_ℝ)
    (hstat₂ : ∀ q ∈ conformingRTSubmodule hmesh k,
      ∫ x in Ω, ⟪Matrix.toEuclideanLin (A x)⁻¹
          ((SobolevDiv.HDiv.field σ₂ : Euc[d] → Euc[d]) x),
          (SobolevDiv.HDiv.field q : Euc[d] → Euc[d]) x⟫_ℝ =
        ⟪r₂, SobolevDiv.HDiv.div q⟫_ℝ)
    (hdiv₁ : ∀ v ∈ brokenPolyL2Submodule hmesh k, ⟪SobolevDiv.HDiv.div σ₁, v⟫_ℝ = ⟪f, v⟫_ℝ)
    (hdiv₂ : ∀ v ∈ brokenPolyL2Submodule hmesh k, ⟪SobolevDiv.HDiv.div σ₂, v⟫_ℝ = ⟪f, v⟫_ℝ) :
    σ₁ = σ₂ := by
  let δ := σ₁ - σ₂
  have hδ : δ ∈ conformingRTSubmodule hmesh k := Submodule.sub_mem _ hσ₁ hσ₂
  have hδ_div : SobolevDiv.HDiv.div δ = 0 := by
    have hdiff : ∀ v ∈ brokenPolyL2Submodule hmesh k, ⟪SobolevDiv.HDiv.div δ, v⟫_ℝ = 0 := by
      intro v hv
      change ⟪SobolevDiv.HDiv.divL (σ₁ - σ₂), v⟫_ℝ = 0
      rw [map_sub, inner_sub_left, hdiv₁ v hv, hdiv₂ v hv, sub_self]
    have hmem : SobolevDiv.HDiv.div δ ∈ brokenPolyL2Submodule hmesh k :=
      div_mem_brokenPolyL2Submodule_of_mem_conformingRTSubmodule hmesh hδ
    exact inner_self_eq_zero.mp (hdiff _ hmem)
  have hint₁ := integrableOn_toEuclideanLin_inv_inner hmesh hA hsymm hmeas
    (SobolevDiv.HDiv.field σ₁) (SobolevDiv.HDiv.field δ)
  have hint₂ := integrableOn_toEuclideanLin_inv_inner hmesh hA hsymm hmeas
    (SobolevDiv.HDiv.field σ₂) (SobolevDiv.HDiv.field δ)
  have hzero_int : ∫ x in Ω, ⟪Matrix.toEuclideanLin (A x)⁻¹
      ((SobolevDiv.HDiv.field δ : Euc[d] → Euc[d]) x),
      (SobolevDiv.HDiv.field δ : Euc[d] → Euc[d]) x⟫_ℝ = 0 := by
    have hpt :
        ∫ x in Ω, ⟪Matrix.toEuclideanLin (A x)⁻¹
            ((SobolevDiv.HDiv.field δ : Euc[d] → Euc[d]) x),
            (SobolevDiv.HDiv.field δ : Euc[d] → Euc[d]) x⟫_ℝ =
        (∫ x in Ω, ⟪Matrix.toEuclideanLin (A x)⁻¹
            ((SobolevDiv.HDiv.field σ₁ : Euc[d] → Euc[d]) x),
            (SobolevDiv.HDiv.field δ : Euc[d] → Euc[d]) x⟫_ℝ) -
        (∫ x in Ω, ⟪Matrix.toEuclideanLin (A x)⁻¹
            ((SobolevDiv.HDiv.field σ₂ : Euc[d] → Euc[d]) x),
            (SobolevDiv.HDiv.field δ : Euc[d] → Euc[d]) x⟫_ℝ) := by
      rw [← integral_sub hint₁ hint₂]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (SobolevDiv.HDiv.field σ₁) (SobolevDiv.HDiv.field σ₂)] with
        x hx
      have hf : SobolevDiv.HDiv.field δ =
          SobolevDiv.HDiv.field σ₁ - SobolevDiv.HDiv.field σ₂ := by
        change SobolevDiv.HDiv.fieldL (σ₁ - σ₂) =
          SobolevDiv.HDiv.fieldL σ₁ - SobolevDiv.HDiv.fieldL σ₂
        exact map_sub _ _ _
      rw [hf]
      change ⟪Matrix.toEuclideanLin (A x)⁻¹ ((SobolevDiv.HDiv.field σ₁ -
          SobolevDiv.HDiv.field σ₂ : Lp Euc[d] 2 (volume.restrict Ω)) x), _⟫_ℝ = _
      rw [hx]
      simp [map_sub, inner_sub_left]
    rw [hpt, hstat₁ δ hδ, hstat₂ δ hδ, hδ_div, inner_zero_right, inner_zero_right, sub_zero]
  have hκM_pos : 0 < κM := hA.pos.trans_le hA.le
  have hlow : ∀ x ∈ Ω, κM⁻¹ * ‖(SobolevDiv.HDiv.field δ : Euc[d] → Euc[d]) x‖ ^ 2 ≤
      ⟪Matrix.toEuclideanLin (A x)⁻¹ ((SobolevDiv.HDiv.field δ : Euc[d] → Euc[d]) x),
        (SobolevDiv.HDiv.field δ : Euc[d] → Euc[d]) x⟫_ℝ := fun x hx ↦ by
    let u := (SobolevDiv.HDiv.field δ : Euc[d] → Euc[d]) x
    let v := Matrix.toEuclideanLin (A x)⁻¹ u
    have hpos : (A x).PosDef := hA.posDef hx (hsymm x hx)
    have hAv : Matrix.toEuclideanLin (A x) v = u := by
      simpa [v, Matrix.toEuclideanCLM_apply] using
        Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hpos.det_pos.ne' u
    have hnn : 0 ≤ (A x).toQuadraticForm' (v - κM⁻¹ • u) :=
      hA.quadraticForm_nonneg hx (v - κM⁻¹ • u)
    have hup : (A x).toQuadraticForm' u ≤ κM * ‖u‖ ^ 2 := hA.toQuadraticForm'_le hx u
    have hAu_v : ⟪Matrix.toEuclideanLin (A x) u, v⟫_ℝ = ‖u‖ ^ 2 := by
      rw [inner_toEuclideanLin_apply_eq_symm (hsymm x hx), hAv, real_inner_self_eq_norm_sq]
    have hAu_u : ⟪Matrix.toEuclideanLin (A x) u, u⟫_ℝ ≤ κM * ‖u‖ ^ 2 := by
      rwa [inner_toEuclideanLin_self_eq_toQuadraticForm']
    have hexpand : (A x).toQuadraticForm' (v - κM⁻¹ • u) =
        ⟪Matrix.toEuclideanLin (A x)⁻¹ u, u⟫_ℝ - 2 * κM⁻¹ * ‖u‖ ^ 2 +
          κM⁻¹ ^ 2 * ⟪Matrix.toEuclideanLin (A x) u, u⟫_ℝ := by
      have hqeq : (A x).toQuadraticForm' (v - κM⁻¹ • u) =
          ⟪Matrix.toEuclideanLin (A x) (v - κM⁻¹ • u), v - κM⁻¹ • u⟫_ℝ :=
        (inner_toEuclideanLin_self_eq_toQuadraticForm' (A x) (v - κM⁻¹ • u)).symm
      rw [hqeq, map_sub, map_smul, hAv, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, hAu_v,
        real_inner_self_eq_norm_sq, real_inner_comm u v]
      simp only [conj_trivial, v]
      ring
    have hκ : κM⁻¹ ^ 2 * κM = κM⁻¹ := by
      field_simp [hκM_pos.ne']
    have hbound_quad : κM⁻¹ ^ 2 * ⟪Matrix.toEuclideanLin (A x) u, u⟫_ℝ ≤ κM⁻¹ * ‖u‖ ^ 2 := by
      calc κM⁻¹ ^ 2 * ⟪Matrix.toEuclideanLin (A x) u, u⟫_ℝ
          ≤ κM⁻¹ ^ 2 * (κM * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left hAu_u (sq_nonneg _)
        _ = (κM⁻¹ ^ 2 * κM) * ‖u‖ ^ 2 := by ring
        _ = κM⁻¹ * ‖u‖ ^ 2 := by rw [hκ]
    linarith
  have hint_δnorm : IntegrableOn
      (fun x ↦ κM⁻¹ * ‖(SobolevDiv.HDiv.field δ : Euc[d] → Euc[d]) x‖ ^ 2) Ω volume := by
    have hsq : Integrable (fun x ↦ ‖(SobolevDiv.HDiv.field δ : Euc[d] → Euc[d]) x‖ ^ 2)
        (volume.restrict Ω) :=
      ((Lp.memLp (SobolevDiv.HDiv.field δ)).norm.integrable_mul
        (Lp.memLp (SobolevDiv.HDiv.field δ)).norm).congr (.of_forall fun _ ↦ (sq _).symm)
    exact hsq.const_mul κM⁻¹
  have hint_δδ := integrableOn_toEuclideanLin_inv_inner hmesh hA hsymm hmeas
    (SobolevDiv.HDiv.field δ) (SobolevDiv.HDiv.field δ)
  have hle : ∫ x in Ω, κM⁻¹ * ‖(SobolevDiv.HDiv.field δ : Euc[d] → Euc[d]) x‖ ^ 2 ≤ 0 := by
    rw [← hzero_int]
    exact setIntegral_mono_on hint_δnorm hint_δδ hmesh.isOpen.measurableSet hlow
  have hge : 0 ≤ ∫ x in Ω, κM⁻¹ * ‖(SobolevDiv.HDiv.field δ : Euc[d] → Euc[d]) x‖ ^ 2 :=
    setIntegral_nonneg hmesh.isOpen.measurableSet fun x _ ↦
      mul_nonneg (inv_nonneg.mpr hκM_pos.le) (sq_nonneg _)
  have hint_zero : ∫ x in Ω, κM⁻¹ * ‖(SobolevDiv.HDiv.field δ : Euc[d] → Euc[d]) x‖ ^ 2 = 0 :=
    le_antisymm hle hge
  rw [integral_const_mul] at hint_zero
  have hnorm_sq_int : ∫ x in Ω, ‖(SobolevDiv.HDiv.field δ : Euc[d] → Euc[d]) x‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hint_zero).resolve_left (inv_ne_zero hκM_pos.ne')
  have hfield_sq : ‖SobolevDiv.HDiv.field δ‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simpa [real_inner_self_eq_norm_sq] using hnorm_sq_int
  have hfield_zero : SobolevDiv.HDiv.field δ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hfield_sq)
  have hδ_zero : δ = 0 := SobolevDiv.HDiv.ext_field (hfield_zero.trans (map_zero _).symm)
  exact sub_eq_zero.mp hδ_zero

private lemma coeff_eq_C_of_totalDegree_le_zero {d : ℕ} {p : MvPolynomial (Fin d) ℝ}
    (hp : p.totalDegree ≤ 0) : p = MvPolynomial.C (p.coeff 0) :=
  MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hp)

private lemma isHomogeneous_zero_eq_C {d : ℕ} {q : MvPolynomial (Fin d) ℝ}
    (hq : q.IsHomogeneous 0) : ∃ b : ℝ, q = MvPolynomial.C b :=
  ⟨q.coeff 0, coeff_eq_C_of_totalDegree_le_zero hq.totalDegree_le⟩

private lemma singleton_rt0_decomposition (T : MeshSimplex[2]) {σ Q : ℝ}
    (hmesh : IsConformingMesh (interior T.closedInterior) {T} σ Q)
    [IsFiniteMeasure (volume.restrict (interior T.closedInterior))]
    {τ : SobolevDiv.HDiv volume ⟨interior T.closedInterior, hmesh.isOpen⟩}
    (hτ : τ ∈ conformingRTSubmodule hmesh 0) :
    ∃ (a : Euc[2]) (b : ℝ),
      τ = SobolevDiv.HDiv.const (mu := volume)
          (Ω := ⟨interior T.closedInterior, hmesh.isOpen⟩) a +
        b • radialIdentityHDiv hmesh := by
  let Ω := interior T.closedInterior
  obtain ⟨v, hv, hfield⟩ :=
    (mem_conformingRTSubmodule_iff.mp hτ) T (Finset.mem_singleton_self T)
  obtain ⟨p, hp, q_poly, hq_hom, hv_eq⟩ := mem_localRTSpace_iff.mp hv
  have hp_deg := mem_localBDMSpace_iff.mp hp
  let a : Euc[2] := WithLp.toLp 2 fun i ↦ (p i).coeff 0
  obtain ⟨b, hb⟩ := isHomogeneous_zero_eq_C hq_hom
  refine ⟨a, b, SobolevDiv.HDiv.ext_field (Lp.ext ?_)⟩
  have hfield_sum : (SobolevDiv.HDiv.field
      (SobolevDiv.HDiv.const (mu := volume) (Ω := ⟨Ω, hmesh.isOpen⟩) a +
        b • radialIdentityHDiv hmesh) : Euc[2] → Euc[2]) =ᵐ[volume.restrict Ω]
      fun x ↦ a + b • x := by
    have hfl : SobolevDiv.HDiv.field
        (SobolevDiv.HDiv.const (mu := volume) (Ω := ⟨Ω, hmesh.isOpen⟩) a +
          b • radialIdentityHDiv hmesh) =
        SobolevDiv.HDiv.field
          (SobolevDiv.HDiv.const (mu := volume) (Ω := ⟨Ω, hmesh.isOpen⟩) a) +
          b • SobolevDiv.HDiv.field (radialIdentityHDiv hmesh) := by
      change SobolevDiv.HDiv.fieldL _ = _
      rw [map_add, map_smul]
    rw [hfl]
    filter_upwards [Lp.coeFn_add
        (SobolevDiv.HDiv.field
          (SobolevDiv.HDiv.const (mu := volume) (Ω := ⟨Ω, hmesh.isOpen⟩) a))
        (b • SobolevDiv.HDiv.field (radialIdentityHDiv hmesh)),
      Lp.coeFn_smul b (SobolevDiv.HDiv.field (radialIdentityHDiv hmesh)),
      show (SobolevDiv.HDiv.field
          (SobolevDiv.HDiv.const (mu := volume) (Ω := ⟨Ω, hmesh.isOpen⟩) a) :
          Euc[2] → Euc[2]) =ᵐ[volume.restrict Ω] fun _ ↦ a from by
        rw [SobolevDiv.HDiv.field_const]; exact Lp.coeFn_const 2 (volume.restrict Ω) a,
      field_radialIdentityHDiv_ae hmesh] with x had hsm ha hrad
    rw [had, Pi.add_apply, ha, hsm, Pi.smul_apply, hrad, id_eq]
  have hfield_Ω : (SobolevDiv.HDiv.field τ : Euc[2] → Euc[2]) =ᵐ[volume.restrict Ω]
      fun x ↦ a + b • x := by
    have hfield_int : (SobolevDiv.HDiv.field τ : Euc[2] → Euc[2]) =ᵐ[volume.restrict Ω]
        fun x ↦ WithLp.toLp 2 fun i ↦ MvPolynomial.eval x.ofLp (v i) := by
      rwa [← Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T)] at hfield
    refine hfield_int.mono fun x hx ↦ ?_
    rw [hx]
    ext i
    have hvi : v i = MvPolynomial.C (a i) + MvPolynomial.C b * MvPolynomial.X i := by
      rw [hv_eq, hb, Pi.add_apply, polyMulX_apply, coeff_eq_C_of_totalDegree_le_zero (hp_deg i)]
    simp [hvi]
  exact hfield_Ω.trans hfield_sum.symm

private lemma hstat_const_add_radial (Ω : Opens Euc[2])
    (σh : SobolevDiv.HDiv volume Ω)
    (rh : Lp ℝ 2 (volume.restrict (Ω : Set Euc[2])))
    (rad c_a : SobolevDiv.HDiv volume Ω)
    (a : Euc[2]) (b : ℝ)
    (hc_div : SobolevDiv.HDiv.div c_a = 0)
    (hca : (SobolevDiv.HDiv.field c_a : Euc[2] → Euc[2]) =ᵐ[volume.restrict (Ω : Set Euc[2])]
      fun _ ↦ a)
    (hstat_a :
      ∫ x in (Ω : Set Euc[2]),
        ⟪(SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x, a⟫_ℝ = 0)
    (hstat_rad :
      ∫ x in (Ω : Set Euc[2]),
        ⟪(SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x,
          (SobolevDiv.HDiv.field rad : Euc[2] → Euc[2]) x⟫_ℝ =
        ⟪rh, SobolevDiv.HDiv.div rad⟫_ℝ) :
    ∫ x in (Ω : Set Euc[2]),
      ⟪Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹
          ((SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x),
        (SobolevDiv.HDiv.field (c_a + b • rad) : Euc[2] → Euc[2]) x⟫_ℝ =
      ⟪rh, SobolevDiv.HDiv.div (c_a + b • rad)⟫_ℝ := by
  have hfl : SobolevDiv.HDiv.field (c_a + b • rad) =
      SobolevDiv.HDiv.field c_a + b • SobolevDiv.HDiv.field rad :=
    (SobolevDiv.HDiv.fieldL.map_add c_a (b • rad)).trans
      (congrArg (_ + ·) (SobolevDiv.HDiv.fieldL.map_smul b rad))
  have hdl : SobolevDiv.HDiv.div (c_a + b • rad) = b • SobolevDiv.HDiv.div rad := by
    have hd : SobolevDiv.HDiv.div (c_a + b • rad) =
        SobolevDiv.HDiv.div c_a + b • SobolevDiv.HDiv.div rad :=
      (SobolevDiv.HDiv.divL.map_add c_a (b • rad)).trans
        (congrArg (_ + ·) (SobolevDiv.HDiv.divL.map_smul b rad))
    rw [hd, hc_div, zero_add]
  rw [hdl, real_inner_smul_right]
  have hint₁ : IntegrableOn
      (fun x ↦ ⟪(SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x,
        (SobolevDiv.HDiv.field c_a : Euc[2] → Euc[2]) x⟫_ℝ) (Ω : Set Euc[2]) volume :=
    L2.integrable_inner (SobolevDiv.HDiv.field σh) (SobolevDiv.HDiv.field c_a)
  have hint₂ : IntegrableOn
      (fun x ↦ ⟪(SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x,
        ((b • SobolevDiv.HDiv.field rad : Lp Euc[2] 2 (volume.restrict (Ω : Set Euc[2]))) :
          Euc[2] → Euc[2]) x⟫_ℝ) (Ω : Set Euc[2]) volume :=
    L2.integrable_inner (SobolevDiv.HDiv.field σh) (b • SobolevDiv.HDiv.field rad)
  have hlin1 : ∀ z : Euc[2],
      Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ) z = z := fun z ↦ by
    ext i; simp [Matrix.toEuclideanLin]
  have heq1 :
      ∫ x in (Ω : Set Euc[2]), ⟪Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹
          ((SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x),
          (SobolevDiv.HDiv.field (c_a + b • rad) : Euc[2] → Euc[2]) x⟫_ℝ =
        ∫ x in (Ω : Set Euc[2]), (⟪(SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x,
            (SobolevDiv.HDiv.field c_a : Euc[2] → Euc[2]) x⟫_ℝ +
          ⟪(SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x,
            ((b • SobolevDiv.HDiv.field rad : Lp Euc[2] 2 (volume.restrict (Ω : Set Euc[2]))) :
              Euc[2] → Euc[2]) x⟫_ℝ) := by
    refine integral_congr_ae ?_
    have hadd : (SobolevDiv.HDiv.field (c_a + b • rad) : Euc[2] → Euc[2])
        =ᵐ[volume.restrict (Ω : Set Euc[2])]
        (SobolevDiv.HDiv.field c_a : Euc[2] → Euc[2]) +
          ((b • SobolevDiv.HDiv.field rad : Lp Euc[2] 2 (volume.restrict (Ω : Set Euc[2]))) :
            Euc[2] → Euc[2]) := by
      rw [hfl]
      exact Lp.coeFn_add (SobolevDiv.HDiv.field c_a) (b • SobolevDiv.HDiv.field rad)
    filter_upwards [hadd] with x hx
    simp only [inv_one, hlin1]
    rw [hx, Pi.add_apply, inner_add_right]
  have h1 :
      ∫ x in (Ω : Set Euc[2]), ⟪(SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x,
          (SobolevDiv.HDiv.field c_a : Euc[2] → Euc[2]) x⟫_ℝ =
        ∫ x in (Ω : Set Euc[2]), ⟪(SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x, a⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [hca] with x hx
    rw [hx]
  have h2 :
      ∫ x in (Ω : Set Euc[2]), ⟪(SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x,
          ((b • SobolevDiv.HDiv.field rad : Lp Euc[2] 2 (volume.restrict (Ω : Set Euc[2]))) :
            Euc[2] → Euc[2]) x⟫_ℝ =
        b * ∫ x in (Ω : Set Euc[2]), ⟪(SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x,
          (SobolevDiv.HDiv.field rad : Euc[2] → Euc[2]) x⟫_ℝ := by
    calc ∫ x in (Ω : Set Euc[2]), ⟪(SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x,
            ((b • SobolevDiv.HDiv.field rad : Lp Euc[2] 2 (volume.restrict (Ω : Set Euc[2]))) :
              Euc[2] → Euc[2]) x⟫_ℝ
        = ∫ x in (Ω : Set Euc[2]), b * ⟪(SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x,
            (SobolevDiv.HDiv.field rad : Euc[2] → Euc[2]) x⟫_ℝ := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul b (SobolevDiv.HDiv.field rad)] with x hx
          rw [hx, Pi.smul_apply, real_inner_smul_right]
      _ = b * ∫ x in (Ω : Set Euc[2]), ⟪(SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x,
            (SobolevDiv.HDiv.field rad : Euc[2] → Euc[2]) x⟫_ℝ :=
          integral_const_mul _ _
  rw [heq1, integral_add hint₁ hint₂, h1, h2, hstat_a, hstat_rad, zero_add]

private lemma centered_radial_flux_witness_on_simplex (T : MeshSimplex[2]) {σ Q : ℝ}
    (hmesh : IsConformingMesh (interior T.closedInterior) {T} σ Q) :
    let Ω : Set Euc[2] := interior T.closedInterior
    let A : Euc[2] → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    TauCeti.PDE.UniformlyEllipticOn Ω A 1 1 ∧
      (∀ x ∈ Ω, (A x).IsSymm) ∧
      AEStronglyMeasurable A (volume.restrict Ω) ∧
      ∃ (f : Lp ℝ 2 (volume.restrict Ω))
        (σh : SobolevDiv.HDiv volume ⟨Ω, hmesh.isOpen⟩)
        (rh : Lp ℝ 2 (volume.restrict Ω))
        (q : SobolevDiv.HDiv volume ⟨Ω, hmesh.isOpen⟩),
        σh ∈ conformingRTSubmodule hmesh 0 ∧
        rh ∈ brokenPolyL2Submodule hmesh 0 ∧
        q ∈ conformingRTSubmodule hmesh 0 ∧
        (∀ v ∈ brokenPolyL2Submodule hmesh 0, ⟪SobolevDiv.HDiv.div σh, v⟫_ℝ = ⟪f, v⟫_ℝ) ∧
        (∀ τ ∈ conformingRTSubmodule hmesh 0,
          ∫ x in Ω, ⟪Matrix.toEuclideanLin (A x)⁻¹
              ((SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x),
              (SobolevDiv.HDiv.field τ : Euc[2] → Euc[2]) x⟫_ℝ =
            ⟪rh, SobolevDiv.HDiv.div τ⟫_ℝ) ∧
        SobolevDiv.HDiv.div q = SobolevDiv.HDiv.div σh ∧
        q ≠ σh ∧
        σh ≠ 0 ∧
        SobolevDiv.HDiv.div σh ≠ 0 ∧
        ∫ x in Ω, ‖Matrix.toEuclideanLin (CFC.sqrt (A x)⁻¹)
            ((SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x)‖ ^ 2 <
          ∫ x in Ω, ‖Matrix.toEuclideanLin (CFC.sqrt (A x)⁻¹)
            ((SobolevDiv.HDiv.field q : Euc[2] → Euc[2]) x)‖ ^ 2 := by
  let Ω : Set Euc[2] := interior T.closedInterior
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa using hmesh.isBounded.measure_lt_top⟩
  have hvol_pos : 0 < volume.real Ω := by
    have hpos : 0 < volume Ω :=
      isOpen_interior.measure_pos volume (nonempty_interior_closedInterior T)
    exact ENNReal.toReal_pos hpos.ne' hmesh.isBounded.measure_lt_top.ne
  let A : Euc[2] → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  have hA : TauCeti.PDE.UniformlyEllipticOn Ω A 1 1 :=
    TauCeti.PDE.uniformlyEllipticOn_const_one_one Ω
  have hsymm : ∀ x ∈ Ω, (A x).IsSymm := fun _ _ ↦ Matrix.isSymm_one
  have hmeas : AEStronglyMeasurable A (volume.restrict Ω) := aestronglyMeasurable_const
  let xc : Euc[2] := (volume.real Ω)⁻¹ • ∫ x in Ω, x
  let rad : SobolevDiv.HDiv volume ⟨Ω, hmesh.isOpen⟩ := radialIdentityHDiv hmesh
  let σh : SobolevDiv.HDiv volume ⟨Ω, hmesh.isOpen⟩ :=
    (1 / 2 : ℝ) • (rad -
      SobolevDiv.HDiv.const (mu := volume) (Ω := ⟨Ω, hmesh.isOpen⟩) xc)
  let c₀ : ℝ := (∫ x in Ω, ‖x - xc‖ ^ 2) / (4 * volume.real Ω)
  let rh : Lp ℝ 2 (volume.restrict Ω) := Lp.const 2 (volume.restrict Ω) c₀
  let f : Lp ℝ 2 (volume.restrict Ω) := Lp.const 2 (volume.restrict Ω) 1
  let e₀ : Euc[2] := EuclideanSpace.single 0 1
  let q : SobolevDiv.HDiv volume ⟨Ω, hmesh.isOpen⟩ :=
    σh + SobolevDiv.HDiv.const (mu := volume) (Ω := ⟨Ω, hmesh.isOpen⟩) e₀
  have hσh_mem : σh ∈ conformingRTSubmodule hmesh 0 :=
    Submodule.smul_mem _ _ (Submodule.sub_mem _
      (radialIdentityHDiv_mem_conformingRTSubmodule hmesh 0)
      (const_mem_conformingRTSubmodule hmesh 0 xc))
  have hrh_mem : rh ∈ brokenPolyL2Submodule hmesh 0 := const_mem_brokenPolyL2Submodule hmesh 0 c₀
  have hq_mem : q ∈ conformingRTSubmodule hmesh 0 :=
    Submodule.add_mem _ hσh_mem (const_mem_conformingRTSubmodule hmesh 0 e₀)
  have hdiv_σh : SobolevDiv.HDiv.div σh = f := by
    have hdivL : SobolevDiv.HDiv.div σh =
        (1 / 2 : ℝ) • (SobolevDiv.HDiv.div rad -
          SobolevDiv.HDiv.div
            (SobolevDiv.HDiv.const (mu := volume) (Ω := ⟨Ω, hmesh.isOpen⟩) xc)) := by
      change SobolevDiv.HDiv.divL σh = _
      dsimp only [σh]
      rw [map_smul, map_sub]
    rw [hdivL, SobolevDiv.HDiv.div_const, sub_zero]
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (SobolevDiv.HDiv.div rad),
      div_radialIdentityHDiv_ae hmesh, Lp.coeFn_const 2 (volume.restrict Ω) (1 : ℝ)] with
      x hsm hrad h1
    rw [hsm, Pi.smul_apply, hrad, h1, smul_eq_mul]
    norm_num
  have hdiv_eq_q : SobolevDiv.HDiv.div q = SobolevDiv.HDiv.div σh := by
    have hdivL : SobolevDiv.HDiv.div q =
        SobolevDiv.HDiv.div σh +
          SobolevDiv.HDiv.div
            (SobolevDiv.HDiv.const (mu := volume) (Ω := ⟨Ω, hmesh.isOpen⟩) e₀) := by
      change SobolevDiv.HDiv.divL q = _
      exact map_add _ _ _
    rw [hdivL, SobolevDiv.HDiv.div_const, add_zero]
  have hfield_σh : (SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) =ᵐ[volume.restrict Ω]
      fun x ↦ (1 / 2 : ℝ) • (x - xc) := by
    have hfl : SobolevDiv.HDiv.field σh =
        (1 / 2 : ℝ) • (SobolevDiv.HDiv.field rad -
          SobolevDiv.HDiv.field
            (SobolevDiv.HDiv.const (mu := volume) (Ω := ⟨Ω, hmesh.isOpen⟩) xc)) := by
      change SobolevDiv.HDiv.fieldL σh = _
      dsimp only [σh]
      rw [map_smul, map_sub]
    rw [hfl]
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ)
        (SobolevDiv.HDiv.field rad -
          SobolevDiv.HDiv.field
            (SobolevDiv.HDiv.const (mu := volume) (Ω := ⟨Ω, hmesh.isOpen⟩) xc)),
      Lp.coeFn_sub (SobolevDiv.HDiv.field rad)
        (SobolevDiv.HDiv.field
          (SobolevDiv.HDiv.const (mu := volume) (Ω := ⟨Ω, hmesh.isOpen⟩) xc)),
      field_radialIdentityHDiv_ae hmesh,
      show (SobolevDiv.HDiv.field
          (SobolevDiv.HDiv.const (mu := volume) (Ω := ⟨Ω, hmesh.isOpen⟩) xc) :
          Euc[2] → Euc[2]) =ᵐ[volume.restrict Ω] fun _ ↦ xc from by
        rw [SobolevDiv.HDiv.field_const]; exact Lp.coeFn_const 2 (volume.restrict Ω) xc] with
      x hs hsub hrad hc
    rw [hs, Pi.smul_apply, hsub, Pi.sub_apply, hrad, hc, id_eq]
  have hint_id : IntegrableOn (fun x : Euc[2] ↦ x) Ω volume :=
    continuous_id.continuousOn.integrableOn_compact (isCompact_closedInterior T) |>.mono_set
      interior_subset
  have hint_xc : IntegrableOn (fun _ : Euc[2] ↦ xc) Ω volume := integrable_const xc
  have hint_sub : Integrable (fun x : Euc[2] ↦ x - xc) (volume.restrict Ω) :=
    hint_id.sub hint_xc
  have hmean_zero : ∫ x in Ω, (x - xc) = 0 := by
    rw [integral_sub hint_id hint_xc, setIntegral_const, smul_smul,
      mul_inv_cancel₀ hvol_pos.ne', one_smul, sub_self]
  have hstat_const : ∀ a : Euc[2],
      ∫ x in Ω, ⟪(SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x, a⟫_ℝ = 0 := by
    intro a
    have hcongr :
        ∫ x in Ω, ⟪(SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x, a⟫_ℝ =
          (1 / 2 : ℝ) * ⟪∫ x in Ω, (x - xc), a⟫_ℝ := by
      calc ∫ x in Ω, ⟪(SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x, a⟫_ℝ
          = ∫ x in Ω, (1 / 2 : ℝ) * ⟪x - xc, a⟫_ℝ := by
            refine integral_congr_ae ?_
            filter_upwards [hfield_σh] with x hx
            rw [hx, real_inner_smul_left]
        _ = (1 / 2 : ℝ) * ∫ x in Ω, ⟪x - xc, a⟫_ℝ := integral_const_mul _ _
        _ = (1 / 2 : ℝ) * ∫ x in Ω, ⟪a, x - xc⟫_ℝ := by simp_rw [real_inner_comm _ a]
        _ = (1 / 2 : ℝ) * ⟪a, ∫ x in Ω, (x - xc)⟫_ℝ := by rw [integral_inner hint_sub]
        _ = (1 / 2 : ℝ) * ⟪∫ x in Ω, (x - xc), a⟫_ℝ := by rw [real_inner_comm]
    rw [hcongr, hmean_zero, inner_zero_left, mul_zero]
  have hstat_rad :
      ∫ x in Ω, ⟪(SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x,
        (SobolevDiv.HDiv.field rad : Euc[2] → Euc[2]) x⟫_ℝ =
        ⟪rh, SobolevDiv.HDiv.div rad⟫_ℝ := by
    have hsub_xc : ∫ x in Ω, ⟪(1 / 2 : ℝ) • (x - xc), xc⟫_ℝ = 0 := by
      calc ∫ x in Ω, ⟪(1 / 2 : ℝ) • (x - xc), xc⟫_ℝ
          = (1 / 2 : ℝ) * ∫ x in Ω, ⟪x - xc, xc⟫_ℝ := by
            simp_rw [real_inner_smul_left]; exact integral_const_mul _ _
        _ = (1 / 2 : ℝ) * ∫ x in Ω, ⟪xc, x - xc⟫_ℝ := by simp_rw [real_inner_comm _ xc]
        _ = (1 / 2 : ℝ) * ⟪xc, ∫ x in Ω, (x - xc)⟫_ℝ := by rw [integral_inner hint_sub]
        _ = (1 / 2 : ℝ) * ⟪∫ x in Ω, (x - xc), xc⟫_ℝ := by rw [real_inner_comm]
        _ = 0 := by rw [hmean_zero, inner_zero_left, mul_zero]
    have hint_diff : IntegrableOn (fun x : Euc[2] ↦ ⟪(1 / 2 : ℝ) • (x - xc), x - xc⟫_ℝ) Ω
        volume :=
      ((continuous_id.sub continuous_const).const_smul (1 / 2 : ℝ)).inner
        (continuous_id.sub continuous_const) |>.continuousOn.integrableOn_compact
          (isCompact_closedInterior T) |>.mono_set interior_subset
    have hint_xc_pt : IntegrableOn (fun x : Euc[2] ↦ ⟪(1 / 2 : ℝ) • (x - xc), xc⟫_ℝ) Ω
        volume :=
      ((continuous_id.sub continuous_const).const_smul (1 / 2 : ℝ)).inner
        continuous_const |>.continuousOn.integrableOn_compact
          (isCompact_closedInterior T) |>.mono_set interior_subset
    have hlhs :
        ∫ x in Ω, ⟪(SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x,
          (SobolevDiv.HDiv.field rad : Euc[2] → Euc[2]) x⟫_ℝ =
          (1 / 2 : ℝ) * ∫ x in Ω, ‖x - xc‖ ^ 2 := by
      calc ∫ x in Ω, ⟪(SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x,
              (SobolevDiv.HDiv.field rad : Euc[2] → Euc[2]) x⟫_ℝ
          = ∫ x in Ω, ⟪(1 / 2 : ℝ) • (x - xc), x⟫_ℝ := by
            refine integral_congr_ae ?_
            filter_upwards [hfield_σh, field_radialIdentityHDiv_ae hmesh] with x h1 h2
            rw [h1, h2, id_eq]
        _ = ∫ x in Ω, (⟪(1 / 2 : ℝ) • (x - xc), x - xc⟫_ℝ +
              ⟪(1 / 2 : ℝ) • (x - xc), xc⟫_ℝ) := by
            refine setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ ?_
            rw [← inner_add_right, sub_add_cancel]
        _ = (∫ x in Ω, ⟪(1 / 2 : ℝ) • (x - xc), x - xc⟫_ℝ) +
              ∫ x in Ω, ⟪(1 / 2 : ℝ) • (x - xc), xc⟫_ℝ :=
            integral_add hint_diff hint_xc_pt
        _ = ∫ x in Ω, (1 / 2 : ℝ) * ‖x - xc‖ ^ 2 := by
            rw [hsub_xc, add_zero]
            refine setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ ?_
            rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
        _ = (1 / 2 : ℝ) * ∫ x in Ω, ‖x - xc‖ ^ 2 := integral_const_mul _ _
    have hrhs : ⟪rh, SobolevDiv.HDiv.div rad⟫_ℝ = (1 / 2 : ℝ) * ∫ x in Ω, ‖x - xc‖ ^ 2 := by
      rw [L2.inner_def]
      calc ∫ x in Ω, ⟪(rh : Euc[2] → ℝ) x, (SobolevDiv.HDiv.div rad : Euc[2] → ℝ) x⟫_ℝ
          = ∫ _ in Ω, c₀ * 2 := by
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_const 2 (volume.restrict Ω) c₀,
              div_radialIdentityHDiv_ae hmesh] with x h1 h2
            rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
            norm_num
        _ = volume.real Ω * (c₀ * 2) := by rw [setIntegral_const, smul_eq_mul]
        _ = (1 / 2 : ℝ) * ∫ x in Ω, ‖x - xc‖ ^ 2 := by
            simp only [c₀]
            field_simp [hvol_pos.ne']
            norm_num
    exact hlhs.trans hrhs.symm
  have hstat : ∀ τ ∈ conformingRTSubmodule hmesh 0,
      ∫ x in Ω, ⟪Matrix.toEuclideanLin (A x)⁻¹
          ((SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x),
          (SobolevDiv.HDiv.field τ : Euc[2] → Euc[2]) x⟫_ℝ =
        ⟪rh, SobolevDiv.HDiv.div τ⟫_ℝ := by
    intro τ hτ
    obtain ⟨a, b, rfl⟩ := singleton_rt0_decomposition T hmesh hτ
    exact hstat_const_add_radial ⟨Ω, hmesh.isOpen⟩ σh rh rad
      (SobolevDiv.HDiv.const (mu := volume) (Ω := ⟨Ω, hmesh.isOpen⟩) a)
      a b (SobolevDiv.HDiv.div_const _)
      (by rw [SobolevDiv.HDiv.field_const]; exact Lp.coeFn_const 2 (volume.restrict Ω) a)
      (hstat_const a) hstat_rad
  have hdiv_ne : SobolevDiv.HDiv.div σh ≠ 0 := by
    intro hzero
    rw [hdiv_σh] at hzero
    have hev : (f : Euc[2] → ℝ) =ᵐ[volume.restrict Ω] 0 := by
      rw [hzero]; exact Lp.coeFn_zero _ _ _
    have hint1 : ∫ x in Ω, (f : Euc[2] → ℝ) x = volume.real Ω := by
      calc ∫ x in Ω, (f : Euc[2] → ℝ) x = ∫ _ in Ω, (1 : ℝ) := by
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_const 2 (volume.restrict Ω) (1 : ℝ)] with x hx
            exact hx
        _ = volume.real Ω := by rw [setIntegral_const, smul_eq_mul, mul_one]
    have hint0 : ∫ x in Ω, (f : Euc[2] → ℝ) x = 0 := by
      rw [integral_congr_ae hev]
      simp
    linarith [hvol_pos]
  have hσh_ne : σh ≠ 0 := fun hzero ↦
    hdiv_ne ((congrArg SobolevDiv.HDiv.divL hzero).trans SobolevDiv.HDiv.divL.map_zero)
  have hq_ne : q ≠ σh := fun heq ↦ by
    have hconst_zero : SobolevDiv.HDiv.const (mu := volume) (Ω := ⟨Ω, hmesh.isOpen⟩) e₀ = 0 := by
      have hadd : σh + SobolevDiv.HDiv.const (mu := volume) (Ω := ⟨Ω, hmesh.isOpen⟩) e₀ =
          σh + 0 := heq.trans (add_zero σh).symm
      exact add_left_cancel hadd
    have hpos_norm := SobolevDiv.HDiv.norm_field_const_pos (mu := volume)
      (Ω := ⟨Ω, hmesh.isOpen⟩) (nonempty_interior_closedInterior T)
      (v := e₀) (by simp [e₀])
    have hcz : SobolevDiv.HDiv.field
        (SobolevDiv.HDiv.const (mu := volume) (Ω := ⟨Ω, hmesh.isOpen⟩) e₀) = 0 :=
      (congrArg SobolevDiv.HDiv.fieldL hconst_zero).trans SobolevDiv.HDiv.fieldL.map_zero
    rw [hcz, norm_zero] at hpos_norm
    exact lt_irrefl _ hpos_norm
  have henergy_lt :
      ∫ x in Ω, ‖Matrix.toEuclideanLin (CFC.sqrt (A x)⁻¹)
          ((SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x)‖ ^ 2 <
        ∫ x in Ω, ‖Matrix.toEuclideanLin (CFC.sqrt (A x)⁻¹)
          ((SobolevDiv.HDiv.field q : Euc[2] → Euc[2]) x)‖ ^ 2 := by
    have hsqrt1 : CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 := by
      rw [inv_one, CFC.sqrt_one]
    have hlin1 : ∀ z : Euc[2],
        Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ) z = z := fun z ↦ by
      ext i; simp [Matrix.toEuclideanLin]
    let ce₀ : SobolevDiv.HDiv volume ⟨Ω, hmesh.isOpen⟩ :=
      SobolevDiv.HDiv.const (mu := volume) (Ω := ⟨Ω, hmesh.isOpen⟩) e₀
    have hfl : SobolevDiv.HDiv.field q =
        SobolevDiv.HDiv.field σh + SobolevDiv.HDiv.field ce₀ :=
      SobolevDiv.HDiv.fieldL.map_add σh ce₀
    have hint_σσ : Integrable
        (fun x ↦ ‖(SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x‖ ^ 2)
        (volume.restrict Ω) :=
      ((Lp.memLp (SobolevDiv.HDiv.field σh)).norm.integrable_mul
        (Lp.memLp (SobolevDiv.HDiv.field σh)).norm).congr (.of_forall fun _ ↦ (sq _).symm)
    have hint_ce : IntegrableOn (fun _ : Euc[2] ↦ ‖e₀‖ ^ 2) Ω volume :=
      integrable_const (‖e₀‖ ^ 2)
    have hc : (SobolevDiv.HDiv.field ce₀ : Euc[2] → Euc[2]) =ᵐ[volume.restrict Ω]
        fun _ ↦ e₀ := by
      rw [SobolevDiv.HDiv.field_const]; exact Lp.coeFn_const 2 (volume.restrict Ω) e₀
    have hint_cross : IntegrableOn
        (fun x ↦ 2 * ⟪(SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x, e₀⟫_ℝ) Ω volume := by
      have hae : (fun x ↦ ⟪(SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x, e₀⟫_ℝ)
          =ᵐ[volume.restrict Ω] fun x ↦ ⟪(SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x,
          (SobolevDiv.HDiv.field ce₀ : Euc[2] → Euc[2]) x⟫_ℝ :=
        hc.mono fun x hx ↦ by dsimp only; rw [hx]
      have hint0 : IntegrableOn
          (fun x ↦ ⟪(SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x,
            (SobolevDiv.HDiv.field ce₀ : Euc[2] → Euc[2]) x⟫_ℝ) Ω volume :=
        L2.integrable_inner (SobolevDiv.HDiv.field σh) (SobolevDiv.HDiv.field ce₀)
      exact (hint0.congr_fun_ae hae.symm).const_mul 2
    have hsimp_σ :
        ∫ x in Ω, ‖Matrix.toEuclideanLin (CFC.sqrt (A x)⁻¹)
            ((SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x)‖ ^ 2 =
          ∫ x in Ω, ‖(SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x‖ ^ 2 := by
      refine setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ ?_
      simp only [A, hsqrt1, hlin1]
    have hsimp_q :
        ∫ x in Ω, ‖Matrix.toEuclideanLin (CFC.sqrt (A x)⁻¹)
            ((SobolevDiv.HDiv.field q : Euc[2] → Euc[2]) x)‖ ^ 2 =
          (∫ x in Ω, ‖(SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x‖ ^ 2) +
            volume.real Ω := by
      have h1 :
          ∫ x in Ω, ‖Matrix.toEuclideanLin (CFC.sqrt (A x)⁻¹)
              ((SobolevDiv.HDiv.field q : Euc[2] → Euc[2]) x)‖ ^ 2 =
            ∫ x in Ω, (‖(SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x‖ ^ 2 +
              2 * ⟪(SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x, e₀⟫_ℝ +
              ‖e₀‖ ^ 2) := by
        refine integral_congr_ae ?_
        have hadd : (SobolevDiv.HDiv.field q : Euc[2] → Euc[2]) =ᵐ[volume.restrict Ω]
            (SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) +
              (SobolevDiv.HDiv.field ce₀ : Euc[2] → Euc[2]) := by
          rw [hfl]; exact Lp.coeFn_add (SobolevDiv.HDiv.field σh) (SobolevDiv.HDiv.field ce₀)
        filter_upwards [hadd, hc] with x hqx hcx
        simp only [A, hsqrt1, hlin1]
        rw [hqx, Pi.add_apply, hcx, norm_add_sq_real]
      have hint12 : Integrable
          (fun x ↦ ‖(SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x‖ ^ 2 +
            2 * ⟪(SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x, e₀⟫_ℝ)
          (volume.restrict Ω) :=
        hint_σσ.add hint_cross
      rw [h1, integral_add hint12 hint_ce, integral_add hint_σσ hint_cross]
      have hcross0 :
          ∫ x in Ω, 2 * ⟪(SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x, e₀⟫_ℝ = 0 := by
        rw [integral_const_mul, hstat_const e₀, mul_zero]
      have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
      rw [hcross0, add_zero, setIntegral_const, he0_norm, one_pow, smul_eq_mul, mul_one]
    rw [hsimp_σ, hsimp_q]
    linarith [hvol_pos]
  refine ⟨hA, hsymm, hmeas, f, σh, rh, q, hσh_mem, hrh_mem, hq_mem, ?_, hstat, hdiv_eq_q, hq_ne,
    hσh_ne, hdiv_ne, henergy_lt⟩
  intro v _
  rw [hdiv_σh]

/-- **Nondegenerate mixed-Poisson witness**: on the reference 2-simplex `refSimplex 2` with unit
permeability `A = I` and `f = 1`, the centered radial flux
`σh = (1/2) • (radialIdentityHDiv - HDiv.const x_c)` (with domain centroid `x_c`) and constant
pressure multiplier `rh` solve the lowest-order (`k = 0`) mixed finite element problem with
`div σh = 1 ≠ 0`, `σh ≠ 0`, and strictly smaller energy than `σh + HDiv.const e₀`. -/
theorem exists_mixedSpaces_nondegenerate_witness :
    ∃ (Ω : Set Euc[2]) (mesh : Finset MeshSimplex[2]) (σ Q : ℝ)
      (hmesh : IsConformingMesh Ω mesh σ Q)
      (A : Euc[2] → Matrix (Fin 2) (Fin 2) ℝ) (κm κM : ℝ),
      TauCeti.PDE.UniformlyEllipticOn Ω A κm κM ∧
      (∀ x ∈ Ω, (A x).IsSymm) ∧
      AEStronglyMeasurable A (volume.restrict Ω) ∧
      ∃ (f : Lp ℝ 2 (volume.restrict Ω))
        (σh : SobolevDiv.HDiv volume ⟨Ω, hmesh.isOpen⟩)
        (rh : Lp ℝ 2 (volume.restrict Ω))
        (q : SobolevDiv.HDiv volume ⟨Ω, hmesh.isOpen⟩),
        σh ∈ conformingRTSubmodule hmesh 0 ∧
        rh ∈ brokenPolyL2Submodule hmesh 0 ∧
        q ∈ conformingRTSubmodule hmesh 0 ∧
        (∀ v ∈ brokenPolyL2Submodule hmesh 0, ⟪SobolevDiv.HDiv.div σh, v⟫_ℝ = ⟪f, v⟫_ℝ) ∧
        (∀ τ ∈ conformingRTSubmodule hmesh 0,
          ∫ x in Ω, ⟪Matrix.toEuclideanLin (A x)⁻¹
              ((SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x),
              (SobolevDiv.HDiv.field τ : Euc[2] → Euc[2]) x⟫_ℝ =
            ⟪rh, SobolevDiv.HDiv.div τ⟫_ℝ) ∧
        SobolevDiv.HDiv.div q = SobolevDiv.HDiv.div σh ∧
        q ≠ σh ∧
        σh ≠ 0 ∧
        SobolevDiv.HDiv.div σh ≠ 0 ∧
        ∫ x in Ω, ‖Matrix.toEuclideanLin (CFC.sqrt (A x)⁻¹)
            ((SobolevDiv.HDiv.field σh : Euc[2] → Euc[2]) x)‖ ^ 2 <
          ∫ x in Ω, ‖Matrix.toEuclideanLin (CFC.sqrt (A x)⁻¹)
            ((SobolevDiv.HDiv.field q : Euc[2] → Euc[2]) x)‖ ^ 2 := by
  let T : MeshSimplex[2] := refSimplex 2
  have hmesh := isConformingMesh_singleton T
  have hw := centered_radial_flux_witness_on_simplex T hmesh
  exact ⟨interior T.closedInterior, {T}, Metric.diam T.closedInterior / simplexInradius T, 1,
    hmesh, fun _ ↦ 1, 1, 1, hw⟩

end MixedPoissonEquilibratedFlux

end FiniteElement

end
