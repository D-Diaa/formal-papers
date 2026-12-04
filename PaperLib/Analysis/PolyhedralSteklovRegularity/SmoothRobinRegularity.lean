/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BoundedVariation.AnisotropicBV.LipschitzJump
public import PaperLib.Analysis.PDE.CollarCommutator
public import PaperLib.Analysis.PolyhedralSteklovRegularity.HalfSpaceHigher

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.PDE.Regularity.HigherOrder
import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables
import TauCeti.Analysis.Sobolev.Wkp.Gluing
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Global `W^{3,2}` Regularity for Shifted Robin Problems on Smooth Convex Domains

Given a smooth bounded convex domain `Ω = {ψ < 0}` in a finite-dimensional real inner product
space `X`, real shift and Robin parameters `Λ σ : ℝ`, and a source `F_dom ∈ W^{1,2}(Ω)`, this
module upgrades any weak solution `u₀ ∈ W^{1,2}(Ω)` of the shifted Robin problem
`-Δ u₀ + Λ u₀ = F_dom` in `Ω`, `∂_ν u₀ = σ u₀` on `∂Ω` to global `W^{3,2}(Ω)` regularity by
combining:
1. constant-coefficient interior `W^{3,2}` regularity (`TauCeti.PDE.UniformlyEllipticOn`),
2. orthogonal collar flattening (`TauCeti.IsSmoothConvexDomain.exists_orthogonalCollarChart`),
3. a two-step half-space Robin bootstrap (`TauCeti.exists_w22_of_halfSpaceD_robin` followed by
   `TauCeti.exists_w32_of_halfSpaceD_robin`), and
4. a single `W^{3,2}` gluing over a finite open cover of `closure Ω`.

## Main declarations

* `PaperLib.Analysis.PolyhedralSteklovRegularity.exists_interior_w32_of_shifted_laplacian`:
  interior `W^{3,2}` lift on compactly contained subdomains for arbitrary shift `Λ : ℝ` on any
  finite-dimensional real inner product space.
* `PaperLib.Analysis.PolyhedralSteklovRegularity.exists_w32_of_shifted_robin_weak_solution`:
  global `W^{3,2}(Ω₀)` lift on `IsSmoothConvexDomain Ω₀ ψ r R` for arbitrary `Λ σ : ℝ`.
* `PaperLib.Analysis.PolyhedralSteklovRegularity.exists_w32_of_shifted_robin_of_smooth_convex`:
  global `W^{3,2}(Ω)` lift on any nonempty smooth bounded convex domain in any finite-dimensional
  real inner product space for arbitrary `Λ σ : ℝ`.
* `PaperLib.Analysis.PolyhedralSteklovRegularity.exists_w32_of_robin_weak_solution`:
  specialized `W^{3,2}(Ω₀)` lift at the canonical coercive shift `robinShift E r R σ`.
* `PaperLib.Analysis.PolyhedralSteklovRegularity.exists_robin_w32_solution`:
  existence, uniqueness, and global `W^{3,2}` lift at the canonical coercive shift.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace ContinuousLinearMap Module
open TauCeti
open scoped Topology ContDiff InnerProductSpace NNReal ENNReal Matrix Distributions Gradient

namespace PaperLib.Analysis.PolyhedralSteklovRegularity

/-! ### Section 1: Interior `W^{3,2}` regularity -/

section InteriorRegularity

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

/-- Identity-matrix `H¹` energy form pulled back along `(stdOrthonormalBasis ℝ X).repr.symm`. -/
private theorem energyFormH1_one_comp_orthBasis
    {Ω : Opens X}
    {Ω_D : Opens (EuclideanSpace ℝ (Fin (finrank ℝ X)))}
    (hΩ_D : (Ω_D : Set (EuclideanSpace ℝ (Fin (finrank ℝ X)))) =
      (stdOrthonormalBasis ℝ X).repr.symm.toAffineIsometryEquiv ⁻¹' (Ω : Set X))
    (u w : W1p volume Ω 2) :
    PDE.energyFormH1 (fun _ ↦ (1 : Matrix _ _ ℝ)) 0 0
        (W1p.compAffineIsometryEquivL
          (stdOrthonormalBasis ℝ X).repr.symm.toAffineIsometryEquiv hΩ_D u)
        (W1p.compAffineIsometryEquivL
          (stdOrthonormalBasis ℝ X).repr.symm.toAffineIsometryEquiv hΩ_D w) =
      ⟪W1p.gradient u, W1p.gradient w⟫_ℝ := by
  let e : EuclideanSpace ℝ (Fin (finrank ℝ X)) ≃ₗᵢ[ℝ] X :=
    (stdOrthonormalBasis ℝ X).repr.symm
  have hmp : MeasurePreserving e
      (volume.restrict (Ω_D : Set (EuclideanSpace ℝ (Fin (finrank ℝ X)))))
      (volume.restrict (Ω : Set X)) := by
    have hpre : (Ω_D : Set (EuclideanSpace ℝ (Fin (finrank ℝ X)))) = e ⁻¹' (Ω : Set X) := hΩ_D
    simpa only [← hpre] using
      e.measurePreserving.restrict_preimage Ω.isOpen.measurableSet
  have hmat1 : ∀ a b : EuclideanSpace ℝ (Fin (finrank ℝ X)),
      PDE.matrixBilinearForm (1 : Matrix _ _ ℝ) b a = ⟪a, b⟫_ℝ := fun a b ↦ by
    rw [PDE.matrixBilinearForm_apply, Matrix.one_mulVec,
      EuclideanSpace.inner_eq_star_dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.star_apply, star_trivial]
  rw [PDE.energyFormH1_zero_zero_eq_setIntegral, L2.inner_def]
  refine (integral_congr_ae ?_).trans
    (hmp.integral_comp e.toHomeomorph.measurableEmbedding
      (fun y ↦ ⟪W1p.gradient u y, W1p.gradient w y⟫_ℝ))
  filter_upwards [W1p.gradient_compAffineIsometryEquivL_ae e.toAffineIsometryEquiv hΩ_D u,
    W1p.gradient_compAffineIsometryEquivL_ae e.toAffineIsometryEquiv hΩ_D w] with x h1 h2
  have h1' : ⟪W1p.gradient (W1p.compAffineIsometryEquivL e.toAffineIsometryEquiv hΩ_D u) x,
      W1p.gradient (W1p.compAffineIsometryEquivL e.toAffineIsometryEquiv hΩ_D w) x⟫_ℝ =
      ⟪e.symm (W1p.gradient u (e x)), e.symm (W1p.gradient w (e x))⟫_ℝ :=
    congr_arg₂ (inner ℝ) h1 h2
  exact (hmat1 _ _).trans (h1'.trans (e.symm.inner_map_map _ _))

/-- Product integral pulled back along `(stdOrthonormalBasis ℝ X).repr.symm`. -/
private theorem integral_mul_comp_orthBasis
    {Ω : Opens X}
    {Ω_D : Opens (EuclideanSpace ℝ (Fin (finrank ℝ X)))}
    (hΩ_D : (Ω_D : Set (EuclideanSpace ℝ (Fin (finrank ℝ X)))) =
      (stdOrthonormalBasis ℝ X).repr.symm.toAffineIsometryEquiv ⁻¹' (Ω : Set X))
    (g w : W1p volume Ω 2) :
    ∫ x in (Ω_D : Set (EuclideanSpace ℝ (Fin (finrank ℝ X)))),
        Wkp.value 1 (W1p.compAffineIsometryEquivL
          (stdOrthonormalBasis ℝ X).repr.symm.toAffineIsometryEquiv hΩ_D g :
            Wkp volume Ω_D 2 1) x *
          W1p.value (W1p.compAffineIsometryEquivL
            (stdOrthonormalBasis ℝ X).repr.symm.toAffineIsometryEquiv hΩ_D w) x =
      ⟪W1p.value g, W1p.value w⟫_ℝ := by
  let e : EuclideanSpace ℝ (Fin (finrank ℝ X)) ≃ₗᵢ[ℝ] X :=
    (stdOrthonormalBasis ℝ X).repr.symm
  have hmp : MeasurePreserving e
      (volume.restrict (Ω_D : Set (EuclideanSpace ℝ (Fin (finrank ℝ X)))))
      (volume.restrict (Ω : Set X)) := by
    have hpre : (Ω_D : Set (EuclideanSpace ℝ (Fin (finrank ℝ X)))) = e ⁻¹' (Ω : Set X) := hΩ_D
    simpa only [← hpre] using
      e.measurePreserving.restrict_preimage Ω.isOpen.measurableSet
  rw [L2.inner_def]
  refine (integral_congr_ae ?_).trans
    (hmp.integral_comp e.toHomeomorph.measurableEmbedding
      (fun y ↦ ⟪W1p.value g y, W1p.value w y⟫_ℝ))
  filter_upwards [W1p.value_compAffineIsometryEquivL_ae e.toAffineIsometryEquiv hΩ_D g,
    W1p.value_compAffineIsometryEquivL_ae e.toAffineIsometryEquiv hΩ_D w] with x h1 h2
  have h1' : Wkp.value 1 (W1p.compAffineIsometryEquivL
      e.toAffineIsometryEquiv hΩ_D g : Wkp volume Ω_D 2 1) x = W1p.value g (e x) :=
    (congrArg (fun f : Lp ℝ 2 _ ↦ f x) (Wkp.value_one _)).trans h1
  exact (congr_arg₂ (· * ·) h1' h2).trans
    (by rw [RCLike.inner_apply, conj_trivial, mul_comm]; rfl)

/-- Pull back the interior weak PDE `-Δ u₀ + Λ u₀ = F_dom` along
`(stdOrthonormalBasis ℝ X).repr.symm`. -/
private theorem interior_shifted_laplacian_energyFormH1
    {Ω : Opens X} (Λ : ℝ) {F_dom u₀ : W1p volume Ω 2}
    (hu₀ : ∀ v : W1p0 volume Ω 2,
      ⟪W1p.gradient u₀, W1p.gradient (v : W1p volume Ω 2)⟫_ℝ +
        Λ * ⟪W1p.value u₀, W1p.value (v : W1p volume Ω 2)⟫_ℝ =
      ⟪W1p.value F_dom, W1p.value (v : W1p volume Ω 2)⟫_ℝ)
    {Ω_D : Opens (EuclideanSpace ℝ (Fin (finrank ℝ X)))}
    (hΩ_D : (Ω_D : Set (EuclideanSpace ℝ (Fin (finrank ℝ X)))) =
      (stdOrthonormalBasis ℝ X).repr.symm.toAffineIsometryEquiv ⁻¹' (Ω : Set X))
    (v : W1p0 volume Ω_D 2) :
    PDE.energyFormH1 (fun _ ↦ (1 : Matrix _ _ ℝ)) 0 0
        (W1p.compAffineIsometryEquivL
          (stdOrthonormalBasis ℝ X).repr.symm.toAffineIsometryEquiv hΩ_D u₀)
        (v : W1p volume Ω_D 2) =
      ∫ x in (Ω_D : Set (EuclideanSpace ℝ (Fin (finrank ℝ X)))),
        Wkp.value 1 (W1p.compAffineIsometryEquivL
          (stdOrthonormalBasis ℝ X).repr.symm.toAffineIsometryEquiv hΩ_D
          (F_dom - Λ • u₀) : Wkp volume Ω_D 2 1) x *
          W1p.value (v : W1p volume Ω_D 2) x := by
  let e : EuclideanSpace ℝ (Fin (finrank ℝ X)) ≃ₗᵢ[ℝ] X :=
    (stdOrthonormalBasis ℝ X).repr.symm
  have hΩ_X : (Ω : Set X) =
      e.symm.toAffineIsometryEquiv ⁻¹'
        (Ω_D : Set (EuclideanSpace ℝ (Fin (finrank ℝ X)))) := by
    ext x
    change x ∈ (Ω : Set _) ↔ e.symm x ∈ (Ω_D : Set _)
    rw [hΩ_D, Set.mem_preimage]
    change x ∈ (Ω : Set _) ↔ e (e.symm x) ∈ (Ω : Set _)
    rw [e.apply_symm_apply]
  let v_X : W1p0 volume Ω 2 :=
    ⟨W1p.compAffineIsometryEquivL e.symm.toAffineIsometryEquiv hΩ_X (v : W1p volume Ω_D 2),
      W1p.compAffineIsometryEquivL_mem_w1p0Submodule e.symm.toAffineIsometryEquiv hΩ_X v.2⟩
  have hu_v := hu₀ v_X
  have hG_inner : ⟪W1p.gradient u₀, W1p.gradient (v_X : W1p volume Ω 2)⟫_ℝ =
      ⟪W1p.value (F_dom - Λ • u₀), W1p.value (v_X : W1p volume Ω 2)⟫_ℝ := by
    have hGval : W1p.value (F_dom - Λ • u₀) = W1p.value F_dom - Λ • W1p.value u₀ := by
      simp only [← W1p.valueL_apply, map_sub, map_smul]
    rw [hGval, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    linarith
  have h_v_eq :
      W1p.compAffineIsometryEquivL e.toAffineIsometryEquiv hΩ_D (v_X : W1p volume Ω 2) =
        (v : W1p volume Ω_D 2) :=
    W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL
      e.symm.toAffineIsometryEquiv hΩ_X hΩ_D (v : W1p volume Ω_D 2)
  have hLHS := energyFormH1_one_comp_orthBasis hΩ_D u₀ (v_X : W1p volume Ω 2)
  have hRHS := integral_mul_comp_orthBasis hΩ_D (F_dom - Λ • u₀) (v_X : W1p volume Ω 2)
  rw [h_v_eq] at hLHS hRHS
  exact hLHS.trans (hG_inner.trans hRHS.symm)

/-- **Interior `W^{3,2}` regularity for the shifted Laplacian** on any open domain `Ω` in a
finite-dimensional real inner product space `X`: if `u₀ ∈ W^{1,2}(Ω)` satisfies
`-Δ u₀ + Λ u₀ = F_dom` against all `W_0^{1,2}(Ω)` test functions with `F_dom ∈ W^{1,2}(Ω)`, then
`u₀` lies in `W^{3,2}(V)` on every compactly contained open subset `V ⋐ Ω`. -/
theorem exists_interior_w32_of_shifted_laplacian
    {Ω : Opens X} (Λ : ℝ) {F_dom u₀ : W1p volume Ω 2}
    (hu₀ : ∀ v : W1p0 volume Ω 2,
      ⟪W1p.gradient u₀, W1p.gradient (v : W1p volume Ω 2)⟫_ℝ +
        Λ * ⟪W1p.value u₀, W1p.value (v : W1p volume Ω 2)⟫_ℝ =
      ⟪W1p.value F_dom, W1p.value (v : W1p volume Ω 2)⟫_ℝ)
    {V : Opens X}
    (hV_cpt : IsCompact (closure (V : Set X)))
    (hV_sub : closure (V : Set X) ⊆ (Ω : Set X)) :
    ∃ U_V : Wkp volume V 2 3,
      (Wkp.value 3 U_V : X → ℝ) =ᵐ[volume.restrict (V : Set X)] W1p.value u₀ := by
  let e : EuclideanSpace ℝ (Fin (finrank ℝ X)) ≃ₗᵢ[ℝ] X :=
    (stdOrthonormalBasis ℝ X).repr.symm
  let Ω_D : Opens (EuclideanSpace ℝ (Fin (finrank ℝ X))) :=
    ⟨e ⁻¹' (Ω : Set X), Ω.isOpen.preimage e.continuous⟩
  let V_D : Opens (EuclideanSpace ℝ (Fin (finrank ℝ X))) :=
    ⟨e ⁻¹' (V : Set X), V.isOpen.preimage e.continuous⟩
  have hΩ_D : (Ω_D : Set (EuclideanSpace ℝ (Fin (finrank ℝ X)))) =
      e.toAffineIsometryEquiv ⁻¹' (Ω : Set X) := rfl
  have hV_eq : (V : Set X) =
      e.symm ⁻¹' (V_D : Set (EuclideanSpace ℝ (Fin (finrank ℝ X)))) := by
    ext x; simp [V_D]
  let u_D : W1p volume Ω_D 2 :=
    W1p.compAffineIsometryEquivL e.toAffineIsometryEquiv hΩ_D u₀
  have hA1 : ∀ ξ : EuclideanSpace ℝ (Fin (finrank ℝ X)), (1 : ℝ) * ‖ξ‖ ^ 2 ≤
      (WithLp.ofLp ξ) ⬝ᵥ ((1 : Matrix _ _ ℝ) *ᵥ WithLp.ofLp ξ) :=
    fun ξ ↦ by
      rw [one_mul, Matrix.one_mulVec, ← real_inner_self_eq_norm_sq,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct]
  have hpde := interior_shifted_laplacian_energyFormH1 Λ hu₀ hΩ_D
  have hcl_V : closure (V_D : Set (EuclideanSpace ℝ (Fin (finrank ℝ X)))) =
      e ⁻¹' closure (V : Set X) :=
    e.toHomeomorph.preimage_closure (V : Set X) |>.symm
  have hV_D_cpt : IsCompact (closure (V_D : Set (EuclideanSpace ℝ (Fin (finrank ℝ X))))) := by
    rw [hcl_V]
    exact e.toHomeomorph.isClosedEmbedding.isCompact_preimage hV_cpt
  have hV_D_sub : closure (V_D : Set (EuclideanSpace ℝ (Fin (finrank ℝ X)))) ⊆
      (Ω_D : Set (EuclideanSpace ℝ (Fin (finrank ℝ X)))) := by
    rw [hcl_V]; exact Set.preimage_mono hV_sub
  refine (PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL
    (A := (1 : Matrix (Fin (finrank ℝ X)) (Fin (finrank ℝ X)) ℝ))
    zero_lt_one hA1 contDiffOn_const contDiffOn_const 1 hpde hV_D_cpt hV_D_sub).elim
    fun U_D hU_D ↦ ?_
  refine (exists_wkp_comp_linearIsometryEquiv e.symm hV_eq 3 U_D).elim
    fun U_V hU_V ↦ ?_
  refine ⟨U_V, hU_V.trans ?_⟩
  have hmp_V : MeasurePreserving e.symm
      (volume.restrict (V : Set X))
      (volume.restrict (V_D : Set _)) := by
    simpa only [← hV_eq] using
      e.symm.measurePreserving.restrict_preimage V_D.isOpen.measurableSet
  have hV_le_Ω : V_D ≤ Ω_D := SetLike.coe_subset_coe.mp (subset_closure.trans hV_D_sub)
  have h1 : (Wkp.value 3 U_D : EuclideanSpace ℝ (Fin (finrank ℝ X)) → ℝ)
      =ᵐ[volume.restrict (V_D : Set _)]
      fun x ↦ W1p.value u₀ (e x) := by
    rw [hU_D]
    exact (W1p.value_restrictL_ae hV_le_Ω u_D).trans
      ((W1p.value_compAffineIsometryEquivL_ae e.toAffineIsometryEquiv hΩ_D u₀).filter_mono
        (ae_mono (Measure.restrict_mono hV_le_Ω le_rfl)))
  filter_upwards [hmp_V.quasiMeasurePreserving.ae_eq_comp h1] with x hx
  simpa only [Function.comp_apply, e.apply_symm_apply] using hx

/-- Interior `W^{3,2}` regularity of a shifted Robin weak solution on any `V ⋐ Ω₀`. -/
private theorem exists_interior_w32_of_robin
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R) {L : ℝ≥0}
    (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L) (Λ σ : ℝ)
    {F_dom u₀ : W1p volume Ω₀ 2}
    (hu₀ : ∀ v : W1p volume Ω₀ 2,
      ⟪W1p.gradient u₀, W1p.gradient v⟫_ℝ + Λ * ⟪W1p.value u₀, W1p.value v⟫_ℝ -
        σ * ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded u₀,
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded v⟫_ℝ =
        ⟪W1p.value F_dom, W1p.value v⟫_ℝ)
    {V : Opens (WithLp 2 (ℝ × E))}
    (hV_cpt : IsCompact (closure (V : Set (WithLp 2 (ℝ × E)))))
    (hV_sub : closure (V : Set (WithLp 2 (ℝ × E))) ⊆ (Ω₀ : Set (WithLp 2 (ℝ × E)))) :
    ∃ U_V : Wkp volume V 2 3,
      (Wkp.value 3 U_V : WithLp 2 (ℝ × E) → ℝ)
        =ᵐ[volume.restrict (V : Set _)] W1p.value u₀ := by
  refine exists_interior_w32_of_shifted_laplacian Λ (F_dom := F_dom) (fun v ↦ ?_) hV_cpt hV_sub
  have htr0 : W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded
      (v : W1p volume Ω₀ 2) = 0 :=
    W1p.w1p0Submodule_le_ker_frontierTrace ENNReal.ofNat_ne_top hΩ₀ h.isBounded v.2
  have hu_v := hu₀ (v : W1p volume Ω₀ 2)
  rw [htr0, inner_zero_right, mul_zero, sub_zero] at hu_v
  exact hu_v

end InteriorRegularity

/-! ### Section 2: Boundary two-step half-space Robin bootstrap -/

section SmoothMulHelper

/-- Lift `a • w` (`a ∈ C^∞_c`, `w ∈ W^{1,2}(halfSpaceD)`) to `W^{1,2}(halfSpaceD)` via
`W1p.contDiffSMul`, returning an opaque element with its `a.e.` value formula. -/
private theorem exists_w1p_smooth_mul_halfSpaceD
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ}
    (ha_cd : ContDiff ℝ ∞ a) (ha_cpt : HasCompactSupport a)
    (w : W1p volume (halfSpaceD (E := E)) 2) :
    ∃ z : W1p volume (halfSpaceD (E := E)) 2,
      (W1p.value z : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
        =ᵐ[volume.restrict (halfSpaceD (E := E) : Set _)] fun x ↦ a x * W1p.value w x := by
  refine ((ha_cd.of_le (by simp)).exists_abs_le_and_norm_gradient_le ha_cpt).elim fun M hM ↦ ?_
  exact ⟨W1p.contDiffSMul a ha_cd hM.1 (fun x _ ↦ hM.2.1 x) (fun x _ ↦ hM.2.2 x) w,
    W1p.value_contDiffSMul_ae ha_cd hM.1 (fun x _ ↦ hM.2.1 x) (fun x _ ↦ hM.2.2 x) w⟩

end SmoothMulHelper

section BoundaryBootstrap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Step 1 of boundary bootstrap: obtain `W^{2,2}` regularity on `halfSpaceD` for
`χ₁ • (T u₀)`. -/
private theorem exists_collar_w22_step
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R) {L : ℝ≥0}
    (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L) (Λ σ : ℝ)
    {F_dom u₀ : W1p volume Ω₀ 2}
    (hu₀ : ∀ w : W1p volume Ω₀ 2,
      ⟪W1p.gradient u₀, W1p.gradient w⟫_ℝ + Λ * ⟪W1p.value u₀, W1p.value w⟫_ℝ -
        σ * ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded u₀,
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded w⟫_ℝ =
        ⟪W1p.value F_dom, W1p.value w⟫_ℝ)
    {x₀ : WithLp 2 (ℝ × E)} (C : OrthogonalCollarChart Ω₀ ψ x₀)
    {χ₁ η : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ}
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cpt : HasCompactSupport χ₁)
    {M₁ : ℝ} (hM₁0 : 0 ≤ M₁)
    (hχ₁_bd : ∀ y, |χ₁ y| ≤ M₁) (hχ₁_grad : ∀ y, ‖∇ χ₁ y‖ ≤ M₁)
    (hχ₁_tsupp : tsupport χ₁ ⊆ (eSplit (E := E)).symm ⁻¹'
      {z : WithLp 2 (ℝ × E) | |z.fst| ≤ 13 * C.δ / 16 ∧ ‖z.snd‖ ≤ 13 * C.δ / 16})
    (hχ₁_bdry : ∀ y : E, fderiv ℝ χ₁ (eSplit (WithLp.toLp 2 ((0 : ℝ), y)))
      (EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ 0) = 0)
    (hη_cd : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    (hη_one : ∀ z ∈ normalCylinder (E := E) (7 * C.δ / 8) (7 * C.δ / 8), η (eSplit z) = 1)
    (hη_tsupp : tsupport η ⊆ (eSplit (E := E)).symm ⁻¹'
      {z : WithLp 2 (ℝ × E) | |z.fst| ≤ 15 * C.δ / 16 ∧ ‖z.snd‖ ≤ 15 * C.δ / 16})
    {T : W1p volume Ω₀ 2 →L[ℝ] W1p volume (halfSpaceD (E := E)) 2}
    (hT : ∀ u : W1p volume Ω₀ 2,
      (∀ᵐ x ∂volume.restrict
          (((⟨(eSplit (E := E)).symm ⁻¹' normalCylinder (2 * C.δ) (2 * C.δ),
            (isOpen_normalCylinder _ _).preimage (eSplit (E := E)).symm.continuous⟩ ⊓
            halfSpaceD (E := E) : Opens _) : Set _)),
        W1p.value (T u) x = η x * W1p.value u (C.Φ (eSplit.symm x))) ∧
      (∀ᵐ x ∂volume.restrict ((tsupport η)ᶜ ∩ (halfSpaceD (E := E) : Set _)),
        W1p.value (T u) x = 0))
    {β : E → ℝ} (hβ_cd : ContDiff ℝ ∞ β) (hβ_cpt : HasCompactSupport β)
    (hβ_on : ∀ y : E, ‖y‖ ≤ 13 * C.δ / 16 →
      β y = σ * √(1 + ‖gradient C.φ y‖ ^ 2))
    (hTu₀_eq : ∀ᵐ x ∂volume.restrict
        (((⟨(eSplit (E := E)).symm ⁻¹' normalCylinder (7 * C.δ / 8) (7 * C.δ / 8),
          (isOpen_normalCylinder _ _).preimage (eSplit (E := E)).symm.continuous⟩ ⊓
          halfSpaceD (E := E) : Opens _) : Set _)),
      W1p.value (T u₀) x = W1p.value u₀ (C.Φ (eSplit.symm x))) :
    ∃ U_outer : Wkp volume (halfSpaceD (E := E)) 2 2,
      Wkp.firstOrder 1 U_outer =
        W1p.contDiffSMul χ₁ hχ₁_cd hM₁0 (fun x _ ↦ hχ₁_bd x)
          (fun x _ ↦ hχ₁_grad x) (T u₀) := by
  have hδ : 0 < C.δ := C.hδ
  let F' : W1p volume Ω₀ 2 := F_dom + (robinShift E r R σ - Λ) • u₀
  have hu₀' : ∀ w : W1p volume Ω₀ 2,
      robinBilinearForm hΩ₀ h.isBounded (robinShift E r R σ) σ u₀ w =
        ⟪W1p.value F', W1p.value w⟫_ℝ := fun w ↦ by
    have hF' : W1p.value F' =
        W1p.value F_dom + (robinShift E r R σ - Λ) • W1p.value u₀ := by
      simp only [F', ← W1p.valueL_apply, map_add, map_smul]
    rw [robinBilinearForm_apply, hF', inner_add_left, inner_smul_left, RCLike.conj_to_real]
    linarith [hu₀ w]
  refine (exists_collarPushExtL C (r₂ := 13 * C.δ / 16) (by linarith)
    hχ₁_cd hχ₁_cpt hM₁0 hχ₁_bd hχ₁_grad hχ₁_tsupp).elim fun E₁ hE₁ ↦ ?_
  let u₁ : W1p volume (halfSpaceD (E := E)) 2 :=
    W1p.contDiffSMul χ₁ hχ₁_cd hM₁0 (fun x _ ↦ hχ₁_bd x)
      (fun x _ ↦ hχ₁_grad x) (T u₀)
  have hu₁_tr : (halfSpaceTraceD u₁ : E → ℝ) =ᵐ[volume]
      fun y ↦ χ₁ (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) * halfSpaceTraceD (T u₀) y :=
    halfSpaceTraceD_eq_mul_of_value_ae_eq hχ₁_cd hχ₁_cpt
      (W1p.value_contDiffSMul_ae hχ₁_cd hM₁0 (fun x _ ↦ hχ₁_bd x)
        (fun x _ ↦ hχ₁_grad x) (T u₀))
  have hpde1 := collar_localized_robin_pde h hΩ₀ (robinShift E r R σ) σ hu₀' C
    (r₂ := 13 * C.δ / 16) (r_cut := 7 * C.δ / 8) (r_cut₂ := 15 * C.δ / 16)
    (by positivity) (by linarith) (by linarith) (by linarith)
    hχ₁_cd hχ₁_cpt hM₁0 hχ₁_bd hχ₁_grad hχ₁_tsupp hχ₁_bdry
    hη_cd hη_cpt hη_one hη_tsupp hT hE₁.2.2 hβ_on hTu₀_eq hu₁_tr
  have hsm1 := collarComm_smooth C hχ₁_cd hχ₁_cpt
  have hf1_mem : MemLp (fun x ↦
      (C.jacExt x * χ₁ x) * W1p.value (T F') x -
        (robinShift E r R σ * C.jacExt x * χ₁ x + collarCommDiv C χ₁ x) *
          W1p.value (T u₀) x -
        2 * ⟪collarCommVec C χ₁ x, W1p.gradient (T u₀) x⟫_ℝ) 2
      (volume.restrict (halfSpaceD (E := E) : Set _)) :=
    ((memLp_mul_of_hasCompactSupport (C.hjac_cd.mul hχ₁_cd).continuous C.hjac_cpt.mul_right
        (W1p.value (T F'))).sub
      (memLp_mul_of_hasCompactSupport
        (((contDiff_const.mul C.hjac_cd).mul hχ₁_cd).add hsm1.2.1).continuous
        ((((C.hjac_cpt.mul_left).mul_right)).add hsm1.2.2.1)
        (W1p.value (T u₀)))).sub
      ((memLp_inner_of_hasCompactSupport hsm1.2.2.2.1 hsm1.2.2.2.2
        (W1p.gradient (T u₀))).const_mul 2)
  have hf1_ex : ∃ f₁ : Lp ℝ 2 (volume.restrict (halfSpaceD (E := E) : Set _)),
      (f₁ : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
        =ᵐ[volume.restrict (halfSpaceD (E := E) : Set _)]
      fun x ↦ (C.jacExt x * χ₁ x) * W1p.value (T F') x -
        (robinShift E r R σ * C.jacExt x * χ₁ x + collarCommDiv C χ₁ x) *
          W1p.value (T u₀) x -
        2 * ⟪collarCommVec C χ₁ x, W1p.gradient (T u₀) x⟫_ℝ :=
    ⟨hf1_mem.toLp _, hf1_mem.coeFn_toLp⟩
  refine hf1_ex.elim fun f₁ hf₁_ae ↦ ?_
  refine ((hβ_cd.of_le (by simp)).exists_abs_le_and_norm_gradient_le hβ_cpt).elim
    fun Mβ hMβ ↦ ?_
  have hβ_lip : ∀ y₁ y₂ : E, |β y₁ - β y₂| ≤ Mβ * ‖y₁ - y₂‖ := by
    intro y₁ y₂
    have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := β) (s := Set.univ)
      (C := Mβ) (fun y _ ↦ hβ_cd.differentiable (by simp) y)
      (fun y _ ↦ ContinuousLinearMap.opNorm_le_bound _ hMβ.1 fun w ↦ by
        rw [Real.norm_eq_abs, ← inner_gradient_left]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hMβ.2.2 y) (norm_nonneg w)))
      convex_univ (mem_univ y₂) (mem_univ y₁)
    simpa only [Real.norm_eq_abs] using hlip
  have hzero : ∀ v : W1p volume (halfSpaceD (E := E)) 2,
      (∫ y : E, halfSpaceTraceD (Wkp.firstOrder 1
        (0 : Wkp volume (halfSpaceD (E := E)) 2 2)) y * halfSpaceTraceD v y) = 0 := fun v ↦ by
    have h0 : Wkp.firstOrder 1 (0 : Wkp volume (halfSpaceD (E := E)) 2 2) = 0 := by
      rw [← Wkp.firstOrderL_apply 1]; exact map_zero _
    rw [h0, halfSpaceTraceD_zero]
    calc ∫ y : E, (0 : Lp ℝ 2 (volume : Measure E)) y * halfSpaceTraceD v y
        = ∫ _ : E, (0 : ℝ) := integral_congr_ae <|
            (Lp.coeFn_zero ℝ 2 (volume : Measure E)).mono fun y hy ↦
              (congrArg (· * halfSpaceTraceD v y) hy).trans (zero_mul _)
      _ = 0 := integral_zero _ _
  exact exists_w22_of_halfSpaceD_robin C.ha C.hK hMβ.1 hMβ.1
    hβ_cd.continuous.aestronglyMeasurable hMβ.2.1 hβ_lip (f := f₁) (g_b := 0) (u := u₁)
    (fun v ↦ (hpde1 v).trans <|
      ((integral_congr_ae (hf₁_ae.mono fun x hx ↦
        congrArg (· * W1p.value v x) hx.symm)).trans (add_zero _).symm).trans
        (congrArg _ (hzero v).symm))

/-- Pull back a `W^{3,2}(halfSpaceD)` function matching `u₀ ∘ C.Φ ∘ eSplit.symm` on the
small cylinder `normalCylinder (δ/2) (δ/2)` to `W^{3,2}(C.smallNbhd ⊓ Ω₀)`. -/
private theorem pull_w32_halfSpaceD_to_collar_smallNbhd
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ}
    {x₀ : WithLp 2 (ℝ × E)} (C : OrthogonalCollarChart Ω₀ ψ x₀)
    {u₀ : W1p volume Ω₀ 2}
    (U_inner : Wkp volume (halfSpaceD (E := E)) 2 3)
    (hU_sm_eq : (Wkp.value 3 U_inner : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
      =ᵐ[volume.restrict
        (((⟨(eSplit (E := E)).symm ⁻¹' normalCylinder (C.δ / 2) (C.δ / 2),
            (isOpen_normalCylinder _ _).preimage (eSplit (E := E)).symm.continuous⟩ ⊓
          halfSpaceD (E := E) : Opens _) : Set _))]
      fun x ↦ W1p.value u₀ (C.Φ (eSplit.symm x))) :
    ∃ U_b : Wkp volume (C.smallNbhd ⊓ Ω₀) 2 3,
      (Wkp.value 3 U_b : WithLp 2 (ℝ × E) → ℝ)
        =ᵐ[volume.restrict ((C.smallNbhd ⊓ Ω₀ : Opens _) : Set _)] W1p.value u₀ := by
  let U_sm : Opens (WithLp 2 (ℝ × E)) :=
    ⟨normalCylinder (C.δ / 2) (C.δ / 2), isOpen_normalCylinder _ _⟩
  let U_sm_D : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E + 1))) :=
    ⟨(eSplit (E := E)).symm ⁻¹' (U_sm : Set _),
      U_sm.isOpen.preimage (eSplit (E := E)).symm.continuous⟩
  have hpre_sm : ((U_sm ⊓ normalHalfSpace (E := E) 0 : Opens _) : Set _) =
      (eSplit (E := E)) ⁻¹' ((U_sm_D ⊓ halfSpaceD (E := E) : Opens _) : Set _) := by
    ext z
    change z ∈ (U_sm : Set _) ∧ z ∈ (normalHalfSpace (E := E) 0 : Set _) ↔
      eSplit.symm (eSplit z) ∈ (U_sm : Set _) ∧
        z ∈ (eSplit (E := E)).toAffineIsometryEquiv ⁻¹' (halfSpaceD (E := E) : Set _)
    rw [eSplit.symm_apply_apply, ← coe_normalHalfSpace_eq_preimage_halfSpaceD]
  let U_sm_res : Wkp volume (U_sm_D ⊓ halfSpaceD (E := E)) 2 3 :=
    Wkp.restrictL (inf_le_right : U_sm_D ⊓ halfSpaceD (E := E) ≤ halfSpaceD (E := E)) 3 U_inner
  refine (exists_wkp_comp_linearIsometryEquiv (eSplit (E := E)) hpre_sm 3 U_sm_res).elim
    fun U_sm_X hU_sm_X ↦ ?_
  let U_b : Wkp volume (C.smallNbhd ⊓ Ω₀) 2 3 :=
    Wkp.compL C.hΦ_inv_cov_small ENNReal.ofNat_ne_top U_sm_X
  refine ⟨U_b, ?_⟩
  have hU_inner_sm : (Wkp.value 3 U_sm_res : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
      =ᵐ[volume.restrict ((U_sm_D ⊓ halfSpaceD (E := E) : Opens _) : Set _)]
    fun x ↦ W1p.value u₀ (C.Φ (eSplit.symm x)) :=
    (Wkp.value_restrictL_ae (inf_le_right : U_sm_D ⊓ halfSpaceD (E := E) ≤ _) 3 U_inner).trans
      hU_sm_eq
  have hmp_sm : MeasurePreserving (eSplit (E := E))
      (volume.restrict ((U_sm ⊓ normalHalfSpace (E := E) 0 : Opens _) : Set _))
      (volume.restrict ((U_sm_D ⊓ halfSpaceD (E := E) : Opens _) : Set _)) := by
    simpa only [← hpre_sm] using
      (eSplit (E := E)).measurePreserving.restrict_preimage
        (U_sm_D ⊓ halfSpaceD (E := E)).isOpen.measurableSet
  have hU_X_ae : ∀ᵐ z ∂volume.restrict
      ((U_sm ⊓ normalHalfSpace (E := E) 0 : Opens _) : Set _),
      Wkp.value 3 U_sm_X z = W1p.value u₀ (C.Φ z) := by
    filter_upwards [hU_sm_X, hmp_sm.quasiMeasurePreserving.ae_eq_comp hU_inner_sm] with z h1 h2
    simp only [Function.comp_apply, eSplit.symm_apply_apply] at h2
    exact h1.trans h2
  have hU_cyl_ae : ∀ᵐ z ∂volume.restrict
      (((⟨normalCylinder (2 * C.δ) (2 * C.δ), isOpen_normalCylinder _ _⟩ ⊓
        normalHalfSpace (E := E) 0 : Opens _) : Set _)),
      z ∈ (U_sm : Set _) → Wkp.value 3 U_sm_X z = W1p.value u₀ (C.Φ z) := by
    rw [ae_restrict_iff' (⟨normalCylinder (2 * C.δ) (2 * C.δ), isOpen_normalCylinder _ _⟩ ⊓
      normalHalfSpace (E := E) 0).isOpen.measurableSet]
    rw [ae_restrict_iff' (U_sm ⊓ normalHalfSpace (E := E) 0).isOpen.measurableSet] at hU_X_ae
    filter_upwards [hU_X_ae] with z hz ⟨_, hzH⟩ hzU
    exact hz ⟨hzU, hzH⟩
  have hinv_ae := (ae_comp_collar_inv C hU_cyl_ae).filter_mono
    (ae_mono (Measure.restrict_mono (inf_le_inf_right Ω₀ C.hV_small_le) le_rfl))
  filter_upwards [Wkp.value_compL_ae C.hΦ_inv_cov_small ENNReal.ofNat_ne_top U_sm_X,
    hinv_ae, ae_restrict_mem (C.smallNbhd ⊓ Ω₀).isOpen.measurableSet] with x h1 h2 ⟨hxS, _⟩
  rw [h1, h2 (C.hmaps_inv_small hxS)]
  exact congrArg (W1p.value u₀) (C.hrightInv (C.hV_small_le hxS))

omit [MeasurableSpace E] [BorelSpace E] in
/-- Construct the `W^{1,2}(halfSpaceD)` right-hand side `F_w1p` for Step 2 of the collar
bootstrap. -/
private theorem exists_collar_w32_rhs
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ}
    {x₀ : WithLp 2 (ℝ × E)} (C : OrthogonalCollarChart Ω₀ ψ x₀)
    {χ₂ : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ}
    (hχ₂_cd : ContDiff ℝ ∞ χ₂) (hχ₂_cpt : HasCompactSupport χ₂)
    (Λ₀ : ℝ) (F' : W1p volume (halfSpaceD (E := E)) 2)
    (U_outer : Wkp volume (halfSpaceD (E := E)) 2 2)
    {u₁ : W1p volume (halfSpaceD (E := E)) 2}
    (hU_outer : Wkp.firstOrder 1 U_outer = u₁) :
    ∃ F_w1p : W1p volume (halfSpaceD (E := E)) 2,
      (W1p.value F_w1p : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
        =ᵐ[volume.restrict (halfSpaceD (E := E) : Set _)]
      fun x ↦ (C.jacExt x * χ₂ x) * W1p.value F' x -
        (Λ₀ * C.jacExt x * χ₂ x + collarCommDiv C χ₂ x) * W1p.value u₁ x -
        2 * ⟪collarCommVec C χ₂ x, W1p.gradient u₁ x⟫_ℝ := by
  have hsm2 := collarComm_smooth C hχ₂_cd hχ₂_cpt
  let b := EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ
  choose D_u hD_u using fun j : Fin (finrank ℝ E + 1) ↦
    Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq U_outer (b j)
  have hD_grad : ∀ j, (W1p.value (D_u j) : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
      =ᵐ[volume.restrict (halfSpaceD (E := E) : Set _)]
      fun x ↦ ⟪W1p.gradient u₁ x, b j⟫_ℝ := fun j ↦ by
    have hwd : HasWeakLineDerivOn volume (halfSpaceD (E := E)) (W1p.value u₁)
        (W1p.value (D_u j)) (b j) := by
      have h1 := (hD_u j).1
      rw [← Wkp.value_firstOrder 1 U_outer, hU_outer] at h1
      exact h1
    exact (hwd.ae_eq ((W1p.hasWeakFDerivOn u₁).hasWeakLineDerivOn (b j))).mono fun x hx ↦ by
      simpa only [innerSL_apply_apply] using hx
  refine (exists_w1p_smooth_mul_halfSpaceD (C.hjac_cd.mul hχ₂_cd) (C.hjac_cpt.mul_right)
    F').elim fun F_a hF_a ↦ ?_
  refine (exists_w1p_smooth_mul_halfSpaceD
    (((contDiff_const (c := Λ₀)).mul C.hjac_cd).mul hχ₂_cd |>.add hsm2.2.1)
    (((C.hjac_cpt.mul_left).mul_right).add hsm2.2.2.1) u₁).elim fun F_b hF_b ↦ ?_
  have hF_j_ex : ∀ j : Fin (finrank ℝ E + 1),
      ∃ F_j : W1p volume (halfSpaceD (E := E)) 2,
        (W1p.value F_j : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
          =ᵐ[volume.restrict (halfSpaceD (E := E) : Set _)]
        fun x ↦ (2 * collarCommVec C χ₂ x j) * W1p.value (D_u j) x := fun j ↦
    exists_w1p_smooth_mul_halfSpaceD (contDiff_const.mul (hsm2.1 j).1)
      ((hsm2.1 j).2.mul_left) (D_u j)
  choose F_j hF_j using hF_j_ex
  let F_w1p : W1p volume (halfSpaceD (E := E)) 2 := F_a - F_b - ∑ j, F_j j
  refine ⟨F_w1p, ?_⟩
  have hval_sub1 : W1p.value F_w1p =
      W1p.value F_a - W1p.value F_b - ∑ j, W1p.value (F_j j) := by
    simp only [F_w1p, ← W1p.valueL_apply, map_sub, map_sum]
  have hsum_ae : (⇑(∑ j : Fin (finrank ℝ E + 1), W1p.value (F_j j)) :
      EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
      =ᵐ[volume.restrict (halfSpaceD (E := E) : Set _)]
    fun x ↦ ∑ j, W1p.value (F_j j) x := by
    clear hval_sub1
    induction (Finset.univ : Finset (Fin (finrank ℝ E + 1))) using Finset.cons_induction with
    | empty =>
      rw [Finset.sum_empty]
      exact (Lp.coeFn_zero ℝ 2 (volume.restrict (halfSpaceD (E := E) :
        Set (EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))))).mono fun _ hx ↦
        hx.trans (Finset.sum_empty.symm)
    | cons a s has ih =>
      rw [Finset.sum_cons]
      filter_upwards [Lp.coeFn_add (W1p.value (F_j a)) (∑ j ∈ s, W1p.value (F_j j)), ih]
        with x h1 h2
      exact h1.trans ((congrArg (W1p.value (F_j a) x + ·) h2).trans
        (Finset.sum_cons (f := fun j ↦ W1p.value (F_j j) x) has).symm)
  rw [hval_sub1]
  filter_upwards [Lp.coeFn_sub (W1p.value F_a - W1p.value F_b) (∑ j, W1p.value (F_j j)),
    Lp.coeFn_sub (W1p.value F_a) (W1p.value F_b),
    hF_a, hF_b, hsum_ae, ae_all_iff.2 hF_j, ae_all_iff.2 hD_grad]
    with x hs1 hs2 ha hb hsum hfj hdg
  have hdot : (∑ j : Fin (finrank ℝ E + 1), W1p.value (F_j j) x) =
      2 * ⟪collarCommVec C χ₂ x, W1p.gradient u₁ x⟫_ℝ := by
    have h1 : (∑ j : Fin (finrank ℝ E + 1), W1p.value (F_j j) x) =
        2 * ∑ j, collarCommVec C χ₂ x j * ⟪W1p.gradient u₁ x, b j⟫_ℝ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc W1p.value (F_j j) x
          = (2 * collarCommVec C χ₂ x j) * W1p.value (D_u j) x := hfj j
        _ = (2 * collarCommVec C χ₂ x j) * ⟪W1p.gradient u₁ x, b j⟫_ℝ :=
            congrArg _ (hdg j)
        _ = 2 * (collarCommVec C χ₂ x j * ⟪W1p.gradient u₁ x, b j⟫_ℝ) := by ring
    have h2 : (∑ j : Fin (finrank ℝ E + 1),
          collarCommVec C χ₂ x j * ⟪W1p.gradient u₁ x, b j⟫_ℝ) =
        ⟪collarCommVec C χ₂ x, W1p.gradient u₁ x⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right,
        RCLike.conj_to_real, one_mul, star_trivial, mul_comm]
    exact h1.trans (congrArg (2 * ·) h2)
  calc (W1p.value F_a - W1p.value F_b - ∑ j, W1p.value (F_j j)) x
      = (W1p.value F_a - W1p.value F_b) x - (∑ j, W1p.value (F_j j)) x := hs1
    _ = (W1p.value F_a x - W1p.value F_b x) - ∑ j, W1p.value (F_j j) x :=
        congr_arg₂ (· - ·) hs2 hsum
    _ = ((C.jacExt x * χ₂ x) * W1p.value F' x -
          (Λ₀ * C.jacExt x * χ₂ x + collarCommDiv C χ₂ x) *
            W1p.value u₁ x) -
          2 * ⟪collarCommVec C χ₂ x, W1p.gradient u₁ x⟫_ℝ :=
        congr_arg₂ (· - ·) (congr_arg₂ (· - ·) ha hb) hdot

/-- Step 2 of the collar bootstrap: given `U_outer : W^{2,2}(halfSpaceD)` lifting `u₁`, build
the `W^{1,2}` RHS for `u₂ = χ₂ • u₁` and lift `u₂` to `W^{3,2}(halfSpaceD)` via
`exists_w32_of_halfSpaceD_robin`. -/
private theorem exists_collar_w32_step
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R) {L : ℝ≥0}
    (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L) (Λ σ : ℝ)
    {F_dom u₀ : W1p volume Ω₀ 2}
    (hu₀ : ∀ w : W1p volume Ω₀ 2,
      ⟪W1p.gradient u₀, W1p.gradient w⟫_ℝ + Λ * ⟪W1p.value u₀, W1p.value w⟫_ℝ -
        σ * ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded u₀,
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded w⟫_ℝ =
        ⟪W1p.value F_dom, W1p.value w⟫_ℝ)
    {x₀ : WithLp 2 (ℝ × E)} (C : OrthogonalCollarChart Ω₀ ψ x₀)
    {χ₂ : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ}
    (hχ₂_cd : ContDiff ℝ ∞ χ₂) (hχ₂_cpt : HasCompactSupport χ₂)
    {M₂ : ℝ} (hM₂0 : 0 ≤ M₂) (hχ₂_bd : ∀ x, |χ₂ x| ≤ M₂)
    (hχ₂_grad : ∀ x, ‖gradient χ₂ x‖ ≤ M₂)
    (hχ₂_one : ∀ z ∈ normalCylinder (E := E) (C.δ / 2) (C.δ / 2), χ₂ (eSplit z) = 1)
    (hχ₂_tsupp : ∀ x ∈ tsupport χ₂,
      |(eSplit.symm x).fst| ≤ 5 * C.δ / 8 ∧ ‖(eSplit.symm x).snd‖ ≤ 5 * C.δ / 8)
    (hχ₂_bdry : ∀ y : E, fderiv ℝ χ₂ (eSplit (WithLp.toLp 2 ((0 : ℝ), y)))
      (EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ 0) = 0)
    {η : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ}
    (hη_cd : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    (hη_one2 : ∀ z ∈ normalCylinder (E := E) (3 * C.δ / 4) (3 * C.δ / 4), η (eSplit z) = 1)
    (hη_tsupp : ∀ x ∈ tsupport η,
      |(eSplit.symm x).fst| ≤ 15 * C.δ / 16 ∧ ‖(eSplit.symm x).snd‖ ≤ 15 * C.δ / 16)
    {T : W1p volume Ω₀ 2 →L[ℝ] W1p volume (halfSpaceD (E := E)) 2}
    (hT : ∀ u : W1p volume Ω₀ 2,
      (∀ᵐ x ∂volume.restrict
          (((⟨(eSplit (E := E)).symm ⁻¹' normalCylinder (2 * C.δ) (2 * C.δ),
            (isOpen_normalCylinder _ _).preimage (eSplit (E := E)).symm.continuous⟩ ⊓
            halfSpaceD (E := E) : Opens _) : Set _)),
        W1p.value (T u) x = η x * W1p.value u (C.Φ (eSplit.symm x))) ∧
      (∀ᵐ x ∂volume.restrict ((tsupport η)ᶜ ∩ (halfSpaceD (E := E) : Set _)),
        W1p.value (T u) x = 0))
    {β : E → ℝ} (hβ_cd : ContDiff ℝ ∞ β) (hβ_cpt : HasCompactSupport β)
    (hβ_on2 : ∀ y : E, ‖y‖ ≤ 5 * C.δ / 8 →
      β y = σ * √(1 + ‖gradient C.φ y‖ ^ 2))
    {u₁ : W1p volume (halfSpaceD (E := E)) 2}
    (U_outer : Wkp volume (halfSpaceD (E := E)) 2 2)
    (hU_outer : Wkp.firstOrder 1 U_outer = u₁)
    (hu₁_eq : ∀ᵐ x ∂volume.restrict
        (((⟨(eSplit (E := E)).symm ⁻¹' normalCylinder (3 * C.δ / 4) (3 * C.δ / 4),
          (isOpen_normalCylinder _ _).preimage (eSplit (E := E)).symm.continuous⟩ ⊓
          halfSpaceD (E := E) : Opens _) : Set _)),
      W1p.value u₁ x = W1p.value u₀ (C.Φ (eSplit.symm x)))
    (hu₂_tr : (halfSpaceTraceD (W1p.contDiffSMul χ₂ hχ₂_cd hM₂0 (fun x _ ↦ hχ₂_bd x)
        (fun x _ ↦ hχ₂_grad x) u₁) : E → ℝ) =ᵐ[volume]
      fun y ↦ χ₂ (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) * halfSpaceTraceD (T u₀) y) :
    ∃ U_inner : Wkp volume (halfSpaceD (E := E)) 2 3,
      (Wkp.value 3 U_inner : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
        =ᵐ[volume.restrict
          (((⟨(eSplit (E := E)).symm ⁻¹' normalCylinder (C.δ / 2) (C.δ / 2),
              (isOpen_normalCylinder _ _).preimage (eSplit (E := E)).symm.continuous⟩ ⊓
            halfSpaceD (E := E) : Opens _) : Set _))]
        fun x ↦ W1p.value u₀ (C.Φ (eSplit.symm x)) := by
  have hδ : 0 < C.δ := C.hδ
  have hF'_ex : ∃ F' : W1p volume Ω₀ 2,
      ∀ w : W1p volume Ω₀ 2,
        robinBilinearForm hΩ₀ h.isBounded (robinShift E r R σ) σ u₀ w =
          ⟪W1p.value F', W1p.value w⟫_ℝ := by
    refine ⟨F_dom + (robinShift E r R σ - Λ) • u₀, fun w ↦ ?_⟩
    have hF' : W1p.value (F_dom + (robinShift E r R σ - Λ) • u₀) =
        W1p.value F_dom + (robinShift E r R σ - Λ) • W1p.value u₀ := by
      simp only [← W1p.valueL_apply, map_add, map_smul]
    rw [robinBilinearForm_apply, hF', inner_add_left, inner_smul_left, RCLike.conj_to_real]
    linarith [hu₀ w]
  refine hF'_ex.elim fun F' hu₀' ↦ ?_
  refine (exists_collarPushExtL C (r₂ := 5 * C.δ / 8) (by linarith)
    hχ₂_cd hχ₂_cpt hM₂0 hχ₂_bd hχ₂_grad hχ₂_tsupp).elim fun E₂ hE₂ ↦ ?_
  let u₂ : W1p volume (halfSpaceD (E := E)) 2 :=
    W1p.contDiffSMul χ₂ hχ₂_cd hM₂0 (fun x _ ↦ hχ₂_bd x) (fun x _ ↦ hχ₂_grad x) u₁
  have hpde2 := collar_localized_robin_pde h hΩ₀ (robinShift E r R σ) σ hu₀' C
    (r₂ := 5 * C.δ / 8) (r_cut := 3 * C.δ / 4) (r_cut₂ := 15 * C.δ / 16)
    (by positivity) (by linarith) (by linarith) (by linarith)
    hχ₂_cd hχ₂_cpt hM₂0 hχ₂_bd hχ₂_grad hχ₂_tsupp hχ₂_bdry
    hη_cd hη_cpt hη_one2 hη_tsupp hT hE₂.2.2 hβ_on2 hu₁_eq hu₂_tr
  refine (exists_collar_w32_rhs C hχ₂_cd hχ₂_cpt (robinShift E r R σ) (T F')
    U_outer hU_outer).elim fun F_w1p hFw1p_ae ↦ ?_
  refine (exists_w32_of_halfSpaceD_robin C.ha C.hK C.ha_cd C.ha_d1 C.ha_d2 C.ha_bdry
    hβ_cd hβ_cpt (F := F_w1p) (u := u₂) (fun v ↦ (hpde2 v).trans <| by
      refine integral_congr_ae ?_
      filter_upwards [hFw1p_ae] with x hx
      exact congrArg (· * W1p.value v x) hx.symm)).elim fun U_inner hU_inner ↦ ?_
  refine ⟨U_inner, ?_⟩
  have hle : (⟨(eSplit (E := E)).symm ⁻¹' normalCylinder (C.δ / 2) (C.δ / 2),
        (isOpen_normalCylinder _ _).preimage (eSplit (E := E)).symm.continuous⟩ ⊓
      halfSpaceD (E := E) : Opens _) ≤
      ⟨(eSplit (E := E)).symm ⁻¹' normalCylinder (3 * C.δ / 4) (3 * C.δ / 4),
        (isOpen_normalCylinder _ _).preimage (eSplit (E := E)).symm.continuous⟩ ⊓
      halfSpaceD (E := E) := by
    intro x ⟨hx1, hx2⟩
    have hm := mem_normalCylinder.1 hx1
    exact ⟨mem_normalCylinder.2 ⟨by linarith, by linarith, by linarith⟩, hx2⟩
  rw [hU_inner]
  filter_upwards [(W1p.value_contDiffSMul_ae hχ₂_cd hM₂0 (fun x _ ↦ hχ₂_bd x)
      (fun x _ ↦ hχ₂_grad x) u₁).filter_mono
      (ae_mono (Measure.restrict_mono inf_le_right le_rfl)),
    hu₁_eq.filter_mono (ae_mono (Measure.restrict_mono hle le_rfl)),
    ae_restrict_mem (⟨(eSplit (E := E)).symm ⁻¹' normalCylinder (C.δ / 2) (C.δ / 2),
        (isOpen_normalCylinder _ _).preimage (eSplit (E := E)).symm.continuous⟩ ⊓
      halfSpaceD (E := E)).isOpen.measurableSet] with x h1 h2 ⟨hxc, _⟩
  have hχ₂_1 : χ₂ x = 1 := by
    simpa only [eSplit.apply_symm_apply] using hχ₂_one (eSplit.symm x) hxc
  exact h1.trans ((smul_eq_mul _ _).trans ((congrArg (· * _) hχ₂_1).trans ((one_mul _).trans h2)))

/-- Boundary `W^{3,2}` regularity on `C.smallNbhd ⊓ Ω₀` around `x₀ ∈ ∂Ω₀` via the two-step
half-space Robin bootstrap (`W^{1,2}` to `W^{2,2}` to `W^{3,2}`). -/
private theorem exists_collar_w32_of_robin
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R) {L : ℝ≥0}
    (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L) (Λ σ : ℝ)
    {F_dom u₀ : W1p volume Ω₀ 2}
    (hu₀ : ∀ w : W1p volume Ω₀ 2,
      ⟪W1p.gradient u₀, W1p.gradient w⟫_ℝ + Λ * ⟪W1p.value u₀, W1p.value w⟫_ℝ -
        σ * ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded u₀,
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded w⟫_ℝ =
        ⟪W1p.value F_dom, W1p.value w⟫_ℝ)
    {x₀ : WithLp 2 (ℝ × E)} (C : OrthogonalCollarChart Ω₀ ψ x₀) :
    ∃ U_b : Wkp volume (C.smallNbhd ⊓ Ω₀) 2 3,
      (Wkp.value 3 U_b : WithLp 2 (ℝ × E) → ℝ)
        =ᵐ[volume.restrict ((C.smallNbhd ⊓ Ω₀ : Opens _) : Set _)] W1p.value u₀ := by
  have hδ : 0 < C.δ := C.hδ
  refine (exists_product_cylinder_bump_D (E := E) (r₁ := 7 * C.δ / 8) (r₂ := 15 * C.δ / 16)
    (by positivity) (by linarith)).elim fun η hη ↦ ?_
  refine (exists_product_cylinder_bump_D (E := E) (r₁ := 3 * C.δ / 4) (r₂ := 13 * C.δ / 16)
    (by positivity) (by linarith)).elim fun χ₁ hχ₁ ↦ ?_
  refine (exists_product_cylinder_bump_D (E := E) (r₁ := C.δ / 2) (r₂ := 5 * C.δ / 8)
    (by positivity) (by linarith)).elim fun χ₂ hχ₂ ↦ ?_
  refine ((hχ₁.1.of_le (by simp)).exists_abs_le_and_norm_gradient_le hχ₁.2.1).elim
    fun M₁ hM₁ ↦ ?_
  refine ((hχ₂.1.of_le (by simp)).exists_abs_le_and_norm_gradient_le hχ₂.2.1).elim
    fun M₂ hM₂ ↦ ?_
  refine (exists_collarCutPullL C (r₂ := 15 * C.δ / 16) (by linarith)
    hη.1 hη.2.1 hη.2.2.2.2.1).elim fun T hT ↦ ?_
  refine (exists_smooth_boundary_weight C (r₂ := 13 * C.δ / 16)
    (by positivity) (by linarith) σ).elim fun β hβ ↦ ?_
  have hTu₀_eq : ∀ᵐ x ∂volume.restrict
      (((⟨(eSplit (E := E)).symm ⁻¹' normalCylinder (7 * C.δ / 8) (7 * C.δ / 8),
        (isOpen_normalCylinder _ _).preimage (eSplit (E := E)).symm.continuous⟩ ⊓
        halfSpaceD (E := E) : Opens _) : Set _)),
      W1p.value (T u₀) x = W1p.value u₀ (C.Φ (eSplit.symm x)) := by
    have hle : (⟨(eSplit (E := E)).symm ⁻¹' normalCylinder (7 * C.δ / 8) (7 * C.δ / 8),
        (isOpen_normalCylinder _ _).preimage (eSplit (E := E)).symm.continuous⟩ ⊓
        halfSpaceD (E := E) : Opens _) ≤
        ⟨(eSplit (E := E)).symm ⁻¹' normalCylinder (2 * C.δ) (2 * C.δ),
          (isOpen_normalCylinder _ _).preimage (eSplit (E := E)).symm.continuous⟩ ⊓
        halfSpaceD (E := E) := by
      intro x ⟨hx1, hx2⟩
      have hm := mem_normalCylinder.1 hx1
      exact ⟨mem_normalCylinder.2 ⟨by linarith, by linarith, by linarith⟩, hx2⟩
    filter_upwards [(hT u₀).1.filter_mono (ae_mono (Measure.restrict_mono hle le_rfl)),
      ae_restrict_mem
        (⟨(eSplit (E := E)).symm ⁻¹' normalCylinder (7 * C.δ / 8) (7 * C.δ / 8),
          (isOpen_normalCylinder _ _).preimage (eSplit (E := E)).symm.continuous⟩ ⊓
          halfSpaceD (E := E)).isOpen.measurableSet] with x hx ⟨hxc, _⟩
    have hη1 : η x = 1 := by
      simpa only [eSplit.apply_symm_apply] using hη.2.2.2.1 (eSplit.symm x) hxc
    exact hx.trans ((congrArg (· * _) hη1).trans (one_mul _))
  refine (exists_collar_w22_step h hΩ₀ Λ σ hu₀ C hχ₁.1 hχ₁.2.1 hM₁.1 hM₁.2.1 hM₁.2.2
    hχ₁.2.2.2.2.1 hχ₁.2.2.2.2.2 hη.1 hη.2.1 hη.2.2.2.1 hη.2.2.2.2.1 hT
    hβ.1 hβ.2.1 hβ.2.2 hTu₀_eq).elim fun U_outer hU_outer ↦ ?_
  let u₁ : W1p volume (halfSpaceD (E := E)) 2 :=
    W1p.contDiffSMul χ₁ hχ₁.1 hM₁.1 (fun x _ ↦ hM₁.2.1 x) (fun x _ ↦ hM₁.2.2 x) (T u₀)
  have hu₁_val := W1p.value_contDiffSMul_ae hχ₁.1 hM₁.1 (fun x _ ↦ hM₁.2.1 x)
    (fun x _ ↦ hM₁.2.2 x) (T u₀)
  have hu₁_eq : ∀ᵐ x ∂volume.restrict
      (((⟨(eSplit (E := E)).symm ⁻¹' normalCylinder (3 * C.δ / 4) (3 * C.δ / 4),
        (isOpen_normalCylinder _ _).preimage (eSplit (E := E)).symm.continuous⟩ ⊓
        halfSpaceD (E := E) : Opens _) : Set _)),
      W1p.value u₁ x = W1p.value u₀ (C.Φ (eSplit.symm x)) := by
    have hle : (⟨(eSplit (E := E)).symm ⁻¹' normalCylinder (3 * C.δ / 4) (3 * C.δ / 4),
        (isOpen_normalCylinder _ _).preimage (eSplit (E := E)).symm.continuous⟩ ⊓
        halfSpaceD (E := E) : Opens _) ≤
        ⟨(eSplit (E := E)).symm ⁻¹' normalCylinder (7 * C.δ / 8) (7 * C.δ / 8),
          (isOpen_normalCylinder _ _).preimage (eSplit (E := E)).symm.continuous⟩ ⊓
        halfSpaceD (E := E) := by
      intro x ⟨hx1, hx2⟩
      have hm := mem_normalCylinder.1 hx1
      exact ⟨mem_normalCylinder.2 ⟨by linarith, by linarith, by linarith⟩, hx2⟩
    filter_upwards [hu₁_val.filter_mono (ae_mono (Measure.restrict_mono inf_le_right le_rfl)),
      hTu₀_eq.filter_mono (ae_mono (Measure.restrict_mono hle le_rfl)),
      ae_restrict_mem
        (⟨(eSplit (E := E)).symm ⁻¹' normalCylinder (3 * C.δ / 4) (3 * C.δ / 4),
          (isOpen_normalCylinder _ _).preimage (eSplit (E := E)).symm.continuous⟩ ⊓
          halfSpaceD (E := E)).isOpen.measurableSet] with x h1 h2 ⟨hxc, _⟩
    have hχ₁_1 : χ₁ x = 1 := by
      simpa only [eSplit.apply_symm_apply] using hχ₁.2.2.2.1 (eSplit.symm x) hxc
    exact h1.trans ((smul_eq_mul _ _).trans ((congrArg (· * _) hχ₁_1).trans ((one_mul _).trans h2)))
  have hu₂_val_T : (W1p.value (W1p.contDiffSMul χ₂ hχ₂.1 hM₂.1 (fun x _ ↦ hM₂.2.1 x)
        (fun x _ ↦ hM₂.2.2 x) u₁) : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
      =ᵐ[volume.restrict (halfSpaceD (E := E) : Set _)]
      fun x ↦ χ₂ x * W1p.value (T u₀) x := by
    filter_upwards [W1p.value_contDiffSMul_ae hχ₂.1 hM₂.1 (fun x _ ↦ hM₂.2.1 x)
        (fun x _ ↦ hM₂.2.2 x) u₁, hu₁_val] with x h2 h1
    refine (h2.trans ((smul_eq_mul _ _).trans
      (congrArg (χ₂ x * ·) (h1.trans (smul_eq_mul _ _))))).trans ?_
    by_cases hx : x ∈ tsupport χ₂
    · have ⟨ha, hb⟩ := hχ₂.2.2.2.2.1 hx
      have hmem : eSplit.symm x ∈ normalCylinder (E := E) (3 * C.δ / 4) (3 * C.δ / 4) :=
        mem_normalCylinder.2 ⟨by linarith [(abs_le.1 ha).1],
          by linarith [(abs_le.1 ha).2], by linarith⟩
      have hχ₁_1 : χ₁ x = 1 := by
        simpa only [eSplit.apply_symm_apply] using hχ₁.2.2.2.1 (eSplit.symm x) hmem
      exact congrArg (χ₂ x * ·) ((congrArg (· * _) hχ₁_1).trans (one_mul _))
    · have h0 : χ₂ x = 0 := image_eq_zero_of_notMem_tsupport hx
      exact (congrArg (· * _) h0).trans
        ((zero_mul _).trans ((zero_mul _).symm.trans (congrArg (· * _) h0).symm))
  have hu₂_tr : (halfSpaceTraceD (W1p.contDiffSMul χ₂ hχ₂.1 hM₂.1 (fun x _ ↦ hM₂.2.1 x)
        (fun x _ ↦ hM₂.2.2 x) u₁) : E → ℝ) =ᵐ[volume]
      fun y ↦ χ₂ (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) * halfSpaceTraceD (T u₀) y :=
    halfSpaceTraceD_eq_mul_of_value_ae_eq hχ₂.1 hχ₂.2.1 hu₂_val_T
  have hβ_on2 : ∀ y : E, ‖y‖ ≤ 5 * C.δ / 8 →
      β y = σ * √(1 + ‖gradient C.φ y‖ ^ 2) :=
    fun y hy ↦ hβ.2.2 y (by linarith)
  have hη_one2 : ∀ z ∈ normalCylinder (E := E) (3 * C.δ / 4) (3 * C.δ / 4),
      η (eSplit z) = 1 := fun z hz ↦ hη.2.2.2.1 z (by
    have hm := mem_normalCylinder.1 hz
    exact mem_normalCylinder.2 ⟨by linarith, by linarith, by linarith⟩)
  refine (exists_collar_w32_step h hΩ₀ Λ σ hu₀ C hχ₂.1 hχ₂.2.1 hM₂.1 hM₂.2.1 hM₂.2.2
    hχ₂.2.2.2.1 hχ₂.2.2.2.2.1 hχ₂.2.2.2.2.2 hη.1 hη.2.1 hη_one2 hη.2.2.2.2.1 hT
    hβ.1 hβ.2.1 hβ_on2 U_outer hU_outer hu₁_eq hu₂_tr).elim fun U_inner hU_inner ↦ ?_
  exact pull_w32_halfSpaceD_to_collar_smallNbhd C U_inner hU_inner

end BoundaryBootstrap

/-! ### Section 3: Global `W^{3,2}` regularity by finite gluing -/

section GlobalRobinRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Global `W^{3,2}` regularity for shifted Robin weak solutions** on a smooth bounded convex
domain `Ω₀ = {ψ < 0}` in `WithLp 2 (ℝ × E)` for arbitrary shift `Λ : ℝ` and Robin parameter
`σ : ℝ`: every weak solution `u₀ ∈ W^{1,2}(Ω₀)` with source `F_dom ∈ W^{1,2}(Ω₀)` lifts to a
global `W^{3,2}(Ω₀)` function `U₀`. -/
theorem exists_w32_of_shifted_robin_weak_solution
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R) {L : ℝ≥0}
    (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L) (Λ σ : ℝ)
    {F_dom u₀ : W1p volume Ω₀ 2}
    (hu₀ : ∀ v : W1p volume Ω₀ 2,
      ⟪W1p.gradient u₀, W1p.gradient v⟫_ℝ + Λ * ⟪W1p.value u₀, W1p.value v⟫_ℝ -
        σ * ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded u₀,
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded v⟫_ℝ =
        ⟪W1p.value F_dom, W1p.value v⟫_ℝ) :
    ∃ U₀ : Wkp volume Ω₀ 2 3, Wkp.value 3 U₀ = W1p.value u₀ := by
  let X := WithLp 2 (ℝ × E)
  have hbdry_ex : ∀ x : frontier (Ω₀ : Set X),
      ∃ (V : Opens X) (U : Wkp volume (V ⊓ Ω₀) 2 3),
        (x : X) ∈ V ∧
        (Wkp.value 3 U : X → ℝ) =ᵐ[volume.restrict ((V ⊓ Ω₀ : Opens X) : Set X)]
          W1p.value u₀ := fun x ↦ by
    refine (h.exists_orthogonalCollarChart x.2).elim fun C ↦ ?_
    refine (exists_collar_w32_of_robin h hΩ₀ Λ σ hu₀ C).elim fun U_b hU_b ↦ ?_
    exact ⟨C.smallNbhd, U_b, C.hx₀_small, hU_b⟩
  choose V_b U_b hxV_b hUb_ae using hbdry_ex
  have hfr_cpt : IsCompact (frontier (Ω₀ : Set X)) :=
    h.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfr_cov : frontier (Ω₀ : Set X) ⊆ ⋃ x : frontier (Ω₀ : Set X), (V_b x : Set X) :=
    fun x hx ↦ Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxV_b ⟨x, hx⟩⟩
  refine (hfr_cpt.elim_finite_subcover (fun x : frontier (Ω₀ : Set X) ↦ (V_b x : Set X))
    (fun x ↦ (V_b x).isOpen) hfr_cov).elim fun t_b ht_b ↦ ?_
  let K_int : Set X := closure (Ω₀ : Set X) \ ⋃ x ∈ t_b, (V_b x : Set X)
  have hK_cpt : IsCompact K_int :=
    h.isCompact_closure.diff (isOpen_biUnion fun x _ ↦ (V_b x).isOpen)
  have hK_sub : K_int ⊆ (Ω₀ : Set X) := fun y ⟨hyc, hyn⟩ ↦ by
    by_contra hyΩ
    exact hyn (ht_b ⟨hyc, by rwa [Ω₀.isOpen.interior_eq]⟩)
  have hint_ex : ∀ y : K_int,
      ∃ (W : Opens X) (U : Wkp volume W 2 3),
        (y : X) ∈ W ∧ W ≤ Ω₀ ∧
        (Wkp.value 3 U : X → ℝ) =ᵐ[volume.restrict (W : Set X)] W1p.value u₀ := fun y ↦ by
    have hyΩ : (y : X) ∈ (Ω₀ : Set X) := hK_sub y.2
    refine (Metric.isOpen_iff.1 Ω₀.isOpen y.1 hyΩ).elim fun ρ hρ ↦ ?_
    let W : Opens X := ⟨Metric.ball y.1 (ρ / 2), Metric.isOpen_ball⟩
    have hW_sub : closure (W : Set X) ⊆ (Ω₀ : Set X) :=
      (Metric.closure_ball_subset_closedBall).trans
        ((Metric.closedBall_subset_ball (by linarith [hρ.1])).trans hρ.2)
    have hW_cpt : IsCompact (closure (W : Set X)) :=
      (isCompact_closedBall y.1 (ρ / 2)).of_isClosed_subset isClosed_closure
        Metric.closure_ball_subset_closedBall
    refine (exists_interior_w32_of_robin h hΩ₀ Λ σ hu₀ hW_cpt hW_sub).elim fun U hU ↦ ?_
    exact ⟨W, U, Metric.mem_ball_self (by linarith [hρ.1]),
      SetLike.coe_subset_coe.1 (subset_closure.trans hW_sub), hU⟩
  choose W_i U_i hyW_i hWi_le hUi_ae using hint_ex
  have hK_cov : K_int ⊆ ⋃ y : K_int, (W_i y : Set X) :=
    fun y hy ↦ Set.mem_iUnion.2 ⟨⟨y, hy⟩, hyW_i ⟨y, hy⟩⟩
  refine (hK_cpt.elim_finite_subcover (fun y : K_int ↦ (W_i y : Set X))
    (fun y ↦ (W_i y).isOpen) hK_cov).elim fun t_i ht_i ↦ ?_
  let ι := {x // x ∈ t_b} ⊕ {y // y ∈ t_i}
  let V : ι → Opens X := Sum.elim (fun x ↦ V_b x.1 ⊓ Ω₀) (fun y ↦ W_i y.1)
  let w : ∀ i : ι, Wkp volume (V i) 2 3 :=
    fun i ↦ match i with
      | Sum.inl x => U_b x.1
      | Sum.inr y => U_i y.1
  have hle : ∀ i : ι, V i ≤ Ω₀ := fun i ↦ by
    cases i with
    | inl x => exact inf_le_right
    | inr y => exact hWi_le y.1
  have hcov : Ω₀ ≤ ⨆ i : ι, V i := fun z hz ↦ by
    rw [Opens.mem_iSup]
    by_cases hzb : z ∈ ⋃ x ∈ t_b, (V_b x : Set X)
    · rw [Set.mem_iUnion₂] at hzb
      refine hzb.elim fun x hx ↦ hx.elim fun hxt hzx ↦ ?_
      exact ⟨Sum.inl ⟨x, hxt⟩, ⟨hzx, hz⟩⟩
    · have hzK : z ∈ K_int := ⟨subset_closure hz, hzb⟩
      have hzi := ht_i hzK
      rw [Set.mem_iUnion₂] at hzi
      refine hzi.elim fun y hy ↦ hy.elim fun hyt hzy ↦ ?_
      exact ⟨Sum.inr ⟨y, hyt⟩, hzy⟩
  have hw_ae : ∀ i : ι,
      (Wkp.value 3 (w i) : X → ℝ) =ᵐ[volume.restrict (V i : Set X)]
        W1p.value u₀ := fun i ↦ by
    cases i with
    | inl x => exact hUb_ae x.1
    | inr y => exact hUi_ae y.1
  have hcompat : ∀ i j : ι,
      Wkp.restrictL (inf_le_left : V i ⊓ V j ≤ V i) 3 (w i) =
        Wkp.restrictL (inf_le_right : V i ⊓ V j ≤ V j) 3 (w j) := fun i j ↦ by
    apply Wkp.ext 3; apply Lp.ext
    have h1 := (Wkp.value_restrictL_ae (inf_le_left : V i ⊓ V j ≤ V i) 3 (w i)).trans
      ((hw_ae i).filter_mono (ae_mono (Measure.restrict_mono inf_le_left le_rfl)))
    have h2 := (Wkp.value_restrictL_ae (inf_le_right : V i ⊓ V j ≤ V j) 3 (w j)).trans
      ((hw_ae j).filter_mono (ae_mono (Measure.restrict_mono inf_le_right le_rfl)))
    exact h1.trans h2.symm
  refine (Wkp.exists_glue_of_restrictL_eq hle hcov 3 w hcompat).elim fun U₀ hU₀ ↦ ?_
  refine ⟨U₀, Lp.ext ?_⟩
  have hle_eq : ∀ᵐ x ∂volume,
      x ∈ (Ω₀ : Set X) → Wkp.value 3 U₀ x = W1p.value u₀ x := by
    have hall : ∀ i : ι, ∀ᵐ x ∂volume, x ∈ (V i : Set X) →
        Wkp.value 3 U₀ x = W1p.value u₀ x := fun i ↦ by
      rw [← ae_restrict_iff' (V i).isOpen.measurableSet]
      have h1 := Wkp.value_restrictL_ae (hle i) 3 U₀
      rw [hU₀.1 i] at h1
      exact h1.symm.trans (hw_ae i)
    filter_upwards [ae_all_iff.2 hall] with x hx hxΩ
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcov hxΩ)
    exact hx i hi
  exact (ae_restrict_iff' Ω₀.isOpen.measurableSet).2 hle_eq

/-- Intertwining between `TauCeti.W1p.frontierTrace` on `Ω₀ = e '' Ω` and the ambient
`lipschitzDomainTrace` on `Ω` along `e : X ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)`. -/
private theorem frontierTrace_comp_affineIsometryEquiv_eq_lipschitzDomainTrace
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    {Ω : Opens X} {Ω₀ : Opens (WithLp 2 (ℝ × E))}
    (e : X ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    (hΩ₀_pre : (Ω₀ : Set (WithLp 2 (ℝ × E))) = e.symm ⁻¹' (Ω : Set X))
    (hmp_symm : MeasurePreserving e.symm
      (volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E))))
      (volume.restrict (Ω : Set X)))
    (hmp_fr : MeasurePreserving e
      ((Measure.euclideanHausdorffMeasure
        (finrank ℝ X - 1) : Measure X).restrict (frontier (Ω : Set X)))
      ((Measure.euclideanHausdorffMeasure
        (finrank ℝ E) : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω₀ : Set (WithLp 2 (ℝ × E))))))
    (hb : Bornology.IsBounded (Ω : Set X))
    (hΩ : (Ω : Set X).IsLipschitzDomain E)
    (hdim : finrank ℝ X = finrank ℝ E + 1)
    {L : ℝ≥0} (hΩ₀_lip : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb₀ : Bornology.IsBounded (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (u : W1p volume Ω 2) :
    Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ e hmp_fr
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀_lip hb₀
          (W1p.compAffineIsometryEquivL e.symm hΩ₀_pre u)) =
      PaperLib.AnisotropicBV.W1p.lipschitzDomainTrace (p := 2)
        ENNReal.ofNat_ne_top hΩ hb hdim u := by
  let T : W1p volume Ω 2 →L[ℝ]
      Lp ℝ 2 ((Measure.euclideanHausdorffMeasure
        (finrank ℝ X - 1) : Measure X).restrict (frontier (Ω : Set X))) :=
    (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ e hmp_fr).toContinuousLinearMap.comp <|
      (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀_lip hb₀).comp <|
        W1p.compAffineIsometryEquivL e.symm hΩ₀_pre
  have hT_eq : T = PaperLib.AnisotropicBV.W1p.lipschitzDomainTrace (p := 2)
      ENNReal.ofNat_ne_top hΩ hb hdim := by
    refine PaperLib.AnisotropicBV.W1p.eq_lipschitzDomainTrace (p := 2)
      ENNReal.ofNat_ne_top hΩ hb hdim T fun φ ↦ ?_
    let wφ := W1p.compAffineIsometryEquivL e.symm hΩ₀_pre
      (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ))
    have hφ_img : ContinuousOn (fun y ↦ φ (e.symm y))
        (closure (Ω₀ : Set (WithLp 2 (ℝ × E)))) :=
      φ.continuous.comp_continuousOn e.symm.continuous.continuousOn
    have hwφ_img : W1p.value wφ =ᵐ[volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))]
        fun y ↦ φ (e.symm y) :=
      (W1p.value_compAffineIsometryEquivL_ae e.symm hΩ₀_pre _).trans
        (hmp_symm.quasiMeasurePreserving.ae_eq_comp
          (W1p.value_restrictL_ofTestFunctionₗ_ae (le_top : Ω ≤ ⊤) φ))
    have htr := W1p.frontierTrace_ae_eq_of_continuousOn
      ENNReal.ofNat_ne_top hΩ₀_lip hb₀ hφ_img hwφ_img
    filter_upwards [Lp.coeFn_compMeasurePreserving
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀_lip hb₀ wφ) hmp_fr,
      hmp_fr.quasiMeasurePreserving.ae_eq_comp htr] with x hx1 hx2
    change Lp.compMeasurePreserving e hmp_fr
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀_lip hb₀ wφ) x = φ x
    rw [hx1]
    exact hx2.trans (congrArg φ (e.symm_apply_apply x))
  exact congrArg (fun f ↦ f u) hT_eq

/-- Value `L²` inner product invariant under `W1p.compAffineIsometryEquivL`. -/
private theorem inner_value_compAffineIsometryEquivL
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    {Ω : Opens X} {Ω₀ : Opens (WithLp 2 (ℝ × E))}
    (e : X ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    (hΩ₀_pre : (Ω₀ : Set (WithLp 2 (ℝ × E))) = e.symm ⁻¹' (Ω : Set X))
    (hΩ_pre : (Ω : Set X) = e ⁻¹' (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (hmp_symm : MeasurePreserving e.symm
      (volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E))))
      (volume.restrict (Ω : Set X)))
    (g : W1p volume Ω 2) (w : W1p volume Ω₀ 2) :
    ⟪W1p.value (W1p.compAffineIsometryEquivL e.symm hΩ₀_pre g), W1p.value w⟫_ℝ =
      ⟪W1p.value g, W1p.value (W1p.compAffineIsometryEquivL e hΩ_pre w)⟫_ℝ := by
  let w_X : W1p volume Ω 2 := W1p.compAffineIsometryEquivL e hΩ_pre w
  have hw_back : W1p.compAffineIsometryEquivL e.symm hΩ₀_pre w_X = w :=
    W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL e hΩ_pre hΩ₀_pre w
  have hval_w : (W1p.value w : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))]
      fun y ↦ W1p.value w_X (e.symm y) := by
    rw [← hw_back]
    exact W1p.value_compAffineIsometryEquivL_ae e.symm hΩ₀_pre w_X
  rw [L2.inner_def, L2.inner_def]
  refine (integral_congr_ae ?_).trans
    (hmp_symm.integral_comp e.symm.toHomeomorph.measurableEmbedding
      (fun x ↦ ⟪W1p.value g x, W1p.value w_X x⟫_ℝ))
  filter_upwards [W1p.value_compAffineIsometryEquivL_ae e.symm hΩ₀_pre g,
    hval_w] with y h1 h2
  exact congr_arg₂ (inner ℝ) h1 h2

/-- Gradient `L²` inner product invariant under `W1p.compAffineIsometryEquivL`. -/
private theorem inner_gradient_compAffineIsometryEquivL
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    {Ω : Opens X} {Ω₀ : Opens (WithLp 2 (ℝ × E))}
    (e : X ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    (hΩ₀_pre : (Ω₀ : Set (WithLp 2 (ℝ × E))) = e.symm ⁻¹' (Ω : Set X))
    (hΩ_pre : (Ω : Set X) = e ⁻¹' (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (hmp_symm : MeasurePreserving e.symm
      (volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E))))
      (volume.restrict (Ω : Set X)))
    (g : W1p volume Ω 2) (w : W1p volume Ω₀ 2) :
    ⟪W1p.gradient (W1p.compAffineIsometryEquivL e.symm hΩ₀_pre g), W1p.gradient w⟫_ℝ =
      ⟪W1p.gradient g, W1p.gradient (W1p.compAffineIsometryEquivL e hΩ_pre w)⟫_ℝ := by
  let w_X : W1p volume Ω 2 := W1p.compAffineIsometryEquivL e hΩ_pre w
  have hw_back : W1p.compAffineIsometryEquivL e.symm hΩ₀_pre w_X = w :=
    W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL e hΩ_pre hΩ₀_pre w
  have hgrad_w : (W1p.gradient w : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E))
      =ᵐ[volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))]
      fun y ↦ e.symm.linearIsometryEquiv.symm (W1p.gradient w_X (e.symm y)) := by
    rw [← hw_back]
    exact W1p.gradient_compAffineIsometryEquivL_ae e.symm hΩ₀_pre w_X
  rw [L2.inner_def, L2.inner_def]
  refine (integral_congr_ae ?_).trans
    (hmp_symm.integral_comp e.symm.toHomeomorph.measurableEmbedding
      (fun x ↦ ⟪W1p.gradient g x, W1p.gradient w_X x⟫_ℝ))
  filter_upwards [W1p.gradient_compAffineIsometryEquivL_ae e.symm hΩ₀_pre g,
    hgrad_w] with y h1 h2
  have h12 : ⟪W1p.gradient (W1p.compAffineIsometryEquivL e.symm hΩ₀_pre g) y,
        W1p.gradient w y⟫_ℝ =
      ⟪e.symm.linearIsometryEquiv.symm (W1p.gradient g (e.symm y)),
        e.symm.linearIsometryEquiv.symm (W1p.gradient w_X (e.symm y))⟫_ℝ :=
    congr_arg₂ (inner ℝ) h1 h2
  exact h12.trans (e.symm.linearIsometryEquiv.symm.inner_map_map _ _)

/-- Transport the shifted Robin weak PDE from `Ω ⊆ X` to `Ω₀ = e '' Ω ⊆ WithLp 2 (ℝ × E)`
along an affine isometry `e : X ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)`. -/
private theorem robin_weak_eq_comp_affineIsometryEquiv
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    {Ω : Opens X} {Ω₀ : Opens (WithLp 2 (ℝ × E))}
    (e : X ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    (hΩ₀_pre : (Ω₀ : Set (WithLp 2 (ℝ × E))) = e.symm ⁻¹' (Ω : Set X))
    (hΩ₀_img : (Ω₀ : Set (WithLp 2 (ℝ × E))) = e '' (Ω : Set X))
    (hmp_symm : MeasurePreserving e.symm
      (volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E))))
      (volume.restrict (Ω : Set X)))
    (hb : Bornology.IsBounded (Ω : Set X))
    (hΩ : (Ω : Set X).IsLipschitzDomain E)
    (hdim : finrank ℝ X = finrank ℝ E + 1)
    {L : ℝ≥0} (hΩ₀_lip : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb₀ : Bornology.IsBounded (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (Λ σ : ℝ) {F_dom u₀ : W1p volume Ω 2}
    (hu₀ : ∀ v : W1p volume Ω 2,
      ⟪W1p.gradient u₀, W1p.gradient v⟫_ℝ + Λ * ⟪W1p.value u₀, W1p.value v⟫_ℝ -
        σ * ⟪PaperLib.AnisotropicBV.W1p.lipschitzDomainTrace (p := 2)
              ENNReal.ofNat_ne_top hΩ hb hdim u₀,
          PaperLib.AnisotropicBV.W1p.lipschitzDomainTrace (p := 2)
              ENNReal.ofNat_ne_top hΩ hb hdim v⟫_ℝ =
        ⟪W1p.value F_dom, W1p.value v⟫_ℝ) :
    ∀ w : W1p volume Ω₀ 2,
      ⟪W1p.gradient (W1p.compAffineIsometryEquivL e.symm hΩ₀_pre u₀), W1p.gradient w⟫_ℝ +
        Λ * ⟪W1p.value (W1p.compAffineIsometryEquivL e.symm hΩ₀_pre u₀), W1p.value w⟫_ℝ -
        σ * ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀_lip hb₀
              (W1p.compAffineIsometryEquivL e.symm hΩ₀_pre u₀),
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀_lip hb₀ w⟫_ℝ =
        ⟪W1p.value (W1p.compAffineIsometryEquivL e.symm hΩ₀_pre F_dom), W1p.value w⟫_ℝ := by
  have hΩ_pre : (Ω : Set X) = e ⁻¹' (Ω₀ : Set (WithLp 2 (ℝ × E))) := by
    ext x
    rw [Set.mem_preimage, hΩ₀_pre, Set.mem_preimage, e.symm_apply_apply]
  have hmp_fr : MeasurePreserving e
      ((Measure.euclideanHausdorffMeasure
        (finrank ℝ X - 1) : Measure X).restrict (frontier (Ω : Set X)))
      ((Measure.euclideanHausdorffMeasure
        (finrank ℝ E) : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω₀ : Set (WithLp 2 (ℝ × E))))) := by
    have hrank' : finrank ℝ X - 1 = finrank ℝ E := by omega
    have hmp_glob : MeasurePreserving e
        (Measure.euclideanHausdorffMeasure (finrank ℝ X - 1) : Measure X)
        (Measure.euclideanHausdorffMeasure
          (finrank ℝ E) : Measure (WithLp 2 (ℝ × E))) := by
      rw [hrank']
      exact e.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure (finrank ℝ E)
    have hfr_pre : e ⁻¹' frontier (Ω₀ : Set (WithLp 2 (ℝ × E))) = frontier (Ω : Set X) := by
      rw [hΩ₀_img, ← e.coe_toHomeomorph, ← e.toHomeomorph.image_frontier,
        e.coe_toHomeomorph, e.injective.preimage_image]
    have hres := hmp_glob.restrict_preimage_emb e.toHomeomorph.measurableEmbedding
      (frontier (Ω₀ : Set (WithLp 2 (ℝ × E))))
    rwa [hfr_pre] at hres
  have htr_eq := frontierTrace_comp_affineIsometryEquiv_eq_lipschitzDomainTrace
    e hΩ₀_pre hmp_symm hmp_fr hb hΩ hdim hΩ₀_lip hb₀
  let pullFr := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ e hmp_fr
  intro w
  let w_X : W1p volume Ω 2 := W1p.compAffineIsometryEquivL e hΩ_pre w
  have hw_back : W1p.compAffineIsometryEquivL e.symm hΩ₀_pre w_X = w :=
    W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL e hΩ_pre hΩ₀_pre w
  have hG := inner_gradient_compAffineIsometryEquivL e hΩ₀_pre hΩ_pre hmp_symm u₀ w
  have hV := inner_value_compAffineIsometryEquivL e hΩ₀_pre hΩ_pre hmp_symm u₀ w
  have hF := inner_value_compAffineIsometryEquivL e hΩ₀_pre hΩ_pre hmp_symm F_dom w
  have hTr : ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀_lip hb₀
          (W1p.compAffineIsometryEquivL e.symm hΩ₀_pre u₀),
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀_lip hb₀ w⟫_ℝ =
      ⟪PaperLib.AnisotropicBV.W1p.lipschitzDomainTrace (p := 2)
          ENNReal.ofNat_ne_top hΩ hb hdim u₀,
        PaperLib.AnisotropicBV.W1p.lipschitzDomainTrace (p := 2)
          ENNReal.ofNat_ne_top hΩ hb hdim w_X⟫_ℝ := by
    have h1 := (htr_eq u₀).symm
    have h2 : PaperLib.AnisotropicBV.W1p.lipschitzDomainTrace (p := 2)
          ENNReal.ofNat_ne_top hΩ hb hdim w_X =
        pullFr (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀_lip hb₀ w) :=
      (htr_eq w_X).symm.trans (congrArg (fun v ↦ pullFr (W1p.frontierTrace (p := 2)
        ENNReal.ofNat_ne_top hΩ₀_lip hb₀ v)) hw_back)
    rw [h1, h2, pullFr.inner_map_map]
  have hsum :
      ⟪W1p.gradient (W1p.compAffineIsometryEquivL e.symm hΩ₀_pre u₀), W1p.gradient w⟫_ℝ +
        Λ * ⟪W1p.value (W1p.compAffineIsometryEquivL e.symm hΩ₀_pre u₀), W1p.value w⟫_ℝ -
        σ * ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀_lip hb₀
              (W1p.compAffineIsometryEquivL e.symm hΩ₀_pre u₀),
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀_lip hb₀ w⟫_ℝ =
      ⟪W1p.gradient u₀, W1p.gradient w_X⟫_ℝ + Λ * ⟪W1p.value u₀, W1p.value w_X⟫_ℝ -
        σ * ⟪PaperLib.AnisotropicBV.W1p.lipschitzDomainTrace (p := 2)
              ENNReal.ofNat_ne_top hΩ hb hdim u₀,
          PaperLib.AnisotropicBV.W1p.lipschitzDomainTrace (p := 2)
              ENNReal.ofNat_ne_top hΩ hb hdim w_X⟫_ℝ :=
    congr_arg₂ (· - ·)
      (congr_arg₂ (· + ·) hG (congrArg (Λ * ·) hV))
      (congrArg (σ * ·) hTr)
  exact hsum.trans ((hu₀ w_X).trans hF.symm)

/-- Pull back a `W^{3,2}(Ω₀)` lift along `e = e_lin ∘ (· - x₀)` to `W^{3,2}(Ω)`. -/
private theorem exists_w32_pull_affineIsometryEquiv
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    {Ω : Opens X} {Ω₀ : Opens (WithLp 2 (ℝ × E))}
    (e_lin : X ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E)) (x₀ : X)
    (e : X ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    (hsymm_eq : (e.symm : WithLp 2 (ℝ × E) → X) = fun y ↦ e_lin.symm y + x₀)
    (hΩ₀_pre : (Ω₀ : Set (WithLp 2 (ℝ × E))) = e.symm ⁻¹' (Ω : Set X))
    {u₀ : W1p volume Ω 2} (U₀_m : Wkp volume Ω₀ 2 3)
    (hU₀_m : Wkp.value 3 U₀_m = W1p.value (W1p.compAffineIsometryEquivL e.symm hΩ₀_pre u₀)) :
    ∃ U₀ : Wkp volume Ω 2 3, Wkp.value 3 U₀ = W1p.value u₀ := by
  let Ω₁ : Opens X :=
    ⟨(· + x₀) ⁻¹' (Ω : Set X), Ω.isOpen.preimage (continuous_id.add continuous_const)⟩
  have hΩ₁_eq : (Ω₁ : Set X) = e_lin ⁻¹' (Ω₀ : Set (WithLp 2 (ℝ × E))) := by
    ext x
    change x + x₀ ∈ (Ω : Set X) ↔ e_lin x ∈ (Ω₀ : Set (WithLp 2 (ℝ × E)))
    rw [hΩ₀_pre, Set.mem_preimage, hsymm_eq]
    dsimp only
    rw [e_lin.symm_apply_apply]
  obtain ⟨U₁, hU₁⟩ := exists_wkp_comp_linearIsometryEquiv e_lin hΩ₁_eq 3 U₀_m
  have hmaps : Set.MapsTo (· + (-x₀)) (Ω : Set X) (Ω₁ : Set X) := fun x hx ↦ by
    change x + (-x₀) + x₀ ∈ (Ω : Set X)
    simpa [add_assoc] using hx
  have hch : Wkp.IsChangeOfVariables 3 Ω Ω₁ (· + (-x₀)) 1 1 :=
    Wkp.IsChangeOfVariables.add_const (-x₀) hmaps
  let U₀ : Wkp volume Ω 2 3 := Wkp.compL hch ENNReal.ofNat_ne_top U₁
  refine ⟨U₀, Lp.ext ?_⟩
  have hmp_trans : MeasurePreserving (· + (-x₀))
      (volume.restrict (Ω : Set X)) (volume.restrict (Ω₁ : Set X)) := by
    have hpre : (Ω : Set X) = (· + (-x₀)) ⁻¹' (Ω₁ : Set X) := by
      ext x
      change x ∈ (Ω : Set X) ↔ x + (-x₀) + x₀ ∈ (Ω : Set X)
      simp [add_assoc]
    simpa only [← hpre] using
      (measurePreserving_add_right volume (-x₀)).restrict_preimage Ω₁.isOpen.measurableSet
  have hmp_lin : MeasurePreserving e_lin
      (volume.restrict (Ω₁ : Set X)) (volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))) := by
    simpa only [← hΩ₁_eq] using
      e_lin.measurePreserving.restrict_preimage Ω₀.isOpen.measurableSet
  have hU₀_m_val : (Wkp.value 3 U₀_m : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))]
      fun y ↦ W1p.value u₀ (e.symm y) := by
    rw [hU₀_m]
    exact W1p.value_compAffineIsometryEquivL_ae e.symm hΩ₀_pre u₀
  filter_upwards [Wkp.value_compL_ae hch ENNReal.ofNat_ne_top U₁,
    hmp_trans.quasiMeasurePreserving.ae_eq_comp hU₁,
    hmp_trans.quasiMeasurePreserving.ae_eq_comp
      (hmp_lin.quasiMeasurePreserving.ae_eq_comp hU₀_m_val)] with x h1 h2 h3
  have hex : e.symm (e_lin (x + (-x₀))) = x := by
    rw [hsymm_eq]; dsimp only; rw [e_lin.symm_apply_apply]; abel
  exact h1.trans (h2.trans (by simpa only [Function.comp_apply, hex] using h3))

/-- **Coordinate-independent global `W^{3,2}` regularity for shifted Robin weak solutions** on
any nonempty smooth bounded convex domain `Ω = {ψ < 0}` in a finite-dimensional real inner
product space `X` (`finrank ℝ X = finrank ℝ E + 1`), for arbitrary real shift `Λ : ℝ` and Robin
parameter `σ : ℝ`. -/
theorem exists_w32_of_shifted_robin_of_smooth_convex
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    {Ω : Opens X} {ψ : X → ℝ}
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_conv : ConvexOn ℝ Set.univ ψ)
    (hΩ_ψ : ∀ x, x ∈ Ω ↔ ψ x < 0)
    (hne : (Ω : Set X).Nonempty) (hb : Bornology.IsBounded (Ω : Set X))
    (hΩ : (Ω : Set X).IsLipschitzDomain E)
    (hdim : finrank ℝ X = finrank ℝ E + 1) (Λ σ : ℝ)
    {F_dom u₀ : W1p volume Ω 2}
    (hu₀ : ∀ v : W1p volume Ω 2,
      ⟪W1p.gradient u₀, W1p.gradient v⟫_ℝ + Λ * ⟪W1p.value u₀, W1p.value v⟫_ℝ -
        σ * ⟪PaperLib.AnisotropicBV.W1p.lipschitzDomainTrace (p := 2)
              ENNReal.ofNat_ne_top hΩ hb hdim u₀,
          PaperLib.AnisotropicBV.W1p.lipschitzDomainTrace (p := 2)
              ENNReal.ofNat_ne_top hΩ hb hdim v⟫_ℝ =
        ⟪W1p.value F_dom, W1p.value v⟫_ℝ) :
    ∃ U₀ : Wkp volume Ω 2 3, Wkp.value 3 U₀ = W1p.value u₀ := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hrank : finrank ℝ X = finrank ℝ (WithLp 2 (ℝ × E)) := by
    rw [hdim, ← (WithLp.linearEquiv 2 ℝ (ℝ × E)).symm.finrank_eq, finrank_prod,
      finrank_self, add_comm]
  let e_lin : X ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E) :=
    (stdOrthonormalBasis ℝ X).equiv
      (stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E))) (finCongr hrank)
  let e : X ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E) :=
    (AffineIsometryEquiv.constVAdd ℝ X (-x₀)).trans e_lin.toAffineIsometryEquiv
  let Ω₀ : Opens (WithLp 2 (ℝ × E)) :=
    ⟨e.symm ⁻¹' (Ω : Set X), Ω.isOpen.preimage e.symm.continuous⟩
  have hΩ₀_pre : (Ω₀ : Set (WithLp 2 (ℝ × E))) = e.symm ⁻¹' (Ω : Set X) := rfl
  have hΩ₀_img : (Ω₀ : Set (WithLp 2 (ℝ × E))) = e '' (Ω : Set X) := by
    ext y
    simp only [hΩ₀_pre, Set.mem_preimage, Set.mem_image]
    exact ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩,
      fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, e.symm_apply_apply]; exact hx⟩
  have h0_mem : (0 : WithLp 2 (ℝ × E)) ∈ (Ω₀ : Set (WithLp 2 (ℝ × E))) := by
    rw [hΩ₀_pre, Set.mem_preimage]
    have hsymm0 : e.symm 0 = x₀ := by
      apply e.injective
      rw [e.apply_symm_apply]
      simp [e]
    rwa [hsymm0]
  obtain ⟨r, hr, hball₀⟩ := Metric.isOpen_iff.1 Ω₀.isOpen 0 h0_mem
  obtain ⟨R₀, hR₀⟩ := (hΩ₀_img ▸ e.lipschitzWith.isBounded_image hb).subset_ball 0
  let R : ℝ := max R₀ r
  have hR : r ≤ R := le_max_right R₀ r
  have hsub₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))) ⊆ Metric.ball 0 R :=
    hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ r))
  have hsymm_eq : (e.symm : WithLp 2 (ℝ × E) → X) = fun y ↦ e_lin.symm y + x₀ := by
    funext y
    rw [e.symm_apply_eq]
    simp only [e, AffineIsometryEquiv.coe_trans, Function.comp_apply,
      AffineIsometryEquiv.coe_constVAdd, vadd_eq_add,
      LinearIsometryEquiv.coe_toAffineIsometryEquiv]
    rw [add_comm _ x₀, neg_add_cancel_left]
    exact (e_lin.apply_symm_apply y).symm
  let ψ₀ : WithLp 2 (ℝ × E) → ℝ := fun y ↦ ψ (e.symm y)
  have hψ₀_cd : ContDiff ℝ ∞ ψ₀ := by
    have he_cd : ContDiff ℝ ∞ (e.symm : WithLp 2 (ℝ × E) → X) := by
      rw [hsymm_eq]
      exact e_lin.symm.contDiff.add contDiff_const
    exact hψ_cd.comp he_cd
  have hψ₀_conv : ConvexOn ℝ Set.univ ψ₀ := by
    refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb_nonneg hab ↦ ?_⟩
    have haff : e.symm (a • y₁ + b • y₂) = a • e.symm y₁ + b • e.symm y₂ := by
      simp only [hsymm_eq, map_add, map_smul]
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    dsimp only [ψ₀]
    rw [haff]
    exact hψ_conv.2 (Set.mem_univ (e.symm y₁)) (Set.mem_univ (e.symm y₂)) ha hb_nonneg hab
  have hsm : IsSmoothConvexDomain Ω₀ ψ₀ r R :=
    { hr := hr
      hR := hR
      contDiff := hψ₀_cd
      convexOn := hψ₀_conv
      mem_iff := fun y ↦ hΩ_ψ (e.symm y)
      ball_subset := hball₀
      subset_ball := hsub₀ }
  have hΩ₀_lip : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith 1 :=
    hsm.isLipschitzDomainWith zero_lt_one
  have hmp_symm : MeasurePreserving e.symm
      (volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E))))
      (volume.restrict (Ω : Set X)) := by
    have hmp_all : MeasurePreserving e.symm volume volume := by
      rw [hsymm_eq]
      exact (measurePreserving_add_right volume x₀).comp e_lin.symm.measurePreserving
    rw [hΩ₀_pre]
    exact hmp_all.restrict_preimage Ω.isOpen.measurableSet
  have hu₀_m := robin_weak_eq_comp_affineIsometryEquiv e hΩ₀_pre hΩ₀_img hmp_symm
    hb hΩ hdim hΩ₀_lip hsm.isBounded Λ σ hu₀
  obtain ⟨U₀_m, hU₀_m⟩ := exists_w32_of_shifted_robin_weak_solution hsm hΩ₀_lip Λ σ hu₀_m
  exact exists_w32_pull_affineIsometryEquiv e_lin x₀ e hsymm_eq hΩ₀_pre U₀_m hU₀_m

/-- **Global `W^{3,2}` regularity at the canonical coercive shift** `robinShift E r R σ` on a
smooth bounded convex domain `Ω₀ = {ψ < 0}` in `WithLp 2 (ℝ × E)`. -/
theorem exists_w32_of_robin_weak_solution
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R) {L : ℝ≥0}
    (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L) (σ : ℝ)
    {F_dom u₀ : W1p volume Ω₀ 2}
    (hu₀ : ∀ v : W1p volume Ω₀ 2,
      robinBilinearForm hΩ₀ h.isBounded (robinShift E r R σ) σ u₀ v =
        ⟪W1p.value F_dom, W1p.value v⟫_ℝ) :
    ∃ U₀ : Wkp volume Ω₀ 2 3, Wkp.value 3 U₀ = W1p.value u₀ :=
  exists_w32_of_shifted_robin_weak_solution h hΩ₀ (robinShift E r R σ) σ fun v ↦ by
    have hv := hu₀ v
    rwa [robinBilinearForm_apply] at hv

/-- **Global `W^{3,2}` existence and regularity at the canonical coercive shift**
`robinShift E r R σ` on a smooth bounded convex domain `Ω₀ = {ψ < 0}` in `WithLp 2 (ℝ × E)`. -/
theorem exists_robin_w32_solution
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R) {L : ℝ≥0}
    (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L) (σ : ℝ)
    (F_dom : W1p volume Ω₀ 2) :
    ∃! u₀ : W1p volume Ω₀ 2,
      (∀ v : W1p volume Ω₀ 2,
        robinBilinearForm hΩ₀ h.isBounded (robinShift E r R σ) σ u₀ v =
          ⟪W1p.value F_dom, W1p.value v⟫_ℝ) ∧
      ‖u₀‖ ≤ 2 * ‖W1p.value F_dom‖ ∧
      ∃ U₀ : Wkp volume Ω₀ 2 3, Wkp.value 3 U₀ = W1p.value u₀ := by
  refine (existsUnique_robin_weak_solution h hΩ₀ σ le_rfl (W1p.value F_dom)).elim
    fun u₀ hu₀_1 hu₀_2 ↦ ?_
  refine (exists_w32_of_robin_weak_solution h hΩ₀ σ hu₀_1.1).elim fun U₀ hU₀ ↦ ?_
  exact ⟨u₀, ⟨hu₀_1.1, hu₀_1.2, U₀, hU₀⟩,
    fun w ⟨hw, hbd, _⟩ ↦ hu₀_2 w ⟨hw, hbd⟩⟩

end GlobalRobinRegularity

end PaperLib.Analysis.PolyhedralSteklovRegularity
