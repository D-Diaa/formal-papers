module

public import PaperLib.RepresentationTheory.Continuous.CompactMultiplier.FourierSynthesis

import TauCeti.RepresentationTheory.Compact.Invariants

/-!
# Assiamoua Bochner–Fourier Transform and Assiamoua–Fourier Spaces

Definitions and foundational algebraic, analytic, and Hilbert/Banach properties of the
Assiamoua vector-valued Bochner–Fourier transform and Assiamoua–Fourier block/direct-sum spaces
over compact topological groups.

All core definitions (`PaperLib.BochnerFourier.assiamouaFourierFun`,
`PaperLib.BochnerFourier.AssiamouaBlock`, `PaperLib.BochnerFourier.AssiamouaSpace`,
`PaperLib.BochnerFourier.assiamouaFourierBlock`, and
`PaperLib.BochnerFourier.assiamouaFourierLpBlock`) are formulated over an arbitrary complex normed
space `H` (`[NormedAddCommGroup H] [NormedSpace ℂ H]`), adding `[CompleteSpace H]` only where
Bochner integration or completeness requires it, and reserving `[InnerProductSpace ℂ H]` strictly
for the Hilbert structure on `PaperLib.BochnerFourier.AssiamouaBlock m H 2` and inner-product
identities.

## Main declarations

* `PaperLib.BochnerFourier.irrepMatrixCoeff`: canonical continuous matrix coefficient
  `x ↦ ⟪m.basis j, m.rep x (m.basis i)⟫_ℂ` of an `IrrepModel ℂ G`, with uniform norm bound,
  multiplication/inversion laws, and Schur orthogonality
  (`PaperLib.BochnerFourier.integral_irrepMatrixCoeff_mul_conj`).
* `PaperLib.BochnerFourier.assiamouaFourierFun`: the Assiamoua Bochner–Fourier integral
  `ξ η ↦ ∫ x, ⟪η, (m.rep x).adjoint ξ⟫_ℂ • f x ∂haarProb G`, with entry formula, sesquilinearity,
  `L¹` bound, right/left translation covariance
  (`PaperLib.BochnerFourier.assiamouaFourierFun_rightRegularLp`), Schur vanishing of constant
  functions on nontrivial irreps
  (`PaperLib.BochnerFourier.assiamouaFourierFun_const_of_not_isTrivial`), and scalar bridge
  `PaperLib.BochnerFourier.assiamouaFourierFun_complex_eq_inner_fourierOp`.
* `PaperLib.BochnerFourier.AssiamouaBlock`: sesquilinear block space on
  `EuclideanSpace ℂ (Fin m.dim)` equipped with the operator norm for `p = ∞`, the weighted `L^p`
  matrix-entry norm for `1 ≤ p < ∞`, completeness when `[CompleteSpace H]`, and
  `InnerProductSpace ℂ` at `p = 2` when `[InnerProductSpace ℂ H]`, with
  `AssiamouaBlock.norm_rpow_eq`, `AssiamouaBlock.norm_top_eq`, `AssiamouaBlock.inner_eq`,
  `AssiamouaBlock.norm_apply_le`, and `AssiamouaBlock.norm_entry_le`.
* `PaperLib.BochnerFourier.AssiamouaSpace`, `PaperLib.BochnerFourier.assiamouaFourierBlock`,
  `PaperLib.BochnerFourier.assiamouaFourierLpBlock`: the `ℓᵖ` Assiamoua–Fourier space and block
  constructors for integrable and `Lp` functions.
* `PaperLib.BochnerFourier.AssiamouaSpace.restrictFinset`,
  `PaperLib.BochnerFourier.AssiamouaSpace.restrictComplFinset`,
  `PaperLib.BochnerFourier.AssiamouaSpace.norm_rpow_eq_tsum`,
  `PaperLib.BochnerFourier.AssiamouaSpace.norm_top_eq_iSup`,
  `PaperLib.BochnerFourier.AssiamouaSpace.tendsto_restrictFinset`,
  `PaperLib.BochnerFourier.AssiamouaSpace.toAssiamouaTwo`: finite-support truncations, norm
  formulas, directed convergence for `1 ≤ p < ∞`, and the contractive embedding into
  `AssiamouaSpace models H 2` for `1 ≤ p ≤ 2`.
-/

public section

open Filter MeasureTheory Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace PaperLib.BochnerFourier

open TauCeti

/-! ### Canonical matrix coefficients of irreducible unitary models -/

section IrrepMatrixCoeff

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Canonical continuous matrix coefficient `x ↦ ⟪m.basis j, m.rep x (m.basis i)⟫_ℂ`
of an irreducible unitary model `m : IrrepModel ℂ G`, equal to the complex conjugate of
`ContRepresentation.matrixCoeff m.rep m.continuous_rep (m.basis i) (m.basis j)`. -/
noncomputable def irrepMatrixCoeff (m : IrrepModel ℂ G) (i j : Fin m.dim) : C(G, ℂ) where
  toFun x := ⟪m.basis j, m.rep x (m.basis i)⟫_ℂ
  continuous_toFun := continuous_const.inner (m.continuous_rep.clm_apply continuous_const)

@[simp] theorem irrepMatrixCoeff_apply (m : IrrepModel ℂ G) (i j : Fin m.dim) (x : G) :
    irrepMatrixCoeff m i j x = ⟪m.basis j, m.rep x (m.basis i)⟫_ℂ := by rw [irrepMatrixCoeff]; rfl

theorem irrepMatrixCoeff_eq_conj_matrixCoeff (m : IrrepModel ℂ G) (i j : Fin m.dim) (x : G) :
    irrepMatrixCoeff m i j x = starRingEnd ℂ
      (ContRepresentation.matrixCoeff m.rep m.continuous_rep (m.basis i) (m.basis j) x) := by
  rw [irrepMatrixCoeff_apply, ContRepresentation.matrixCoeff_apply, inner_conj_symm]

theorem irrepMatrixCoeff_one (m : IrrepModel ℂ G) (i j : Fin m.dim) :
    irrepMatrixCoeff m i j 1 = if j = i then 1 else 0 := by
  classical simp [m.basis.inner_eq_ite]

/-- Pointwise unit bound `‖irrepMatrixCoeff m i j x‖ ≤ 1` for a unitary irreducible model. -/
theorem norm_irrepMatrixCoeff_apply_le_one (m : IrrepModel ℂ G) (i j : Fin m.dim) (x : G) :
    ‖irrepMatrixCoeff m i j x‖ ≤ 1 := by
  rw [irrepMatrixCoeff_apply]
  calc ‖⟪m.basis j, m.rep x (m.basis i)⟫_ℂ‖
      ≤ ‖m.basis j‖ * ‖m.rep x (m.basis i)‖ := norm_inner_le_norm _ _
    _ = 1 := by rw [m.isUnitary.norm_map, m.basis.norm_eq_one, m.basis.norm_eq_one, mul_one]

/-- Uniform norm bound `‖irrepMatrixCoeff m i j‖ ≤ 1` in `C(G, ℂ)` on a compact group. -/
theorem norm_irrepMatrixCoeff_le_one [CompactSpace G] (m : IrrepModel ℂ G) (i j : Fin m.dim) :
    ‖irrepMatrixCoeff m i j‖ ≤ 1 :=
  (ContinuousMap.norm_le _ zero_le_one).mpr (norm_irrepMatrixCoeff_apply_le_one m i j)

/-- Matrix multiplication law for `irrepMatrixCoeff` at a group product `x * y`. -/
theorem irrepMatrixCoeff_mul (m : IrrepModel ℂ G) (i j : Fin m.dim) (x y : G) :
    irrepMatrixCoeff m i j (x * y) =
      ∑ k : Fin m.dim, irrepMatrixCoeff m k j x * irrepMatrixCoeff m i k y := by
  rw [irrepMatrixCoeff_apply, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [← m.basis.sum_repr' (m.rep y (m.basis i))]
  simp_rw [map_sum, map_smul, inner_sum, inner_smul_right, irrepMatrixCoeff_apply, mul_comm]

/-- Inversion involution law `irrepMatrixCoeff m i j x⁻¹ = conj (irrepMatrixCoeff m j i x)`. -/
theorem irrepMatrixCoeff_inv (m : IrrepModel ℂ G) (i j : Fin m.dim) (x : G) :
    irrepMatrixCoeff m i j x⁻¹ = starRingEnd ℂ (irrepMatrixCoeff m j i x) := by
  rw [irrepMatrixCoeff_apply, irrepMatrixCoeff_apply, m.isUnitary.inner_map_right, inv_inv,
    inner_conj_symm]

section Schur

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- First Schur orthogonality relation for `irrepMatrixCoeff` on a single model `m`. -/
theorem integral_irrepMatrixCoeff_mul_conj (m : IrrepModel ℂ G) (i j k l : Fin m.dim) :
    ∫ x : G, irrepMatrixCoeff m i j x * starRingEnd ℂ (irrepMatrixCoeff m k l x) ∂haarProb G =
      if i = k ∧ j = l then ((m.dim : ℂ))⁻¹ else 0 := by
  have heq :
      (∫ x : G, irrepMatrixCoeff m i j x * starRingEnd ℂ (irrepMatrixCoeff m k l x) ∂haarProb G) =
        ⟪ContRepresentation.matrixCoeffLp m.rep m.continuous_rep (m.basis i) (m.basis j),
          ContRepresentation.matrixCoeffLp m.rep m.continuous_rep (m.basis k) (m.basis l)⟫_ℂ := by
    rw [ContRepresentation.inner_matrixCoeffLp]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
    rw [irrepMatrixCoeff_apply, irrepMatrixCoeff_apply, inner_conj_symm, inner_conj_symm, mul_comm]
  rw [heq, m.rep.schur_orthogonality_basis m.continuous_rep m.isUnitary m.isIrreducible m.basis
    j i l k]
  classical split_ifs <;> simp_all

/-- Second Schur orthogonality relation for `irrepMatrixCoeff` across inequivalent models. -/
theorem integral_irrepMatrixCoeff_mul_conj_of_isEmpty_equiv {m₁ m₂ : IrrepModel ℂ G}
    (hne : IsEmpty (ContRepresentation.Equiv m₁.rep m₂.rep))
    (i₁ j₁ : Fin m₁.dim) (i₂ j₂ : Fin m₂.dim) :
    ∫ x : G, irrepMatrixCoeff m₁ i₁ j₁ x *
        starRingEnd ℂ (irrepMatrixCoeff m₂ i₂ j₂ x) ∂haarProb G = 0 := by
  have heq :
      (∫ x : G, irrepMatrixCoeff m₁ i₁ j₁ x *
          starRingEnd ℂ (irrepMatrixCoeff m₂ i₂ j₂ x) ∂haarProb G) =
        ⟪ContRepresentation.matrixCoeffLp m₁.rep m₁.continuous_rep (m₁.basis i₁) (m₁.basis j₁),
          ContRepresentation.matrixCoeffLp m₂.rep m₂.continuous_rep
            (m₂.basis i₂) (m₂.basis j₂)⟫_ℂ := by
    rw [ContRepresentation.inner_matrixCoeffLp]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
    rw [irrepMatrixCoeff_apply, irrepMatrixCoeff_apply, inner_conj_symm, inner_conj_symm, mul_comm]
  rw [heq]
  exact m₁.rep.schur_orthogonality m₁.continuous_rep m₂.rep m₂.continuous_rep m₂.isUnitary
    m₁.isIrreducible m₂.isIrreducible hne _ _ _ _

end Schur

end IrrepMatrixCoeff

/-! ### The Assiamoua Bochner–Fourier pairing -/

section AssiamouaFourierFun

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Assiamoua Bochner–Fourier transform pairing
`(ξ, η) ↦ ∫ x, ⟪η, (m.rep x).adjoint ξ⟫_ℂ • f x ∂haarProb G`
of `f : G → H` at `m : IrrepModel ℂ G`, linear in `ξ` and conjugate-linear in `η`. -/
noncomputable def assiamouaFourierFun (m : IrrepModel ℂ G) (f : G → H)
    (ξ η : EuclideanSpace ℂ (Fin m.dim)) : H :=
  ∫ x, ⟪η, (m.rep x).adjoint ξ⟫_ℂ • f x ∂haarProb G

theorem assiamouaFourierFun_def (m : IrrepModel ℂ G) (f : G → H)
    (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    assiamouaFourierFun m f ξ η = ∫ x, ⟪η, (m.rep x).adjoint ξ⟫_ℂ • f x ∂haarProb G := by
  rw [assiamouaFourierFun]

/-- Bochner integrability of the Assiamoua Fourier integrand for `f ∈ L¹(haarProb G; H)`. -/
theorem integrable_inner_adjoint_smul (m : IrrepModel ℂ G) {f : G → H}
    (hf : Integrable f (haarProb G)) (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    Integrable (fun x ↦ ⟪η, (m.rep x).adjoint ξ⟫_ℂ • f x) (haarProb G) := by
  have hcont : Continuous fun x : G ↦ ⟪η, (m.rep x).adjoint ξ⟫_ℂ := by
    have heq : (fun x : G ↦ ⟪η, (m.rep x).adjoint ξ⟫_ℂ) = fun x : G ↦ ⟪η, m.rep x⁻¹ ξ⟫_ℂ :=
      funext fun x ↦ by rw [m.isUnitary.adjoint_eq_inv]
    rw [heq]
    exact continuous_const.inner ((m.continuous_rep.comp continuous_inv).clm_apply continuous_const)
  refine (hf.norm.const_mul (‖ξ‖ * ‖η‖)).mono' (hcont.aestronglyMeasurable.smul hf.1)
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖⟪η, (m.rep x).adjoint ξ⟫_ℂ‖ = ‖⟪η, m.rep x⁻¹ ξ⟫_ℂ‖ := by rw [m.isUnitary.adjoint_eq_inv]
    _ ≤ ‖η‖ * ‖m.rep x⁻¹ ξ‖ := norm_inner_le_norm _ _
    _ = ‖ξ‖ * ‖η‖ := by rw [m.isUnitary.norm_map, mul_comm]

theorem assiamouaFourierFun_congr_ae (m : IrrepModel ℂ G) {f₁ f₂ : G → H}
    (h : f₁ =ᵐ[haarProb G] f₂) (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    assiamouaFourierFun m f₁ ξ η = assiamouaFourierFun m f₂ ξ η :=
  integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- Matrix-entry evaluation of `PaperLib.BochnerFourier.assiamouaFourierFun` in terms of
`irrepMatrixCoeff`. -/
theorem assiamouaFourierFun_entry (m : IrrepModel ℂ G) (f : G → H) (i j : Fin m.dim) :
    assiamouaFourierFun m f (m.basis j) (m.basis i) =
      ∫ x, starRingEnd ℂ (irrepMatrixCoeff m i j x) • f x ∂haarProb G := by
  rw [assiamouaFourierFun_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [ContinuousLinearMap.adjoint_inner_right, irrepMatrixCoeff_apply, inner_conj_symm]

@[simp] theorem assiamouaFourierFun_zero_left (m : IrrepModel ℂ G) (f : G → H)
    (η : EuclideanSpace ℂ (Fin m.dim)) : assiamouaFourierFun m f 0 η = 0 := by
  simp [assiamouaFourierFun_def]

@[simp] theorem assiamouaFourierFun_zero_right (m : IrrepModel ℂ G) (f : G → H)
    (ξ : EuclideanSpace ℂ (Fin m.dim)) : assiamouaFourierFun m f ξ 0 = 0 := by
  simp [assiamouaFourierFun_def]

theorem assiamouaFourierFun_add_left (m : IrrepModel ℂ G) {f : G → H}
    (hf : Integrable f (haarProb G)) (ξ₁ ξ₂ η : EuclideanSpace ℂ (Fin m.dim)) :
    assiamouaFourierFun m f (ξ₁ + ξ₂) η =
      assiamouaFourierFun m f ξ₁ η + assiamouaFourierFun m f ξ₂ η := by
  rw [assiamouaFourierFun_def, assiamouaFourierFun_def, assiamouaFourierFun_def]
  simp_rw [map_add, inner_add_right, add_smul]
  exact integral_add (integrable_inner_adjoint_smul m hf ξ₁ η)
    (integrable_inner_adjoint_smul m hf ξ₂ η)

theorem assiamouaFourierFun_add_right (m : IrrepModel ℂ G) {f : G → H}
    (hf : Integrable f (haarProb G)) (ξ η₁ η₂ : EuclideanSpace ℂ (Fin m.dim)) :
    assiamouaFourierFun m f ξ (η₁ + η₂) =
      assiamouaFourierFun m f ξ η₁ + assiamouaFourierFun m f ξ η₂ := by
  rw [assiamouaFourierFun_def, assiamouaFourierFun_def, assiamouaFourierFun_def]
  simp_rw [inner_add_left, add_smul]
  exact integral_add (integrable_inner_adjoint_smul m hf ξ η₁)
    (integrable_inner_adjoint_smul m hf ξ η₂)

@[simp] theorem assiamouaFourierFun_smul_left (m : IrrepModel ℂ G) (f : G → H) (c : ℂ)
    (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    assiamouaFourierFun m f (c • ξ) η = c • assiamouaFourierFun m f ξ η := by
  rw [assiamouaFourierFun_def, assiamouaFourierFun_def, ← integral_smul]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [map_smul, inner_smul_right, mul_smul])

@[simp] theorem assiamouaFourierFun_smul_right (m : IrrepModel ℂ G) (f : G → H) (c : ℂ)
    (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    assiamouaFourierFun m f ξ (c • η) = starRingEnd ℂ c • assiamouaFourierFun m f ξ η := by
  rw [assiamouaFourierFun_def, assiamouaFourierFun_def, ← integral_smul]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [inner_smul_left, mul_smul])

@[simp] theorem assiamouaFourierFun_zero_fun (m : IrrepModel ℂ G)
    (ξ η : EuclideanSpace ℂ (Fin m.dim)) : assiamouaFourierFun m (0 : G → H) ξ η = 0 := by
  simp [assiamouaFourierFun_def]

theorem assiamouaFourierFun_add_fun (m : IrrepModel ℂ G) {f₁ f₂ : G → H}
    (hf₁ : Integrable f₁ (haarProb G)) (hf₂ : Integrable f₂ (haarProb G))
    (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    assiamouaFourierFun m (f₁ + f₂) ξ η =
      assiamouaFourierFun m f₁ ξ η + assiamouaFourierFun m f₂ ξ η := by
  rw [assiamouaFourierFun_def, assiamouaFourierFun_def, assiamouaFourierFun_def]
  simp_rw [Pi.add_apply, smul_add]
  exact integral_add (integrable_inner_adjoint_smul m hf₁ ξ η)
    (integrable_inner_adjoint_smul m hf₂ ξ η)

@[simp] theorem assiamouaFourierFun_neg_fun (m : IrrepModel ℂ G) (f : G → H)
    (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    assiamouaFourierFun m (-f) ξ η = -assiamouaFourierFun m f ξ η := by
  rw [assiamouaFourierFun_def, assiamouaFourierFun_def]; simp_rw [Pi.neg_apply, smul_neg]
  exact integral_neg _

theorem assiamouaFourierFun_sub_fun (m : IrrepModel ℂ G) {f₁ f₂ : G → H}
    (hf₁ : Integrable f₁ (haarProb G)) (hf₂ : Integrable f₂ (haarProb G))
    (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    assiamouaFourierFun m (f₁ - f₂) ξ η =
      assiamouaFourierFun m f₁ ξ η - assiamouaFourierFun m f₂ ξ η := by
  rw [sub_eq_add_neg, assiamouaFourierFun_add_fun m hf₁ hf₂.neg, assiamouaFourierFun_neg_fun,
    ← sub_eq_add_neg]

@[simp] theorem assiamouaFourierFun_smul_fun (m : IrrepModel ℂ G) (c : ℂ) (f : G → H)
    (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    assiamouaFourierFun m (c • f) ξ η = c • assiamouaFourierFun m f ξ η := by
  rw [assiamouaFourierFun_def, assiamouaFourierFun_def]
  simp_rw [Pi.smul_apply, smul_comm _ c]; exact integral_smul c _

/-- Fundamental `L¹` norm bound for `PaperLib.BochnerFourier.assiamouaFourierFun`. -/
theorem norm_assiamouaFourierFun_le (m : IrrepModel ℂ G) {f : G → H}
    (hf : Integrable f (haarProb G)) (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    ‖assiamouaFourierFun m f ξ η‖ ≤ ‖ξ‖ * ‖η‖ * ∫ x, ‖f x‖ ∂haarProb G := by
  have hr : (‖ξ‖ * ‖η‖) * ∫ x, ‖f x‖ ∂haarProb G =
      ∫ x, (‖ξ‖ * ‖η‖) * ‖f x‖ ∂haarProb G := (integral_const_mul _ _).symm
  rw [assiamouaFourierFun_def, hr]
  refine norm_integral_le_of_norm_le (hf.norm.const_mul (‖ξ‖ * ‖η‖))
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖⟪η, (m.rep x).adjoint ξ⟫_ℂ‖ = ‖⟪η, m.rep x⁻¹ ξ⟫_ℂ‖ := by rw [m.isUnitary.adjoint_eq_inv]
    _ ≤ ‖η‖ * ‖m.rep x⁻¹ ξ‖ := norm_inner_le_norm _ _
    _ = ‖ξ‖ * ‖η‖ := by rw [m.isUnitary.norm_map, mul_comm]

/-- Right-translation covariance of `PaperLib.BochnerFourier.assiamouaFourierFun`. -/
theorem assiamouaFourierFun_mul_right (m : IrrepModel ℂ G) (f : G → H) (g : G)
    (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    assiamouaFourierFun m (fun x ↦ f (x * g)) ξ η = assiamouaFourierFun m f ξ (m.rep g⁻¹ η) := by
  rw [assiamouaFourierFun_def, assiamouaFourierFun_def, ← integral_mul_right_eq_self
    (fun x ↦ ⟪η, (m.rep x).adjoint ξ⟫_ℂ • f (x * g)) g⁻¹]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [inv_mul_cancel_right]; congr 1
  rw [m.isUnitary.adjoint_eq_inv, m.isUnitary.adjoint_eq_inv, mul_inv_rev, inv_inv, map_mul,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, m.isUnitary.inner_map_right]

/-- Right-translation covariance on `Lp H q (haarProb G)` via `Lp.compMeasurePreserving`. -/
theorem assiamouaFourierFun_compMeasurePreserving_mul_right {q : ℝ≥0∞}
    (m : IrrepModel ℂ G) (f : Lp H q (haarProb G)) (g : G)
    (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    assiamouaFourierFun m (Lp.compMeasurePreserving (· * g)
        (measurePreserving_mul_right (haarProb G) g) f) ξ η =
      assiamouaFourierFun m f ξ (m.rep g⁻¹ η) := by
  have hae : (Lp.compMeasurePreserving (· * g) (measurePreserving_mul_right (haarProb G) g) f :
        G → H) =ᵐ[haarProb G] fun x ↦ f (x * g) :=
    (Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_right (haarProb G) g)).mono
      fun _ hx ↦ hx
  rw [assiamouaFourierFun_congr_ae m hae ξ η, assiamouaFourierFun_mul_right]

/-- Right-regular covariance of `PaperLib.BochnerFourier.assiamouaFourierFun` on
`Lp ℂ 2 (haarProb G)`. -/
theorem assiamouaFourierFun_rightRegularLp (m : IrrepModel ℂ G) (f : Lp ℂ 2 (haarProb G))
    (g : G) (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    assiamouaFourierFun m (rightRegularLp ℂ G g f) ξ η =
      assiamouaFourierFun m f ξ (m.rep g⁻¹ η) := by
  rw [rightRegularLp_apply]
  exact assiamouaFourierFun_compMeasurePreserving_mul_right m f g ξ η

/-- Left-translation covariance of `PaperLib.BochnerFourier.assiamouaFourierFun`. -/
theorem assiamouaFourierFun_mul_left (m : IrrepModel ℂ G) (f : G → H) (g : G)
    (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    assiamouaFourierFun m (fun x ↦ f (g⁻¹ * x)) ξ η = assiamouaFourierFun m f (m.rep g⁻¹ ξ) η := by
  rw [assiamouaFourierFun_def, assiamouaFourierFun_def, ← integral_mul_left_eq_self
    (fun x ↦ ⟪η, (m.rep x).adjoint ξ⟫_ℂ • f (g⁻¹ * x)) g]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [inv_mul_cancel_left]; congr 1
  rw [m.isUnitary.adjoint_eq_inv, m.isUnitary.adjoint_eq_inv, mul_inv_rev, map_mul,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

/-- Left-regular covariance of `PaperLib.BochnerFourier.assiamouaFourierFun` on
`Lp H q (haarProb G)`. -/
theorem assiamouaFourierFun_leftRegular {q : ℝ≥0∞} [Fact (1 ≤ q)] (m : IrrepModel ℂ G)
    (f : Lp H q (haarProb G)) (g : G) (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    assiamouaFourierFun m ((haarProb G).leftRegular ℂ H q g f) ξ η =
      assiamouaFourierFun m f (m.rep g⁻¹ ξ) η := by
  have hae : ((haarProb G).leftRegular ℂ H q g f : G → H) =ᵐ[haarProb G] fun x ↦ f (g⁻¹ * x) :=
    ((haarProb G).coeFn_leftRegular q g f).mono fun _ hx ↦ hx
  rw [assiamouaFourierFun_congr_ae m hae ξ η, assiamouaFourierFun_mul_left]

/-- Vanishing of `PaperLib.BochnerFourier.assiamouaFourierFun` on constant functions for every
nontrivial irreducible unitary model, proved via Schur's lemma on the Haar averaging intertwiner. -/
theorem assiamouaFourierFun_const_of_not_isTrivial (m : IrrepModel ℂ G)
    (hm : ¬ m.rep.toRepresentation.IsTrivial) (v : H)
    (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    assiamouaFourierFun m (fun _ ↦ v) ξ η = 0 := by
  by_cases hH : CompleteSpace H
  · let P : ContIntertwiningMap m.rep m.rep :=
      { toContinuousLinearMap := m.rep.haarAverageMap m.continuous_rep
        isIntertwining' g := by
          rw [ContRepresentation.comp_haarAverageMap, ContRepresentation.haarAverageMap_comp] }
    obtain ⟨c, hc⟩ := m.rep.exists_eq_smul_one_of_isIrreducible m.isIrreducible P
    have hP_eq : m.rep.haarAverageMap m.continuous_rep =
        c • ContinuousLinearMap.id ℂ _ := congrArg ContIntertwiningMap.toContinuousLinearMap hc
    have hc0 : c = 0 := by
      by_contra hne
      apply hm
      refine ⟨fun g ↦ LinearMap.ext fun w ↦ ?_⟩
      have hcomm := DFunLike.congr_fun
        (ContRepresentation.comp_haarAverageMap m.rep m.continuous_rep g) w
      rw [ContinuousLinearMap.comp_apply, hP_eq, smul_apply, ContinuousLinearMap.id_apply,
        map_smul] at hcomm
      exact smul_right_injective _ hne hcomm
    have hP0 : m.rep.haarAverageMap m.continuous_rep = 0 := by rw [hP_eq, hc0, zero_smul]
    have hscalar : ∫ x, ⟪η, (m.rep x).adjoint ξ⟫_ℂ ∂haarProb G = 0 := by
      have hint : Integrable (fun x : G ↦ m.rep x η) (haarProb G) :=
        (m.continuous_rep.clm_apply continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hcomm := (innerSL ℂ ξ).integral_comp_comm hint
      have heq : (fun x : G ↦ ⟪η, (m.rep x).adjoint ξ⟫_ℂ) =
          fun x : G ↦ (starRingEnd ℂ) (innerSL ℂ ξ (m.rep x η)) := by
        ext x; rw [ContinuousLinearMap.adjoint_inner_right, innerSL_apply_apply, inner_conj_symm]
      rw [heq, integral_conj, hcomm, innerSL_apply_apply,
        ← ContRepresentation.haarAverageMap_apply m.rep m.continuous_rep η, hP0, zero_apply,
        inner_zero_right, map_zero]
    rw [assiamouaFourierFun_def, integral_smul_const, hscalar, zero_smul]
  · rw [assiamouaFourierFun_def, integral_of_not_completeSpace hH]

end AssiamouaFourierFun

section AssiamouaFourierFunBridge

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- Scalar bridge comparing `PaperLib.BochnerFourier.assiamouaFourierFun` on `ℂ`-valued functions
with `TauCeti.IrrepModel.fourierOp`: `assiamouaFourierFun m f ξ η = ⟪η, m.fourierOp f ξ⟫_ℂ`. -/
theorem assiamouaFourierFun_complex_eq_inner_fourierOp (m : IrrepModel ℂ G) {f : G → ℂ}
    (hf : Integrable f (haarProb G)) (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    assiamouaFourierFun m f ξ η = ⟪η, m.fourierOp f ξ⟫_ℂ := by
  rw [assiamouaFourierFun_def, m.inner_fourierOp_right hf η ξ]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul, mul_comm, ContinuousLinearMap.adjoint_inner_right]

end AssiamouaFourierFunBridge

section AssiamouaFourierFunInner

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- Right inner-product identity for `PaperLib.BochnerFourier.assiamouaFourierFun` in a Hilbert
space `H`. -/
theorem inner_assiamouaFourierFun (m : IrrepModel ℂ G) {f : G → H}
    (hf : Integrable f (haarProb G)) (v : H) (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    ⟪v, assiamouaFourierFun m f ξ η⟫_ℂ =
      ∫ x, ⟪η, (m.rep x).adjoint ξ⟫_ℂ * ⟪v, f x⟫_ℂ ∂haarProb G := by
  rw [assiamouaFourierFun_def]
  have hcomm := ((innerSL ℂ v).integral_comp_comm (integrable_inner_adjoint_smul m hf ξ η)).symm
  dsimp only [innerSL_apply_apply] at hcomm; rw [hcomm]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [inner_smul_right])

/-- Left inner-product identity for `PaperLib.BochnerFourier.assiamouaFourierFun` in a Hilbert
space `H`. -/
theorem inner_assiamouaFourierFun_left (m : IrrepModel ℂ G) {f : G → H}
    (hf : Integrable f (haarProb G)) (v : H) (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    ⟪assiamouaFourierFun m f ξ η, v⟫_ℂ =
      ∫ x, starRingEnd ℂ ⟪η, (m.rep x).adjoint ξ⟫_ℂ * ⟪f x, v⟫_ℂ ∂haarProb G := by
  rw [← inner_conj_symm, inner_assiamouaFourierFun m hf, ← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [map_mul, inner_conj_symm (f x) v])

end AssiamouaFourierFunInner

/-! ### Assiamoua blocks and their normed/Hilbert space structures -/

section AssiamouaBlockAlgebra

/-- Sesquilinear Assiamoua Fourier block at an irreducible unitary model `m` with values in `H`,
indexed by exponent `p : ℝ≥0∞`. Maps `ξ ↦ η ↦ Φ ξ η` are `ℂ`-linear in `ξ` and conjugate-linear
in `η`. -/
structure AssiamouaBlock {G : Type*} [Group G] [TopologicalSpace G] (m : IrrepModel ℂ G)
    (H : Type*) [AddCommGroup H] [Module ℂ H] (p : ℝ≥0∞) where
  /-- The underlying sesquilinear map, `ℂ`-linear in the first slot and conjugate-linear in the
  second slot. -/
  toLinearMap :
    EuclideanSpace ℂ (Fin m.dim) →ₗ[ℂ] EuclideanSpace ℂ (Fin m.dim) →ₗ⋆[ℂ] H

namespace AssiamouaBlock

variable {G : Type*} [Group G] [TopologicalSpace G] {m : IrrepModel ℂ G}
  {H : Type*} [AddCommGroup H] [Module ℂ H] {p : ℝ≥0∞}

instance instCoeFun : CoeFun (AssiamouaBlock m H p)
    (fun _ ↦ EuclideanSpace ℂ (Fin m.dim) → EuclideanSpace ℂ (Fin m.dim) → H) where
  coe Φ ξ η := Φ.toLinearMap ξ η

theorem toLinearMap_injective : Function.Injective (toLinearMap : AssiamouaBlock m H p → _) := by
  rintro ⟨Φ⟩ ⟨Ψ⟩ h; cases h; rfl

@[ext]
theorem ext {Φ Ψ : AssiamouaBlock m H p} (h : ∀ ξ η, Φ ξ η = Ψ ξ η) : Φ = Ψ :=
  toLinearMap_injective (LinearMap.ext fun ξ ↦ LinearMap.ext fun η ↦ h ξ η)

@[simp] theorem coe_mk (T : EuclideanSpace ℂ (Fin m.dim) →ₗ[ℂ]
    EuclideanSpace ℂ (Fin m.dim) →ₗ⋆[ℂ] H) (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    (⟨T⟩ : AssiamouaBlock m H p) ξ η = T ξ η := rfl

theorem toLinearMap_apply (Φ : AssiamouaBlock m H p) (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    Φ.toLinearMap ξ η = Φ ξ η := rfl

instance instAddCommGroup : AddCommGroup (AssiamouaBlock m H p) where
  zero := ⟨0⟩
  add Φ Ψ := ⟨Φ.toLinearMap + Ψ.toLinearMap⟩
  neg Φ := ⟨-Φ.toLinearMap⟩
  sub Φ Ψ := ⟨Φ.toLinearMap - Ψ.toLinearMap⟩
  nsmul n Φ := ⟨n • Φ.toLinearMap⟩
  zsmul z Φ := ⟨z • Φ.toLinearMap⟩
  add_assoc _ _ _ := toLinearMap_injective (add_assoc _ _ _)
  zero_add _ := toLinearMap_injective (zero_add _)
  add_zero _ := toLinearMap_injective (add_zero _)
  nsmul_zero _ := toLinearMap_injective (zero_nsmul _)
  nsmul_succ _ _ := toLinearMap_injective (succ_nsmul _ _)
  zsmul_zero' _ := toLinearMap_injective (zero_zsmul _)
  zsmul_succ' n Φ := toLinearMap_injective (SubNegMonoid.zsmul_succ' n Φ.toLinearMap)
  zsmul_neg' n Φ := toLinearMap_injective (SubNegMonoid.zsmul_neg' n Φ.toLinearMap)
  neg_add_cancel _ := toLinearMap_injective (neg_add_cancel _)
  add_comm _ _ := toLinearMap_injective (add_comm _ _)
  sub_eq_add_neg _ _ := toLinearMap_injective (sub_eq_add_neg _ _)

instance instModule : Module ℂ (AssiamouaBlock m H p) where
  smul c Φ := ⟨c • Φ.toLinearMap⟩
  one_smul _ := toLinearMap_injective (one_smul _ _)
  mul_smul _ _ _ := toLinearMap_injective (mul_smul _ _ _)
  smul_zero _ := toLinearMap_injective (smul_zero _)
  smul_add _ _ _ := toLinearMap_injective (smul_add _ _ _)
  add_smul _ _ _ := toLinearMap_injective (add_smul _ _ _)
  zero_smul _ := toLinearMap_injective (zero_smul ℂ _)

@[simp] theorem zero_apply (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    (0 : AssiamouaBlock m H p) ξ η = 0 := rfl

@[simp] theorem add_apply (Φ Ψ : AssiamouaBlock m H p) (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    (Φ + Ψ) ξ η = Φ ξ η + Ψ ξ η := rfl

@[simp] theorem neg_apply (Φ : AssiamouaBlock m H p) (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    (-Φ) ξ η = -Φ ξ η := rfl

@[simp] theorem sub_apply (Φ Ψ : AssiamouaBlock m H p) (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    (Φ - Ψ) ξ η = Φ ξ η - Ψ ξ η := rfl

@[simp] theorem smul_apply (c : ℂ) (Φ : AssiamouaBlock m H p)
    (ξ η : EuclideanSpace ℂ (Fin m.dim)) : (c • Φ) ξ η = c • Φ ξ η := rfl

@[simp] theorem sum_apply {κ : Type*} (s : Finset κ) (f : κ → AssiamouaBlock m H p)
    (ξ η : EuclideanSpace ℂ (Fin m.dim)) : (∑ k ∈ s, f k) ξ η = ∑ k ∈ s, f k ξ η := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

theorem map_zero_left (Φ : AssiamouaBlock m H p) (η : EuclideanSpace ℂ (Fin m.dim)) :
    Φ 0 η = 0 := by rw [← toLinearMap_apply, map_zero, LinearMap.zero_apply]

@[simp] theorem map_zero_right (Φ : AssiamouaBlock m H p) (ξ : EuclideanSpace ℂ (Fin m.dim)) :
    Φ ξ 0 = 0 := by rw [← toLinearMap_apply, map_zero]

theorem map_add_left (Φ : AssiamouaBlock m H p) (ξ₁ ξ₂ η : EuclideanSpace ℂ (Fin m.dim)) :
    Φ (ξ₁ + ξ₂) η = Φ ξ₁ η + Φ ξ₂ η := by rw [← toLinearMap_apply, map_add, LinearMap.add_apply]

theorem map_add_right (Φ : AssiamouaBlock m H p) (ξ η₁ η₂ : EuclideanSpace ℂ (Fin m.dim)) :
    Φ ξ (η₁ + η₂) = Φ ξ η₁ + Φ ξ η₂ := by rw [← toLinearMap_apply, map_add]

theorem map_smul_left (Φ : AssiamouaBlock m H p) (c : ℂ)
    (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    Φ (c • ξ) η = c • Φ ξ η := by rw [← toLinearMap_apply, map_smul, LinearMap.smul_apply]

theorem map_smul_right (Φ : AssiamouaBlock m H p) (c : ℂ)
    (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    Φ ξ (c • η) = starRingEnd ℂ c • Φ ξ η := by rw [← toLinearMap_apply, map_smulₛₗ]

theorem map_sum_left {κ : Type*} (Φ : AssiamouaBlock m H p) (s : Finset κ)
    (u : κ → EuclideanSpace ℂ (Fin m.dim)) (η : EuclideanSpace ℂ (Fin m.dim)) :
    Φ (∑ k ∈ s, u k) η = ∑ k ∈ s, Φ (u k) η := by
  rw [← toLinearMap_apply, map_sum, LinearMap.sum_apply]

theorem map_sum_right {κ : Type*} (Φ : AssiamouaBlock m H p)
    (ξ : EuclideanSpace ℂ (Fin m.dim)) (s : Finset κ) (v : κ → EuclideanSpace ℂ (Fin m.dim)) :
    Φ ξ (∑ k ∈ s, v k) = ∑ k ∈ s, Φ ξ (v k) := by rw [← toLinearMap_apply, map_sum]

end AssiamouaBlock

end AssiamouaBlockAlgebra

section RpowMonotonicity

/-- Finite-sum `ℓ^{r₂}` norm is dominated by `ℓ^{r₁}` norm for `0 < r₁ ≤ r₂`. -/
private lemma rpow_sum_le_sum_rpow {κ : Type*} (s : Finset κ) {a : κ → ℝ}
    (ha : ∀ k ∈ s, 0 ≤ a k) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h₁₂ : r₁ ≤ r₂) :
    (∑ k ∈ s, a k ^ r₂) ^ (1 / r₂) ≤ (∑ k ∈ s, a k ^ r₁) ^ (1 / r₁) := by
  have hr₂ : 0 < r₂ := hr₁.trans_le h₁₂
  set S : ℝ := (∑ k ∈ s, a k ^ r₁) ^ (1 / r₁)
  have hsum₁_nn : 0 ≤ ∑ k ∈ s, a k ^ r₁ :=
    Finset.sum_nonneg fun k hk ↦ Real.rpow_nonneg (ha k hk) _
  rcases (Real.rpow_nonneg hsum₁_nn (1 / r₁)).eq_or_lt with hS0 | hS_pos
  · have hsum₁0 : ∑ k ∈ s, a k ^ r₁ = 0 := by
      by_contra hne
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne hsum₁_nn (Ne.symm hne)) (1 / r₁)).ne' hS0.symm
    have ha0 : ∀ k ∈ s, a k = 0 := fun k hk ↦ (Real.rpow_eq_zero (ha k hk) hr₁.ne').mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ Real.rpow_nonneg (ha j hj) _).mp hsum₁0 k hk
    rw [Finset.sum_eq_zero fun k hk ↦ by rw [ha0 k hk, Real.zero_rpow hr₂.ne'],
      Real.zero_rpow (one_div_ne_zero hr₂.ne')]
    exact hS0 ▸ le_rfl
  · have hpowS : S ^ r₁ = ∑ k ∈ s, a k ^ r₁ := by
      dsimp only [S]; rw [← Real.rpow_mul hsum₁_nn, one_div_mul_cancel hr₁.ne', Real.rpow_one]
    have hle_div : ∀ k ∈ s, a k / S ≤ 1 := fun k hk ↦ (div_le_one hS_pos).mpr <|
      (Real.rpow_le_rpow_iff (ha k hk) hS_pos.le hr₁).mp <|
        (Finset.single_le_sum (fun j hj ↦ Real.rpow_nonneg (ha j hj) _) hk).trans_eq hpowS.symm
    have hsum_div : (∑ k ∈ s, a k ^ r₂) / S ^ r₂ ≤ 1 := by
      calc (∑ k ∈ s, a k ^ r₂) / S ^ r₂
          = ∑ k ∈ s, (a k / S) ^ r₂ := by
              rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k hk ↦
                (Real.div_rpow (ha k hk) hS_pos.le r₂).symm
        _ ≤ ∑ k ∈ s, (a k / S) ^ r₁ := Finset.sum_le_sum fun k hk ↦
              Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (ha k hk) hS_pos.le) (hle_div k hk)
                hr₁.le h₁₂
        _ = (∑ k ∈ s, a k ^ r₁) / S ^ r₁ := by
              rw [Finset.sum_div]
              exact Finset.sum_congr rfl fun k hk ↦ Real.div_rpow (ha k hk) hS_pos.le r₁
        _ = 1 := by rw [← hpowS, div_self (Real.rpow_pos_of_pos hS_pos r₁).ne']
    calc (∑ k ∈ s, a k ^ r₂) ^ (1 / r₂) ≤ (S ^ r₂) ^ (1 / r₂) := Real.rpow_le_rpow
            (Finset.sum_nonneg fun k hk ↦ Real.rpow_nonneg (ha k hk) _)
            ((div_le_one (Real.rpow_pos_of_pos hS_pos r₂)).mp hsum_div) (one_div_nonneg.mpr hr₂.le)
      _ = S := by rw [← Real.rpow_mul hS_pos.le, mul_one_div_cancel hr₂.ne', Real.rpow_one]

end RpowMonotonicity

section AssiamouaBlockNorm

namespace AssiamouaBlock

variable {G : Type*} [Group G] [TopologicalSpace G]

private lemma apply_eq_sum_basis {m : IrrepModel ℂ G} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {p : ℝ≥0∞} (Φ : AssiamouaBlock m H p)
    (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    Φ ξ η = ∑ j : Fin m.dim, ∑ i : Fin m.dim,
      (⟪m.basis j, ξ⟫_ℂ * starRingEnd ℂ ⟪m.basis i, η⟫_ℂ) • Φ (m.basis j) (m.basis i) := by
  conv_lhs => rw [← m.basis.sum_repr' ξ, ← m.basis.sum_repr' η]
  rw [Φ.map_sum_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Φ.map_smul_left, Φ.map_sum_right, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Φ.map_smul_right, smul_smul]

private lemma sum_norm_inner_basis_le {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    (ξ : EuclideanSpace ℂ (Fin d)) : ∑ j : Fin d, ‖⟪b j, ξ⟫_ℂ‖ ≤ ‖ξ‖ * Real.sqrt d := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun j ↦ ‖⟪b j, ξ⟫_ℂ‖) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, b.sum_sq_norm_inner_right] at hcs
  have hsq : (∑ j : Fin d, ‖⟪b j, ξ⟫_ℂ‖) ^ 2 ≤ (‖ξ‖ * Real.sqrt d) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))

private lemma norm_apply_le_dim_mul_entry_bound {m : IrrepModel ℂ G} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] {p : ℝ≥0∞} (Φ : AssiamouaBlock m H p)
    {M : ℝ} (hM : ∀ i j : Fin m.dim, ‖Φ (m.basis j) (m.basis i)‖ ≤ M)
    (ξ η : EuclideanSpace ℂ (Fin m.dim)) : ‖Φ ξ η‖ ≤ (m.dim : ℝ) * M * ‖ξ‖ * ‖η‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ⟨0, m.dim_pos⟩ ⟨0, m.dim_pos⟩)
  rw [Φ.apply_eq_sum_basis]
  calc ‖∑ j : Fin m.dim, ∑ i : Fin m.dim,
          (⟪m.basis j, ξ⟫_ℂ * starRingEnd ℂ ⟪m.basis i, η⟫_ℂ) • Φ (m.basis j) (m.basis i)‖
      ≤ ∑ j : Fin m.dim, ∑ i : Fin m.dim, ‖⟪m.basis j, ξ⟫_ℂ‖ * ‖⟪m.basis i, η⟫_ℂ‖ * M := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun i _ ↦ ?_))
        rw [norm_smul, norm_mul, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_left (hM i j) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (∑ j : Fin m.dim, ‖⟪m.basis j, ξ⟫_ℂ‖) * (∑ i : Fin m.dim, ‖⟪m.basis i, η⟫_ℂ‖) * M := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rw [← Finset.sum_mul]
    _ ≤ (‖ξ‖ * Real.sqrt m.dim) * (‖η‖ * Real.sqrt m.dim) * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul (sum_norm_inner_basis_le m.basis ξ)
          (sum_norm_inner_basis_le m.basis η) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (by positivity)) hM0
    _ = (m.dim : ℝ) * M * ‖ξ‖ * ‖η‖ := by
        have hsq : Real.sqrt m.dim * Real.sqrt m.dim = m.dim :=
          Real.mul_self_sqrt (Nat.cast_nonneg _)
        calc (‖ξ‖ * Real.sqrt m.dim) * (‖η‖ * Real.sqrt m.dim) * M
            = (Real.sqrt m.dim * Real.sqrt m.dim) * M * ‖ξ‖ * ‖η‖ := by ring
          _ = (m.dim : ℝ) * M * ‖ξ‖ * ‖η‖ := by rw [hsq]

private lemma bddAbove_top_set {m : IrrepModel ℂ G} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (Φ : AssiamouaBlock m H ∞) :
    BddAbove {r : ℝ | ∃ ξ η : EuclideanSpace ℂ (Fin m.dim),
      ‖ξ‖ ≤ 1 ∧ ‖η‖ ≤ 1 ∧ ‖Φ ξ η‖ = r} := by
  let M : ℝ :=
    ‖WithLp.toLp ∞ (fun ij : Fin m.dim × Fin m.dim ↦ Φ (m.basis ij.2) (m.basis ij.1))‖
  refine ⟨(m.dim : ℝ) * M, ?_⟩
  rintro r ⟨ξ, η, hξ, hη, rfl⟩
  have hM : ∀ i j : Fin m.dim, ‖Φ (m.basis j) (m.basis i)‖ ≤ M := fun i j ↦
    PiLp.norm_apply_le
      (WithLp.toLp ∞ fun ij : Fin m.dim × Fin m.dim ↦ Φ (m.basis ij.2) (m.basis ij.1)) (i, j)
  have hM0 : 0 ≤ M := norm_nonneg _
  exact (norm_apply_le_dim_mul_entry_bound Φ hM ξ η).trans <|
    (mul_le_mul (mul_le_mul_of_nonneg_left hξ (by positivity)) hη (norm_nonneg _)
      (by positivity)).trans_eq (by ring)

private lemma nonempty_top_set {m : IrrepModel ℂ G} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (Φ : AssiamouaBlock m H ∞) :
    ({r : ℝ | ∃ ξ η : EuclideanSpace ℂ (Fin m.dim),
      ‖ξ‖ ≤ 1 ∧ ‖η‖ ≤ 1 ∧ ‖Φ ξ η‖ = r}).Nonempty :=
  ⟨0, 0, 0, by simp, by simp, by simp⟩

section NormInstances

variable (m : IrrepModel ℂ G) (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] (p : ℝ≥0∞)

noncomputable instance instNorm : Norm (AssiamouaBlock m H p) where
  norm Φ := if p = ∞ then sSup {r : ℝ | ∃ ξ η : EuclideanSpace ℂ (Fin m.dim),
      ‖ξ‖ ≤ 1 ∧ ‖η‖ ≤ 1 ∧ ‖Φ ξ η‖ = r}
    else (m.dim : ℝ) ^ (1 / p.toReal) *
      ‖WithLp.toLp p (fun ij : Fin m.dim × Fin m.dim ↦ Φ (m.basis ij.2) (m.basis ij.1))‖

end NormInstances

/-- Exact norm formula for `AssiamouaBlock m H ∞`. -/
theorem norm_top_eq {m : IrrepModel ℂ G} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (Φ : AssiamouaBlock m H ∞) :
    ‖Φ‖ = sSup {r : ℝ | ∃ ξ η : EuclideanSpace ℂ (Fin m.dim),
      ‖ξ‖ ≤ 1 ∧ ‖η‖ ≤ 1 ∧ ‖Φ ξ η‖ = r} := by
  change (if (∞ : ℝ≥0∞) = ∞ then _ else _) = _; rw [ite_eq_left rfl]

/-- Exact norm formula for `AssiamouaBlock m H p` when `p ≠ ∞`. -/
theorem norm_eq_of_ne_top {m : IrrepModel ℂ G} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {p : ℝ≥0∞} (hp : p ≠ ∞) (Φ : AssiamouaBlock m H p) :
    ‖Φ‖ = (m.dim : ℝ) ^ (1 / p.toReal) *
      ‖WithLp.toLp p (fun ij : Fin m.dim × Fin m.dim ↦ Φ (m.basis ij.2) (m.basis ij.1))‖ := by
  change (if p = ∞ then _ else _) = _; rw [ite_eq_right hp]

/-- Upper bound criterion for the `p = ∞` block norm. -/
theorem norm_top_le {m : IrrepModel ℂ G} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (Φ : AssiamouaBlock m H ∞) {C : ℝ}
    (hΦ : ∀ ξ η : EuclideanSpace ℂ (Fin m.dim), ‖ξ‖ ≤ 1 → ‖η‖ ≤ 1 → ‖Φ ξ η‖ ≤ C) :
    ‖Φ‖ ≤ C :=
  norm_top_eq Φ ▸ csSup_le (nonempty_top_set Φ) fun _ ⟨ξ, η, hξ, hη, hr⟩ ↦ hr ▸ hΦ ξ η hξ hη

/-- Evaluation bound `‖Φ ξ η‖ ≤ ‖Φ‖ * ‖ξ‖ * ‖η‖` for `p = ∞`. -/
theorem norm_apply_le_top {m : IrrepModel ℂ G} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (Φ : AssiamouaBlock m H ∞) (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    ‖Φ ξ η‖ ≤ ‖Φ‖ * ‖ξ‖ * ‖η‖ := by
  by_cases hξ : ξ = 0; · subst hξ; simp
  by_cases hη : η = 0; · subst hη; simp
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hη_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη
  let ξ₀ : EuclideanSpace ℂ (Fin m.dim) := ((‖ξ‖ : ℂ))⁻¹ • ξ
  let η₀ : EuclideanSpace ℂ (Fin m.dim) := ((‖η‖ : ℂ))⁻¹ • η
  have hξ₀ : ‖ξ₀‖ ≤ 1 := by simp [ξ₀, norm_smul, inv_mul_cancel₀ hξ_pos.ne']
  have hη₀ : ‖η₀‖ ≤ 1 := by simp [η₀, norm_smul, inv_mul_cancel₀ hη_pos.ne']
  have hle : ‖Φ ξ₀ η₀‖ ≤ ‖Φ‖ :=
    norm_top_eq Φ ▸ le_csSup (bddAbove_top_set Φ) ⟨ξ₀, η₀, hξ₀, hη₀, rfl⟩
  have heq : Φ ξ η = ((‖ξ‖ : ℂ) * (‖η‖ : ℂ)) • Φ ξ₀ η₀ := by
    have h1 : (‖ξ‖ : ℂ) • ξ₀ = ξ := by
      dsimp only [ξ₀]
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hξ_pos.ne'), one_smul]
    have h2 : (‖η‖ : ℂ) • η₀ = η := by
      dsimp only [η₀]
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hη_pos.ne'), one_smul]
    conv_lhs => rw [← h1, ← h2]
    rw [Φ.map_smul_left, Φ.map_smul_right, Complex.conj_ofReal, smul_smul, mul_comm]
  rw [heq, norm_smul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hξ_pos.le, Real.norm_of_nonneg hη_pos.le]
  exact (mul_le_mul_of_nonneg_left hle (mul_nonneg hξ_pos.le hη_pos.le)).trans_eq (by ring)

private lemma norm_zero_aux {m : IrrepModel ℂ G} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {p : ℝ≥0∞} [Fact (1 ≤ p)] : ‖(0 : AssiamouaBlock m H p)‖ = 0 := by
  rcases eq_or_ne p ∞ with rfl | hp
  · exact le_antisymm (norm_top_le 0 fun _ _ _ _ ↦ by simp)
      (norm_top_eq (0 : AssiamouaBlock m H ∞) ▸ le_csSup (bddAbove_top_set 0)
        ⟨0, 0, by simp, by simp, by simp⟩)
  · rw [norm_eq_of_ne_top hp]
    have hz : WithLp.toLp p (fun ij : Fin m.dim × Fin m.dim ↦
        (0 : AssiamouaBlock m H p) (m.basis ij.2) (m.basis ij.1)) = 0 := by
      ext ij; rw [PiLp.toLp_apply, zero_apply, WithLp.ofLp_zero, Pi.zero_apply]
    rw [hz, norm_zero, mul_zero]

private lemma norm_neg_aux {m : IrrepModel ℂ G} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {p : ℝ≥0∞} [Fact (1 ≤ p)] (Φ : AssiamouaBlock m H p) : ‖-Φ‖ = ‖Φ‖ := by
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [norm_top_eq, norm_top_eq]; congr 1; ext r
    simp only [Set.mem_ofPred_eq, neg_apply, norm_neg]
  · rw [norm_eq_of_ne_top hp, norm_eq_of_ne_top hp]
    have hneg : WithLp.toLp p (fun ij : Fin m.dim × Fin m.dim ↦
          (-Φ) (m.basis ij.2) (m.basis ij.1)) =
        -WithLp.toLp p (fun ij : Fin m.dim × Fin m.dim ↦ Φ (m.basis ij.2) (m.basis ij.1)) := by
      ext ij; rw [PiLp.toLp_apply, neg_apply, PiLp.neg_apply, PiLp.toLp_apply]
    rw [hneg, norm_neg]

private lemma norm_add_le_aux {m : IrrepModel ℂ G} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {p : ℝ≥0∞} [Fact (1 ≤ p)] (Φ Ψ : AssiamouaBlock m H p) :
    ‖Φ + Ψ‖ ≤ ‖Φ‖ + ‖Ψ‖ := by
  rcases eq_or_ne p ∞ with rfl | hp
  · have hΦ0 : 0 ≤ ‖Φ‖ := norm_top_eq Φ ▸
      (norm_nonneg (Φ 0 0)).trans (le_csSup (bddAbove_top_set Φ) ⟨0, 0, by simp, by simp, rfl⟩)
    have hΨ0 : 0 ≤ ‖Ψ‖ := norm_top_eq Ψ ▸
      (norm_nonneg (Ψ 0 0)).trans (le_csSup (bddAbove_top_set Ψ) ⟨0, 0, by simp, by simp, rfl⟩)
    refine norm_top_le (Φ + Ψ) fun ξ η hξ hη ↦ ?_
    rw [add_apply]
    calc ‖Φ ξ η + Ψ ξ η‖ ≤ ‖Φ ξ η‖ + ‖Ψ ξ η‖ := norm_add_le _ _
      _ ≤ ‖Φ‖ * ‖ξ‖ * ‖η‖ + ‖Ψ‖ * ‖ξ‖ * ‖η‖ :=
          add_le_add (norm_apply_le_top Φ ξ η) (norm_apply_le_top Ψ ξ η)
      _ ≤ ‖Φ‖ * 1 * 1 + ‖Ψ‖ * 1 * 1 := by gcongr
      _ = ‖Φ‖ + ‖Ψ‖ := by ring
  · rw [norm_eq_of_ne_top hp, norm_eq_of_ne_top hp, norm_eq_of_ne_top hp, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hadd : WithLp.toLp p (fun ij : Fin m.dim × Fin m.dim ↦
          (Φ + Ψ) (m.basis ij.2) (m.basis ij.1)) =
        WithLp.toLp p (fun ij : Fin m.dim × Fin m.dim ↦ Φ (m.basis ij.2) (m.basis ij.1)) +
        WithLp.toLp p (fun ij : Fin m.dim × Fin m.dim ↦ Ψ (m.basis ij.2) (m.basis ij.1)) := by
      ext ij; rw [PiLp.toLp_apply, add_apply, PiLp.add_apply, PiLp.toLp_apply, PiLp.toLp_apply]
    rw [hadd]; exact norm_add_le _ _

private lemma eq_zero_of_norm_eq_zero_aux {m : IrrepModel ℂ G} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : AssiamouaBlock m H p}
    (hΦ : ‖Φ‖ = 0) : Φ = 0 := by
  ext ξ η; rw [zero_apply]
  rcases eq_or_ne p ∞ with rfl | hp
  · exact norm_le_zero_iff.mp ((norm_apply_le_top Φ ξ η).trans_eq (by rw [hΦ, zero_mul, zero_mul]))
  · rw [norm_eq_of_ne_top hp] at hΦ
    have hd : (m.dim : ℝ) ^ (1 / p.toReal) ≠ 0 :=
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr m.dim_pos) _).ne'
    have hvec : WithLp.toLp p (fun ij : Fin m.dim × Fin m.dim ↦
        Φ (m.basis ij.2) (m.basis ij.1)) = 0 :=
      norm_eq_zero.mp ((mul_eq_zero.mp hΦ).resolve_left hd)
    have hent : ∀ i j : Fin m.dim, Φ (m.basis j) (m.basis i) = 0 := fun i j ↦ by
      simpa only [WithLp.ofLp_toLp, WithLp.ofLp_zero, Pi.zero_apply] using
        congrFun (congrArg WithLp.ofLp hvec) (i, j)
    rw [Φ.apply_eq_sum_basis]; simp [hent]

private lemma norm_smul_le_aux {m : IrrepModel ℂ G} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℂ) (Φ : AssiamouaBlock m H p) :
    ‖c • Φ‖ ≤ ‖c‖ * ‖Φ‖ := by
  rcases eq_or_ne p ∞ with rfl | hp
  · have hΦ0 : 0 ≤ ‖Φ‖ := norm_top_eq Φ ▸
      (norm_nonneg (Φ 0 0)).trans (le_csSup (bddAbove_top_set Φ) ⟨0, 0, by simp, by simp, rfl⟩)
    refine norm_top_le (c • Φ) fun ξ η hξ hη ↦ ?_
    rw [smul_apply, norm_smul]
    calc ‖c‖ * ‖Φ ξ η‖ ≤ ‖c‖ * (‖Φ‖ * ‖ξ‖ * ‖η‖) :=
          mul_le_mul_of_nonneg_left (norm_apply_le_top Φ ξ η) (norm_nonneg c)
      _ ≤ ‖c‖ * (‖Φ‖ * 1 * 1) := by gcongr
      _ = ‖c‖ * ‖Φ‖ := by ring
  · rw [norm_eq_of_ne_top hp, norm_eq_of_ne_top hp]
    have hsm : WithLp.toLp p (fun ij : Fin m.dim × Fin m.dim ↦
          (c • Φ) (m.basis ij.2) (m.basis ij.1)) =
        c • WithLp.toLp p (fun ij : Fin m.dim × Fin m.dim ↦ Φ (m.basis ij.2) (m.basis ij.1)) := by
      ext ij; rw [PiLp.toLp_apply, smul_apply, PiLp.smul_apply, PiLp.toLp_apply]
    rw [hsm, norm_smul]; exact le_of_eq (by ring)

section NormedInstances

variable (m : IrrepModel ℂ G) (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H]
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (AssiamouaBlock m H p) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := norm
      map_zero' := by exact norm_zero_aux
      neg' := by exact norm_neg_aux
      add_le' := by exact norm_add_le_aux
      eq_zero_of_map_eq_zero' := fun _ ↦ by exact eq_zero_of_norm_eq_zero_aux }

noncomputable instance instNormedSpace : NormedSpace ℂ (AssiamouaBlock m H p) where
  norm_smul_le := by exact norm_smul_le_aux

end NormedInstances

/-- `p`-th power norm identity for `AssiamouaBlock m H p` (`1 ≤ p < ∞`). -/
theorem norm_rpow_eq {m : IrrepModel ℂ G} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (Φ : AssiamouaBlock m H p) :
    ‖Φ‖ ^ p.toReal =
      (m.dim : ℝ) * ∑ i : Fin m.dim, ∑ j : Fin m.dim, ‖Φ (m.basis j) (m.basis i)‖ ^ p.toReal := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rw [norm_eq_of_ne_top hp, Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (norm_nonneg _),
    ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hp0.ne', Real.rpow_one,
    PiLp.norm_eq_sum hp0, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
      (norm_nonneg _) _), one_div_mul_cancel hp0.ne', Real.rpow_one, Fintype.sum_prod_type]

/-- Squared norm identity for `AssiamouaBlock m H 2` over any complex normed space `H`. -/
theorem norm_sq_eq {m : IrrepModel ℂ G} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (Φ : AssiamouaBlock m H 2) :
    ‖Φ‖ ^ 2 = (m.dim : ℝ) * ∑ i : Fin m.dim, ∑ j : Fin m.dim, ‖Φ (m.basis j) (m.basis i)‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    norm_rpow_eq (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top Φ

/-- Entrywise bound `‖Φ (m.basis j) (m.basis i)‖ ≤ ‖Φ‖` for any `1 ≤ p ≤ ∞`. -/
theorem norm_entry_le {m : IrrepModel ℂ G} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (Φ : AssiamouaBlock m H p) (i j : Fin m.dim) :
    ‖Φ (m.basis j) (m.basis i)‖ ≤ ‖Φ‖ := by
  rcases eq_or_ne p ∞ with rfl | hp
  · calc ‖Φ (m.basis j) (m.basis i)‖
        ≤ ‖Φ‖ * ‖m.basis j‖ * ‖m.basis i‖ := norm_apply_le_top Φ (m.basis j) (m.basis i)
      _ = ‖Φ‖ := by rw [m.basis.norm_eq_one, m.basis.norm_eq_one, mul_one, mul_one]
  · rw [norm_eq_of_ne_top hp]
    have hd1 : (1 : ℝ) ≤ (m.dim : ℝ) ^ (1 / p.toReal) :=
      Real.one_le_rpow (Nat.one_le_cast.mpr m.dim_pos) (one_div_nonneg.mpr ENNReal.toReal_nonneg)
    have hle : ‖Φ (m.basis j) (m.basis i)‖ ≤
        ‖WithLp.toLp p (fun ij : Fin m.dim × Fin m.dim ↦ Φ (m.basis ij.2) (m.basis ij.1))‖ :=
      PiLp.norm_apply_le
        (WithLp.toLp p fun ij : Fin m.dim × Fin m.dim ↦ Φ (m.basis ij.2) (m.basis ij.1)) (i, j)
    exact (one_mul _).symm.trans_le (mul_le_mul hd1 hle (norm_nonneg _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- General evaluation bound `‖Φ ξ η‖ ≤ (m.dim : ℝ) * ‖Φ‖ * ‖ξ‖ * ‖η‖` for all `1 ≤ p ≤ ∞`. -/
theorem norm_apply_le {m : IrrepModel ℂ G} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (Φ : AssiamouaBlock m H p)
    (ξ η : EuclideanSpace ℂ (Fin m.dim)) : ‖Φ ξ η‖ ≤ (m.dim : ℝ) * ‖Φ‖ * ‖ξ‖ * ‖η‖ :=
  norm_apply_le_dim_mul_entry_bound Φ (norm_entry_le Φ) ξ η

/-- Sharp evaluation bound `‖Φ ξ η‖ ≤ ‖Φ‖ * ‖ξ‖ * ‖η‖` when `1 ≤ p ≤ 2`. -/
theorem norm_apply_le_of_le_two {m : IrrepModel ℂ G} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : p ≤ 2) (Φ : AssiamouaBlock m H p)
    (ξ η : EuclideanSpace ℂ (Fin m.dim)) : ‖Φ ξ η‖ ≤ ‖Φ‖ * ‖ξ‖ * ‖η‖ := by
  have hp_ne_top : p ≠ ∞ := (hp2.trans_lt (by norm_num : (2 : ℝ≥0∞) < ∞)).ne
  have hp1 : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp_ne_top (Fact.out : 1 ≤ p)
  have hp_le2 : p.toReal ≤ 2 := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_mono ENNReal.ofNat_ne_top hp2
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp1
  rw [Φ.apply_eq_sum_basis]
  have htri : ‖∑ j : Fin m.dim, ∑ i : Fin m.dim,
        (⟪m.basis j, ξ⟫_ℂ * starRingEnd ℂ ⟪m.basis i, η⟫_ℂ) • Φ (m.basis j) (m.basis i)‖ ≤
      ∑ ij : Fin m.dim × Fin m.dim,
        ‖Φ (m.basis ij.2) (m.basis ij.1)‖ * (‖⟪m.basis ij.2, ξ⟫_ℂ‖ * ‖⟪m.basis ij.1, η⟫_ℂ‖) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
    rw [norm_smul, norm_mul, Complex.norm_conj, mul_comm]
  refine htri.trans ?_
  have hd1 : (1 : ℝ) ≤ m.dim := Nat.one_le_cast.mpr m.dim_pos
  have hPhi_le : (∑ ij : Fin m.dim × Fin m.dim,
      ‖Φ (m.basis ij.2) (m.basis ij.1)‖ ^ p.toReal) ^ (1 / p.toReal) ≤ ‖Φ‖ := by
    have hsum_le : ∑ ij : Fin m.dim × Fin m.dim, ‖Φ (m.basis ij.2) (m.basis ij.1)‖ ^ p.toReal ≤
        ‖Φ‖ ^ p.toReal := by
      rw [Fintype.sum_prod_type, norm_rpow_eq hp_ne_top Φ]
      exact le_mul_of_one_le_left
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        hd1
    calc (∑ ij : Fin m.dim × Fin m.dim, ‖Φ (m.basis ij.2) (m.basis ij.1)‖ ^ p.toReal) ^
            (1 / p.toReal)
        ≤ (‖Φ‖ ^ p.toReal) ^ (1 / p.toReal) := Real.rpow_le_rpow
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            hsum_le (one_div_nonneg.mpr hp_pos.le)
      _ = ‖Φ‖ := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  rcases hp1.eq_or_lt with hp1_eq | hp1_lt
  · have hPhi_one : ∑ ij : Fin m.dim × Fin m.dim, ‖Φ (m.basis ij.2) (m.basis ij.1)‖ ≤ ‖Φ‖ := by
      simpa only [← hp1_eq, Real.rpow_one, one_div, inv_one] using hPhi_le
    calc ∑ ij : Fin m.dim × Fin m.dim,
            ‖Φ (m.basis ij.2) (m.basis ij.1)‖ * (‖⟪m.basis ij.2, ξ⟫_ℂ‖ * ‖⟪m.basis ij.1, η⟫_ℂ‖)
        ≤ (∑ ij : Fin m.dim × Fin m.dim, ‖Φ (m.basis ij.2) (m.basis ij.1)‖) * (‖ξ‖ * ‖η‖) := by
            rw [Finset.sum_mul]; exact Finset.sum_le_sum fun ij _ ↦ mul_le_mul_of_nonneg_left
              (mul_le_mul ((norm_inner_le_norm _ _).trans_eq (by rw [m.basis.norm_eq_one, one_mul]))
                ((norm_inner_le_norm _ _).trans_eq (by rw [m.basis.norm_eq_one, one_mul]))
                (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ ‖Φ‖ * ‖ξ‖ * ‖η‖ :=
          (mul_le_mul_of_nonneg_right hPhi_one (by positivity)).trans_eq (by ring)
  · let q : ℝ := Real.conjExponent p.toReal
    have hpq : p.toReal.HolderConjugate q := Real.HolderConjugate.conjExponent hp1_lt
    have hq_ge2 : 2 ≤ q := by
      have h1 : (2 : ℝ)⁻¹ ≤ p.toReal⁻¹ := (inv_le_inv₀ zero_lt_two hp_pos).mpr hp_le2
      have hinv : q⁻¹ ≤ (2 : ℝ)⁻¹ := by
        calc q⁻¹ = 1 - p.toReal⁻¹ := eq_sub_of_add_eq' hpq.inv_add_inv_eq_one
          _ ≤ 1 - (2 : ℝ)⁻¹ := sub_le_sub_left h1 1
          _ = (2 : ℝ)⁻¹ := by norm_num
      exact (inv_le_inv₀ hpq.symm.pos zero_lt_two).mp hinv
    have hL2 : (∑ ij : Fin m.dim × Fin m.dim,
        (‖⟪m.basis ij.2, ξ⟫_ℂ‖ * ‖⟪m.basis ij.1, η⟫_ℂ‖) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = ‖ξ‖ * ‖η‖ := by
      rw [Fintype.sum_prod_type]
      have hmul : (∑ i : Fin m.dim, ∑ j : Fin m.dim,
            (‖⟪m.basis j, ξ⟫_ℂ‖ * ‖⟪m.basis i, η⟫_ℂ‖) ^ (2 : ℝ)) =
          (∑ j : Fin m.dim, ‖⟪m.basis j, ξ⟫_ℂ‖ ^ 2) *
            (∑ i : Fin m.dim, ‖⟪m.basis i, η⟫_ℂ‖ ^ 2) := by
        simp only [Real.rpow_two]; simp_rw [mul_pow, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hmul, m.basis.sum_sq_norm_inner_right, m.basis.sum_sq_norm_inner_right, ← mul_pow,
        ← Real.rpow_two, ← Real.rpow_mul (by positivity), mul_one_div_cancel (by norm_num),
        Real.rpow_one]
    have hq_le : (∑ ij : Fin m.dim × Fin m.dim,
        (‖⟪m.basis ij.2, ξ⟫_ℂ‖ * ‖⟪m.basis ij.1, η⟫_ℂ‖) ^ q) ^ (1 / q) ≤ ‖ξ‖ * ‖η‖ :=
      hL2 ▸ rpow_sum_le_sum_rpow Finset.univ (fun _ _ ↦ by positivity) zero_lt_two hq_ge2
    have hq_nn : 0 ≤ (∑ ij : Fin m.dim × Fin m.dim,
        (‖⟪m.basis ij.2, ξ⟫_ℂ‖ * ‖⟪m.basis ij.1, η⟫_ℂ‖) ^ q) ^ (1 / q) :=
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _) _
    have hhold :
        ∑ ij : Fin m.dim × Fin m.dim,
            ‖Φ (m.basis ij.2) (m.basis ij.1)‖ * (‖⟪m.basis ij.2, ξ⟫_ℂ‖ * ‖⟪m.basis ij.1, η⟫_ℂ‖) ≤
          (∑ ij : Fin m.dim × Fin m.dim, ‖Φ (m.basis ij.2) (m.basis ij.1)‖ ^ p.toReal) ^
              (1 / p.toReal) *
            (∑ ij : Fin m.dim × Fin m.dim,
              (‖⟪m.basis ij.2, ξ⟫_ℂ‖ * ‖⟪m.basis ij.1, η⟫_ℂ‖) ^ q) ^ (1 / q) :=
      Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.univ : Finset (Fin m.dim × Fin m.dim)) hpq
        (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ by positivity)
    exact hhold.trans ((mul_le_mul hPhi_le hq_le hq_nn (norm_nonneg Φ)).trans_eq (by ring))

private noncomputable def entryLinearEquiv (m : IrrepModel ℂ G) (H : Type*) [NormedAddCommGroup H]
    [NormedSpace ℂ H] (p : ℝ≥0∞) :
    AssiamouaBlock m H p ≃ₗ[ℂ] (Fin m.dim × Fin m.dim → H) where
  toFun Φ ij := Φ (m.basis ij.2) (m.basis ij.1)
  map_add' _ _ := rfl
  map_smul' _ _ := by ext; rfl
  invFun A :=
    ⟨{ toFun ξ :=
        { toFun η := ∑ j : Fin m.dim, ∑ i : Fin m.dim,
            (⟪m.basis j, ξ⟫_ℂ * starRingEnd ℂ ⟪m.basis i, η⟫_ℂ) • A (i, j)
          map_add' η₁ η₂ := by
            simp_rw [inner_add_right, map_add, mul_add, add_smul, Finset.sum_add_distrib]
          map_smul' c η := by
            simp_rw [inner_smul_right, map_mul, mul_left_comm (⟪m.basis _, ξ⟫_ℂ), ← smul_smul,
              ← Finset.smul_sum] }
       map_add' ξ₁ ξ₂ := LinearMap.ext fun η ↦ by
         simp_rw [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, inner_add_right,
           add_mul, add_smul, Finset.sum_add_distrib]
       map_smul' c ξ := LinearMap.ext fun η ↦ by
         simp_rw [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
           inner_smul_right, mul_assoc, ← smul_smul, ← Finset.smul_sum] }⟩
  left_inv Φ := by ext ξ η; exact (Φ.apply_eq_sum_basis ξ η).symm
  right_inv A := by
    classical ext ⟨i₀, j₀⟩; dsimp only [coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [m.basis.inner_eq_ite]; simp

/-- Continuous linear equivalence between `AssiamouaBlock m H p` and the coordinate space
`Fin m.dim × Fin m.dim → H`. -/
noncomputable def entryEquiv (m : IrrepModel ℂ G) (H : Type*) [NormedAddCommGroup H]
    [NormedSpace ℂ H] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    AssiamouaBlock m H p ≃L[ℂ] (Fin m.dim × Fin m.dim → H) :=
  LinearEquiv.toContinuousLinearEquivOfBounds (entryLinearEquiv m H p) 1 ((m.dim : ℝ) ^ 3)
    (fun Φ ↦ by rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg Φ)]
                exact fun ⟨i, j⟩ ↦ norm_entry_le Φ i j)
    (fun A ↦ by
      let Φ : AssiamouaBlock m H p := (entryLinearEquiv m H p).symm A
      change ‖Φ‖ ≤ (m.dim : ℝ) ^ 3 * ‖A‖
      have hA_ent : ∀ i j : Fin m.dim, ‖Φ (m.basis j) (m.basis i)‖ ≤ ‖A‖ := fun i j ↦ by
        have hpt : Φ (m.basis j) (m.basis i) = A (i, j) :=
          congrFun ((entryLinearEquiv m H p).apply_symm_apply A) (i, j)
        exact hpt ▸ norm_le_pi_norm A (i, j)
      have hd1 : (1 : ℝ) ≤ m.dim := Nat.one_le_cast.mpr m.dim_pos
      rcases eq_or_ne p ∞ with rfl | hp
      · refine norm_top_le Φ fun ξ η hξ hη ↦ ?_
        have hm3 : (m.dim : ℝ) ≤ (m.dim : ℝ) ^ 3 :=
          ((mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left (one_le_pow₀ hd1 (n := 2))
            (Nat.cast_nonneg _))).trans_eq (by ring)
        calc ‖Φ ξ η‖ ≤ (m.dim : ℝ) * ‖A‖ * ‖ξ‖ * ‖η‖ :=
              norm_apply_le_dim_mul_entry_bound Φ hA_ent ξ η
          _ ≤ (m.dim : ℝ) * ‖A‖ * 1 * 1 := by
              have hA0 : 0 ≤ ‖A‖ := norm_nonneg A
              exact mul_le_mul (mul_le_mul_of_nonneg_left hξ (by positivity)) hη (norm_nonneg _)
                (by positivity)
          _ = (m.dim : ℝ) * ‖A‖ := by ring
          _ ≤ (m.dim : ℝ) ^ 3 * ‖A‖ := mul_le_mul_of_nonneg_right hm3 (norm_nonneg _)
      · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
        have hinv1 : 1 / p.toReal ≤ 1 := div_le_one_of_le₀
          (by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p))
          hp0.le
        rw [norm_eq_of_ne_top hp, PiLp.norm_eq_sum hp0]
        have hsum_le : (∑ ij : Fin m.dim × Fin m.dim,
            ‖Φ (m.basis ij.2) (m.basis ij.1)‖ ^ p.toReal) ^ (1 / p.toReal) ≤
            ((m.dim : ℝ) ^ 2) ^ (1 / p.toReal) * ‖A‖ := by
          calc (∑ ij : Fin m.dim × Fin m.dim, ‖Φ (m.basis ij.2) (m.basis ij.1)‖ ^ p.toReal) ^
                  (1 / p.toReal)
              ≤ (∑ _ij : Fin m.dim × Fin m.dim, ‖A‖ ^ p.toReal) ^ (1 / p.toReal) :=
                Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
                  (Finset.sum_le_sum fun ij _ ↦ Real.rpow_le_rpow (norm_nonneg _)
                    (hA_ent ij.1 ij.2) hp0.le) (one_div_nonneg.mpr hp0.le)
            _ = ((m.dim : ℝ) ^ 2) ^ (1 / p.toReal) * ‖A‖ := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
                  nsmul_eq_mul, Nat.cast_mul, ← sq, Real.mul_rpow (sq_nonneg _)
                    (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul (norm_nonneg _),
                  mul_one_div_cancel hp0.ne', Real.rpow_one]
        have hpow_le : (m.dim : ℝ) ^ (1 / p.toReal) * ((m.dim : ℝ) ^ 2) ^ (1 / p.toReal) ≤
            (m.dim : ℝ) ^ 3 := by
          calc (m.dim : ℝ) ^ (1 / p.toReal) * ((m.dim : ℝ) ^ 2) ^ (1 / p.toReal)
              ≤ (m.dim : ℝ) ^ (1 : ℝ) * ((m.dim : ℝ) ^ 2) ^ (1 : ℝ) :=
                mul_le_mul (Real.rpow_le_rpow_of_exponent_le hd1 hinv1)
                  (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hd1) hinv1)
                  (Real.rpow_nonneg (sq_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            _ = (m.dim : ℝ) ^ 3 := by rw [Real.rpow_one, Real.rpow_one]; ring
        calc (m.dim : ℝ) ^ (1 / p.toReal) * (∑ ij : Fin m.dim × Fin m.dim,
                ‖Φ (m.basis ij.2) (m.basis ij.1)‖ ^ p.toReal) ^ (1 / p.toReal)
            ≤ (m.dim : ℝ) ^ (1 / p.toReal) * (((m.dim : ℝ) ^ 2) ^ (1 / p.toReal) * ‖A‖) :=
              mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          _ = ((m.dim : ℝ) ^ (1 / p.toReal) * ((m.dim : ℝ) ^ 2) ^ (1 / p.toReal)) * ‖A‖ := by ring
          _ ≤ (m.dim : ℝ) ^ 3 * ‖A‖ := mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _))

noncomputable instance instCompleteSpace (m : IrrepModel ℂ G) (H : Type*)
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CompleteSpace (AssiamouaBlock m H p) :=
  let e := entryEquiv m H p
  let u : AssiamouaBlock m H p ≃ᵤ (Fin m.dim × Fin m.dim → H) :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun := e.toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun := e.symm.toContinuousLinearMap.uniformContinuous }
  u.completeSpace_iff.mpr inferInstance

section HilbertBlock

variable (m : IrrepModel ℂ G) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

noncomputable instance instInner : Inner ℂ (AssiamouaBlock m H 2) where
  inner Φ Ψ := (m.dim : ℂ) * ∑ i : Fin m.dim, ∑ j : Fin m.dim,
    ⟪Φ (m.basis j) (m.basis i), Ψ (m.basis j) (m.basis i)⟫_ℂ

noncomputable instance instInnerProductSpace : InnerProductSpace ℂ (AssiamouaBlock m H 2) :=
  { instNormedSpace m H 2 with
    norm_sq_eq_re_inner Φ := by
      rw [norm_sq_eq]
      change _ = RCLike.re ((m.dim : ℂ) * ∑ i : Fin m.dim, ∑ j : Fin m.dim,
        ⟪Φ (m.basis j) (m.basis i), Φ (m.basis j) (m.basis i)⟫_ℂ)
      rw [RCLike.re_to_complex, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.re_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ ↦ norm_sq_eq_re_inner (𝕜 := ℂ) (Φ (m.basis j) (m.basis i))
    conj_inner_symm Φ Ψ := by
      change starRingEnd ℂ ((m.dim : ℂ) * ∑ i : Fin m.dim, ∑ j : Fin m.dim,
          ⟪Ψ (m.basis j) (m.basis i), Φ (m.basis j) (m.basis i)⟫_ℂ) =
        (m.dim : ℂ) * ∑ i : Fin m.dim, ∑ j : Fin m.dim,
          ⟪Φ (m.basis j) (m.basis i), Ψ (m.basis j) (m.basis i)⟫_ℂ
      simp only [map_mul, map_natCast, map_sum, inner_conj_symm]
    add_left Φ₁ Φ₂ Ψ := by
      change (m.dim : ℂ) * ∑ i : Fin m.dim, ∑ j : Fin m.dim,
          ⟪(Φ₁ + Φ₂) (m.basis j) (m.basis i), Ψ (m.basis j) (m.basis i)⟫_ℂ =
        (m.dim : ℂ) * ∑ i : Fin m.dim, ∑ j : Fin m.dim,
            ⟪Φ₁ (m.basis j) (m.basis i), Ψ (m.basis j) (m.basis i)⟫_ℂ +
          (m.dim : ℂ) * ∑ i : Fin m.dim, ∑ j : Fin m.dim,
            ⟪Φ₂ (m.basis j) (m.basis i), Ψ (m.basis j) (m.basis i)⟫_ℂ
      simp only [add_apply, inner_add_left, Finset.sum_add_distrib, mul_add]
    smul_left Φ Ψ r := by
      change (m.dim : ℂ) * ∑ i : Fin m.dim, ∑ j : Fin m.dim,
          ⟪(r • Φ) (m.basis j) (m.basis i), Ψ (m.basis j) (m.basis i)⟫_ℂ =
        starRingEnd ℂ r * ((m.dim : ℂ) * ∑ i : Fin m.dim, ∑ j : Fin m.dim,
          ⟪Φ (m.basis j) (m.basis i), Ψ (m.basis j) (m.basis i)⟫_ℂ)
      simp only [smul_apply, inner_smul_left, ← Finset.mul_sum]; ring }

/-- Explicit inner-product formula on `AssiamouaBlock m H 2`. -/
theorem inner_eq (Φ Ψ : AssiamouaBlock m H 2) :
    ⟪Φ, Ψ⟫_ℂ = (m.dim : ℂ) * ∑ i : Fin m.dim, ∑ j : Fin m.dim,
      ⟪Φ (m.basis j) (m.basis i), Ψ (m.basis j) (m.basis i)⟫_ℂ := rfl

end HilbertBlock

end AssiamouaBlock

end AssiamouaBlockNorm

/-! ### Assiamoua–Fourier spaces, Fourier block constructors, and embeddings -/

section AssiamouaSpaceSection

variable {G ι : Type*} [Group G] [TopologicalSpace G]

/-- The Assiamoua–Fourier `ℓᵖ` direct-sum space
`lp (fun i ↦ AssiamouaBlock (models i) H p) p` over a family of irreducible unitary models. -/
abbrev AssiamouaSpace (models : ι → IrrepModel ℂ G) (H : Type*)
    [NormedAddCommGroup H] [NormedSpace ℂ H] (p : ℝ≥0∞) [Fact (1 ≤ p)] : Type _ :=
  lp (fun i ↦ AssiamouaBlock (models i) H p) p

section FourierBlocks

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Construct the `AssiamouaBlock m H p` Fourier coefficient of an integrable `f : G → H`. -/
noncomputable def assiamouaFourierBlock (m : IrrepModel ℂ G) (p : ℝ≥0∞)
    {f : G → H} (hf : Integrable f (haarProb G)) : AssiamouaBlock m H p where
  toLinearMap :=
    { toFun ξ :=
        { toFun := assiamouaFourierFun m f ξ
          map_add' := assiamouaFourierFun_add_right m hf ξ
          map_smul' c η := assiamouaFourierFun_smul_right m f c ξ η }
      map_add' ξ₁ ξ₂ := LinearMap.ext fun η ↦ assiamouaFourierFun_add_left m hf ξ₁ ξ₂ η
      map_smul' c ξ := LinearMap.ext fun η ↦ assiamouaFourierFun_smul_left m f c ξ η }

@[simp] theorem assiamouaFourierBlock_apply (m : IrrepModel ℂ G) (p : ℝ≥0∞)
    {f : G → H} (hf : Integrable f (haarProb G)) (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    assiamouaFourierBlock m p hf ξ η = assiamouaFourierFun m f ξ η := by
  rw [assiamouaFourierBlock]; rfl

theorem assiamouaFourierBlock_congr_ae (m : IrrepModel ℂ G) (p : ℝ≥0∞)
    {f₁ f₂ : G → H} (hf₁ : Integrable f₁ (haarProb G)) (hf₂ : Integrable f₂ (haarProb G))
    (h : f₁ =ᵐ[haarProb G] f₂) : assiamouaFourierBlock m p hf₁ = assiamouaFourierBlock m p hf₂ := by
  ext ξ η; simp only [assiamouaFourierBlock_apply]; exact assiamouaFourierFun_congr_ae m h ξ η

theorem assiamouaFourierBlock_add (m : IrrepModel ℂ G) (p : ℝ≥0∞)
    {f₁ f₂ : G → H} (hf₁ : Integrable f₁ (haarProb G)) (hf₂ : Integrable f₂ (haarProb G)) :
    assiamouaFourierBlock m p (hf₁.add hf₂) =
      assiamouaFourierBlock m p hf₁ + assiamouaFourierBlock m p hf₂ := by
  ext ξ η; simp only [assiamouaFourierBlock_apply, AssiamouaBlock.add_apply]
  exact assiamouaFourierFun_add_fun m hf₁ hf₂ ξ η

theorem assiamouaFourierBlock_neg (m : IrrepModel ℂ G) (p : ℝ≥0∞)
    {f : G → H} (hf : Integrable f (haarProb G)) :
    assiamouaFourierBlock m p hf.neg = -assiamouaFourierBlock m p hf := by
  ext ξ η; simp only [assiamouaFourierBlock_apply, AssiamouaBlock.neg_apply]
  exact assiamouaFourierFun_neg_fun m f ξ η

theorem assiamouaFourierBlock_sub (m : IrrepModel ℂ G) (p : ℝ≥0∞)
    {f₁ f₂ : G → H} (hf₁ : Integrable f₁ (haarProb G)) (hf₂ : Integrable f₂ (haarProb G)) :
    assiamouaFourierBlock m p (hf₁.sub hf₂) =
      assiamouaFourierBlock m p hf₁ - assiamouaFourierBlock m p hf₂ := by
  ext ξ η; simp only [assiamouaFourierBlock_apply, AssiamouaBlock.sub_apply]
  exact assiamouaFourierFun_sub_fun m hf₁ hf₂ ξ η

theorem assiamouaFourierBlock_smul (m : IrrepModel ℂ G) (p : ℝ≥0∞)
    (c : ℂ) {f : G → H} (hf : Integrable f (haarProb G)) :
    assiamouaFourierBlock m p (hf.smul c) = c • assiamouaFourierBlock m p hf := by
  ext ξ η; simp only [assiamouaFourierBlock_apply, AssiamouaBlock.smul_apply]
  exact assiamouaFourierFun_smul_fun m c f ξ η

/-- Contraction bound `‖assiamouaFourierBlock m ∞ hf‖ ≤ ∫ x, ‖f x‖ ∂haarProb G`. -/
theorem norm_assiamouaFourierBlock_top_le (m : IrrepModel ℂ G) {f : G → H}
    (hf : Integrable f (haarProb G)) : ‖assiamouaFourierBlock m ∞ hf‖ ≤ ∫ x, ‖f x‖ ∂haarProb G := by
  refine AssiamouaBlock.norm_top_le _ fun ξ η hξ hη ↦ ?_
  rw [assiamouaFourierBlock_apply]
  have hint_nn : 0 ≤ ∫ x, ‖f x‖ ∂haarProb G := integral_nonneg fun _ ↦ norm_nonneg _
  exact (norm_assiamouaFourierFun_le m hf ξ η).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul hξ hη (norm_nonneg _) zero_le_one) hint_nn).trans_eq
      (by rw [one_mul, one_mul]))

/-- Construct the `AssiamouaBlock m H p` Fourier coefficient of `f : Lp H q (haarProb G)`. -/
noncomputable def assiamouaFourierLpBlock (m : IrrepModel ℂ G) (p : ℝ≥0∞)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (f : Lp H q (haarProb G)) : AssiamouaBlock m H p :=
  assiamouaFourierBlock m p ((Lp.memLp f).integrable (Fact.out : 1 ≤ q))

@[simp] theorem assiamouaFourierLpBlock_apply (m : IrrepModel ℂ G) (p : ℝ≥0∞)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (f : Lp H q (haarProb G)) (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    assiamouaFourierLpBlock m p f ξ η = assiamouaFourierFun m f ξ η :=
  assiamouaFourierBlock_apply m p _ ξ η

@[simp] theorem assiamouaFourierLpBlock_zero (m : IrrepModel ℂ G) (p : ℝ≥0∞)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] : assiamouaFourierLpBlock m p (0 : Lp H q (haarProb G)) = 0 := by
  ext ξ η; simp only [assiamouaFourierLpBlock_apply, AssiamouaBlock.zero_apply]
  exact (assiamouaFourierFun_congr_ae m (Lp.coeFn_zero H q (haarProb G)) ξ η).trans
    (assiamouaFourierFun_zero_fun m ξ η)

theorem assiamouaFourierLpBlock_add (m : IrrepModel ℂ G) (p : ℝ≥0∞)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (f₁ f₂ : Lp H q (haarProb G)) :
    assiamouaFourierLpBlock m p (f₁ + f₂) =
      assiamouaFourierLpBlock m p f₁ + assiamouaFourierLpBlock m p f₂ := by
  ext ξ η; simp only [assiamouaFourierLpBlock_apply, AssiamouaBlock.add_apply]
  exact (assiamouaFourierFun_congr_ae m (Lp.coeFn_add f₁ f₂) ξ η).trans
    (assiamouaFourierFun_add_fun m ((Lp.memLp f₁).integrable Fact.out)
      ((Lp.memLp f₂).integrable Fact.out) ξ η)

theorem assiamouaFourierLpBlock_neg (m : IrrepModel ℂ G) (p : ℝ≥0∞)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (f : Lp H q (haarProb G)) :
    assiamouaFourierLpBlock m p (-f) = -assiamouaFourierLpBlock m p f := by
  ext ξ η; simp only [assiamouaFourierLpBlock_apply, AssiamouaBlock.neg_apply]
  exact (assiamouaFourierFun_congr_ae m (Lp.coeFn_neg f) ξ η).trans
    (assiamouaFourierFun_neg_fun m f ξ η)

theorem assiamouaFourierLpBlock_sub (m : IrrepModel ℂ G) (p : ℝ≥0∞)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (f₁ f₂ : Lp H q (haarProb G)) :
    assiamouaFourierLpBlock m p (f₁ - f₂) =
      assiamouaFourierLpBlock m p f₁ - assiamouaFourierLpBlock m p f₂ := by
  ext ξ η; simp only [assiamouaFourierLpBlock_apply, AssiamouaBlock.sub_apply]
  exact (assiamouaFourierFun_congr_ae m (Lp.coeFn_sub f₁ f₂) ξ η).trans
    (assiamouaFourierFun_sub_fun m ((Lp.memLp f₁).integrable Fact.out)
      ((Lp.memLp f₂).integrable Fact.out) ξ η)

theorem assiamouaFourierLpBlock_smul (m : IrrepModel ℂ G) (p : ℝ≥0∞)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (c : ℂ) (f : Lp H q (haarProb G)) :
    assiamouaFourierLpBlock m p (c • f) = c • assiamouaFourierLpBlock m p f := by
  ext ξ η; simp only [assiamouaFourierLpBlock_apply, AssiamouaBlock.smul_apply]
  exact (assiamouaFourierFun_congr_ae m (Lp.coeFn_smul c f) ξ η).trans
    (assiamouaFourierFun_smul_fun m c f ξ η)

/-- Contraction bound `‖assiamouaFourierLpBlock m ∞ f‖ ≤ ‖f‖` for `f : Lp H 1 (haarProb G)`. -/
theorem norm_assiamouaFourierLpBlock_top_le_L1 (m : IrrepModel ℂ G) (f : Lp H 1 (haarProb G)) :
    ‖assiamouaFourierLpBlock m ∞ f‖ ≤ ‖f‖ :=
  (norm_assiamouaFourierBlock_top_le m ((Lp.memLp f).integrable le_rfl)).trans_eq
    (L1.norm_eq_integral_norm f).symm

end FourierBlocks

namespace AssiamouaSpace

variable {models : ι → IrrepModel ℂ G} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Finite-subset band-limiting projection on `AssiamouaSpace models H p`, keeping coordinates
in `S` and zeroing out `Sᶜ`. -/
noncomputable def restrictFinset (S : Finset ι) :
    AssiamouaSpace models H p →L[ℂ] AssiamouaSpace models H p :=
  LinearMap.mkContinuous
    { toFun Φ := ⟨by classical exact fun i ↦ if i ∈ S then Φ i else 0, by
        classical refine (lp.memℓp Φ).mono' fun i ↦ ?_; split_ifs <;> simp⟩
      map_add' Φ Ψ := by
        classical refine lp.ext (funext fun i ↦ ?_)
        simp only [lp.coeFn_add, Pi.add_apply]; split_ifs <;> simp
      map_smul' c Φ := by
        classical refine lp.ext (funext fun i ↦ ?_)
        simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
    1 fun Φ ↦ by
      classical
      rw [one_mul]
      refine lp.norm_mono (zero_lt_one.trans_le Fact.out).ne' fun i ↦ ?_
      change ‖if i ∈ S then Φ i else 0‖ ≤ ‖Φ i‖
      split_ifs <;> simp

theorem restrictFinset_apply_mem {S : Finset ι} (Φ : AssiamouaSpace models H p) {i : ι}
    (hi : i ∈ S) : restrictFinset S Φ i = Φ i := by
  classical change (if i ∈ S then Φ i else 0) = Φ i; split_ifs; rfl

theorem restrictFinset_apply_notMem {S : Finset ι} (Φ : AssiamouaSpace models H p) {i : ι}
    (hi : i ∉ S) : restrictFinset S Φ i = 0 := by
  classical change (if i ∈ S then Φ i else 0) = 0; split_ifs; rfl

theorem restrictFinset_apply [DecidableEq ι] (S : Finset ι) (Φ : AssiamouaSpace models H p)
    (i : ι) : restrictFinset S Φ i = if i ∈ S then Φ i else 0 := by
  by_cases hi : i ∈ S
  · rw [restrictFinset_apply_mem Φ hi]; split_ifs; rfl
  · rw [restrictFinset_apply_notMem Φ hi]; split_ifs; rfl

theorem norm_restrictFinset_le (S : Finset ι) :
    ‖(restrictFinset S : AssiamouaSpace models H p →L[ℂ] AssiamouaSpace models H p)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem norm_restrictFinset_apply_le (S : Finset ι) (Φ : AssiamouaSpace models H p) :
    ‖restrictFinset S Φ‖ ≤ ‖Φ‖ :=
  ((restrictFinset S).le_opNorm Φ).trans
    ((mul_le_mul_of_nonneg_right (norm_restrictFinset_le S) (norm_nonneg _)).trans_eq (one_mul _))

/-- Complement finite-subset truncation `id - restrictFinset S` on `AssiamouaSpace models H p`,
keeping coordinates in `Sᶜ` and zeroing out `S`. -/
noncomputable def restrictComplFinset (S : Finset ι) :
    AssiamouaSpace models H p →L[ℂ] AssiamouaSpace models H p :=
  ContinuousLinearMap.id ℂ (AssiamouaSpace models H p) - restrictFinset S

theorem restrictComplFinset_apply_mem {S : Finset ι} (Φ : AssiamouaSpace models H p) {i : ι}
    (hi : i ∈ S) : restrictComplFinset S Φ i = 0 := by
  rw [restrictComplFinset, sub_apply, ContinuousLinearMap.id_apply, lp.coeFn_sub, Pi.sub_apply,
    restrictFinset_apply_mem Φ hi, sub_self]

theorem restrictComplFinset_apply_notMem {S : Finset ι} (Φ : AssiamouaSpace models H p) {i : ι}
    (hi : i ∉ S) : restrictComplFinset S Φ i = Φ i := by
  rw [restrictComplFinset, sub_apply, ContinuousLinearMap.id_apply, lp.coeFn_sub, Pi.sub_apply,
    restrictFinset_apply_notMem Φ hi, sub_zero]

theorem restrictComplFinset_apply [DecidableEq ι] (S : Finset ι) (Φ : AssiamouaSpace models H p)
    (i : ι) : restrictComplFinset S Φ i = if i ∈ S then 0 else Φ i := by
  by_cases hi : i ∈ S
  · rw [restrictComplFinset_apply_mem Φ hi]; split_ifs; rfl
  · rw [restrictComplFinset_apply_notMem Φ hi]; split_ifs; rfl

@[simp] theorem restrictFinset_add_restrictComplFinset (S : Finset ι)
    (Φ : AssiamouaSpace models H p) : restrictFinset S Φ + restrictComplFinset S Φ = Φ := by
  rw [restrictComplFinset, sub_apply, ContinuousLinearMap.id_apply, add_sub_cancel]

theorem norm_restrictComplFinset_apply_le (S : Finset ι) (Φ : AssiamouaSpace models H p) :
    ‖restrictComplFinset S Φ‖ ≤ ‖Φ‖ := by
  refine lp.norm_mono (zero_lt_one.trans_le Fact.out).ne' fun i ↦ ?_
  by_cases hi : i ∈ S
  · rw [restrictComplFinset_apply_mem Φ hi, norm_zero]; exact norm_nonneg _
  · rw [restrictComplFinset_apply_notMem Φ hi]

theorem norm_restrictComplFinset_le (S : Finset ι) :
    ‖(restrictComplFinset S :
        AssiamouaSpace models H p →L[ℂ] AssiamouaSpace models H p)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Φ ↦
    (norm_restrictComplFinset_apply_le S Φ).trans_eq (one_mul _).symm

/-- `p`-th power `tsum` formula for the `AssiamouaSpace` norm (`1 ≤ p < ∞`). -/
theorem norm_rpow_eq_tsum (hp : p ≠ ∞) (Φ : AssiamouaSpace models H p) :
    ‖Φ‖ ^ p.toReal = ∑' i : ι, ‖Φ i‖ ^ p.toReal :=
  lp.norm_rpow_eq_tsum (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp) Φ

/-- `p`-th power `tsum` formula for the `AssiamouaSpace` norm in terms of block basis entries
(`1 ≤ p < ∞`). -/
theorem norm_rpow_eq_tsum_entries (hp : p ≠ ∞) (Φ : AssiamouaSpace models H p) :
    ‖Φ‖ ^ p.toReal = ∑' i : ι, ((models i).dim : ℝ) * ∑ a : Fin (models i).dim,
      ∑ b : Fin (models i).dim, ‖Φ i ((models i).basis b) ((models i).basis a)‖ ^ p.toReal := by
  rw [norm_rpow_eq_tsum hp]; exact tsum_congr fun i ↦ AssiamouaBlock.norm_rpow_eq hp (Φ i)

/-- Supremum norm formula for `AssiamouaSpace models H ∞`. -/
theorem norm_top_eq_iSup (Φ : AssiamouaSpace models H ∞) : ‖Φ‖ = ⨆ i : ι, ‖Φ i‖ :=
  lp.norm_eq_ciSup Φ

/-- Directed `Finset` truncation convergence `restrictFinset S Φ → Φ` in `AssiamouaSpace models H p`
for `1 ≤ p < ∞`. -/
theorem tendsto_restrictFinset (hp : p ≠ ∞) (Φ : AssiamouaSpace models H p) :
    Tendsto (fun S : Finset ι ↦ restrictFinset S Φ) atTop (𝓝 Φ) := by
  classical
  have hsum := lp.hasSum_single (E := fun i ↦ AssiamouaBlock (models i) H p) hp Φ
  have heq : (fun S : Finset ι ↦ ∑ i ∈ S, lp.single p i (Φ i)) =
      fun S : Finset ι ↦ restrictFinset S Φ := by
    funext S; refine lp.ext (funext fun i ↦ ?_)
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single, Finset.sum_pi_single]
    by_cases hi : i ∈ S
    · rw [restrictFinset_apply_mem Φ hi]; split_ifs; rfl
    · rw [restrictFinset_apply_notMem Φ hi]; split_ifs; rfl
  rw [HasSum, heq] at hsum; exact hsum

/-- Directed `Finset` tail convergence `restrictComplFinset S Φ → 0` in `AssiamouaSpace models H p`
for `1 ≤ p < ∞`. -/
theorem tendsto_restrictComplFinset (hp : p ≠ ∞) (Φ : AssiamouaSpace models H p) :
    Tendsto (fun S : Finset ι ↦ restrictComplFinset S Φ) atTop (𝓝 0) := by
  have hsub : (fun S : Finset ι ↦ restrictComplFinset S Φ) =
      fun S : Finset ι ↦ Φ - restrictFinset S Φ := funext fun S ↦ by simp [restrictComplFinset]
  rw [hsub, ← sub_self Φ]; exact tendsto_const_nhds.sub (tendsto_restrictFinset hp Φ)

end AssiamouaSpace

section ToAssiamouaTwo

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Single-block contractive inclusion `AssiamouaBlock m H p →L[ℂ] AssiamouaBlock m H 2` for
`1 ≤ p ≤ 2`, using `(m.dim : ℝ) ≥ 1`. -/
noncomputable def AssiamouaBlock.toBlockTwo (m : IrrepModel ℂ G) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp2 : p ≤ 2) : AssiamouaBlock m H p →L[ℂ] AssiamouaBlock m H 2 :=
  LinearMap.mkContinuous
    { toFun Φ := ⟨Φ.toLinearMap⟩
      map_add' _ _ := rfl
      map_smul' _ _ := by ext ξ η; rfl }
    1 fun Φ ↦ by
      rw [one_mul]
      have hp_ne_top : p ≠ ∞ := (hp2.trans_lt (by norm_num : (2 : ℝ≥0∞) < ∞)).ne
      have hp0 : 0 < p.toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_ne_top
      have hp_le2 : p.toReal ≤ 2 := by
        simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_mono ENNReal.ofNat_ne_top hp2
      have hdim_le : (m.dim : ℝ) ^ (1 / (2 : ℝ)) ≤ (m.dim : ℝ) ^ (1 / p.toReal) :=
        Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr m.dim_pos)
          (one_div_le_one_div_of_le hp0 hp_le2)
      have hent_le :
          ‖WithLp.toLp 2 (fun ij : Fin m.dim × Fin m.dim ↦ Φ (m.basis ij.2) (m.basis ij.1))‖ ≤
            ‖WithLp.toLp p (fun ij : Fin m.dim × Fin m.dim ↦ Φ (m.basis ij.2) (m.basis ij.1))‖ := by
        rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal), PiLp.norm_eq_sum hp0]
        exact rpow_sum_le_sum_rpow (Finset.univ : Finset (Fin m.dim × Fin m.dim))
          (fun _ _ ↦ norm_nonneg _) hp0 hp_le2
      change ‖(⟨Φ.toLinearMap⟩ : AssiamouaBlock m H 2)‖ ≤ ‖Φ‖
      rw [AssiamouaBlock.norm_eq_of_ne_top ENNReal.ofNat_ne_top,
        AssiamouaBlock.norm_eq_of_ne_top hp_ne_top, ENNReal.toReal_ofNat]
      exact mul_le_mul hdim_le hent_le (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

@[simp] theorem AssiamouaBlock.toBlockTwo_apply (m : IrrepModel ℂ G) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp2 : p ≤ 2) (Φ : AssiamouaBlock m H p) (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    AssiamouaBlock.toBlockTwo m p hp2 Φ ξ η = Φ ξ η := by rw [AssiamouaBlock.toBlockTwo]; rfl

theorem AssiamouaBlock.norm_toBlockTwo_apply_le (m : IrrepModel ℂ G) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp2 : p ≤ 2) (Φ : AssiamouaBlock m H p) : ‖AssiamouaBlock.toBlockTwo m p hp2 Φ‖ ≤ ‖Φ‖ :=
  ((AssiamouaBlock.toBlockTwo m p hp2).le_opNorm Φ).trans
    ((mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _)
      (norm_nonneg _)).trans_eq (one_mul _))

/-- Contractive embedding `AssiamouaSpace models H p →L[ℂ] AssiamouaSpace models H 2` for
`1 ≤ p ≤ 2`, of operator norm at most `1` since `(models i).dim ≥ 1` for every `i`. -/
noncomputable def AssiamouaSpace.toAssiamouaTwo {models : ι → IrrepModel ℂ G} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp2 : p ≤ 2) :
    AssiamouaSpace models H p →L[ℂ] AssiamouaSpace models H 2 :=
  LinearMap.mkContinuous
    { toFun Φ :=
        ⟨fun i ↦ AssiamouaBlock.toBlockTwo (models i) p hp2 (Φ i),
          ((lp.memℓp Φ).norm.of_exponent_ge hp2).mono fun i ↦
            AssiamouaBlock.norm_toBlockTwo_apply_le (models i) p hp2 (Φ i)⟩
      map_add' _ _ := lp.ext (funext fun _ ↦ AssiamouaBlock.ext fun _ _ ↦ rfl)
      map_smul' _ _ := lp.ext (funext fun _ ↦ AssiamouaBlock.ext fun _ _ ↦ rfl) }
    1 fun Φ ↦ by
      rw [one_mul]
      have hp_ne_top : p ≠ ∞ := (hp2.trans_lt (by norm_num : (2 : ℝ≥0∞) < ∞)).ne
      have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_ne_top
      have hp_le2 : p.toReal ≤ 2 := by
        simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_mono ENNReal.ofNat_ne_top hp2
      refine lp.norm_le_of_forall_sum_le (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        (norm_nonneg Φ) fun s ↦ ?_
      change ∑ i ∈ s, ‖AssiamouaBlock.toBlockTwo (models i) p hp2 (Φ i)‖ ^ (2 : ℝ≥0∞).toReal ≤
        ‖Φ‖ ^ (2 : ℝ≥0∞).toReal
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      have h1 : ∑ i ∈ s, ‖AssiamouaBlock.toBlockTwo (models i) p hp2 (Φ i)‖ ^ 2 ≤
          ∑ i ∈ s, ‖Φ i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
          (AssiamouaBlock.norm_toBlockTwo_apply_le (models i) p hp2 (Φ i)) 2
      have h2 : (∑ i ∈ s, ‖Φ i‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
          (∑ i ∈ s, ‖Φ i‖ ^ p.toReal) ^ (1 / p.toReal) :=
        rpow_sum_le_sum_rpow s (fun _ _ ↦ norm_nonneg _) hp0 hp_le2
      have h3 : (∑ i ∈ s, ‖Φ i‖ ^ p.toReal) ^ (1 / p.toReal) ≤ ‖Φ‖ := by
        calc (∑ i ∈ s, ‖Φ i‖ ^ p.toReal) ^ (1 / p.toReal)
            ≤ (‖Φ‖ ^ p.toReal) ^ (1 / p.toReal) := Real.rpow_le_rpow
                (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
                (lp.sum_rpow_le_norm_rpow hp0 Φ s) (one_div_nonneg.mpr hp0.le)
          _ = ‖Φ‖ := by
                rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
      have hsq : ((∑ i ∈ s, ‖Φ i‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ 2 ≤ ‖Φ‖ ^ 2 :=
        pow_le_pow_left₀ (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _)
          (h2.trans h3) 2
      rw [← Real.rpow_two, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
        one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one] at hsq
      simp only [Real.rpow_two] at hsq
      exact h1.trans hsq

@[simp] theorem AssiamouaSpace.toAssiamouaTwo_apply {models : ι → IrrepModel ℂ G} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp2 : p ≤ 2) (Φ : AssiamouaSpace models H p) (i : ι)
    (ξ η : EuclideanSpace ℂ (Fin (models i).dim)) :
    AssiamouaSpace.toAssiamouaTwo hp2 Φ i ξ η = Φ i ξ η := by
  rw [AssiamouaSpace.toAssiamouaTwo]; rfl

theorem AssiamouaSpace.norm_toAssiamouaTwo_le {models : ι → IrrepModel ℂ G} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp2 : p ≤ 2) :
    ‖(AssiamouaSpace.toAssiamouaTwo hp2 :
        AssiamouaSpace models H p →L[ℂ] AssiamouaSpace models H 2)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem AssiamouaSpace.norm_toAssiamouaTwo_apply_le {models : ι → IrrepModel ℂ G} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp2 : p ≤ 2) (Φ : AssiamouaSpace models H p) :
    ‖AssiamouaSpace.toAssiamouaTwo hp2 Φ‖ ≤ ‖Φ‖ :=
  ((AssiamouaSpace.toAssiamouaTwo hp2).le_opNorm Φ).trans
    ((mul_le_mul_of_nonneg_right (AssiamouaSpace.norm_toAssiamouaTwo_le hp2)
      (norm_nonneg _)).trans_eq (one_mul _))

theorem AssiamouaSpace.toAssiamouaTwo_injective {models : ι → IrrepModel ℂ G} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp2 : p ≤ 2) :
    Function.Injective
      (AssiamouaSpace.toAssiamouaTwo (models := models) (H := H) (p := p) hp2) := by
  intro Φ Ψ h; ext i ξ η
  simpa only [AssiamouaSpace.toAssiamouaTwo_apply] using
    congrArg (fun x : AssiamouaSpace models H 2 ↦ x i ξ η) h

end ToAssiamouaTwo

end AssiamouaSpaceSection

end PaperLib.BochnerFourier
