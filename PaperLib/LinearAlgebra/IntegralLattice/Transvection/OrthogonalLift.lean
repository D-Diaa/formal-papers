module

public import PaperLib.LinearAlgebra.IntegralLattice.Transvection.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Operations
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.HyperbolicPlane
public import TauCeti.LinearAlgebra.IntegralLattice.RankOne.Basic

import TauCeti.LinearAlgebra.IntegralLattice.RankOne.Discriminant

/-!
# Hyperbolic-Summand Orthogonal Lifts, Discriminant Compatibility, and Witnesses

For an integral lattice `M`, the hyperbolic summand lift `hyperbolicOrthogonalLift M : O(M) →*
O(M ⊥ U)` sends `g` to `g ⊥ id_U`. Using the unimodularity of `hyperbolicPlane`, the discriminant
group `A_{M ⊥ U}` projects canonically onto `A_M` via `discriminantGroupHyperbolicSumEquiv`,
upgrading to the discriminant bilinear and quadratic isometries
`discriminantBilinearHyperbolicSumIsometry` and `discriminantQuadraticHyperbolicSumIsometry`.

We prove determinant multiplicativity `Isometry.det_orthogonalSum` and determinant preservation
`det_hyperbolicOrthogonalLift`, discriminant equivariance and discriminant-kernel reflection
`hyperbolicOrthogonalLift_mem_discriminantKernel_iff`, conjugation laws for lifted isometries and
`hyperbolicPlaneSwap` acting on `hyperbolicTransvectionZero` and `hyperbolicTransvectionOne`, and
concrete `[Nontrivial]` witnesses on `a1 ⊥ U` and `(rankOne 4) ⊥ U`.

## Main declarations

- `TauCeti.IntegralLattice.Isometry.det_orthogonalSum`: determinant multiplicativity on orthogonal
  sums of lattice self-isometries.
- `TauCeti.IntegralLattice.hyperbolicOrthogonalLift`,
  `TauCeti.IntegralLattice.hyperbolicOrthogonalLift_injective`,
  `TauCeti.IntegralLattice.det_hyperbolicOrthogonalLift`,
  `TauCeti.IntegralLattice.hyperbolicOrthogonalLift_mem_specialOrthogonalGroup_iff`:
  hyperbolic summand lift `O(M) →* O(M ⊥ U)` and determinant preservation.
- `TauCeti.IntegralLattice.discriminantGroupHyperbolicSumEquiv`,
  `TauCeti.IntegralLattice.discriminantBilinearHyperbolicSumIsometry`,
  `TauCeti.IntegralLattice.discriminantQuadraticHyperbolicSumIsometry`,
  `TauCeti.IntegralLattice.discriminantGroupHyperbolicSumEquiv_hyperbolicOrthogonalLift`,
  `TauCeti.IntegralLattice.discriminantBilinearHyperbolicSumIsometry_hyperbolicOrthogonalLift`,
  `TauCeti.IntegralLattice.discriminantQuadraticHyperbolicSumIsometry_hyperbolicOrthogonalLift`,
  `TauCeti.IntegralLattice.hyperbolicOrthogonalLift_mem_discriminantKernel_iff`:
  canonical discriminant projections, equivariance of `hyperbolicOrthogonalLift`, and
  discriminant-kernel reflection.
- `TauCeti.IntegralLattice.hyperbolicOrthogonalLift_conj_hyperbolicTransvectionZero`,
  `TauCeti.IntegralLattice.hyperbolicOrthogonalLift_conj_hyperbolicTransvectionOne`,
  `TauCeti.IntegralLattice.hyperbolicPlaneSwap_conj_hyperbolicTransvectionZero`,
  `TauCeti.IntegralLattice.hyperbolicPlaneSwap_conj_hyperbolicTransvectionOne`:
  conjugation laws for hyperbolic Eichler transvections under lifted isometries and
  `hyperbolicPlaneSwap`.
- `TauCeti.IntegralLattice.a1UnitGenerator`,
  `TauCeti.IntegralLattice.not_isOfFinOrder_a1_hyperbolicTransvectionZero`,
  `TauCeti.IntegralLattice.exists_mem_discriminantKernel_and_not_isOfFinOrder_a1_hyperbolic`,
  `TauCeti.IntegralLattice.neg_rankOne_four_notMem_discriminantKernel`,
  `TauCeti.IntegralLattice.hyperbolicOrthogonalLift_neg_rankOne_four_notMem_discriminantKernel`:
  nontrivial witnesses on `a1 ⊥ U` and `(rankOne 4) ⊥ U`.
-/

@[expose] public section

namespace TauCeti.IntegralLattice

/-! ## Orthogonal Lifts, Determinants, and Discriminant Equivalence -/

section OrthogonalSumDet

/-- The determinant of an orthogonal sum of lattice self-isometries is the product of their
determinants. -/
@[simp] theorem Isometry.det_orthogonalSum {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℚ V₁]
    [AddCommGroup V₂] [Module ℚ V₂] {L₁ : IntegralLattice V₁} {L₂ : IntegralLattice V₂}
    (f : Isometry L₁ L₁) (g : Isometry L₂ L₂) :
    Isometry.det (L₁.orthogonalSum L₂) (f.orthogonalSum g) =
      Isometry.det L₁ f * Isometry.det L₂ g := by
  apply Units.ext
  rw [Isometry.coe_det, Units.val_mul, Isometry.coe_det, Isometry.coe_det]
  have hconj : ((f.orthogonalSum g).carrierEquiv :
      L₁.orthogonalSum L₂ →ₗ[ℤ] L₁.orthogonalSum L₂) =
    (orthogonalSumCarrierEquiv L₁ L₂).symm.toLinearMap.comp
      ((LinearMap.prodMap (f.carrierEquiv : L₁ →ₗ[ℤ] L₁)
        (g.carrierEquiv : L₂ →ₗ[ℤ] L₂)).comp
        (orthogonalSumCarrierEquiv L₁ L₂).toLinearMap) :=
    LinearMap.ext fun p ↦ (orthogonalSumCarrierEquiv L₁ L₂).injective <| by
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
        LinearMap.prodMap_apply, orthogonalSumFst_apply, orthogonalSumSnd_apply] using
        Isometry.orthogonalSumCarrierEquiv_carrierEquiv f g p
  rw [hconj, ← LinearMap.comp_assoc]
  simpa only [LinearEquiv.symm_symm, LinearMap.comp_assoc, LinearMap.det_prodMap] using
    LinearMap.det_conj
      (LinearMap.prodMap (f.carrierEquiv : L₁ →ₗ[ℤ] L₁) (g.carrierEquiv : L₂ →ₗ[ℤ] L₂))
      (orthogonalSumCarrierEquiv L₁ L₂).symm

end OrthogonalSumDet

section HyperbolicOrthogonalLift

variable {W : Type*} [AddCommGroup W] [Module ℚ W] (M : IntegralLattice W)

/-- The hyperbolic summand lift `ι_U : O(M) →* O(M ⊥ U)` sending `g` to `g ⊥ id_U`. -/
noncomputable def hyperbolicOrthogonalLift :
    Isometry M M →* Isometry (M.orthogonalSum hyperbolicPlane) (M.orthogonalSum hyperbolicPlane) :=
  (Isometry.orthogonalSumHom M hyperbolicPlane).comp (MonoidHom.inl _ _)

/-- Explicit orthogonal-sum formula for `hyperbolicOrthogonalLift`. -/
theorem hyperbolicOrthogonalLift_def (g : Isometry M M) :
    hyperbolicOrthogonalLift M g = g.orthogonalSum (Isometry.refl hyperbolicPlane) := by
  rw [hyperbolicOrthogonalLift, MonoidHom.comp_apply, MonoidHom.inl_apply,
    Isometry.orthogonalSumHom_apply, Isometry.one_def]

@[simp] theorem hyperbolicOrthogonalLift_apply (g : Isometry M M) (p : W × (Fin 2 → ℚ)) :
    hyperbolicOrthogonalLift M g p = (g p.1, p.2) := by
  rw [hyperbolicOrthogonalLift_def, Isometry.orthogonalSum_apply, Isometry.refl_apply]

/-- The hyperbolic summand lift `O(M) →* O(M ⊥ U)` is injective. -/
theorem hyperbolicOrthogonalLift_injective :
    Function.Injective (hyperbolicOrthogonalLift M) :=
  (Isometry.orthogonalSumHom_injective M hyperbolicPlane).comp (Prod.mk_left_injective 1)

/-- Lifting an isometry of `M` by the identity on `hyperbolicPlane` preserves the determinant. -/
@[simp] theorem det_hyperbolicOrthogonalLift (g : Isometry M M) :
    Isometry.det (M.orthogonalSum hyperbolicPlane) (hyperbolicOrthogonalLift M g) =
      Isometry.det M g := by
  rw [hyperbolicOrthogonalLift_def, Isometry.det_orthogonalSum, ← Isometry.one_def, map_one,
    mul_one]

/-- A lifted self-isometry `ι_U(g)` belongs to `SO(M ⊥ U)` if and only if `g ∈ SO(M)`. -/
theorem hyperbolicOrthogonalLift_mem_specialOrthogonalGroup_iff {g : Isometry M M} :
    hyperbolicOrthogonalLift M g ∈ (M.orthogonalSum hyperbolicPlane).specialOrthogonalGroup ↔
      g ∈ M.specialOrthogonalGroup := by
  rw [mem_specialOrthogonalGroup_iff, mem_specialOrthogonalGroup_iff, det_hyperbolicOrthogonalLift]

/-- Canonical `ℤ`-linear equivalence `A_{M ⊥ U} ≃ₗ[ℤ] A_M` projecting off `A_U = 0`. -/
noncomputable def discriminantGroupHyperbolicSumEquiv :
    (M.orthogonalSum hyperbolicPlane).DiscriminantGroup ≃ₗ[ℤ] M.DiscriminantGroup :=
  let _ : Unique hyperbolicPlane.DiscriminantGroup := uniqueOfSubsingleton 0
  (M.discriminantGroupOrthogonalSumEquiv hyperbolicPlane).trans LinearEquiv.prodUnique

/-- First-factor projection formula for `discriminantGroupHyperbolicSumEquiv`. -/
@[simp] theorem discriminantGroupHyperbolicSumEquiv_apply
    (c : (M.orthogonalSum hyperbolicPlane).DiscriminantGroup) :
    discriminantGroupHyperbolicSumEquiv M c =
      (M.discriminantGroupOrthogonalSumEquiv hyperbolicPlane c).1 := rfl

@[simp] theorem discriminantGroupHyperbolicSumEquiv_symm_apply (a : M.DiscriminantGroup) :
    (discriminantGroupHyperbolicSumEquiv M).symm a =
      (M.discriminantGroupOrthogonalSumEquiv hyperbolicPlane).symm (a, 0) := rfl

/-- Representative formula for `discriminantGroupHyperbolicSumEquiv`. -/
theorem discriminantGroupHyperbolicSumEquiv_mk
    (x : (M.orthogonalSum hyperbolicPlane).dualCarrier) :
    discriminantGroupHyperbolicSumEquiv M (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (M.orthogonalSumDualCarrierEquiv hyperbolicPlane x).1 := by
  rw [discriminantGroupHyperbolicSumEquiv_apply, discriminantGroupOrthogonalSumEquiv_mk]

end HyperbolicOrthogonalLift

end TauCeti.IntegralLattice

end

public section

namespace TauCeti.IntegralLattice

/-! ## Discriminant Isometries and Conjugation Laws -/

section HyperbolicDiscriminantIsometry

variable {W : Type*} [AddCommGroup W] [Module ℚ W] (M : IntegralLattice W)

private def prodFstBilinearIsometry (A : FiniteBilinearModule) (B : FiniteBilinearModule)
    (hB : Subsingleton B) :
    FiniteBilinearModule.Isometry (A.prod B) A where
  toAddEquiv :=
    let _ : Unique B := @uniqueOfSubsingleton B hB 0
    AddEquiv.prodUnique
  map_pairing' x y := by
    rw [A.prod_pairing B, hB.elim x.2 0, B.pairing_zero_left, add_zero]
    rfl

private def prodFstQuadraticIsometry (A : FiniteQuadraticModule) (B : FiniteQuadraticModule)
    (hB : Subsingleton B) :
    FiniteQuadraticModule.Isometry (A.prod B) A where
  toLinearEquiv :=
    let _ : Unique B := @uniqueOfSubsingleton B hB 0
    LinearEquiv.prodUnique
  map_app' x := by
    rw [A.prod_quadratic B, hB.elim x.2 0, map_zero, add_zero]
    rfl

/-- Canonical projection isometry of discriminant bilinear modules
`(M ⊥ U).discriminantBilinearModule ≅ M.discriminantBilinearModule` for nondegenerate `M`. -/
noncomputable def discriminantBilinearHyperbolicSumIsometry [M.IsNondegenerate] :
    FiniteBilinearModule.Isometry
      (M.orthogonalSum hyperbolicPlane).discriminantBilinearModule
      M.discriminantBilinearModule :=
  (M.discriminantBilinearIsometryOrthogonalSum hyperbolicPlane).trans
    (prodFstBilinearIsometry _ _ instSubsingletonHyperbolicPlaneDiscriminantGroup)

/-- Underlying additive equivalence of `discriminantBilinearHyperbolicSumIsometry`. -/
@[simp] theorem discriminantBilinearHyperbolicSumIsometry_toAddEquiv [M.IsNondegenerate] :
    (discriminantBilinearHyperbolicSumIsometry M).toAddEquiv =
      (discriminantGroupHyperbolicSumEquiv M).toAddEquiv := by
  rw [discriminantBilinearHyperbolicSumIsometry, FiniteBilinearModule.Isometry.trans_toAddEquiv,
    discriminantBilinearIsometryOrthogonalSum_toAddEquiv]
  rfl

@[simp] theorem discriminantBilinearHyperbolicSumIsometry_apply [M.IsNondegenerate]
    (c : (M.orthogonalSum hyperbolicPlane).DiscriminantGroup) :
    discriminantBilinearHyperbolicSumIsometry M c =
      discriminantGroupHyperbolicSumEquiv M c :=
  congrArg (fun e ↦ e c) (discriminantBilinearHyperbolicSumIsometry_toAddEquiv M)

/-- Representative formula for `discriminantBilinearHyperbolicSumIsometry`. -/
theorem discriminantBilinearHyperbolicSumIsometry_mk [M.IsNondegenerate]
    (x : (M.orthogonalSum hyperbolicPlane).dualCarrier) :
    discriminantBilinearHyperbolicSumIsometry M (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (M.orthogonalSumDualCarrierEquiv hyperbolicPlane x).1 := by
  rw [discriminantBilinearHyperbolicSumIsometry_apply, discriminantGroupHyperbolicSumEquiv_mk]

/-- Canonical projection isometry of discriminant quadratic modules
`(M ⊥ U).discriminantQuadraticModule _ ≅ M.discriminantQuadraticModule hM` for even nondegenerate
`M`. -/
noncomputable def discriminantQuadraticHyperbolicSumIsometry [M.IsNondegenerate] (hM : M.IsEven) :
    FiniteQuadraticModule.Isometry
      ((M.orthogonalSum hyperbolicPlane).discriminantQuadraticModule
        ((M.isEven_orthogonalSum_iff hyperbolicPlane).mpr ⟨hM, isEven_hyperbolicPlane⟩))
      (M.discriminantQuadraticModule hM) :=
  (M.discriminantQuadraticIsometryOrthogonalSum hyperbolicPlane hM isEven_hyperbolicPlane).trans
    (prodFstQuadraticIsometry _ _ instSubsingletonHyperbolicPlaneDiscriminantGroup)

/-- Underlying linear equivalence of `discriminantQuadraticHyperbolicSumIsometry`. -/
theorem discriminantQuadraticHyperbolicSumIsometry_def [M.IsNondegenerate] (hM : M.IsEven) :
    (discriminantQuadraticHyperbolicSumIsometry M hM).toLinearEquiv =
      discriminantGroupHyperbolicSumEquiv M :=
  LinearEquiv.ext fun c ↦ by
    have h := congrArg Prod.fst (M.discriminantQuadraticIsometryOrthogonalSum_apply
      hyperbolicPlane hM isEven_hyperbolicPlane c)
    exact h

@[simp] theorem discriminantQuadraticHyperbolicSumIsometry_toAddEquiv [M.IsNondegenerate]
    (hM : M.IsEven) :
    (discriminantQuadraticHyperbolicSumIsometry M hM).toAddEquiv =
      (discriminantGroupHyperbolicSumEquiv M).toAddEquiv :=
  congrArg LinearEquiv.toAddEquiv (discriminantQuadraticHyperbolicSumIsometry_def M hM)

@[simp] theorem discriminantQuadraticHyperbolicSumIsometry_apply [M.IsNondegenerate]
    (hM : M.IsEven) (c : (M.orthogonalSum hyperbolicPlane).DiscriminantGroup) :
    discriminantQuadraticHyperbolicSumIsometry M hM c =
      discriminantGroupHyperbolicSumEquiv M c :=
  congrArg (fun e ↦ e c) (discriminantQuadraticHyperbolicSumIsometry_def M hM)

/-- Representative formula for `discriminantQuadraticHyperbolicSumIsometry`. -/
theorem discriminantQuadraticHyperbolicSumIsometry_mk [M.IsNondegenerate] (hM : M.IsEven)
    (x : (M.orthogonalSum hyperbolicPlane).dualCarrier) :
    discriminantQuadraticHyperbolicSumIsometry M hM (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (M.orthogonalSumDualCarrierEquiv hyperbolicPlane x).1 := by
  rw [discriminantQuadraticHyperbolicSumIsometry_apply, discriminantGroupHyperbolicSumEquiv_mk]

@[simp] theorem discriminantQuadraticHyperbolicSumIsometry_toFiniteBilinearModule
    [M.IsNondegenerate] (hM : M.IsEven) :
    (discriminantQuadraticHyperbolicSumIsometry M hM).toFiniteBilinearModule =
      discriminantBilinearHyperbolicSumIsometry M := by
  apply FiniteBilinearModule.Isometry.toAddEquiv_injective
  rw [FiniteQuadraticModule.Isometry.toFiniteBilinearModule_toAddEquiv,
    discriminantQuadraticHyperbolicSumIsometry_toAddEquiv,
    discriminantBilinearHyperbolicSumIsometry_toAddEquiv]

/-- The discriminant-group projection `A_{M ⊥ U} ≃ₗ[ℤ] A_M` intertwines the discriminant action of
`hyperbolicOrthogonalLift M g` with that of `g`. -/
theorem discriminantGroupHyperbolicSumEquiv_hyperbolicOrthogonalLift (g : Isometry M M)
    (c : (M.orthogonalSum hyperbolicPlane).DiscriminantGroup) :
    discriminantGroupHyperbolicSumEquiv M
        ((hyperbolicOrthogonalLift M g).discriminantGroupEquiv c) =
      g.discriminantGroupEquiv (discriminantGroupHyperbolicSumEquiv M c) := by
  induction c using Submodule.Quotient.induction_on with | _ z =>
    rw [Isometry.discriminantGroupEquiv_mk, discriminantGroupHyperbolicSumEquiv_mk,
      discriminantGroupHyperbolicSumEquiv_mk, Isometry.discriminantGroupEquiv_mk,
      hyperbolicOrthogonalLift_def, orthogonalSumDualCarrierEquiv_orthogonalSum]

/-- Equivariance of `hyperbolicOrthogonalLift M g` under
`discriminantBilinearHyperbolicSumIsometry`. -/
theorem discriminantBilinearHyperbolicSumIsometry_hyperbolicOrthogonalLift [M.IsNondegenerate]
    (g : Isometry M M) :
    ((hyperbolicOrthogonalLift M g).discriminantBilinearIsometry).trans
        (discriminantBilinearHyperbolicSumIsometry M) =
      (discriminantBilinearHyperbolicSumIsometry M).trans g.discriminantBilinearIsometry := by
  apply FiniteBilinearModule.Isometry.toAddEquiv_injective
  rw [FiniteBilinearModule.Isometry.trans_toAddEquiv,
    FiniteBilinearModule.Isometry.trans_toAddEquiv,
    Isometry.discriminantBilinearIsometry_toAddEquiv,
    discriminantBilinearHyperbolicSumIsometry_toAddEquiv,
    Isometry.discriminantBilinearIsometry_toAddEquiv]
  exact AddEquiv.ext (discriminantGroupHyperbolicSumEquiv_hyperbolicOrthogonalLift M g)

/-- Equivariance of `hyperbolicOrthogonalLift M g` under
`discriminantQuadraticHyperbolicSumIsometry`. -/
theorem discriminantQuadraticHyperbolicSumIsometry_hyperbolicOrthogonalLift [M.IsNondegenerate]
    (hM : M.IsEven) (g : Isometry M M) (c : (M.orthogonalSum hyperbolicPlane).DiscriminantGroup) :
    discriminantQuadraticHyperbolicSumIsometry M hM
        ((hyperbolicOrthogonalLift M g).discriminantQuadraticIsometry
          ((M.isEven_orthogonalSum_iff hyperbolicPlane).mpr ⟨hM, isEven_hyperbolicPlane⟩) c) =
      g.discriminantQuadraticIsometry hM
        (discriminantQuadraticHyperbolicSumIsometry M hM c) := by
  rw [discriminantQuadraticHyperbolicSumIsometry_apply,
    Isometry.discriminantQuadraticIsometry_apply, Isometry.discriminantQuadraticIsometry_apply,
    discriminantQuadraticHyperbolicSumIsometry_apply]
  exact discriminantGroupHyperbolicSumEquiv_hyperbolicOrthogonalLift M g c

/-- A lifted self-isometry `ι_U(g)` belongs to `Õ(M ⊥ U)` if and only if `g ∈ Õ(M)`. -/
@[simp] theorem hyperbolicOrthogonalLift_mem_discriminantKernel_iff {g : Isometry M M} :
    hyperbolicOrthogonalLift M g ∈
      Isometry.discriminantKernel (M.orthogonalSum hyperbolicPlane) ↔
        g ∈ Isometry.discriminantKernel M := by
  rw [← Isometry.ker_discriminantGroupHom, ← Isometry.ker_discriminantGroupHom,
    MonoidHom.mem_ker, MonoidHom.mem_ker, Isometry.discriminantGroupHom_apply,
    Isometry.discriminantGroupHom_apply]
  refine ⟨fun h ↦ LinearEquiv.ext fun a ↦ ?_, fun h ↦ LinearEquiv.ext fun c ↦ ?_⟩
  · have hc := discriminantGroupHyperbolicSumEquiv_hyperbolicOrthogonalLift M g
      ((discriminantGroupHyperbolicSumEquiv M).symm a)
    have h1 := LinearEquiv.congr_fun h ((discriminantGroupHyperbolicSumEquiv M).symm a)
    rw [FunLike.coe_one_eq_id, id_eq] at h1
    rw [h1, LinearEquiv.apply_symm_apply] at hc
    simpa only [FunLike.coe_one_eq_id, id_eq] using hc.symm
  · apply (discriminantGroupHyperbolicSumEquiv M).injective
    rw [discriminantGroupHyperbolicSumEquiv_hyperbolicOrthogonalLift]
    simpa only [FunLike.coe_one_eq_id, id_eq] using
      LinearEquiv.congr_fun h (discriminantGroupHyperbolicSumEquiv M c)

private theorem hyperbolicOrthogonalLift_inv_form (g : Isometry M M) (x : W) (v : M) :
    M.form (g⁻¹ x) v = M.form x (g v) := by
  rw [← g.map_app (g⁻¹ x) v, Isometry.inv_apply, g.apply_symm_apply]

/-- Conjugating `ψ₀(v)` by the lifted isometry `ι_U(g)` yields `ψ₀(g(v))`. -/
@[simp] theorem hyperbolicOrthogonalLift_conj_hyperbolicTransvectionZero (g : Isometry M M)
    (v : M.evenSubmodule) :
    hyperbolicOrthogonalLift M g * hyperbolicTransvectionZero M v *
        (hyperbolicOrthogonalLift M g)⁻¹ =
      hyperbolicTransvectionZero M (g.evenSubmoduleEquiv v) :=
  Isometry.ext fun p ↦ by
    rw [← map_inv (hyperbolicOrthogonalLift M) g, Isometry.mul_apply, Isometry.mul_apply,
      hyperbolicOrthogonalLift_apply, hyperbolicTransvectionZero_apply,
      hyperbolicOrthogonalLift_apply, hyperbolicTransvectionZero_apply]
    exact Prod.ext
      (by simp only [map_add, map_smul, Isometry.inv_apply, Isometry.apply_symm_apply,
        Isometry.coe_evenSubmoduleEquiv_apply, Isometry.coe_carrierEquiv_apply])
      (by simp only [hyperbolicOrthogonalLift_inv_form M g p.1 (v : M),
        Isometry.coe_evenSubmoduleEquiv_apply, Isometry.coe_carrierEquiv_apply,
        Isometry.integralNorm_carrierEquiv])

/-- Conjugating `ψ₁(v)` by the lifted isometry `ι_U(g)` yields `ψ₁(g(v))`. -/
@[simp] theorem hyperbolicOrthogonalLift_conj_hyperbolicTransvectionOne (g : Isometry M M)
    (v : M.evenSubmodule) :
    hyperbolicOrthogonalLift M g * hyperbolicTransvectionOne M v *
        (hyperbolicOrthogonalLift M g)⁻¹ =
      hyperbolicTransvectionOne M (g.evenSubmoduleEquiv v) :=
  Isometry.ext fun p ↦ by
    rw [← map_inv (hyperbolicOrthogonalLift M) g, Isometry.mul_apply, Isometry.mul_apply,
      hyperbolicOrthogonalLift_apply, hyperbolicTransvectionOne_apply,
      hyperbolicOrthogonalLift_apply, hyperbolicTransvectionOne_apply]
    exact Prod.ext
      (by simp only [map_add, map_smul, Isometry.inv_apply, Isometry.apply_symm_apply,
        Isometry.coe_evenSubmoduleEquiv_apply, Isometry.coe_carrierEquiv_apply])
      (by simp only [hyperbolicOrthogonalLift_inv_form M g p.1 (v : M),
        Isometry.coe_evenSubmoduleEquiv_apply, Isometry.coe_carrierEquiv_apply,
        Isometry.integralNorm_carrierEquiv])

private theorem orthogonalSum_refl_hyperbolicPlaneSwap_inv :
    ((Isometry.refl M).orthogonalSum hyperbolicPlaneSwap)⁻¹ =
      (Isometry.refl M).orthogonalSum hyperbolicPlaneSwap :=
  inv_eq_of_mul_eq_one_right <| Isometry.ext fun p ↦ by
    rw [Isometry.mul_apply, Isometry.orthogonalSum_apply, Isometry.orthogonalSum_apply,
      Isometry.refl_apply, Isometry.refl_apply, Isometry.one_apply, hyperbolicPlaneSwap_apply,
      hyperbolicPlaneSwap_apply]
    exact Prod.ext rfl (funext fun i ↦ by fin_cases i <;> simp)

/-- Swapping the two isotropic axes of `hyperbolicPlane` conjugates `ψ₀(v)` to `ψ₁(v)`. -/
@[simp] theorem hyperbolicPlaneSwap_conj_hyperbolicTransvectionZero (v : M.evenSubmodule) :
    ((Isometry.refl M).orthogonalSum hyperbolicPlaneSwap) * hyperbolicTransvectionZero M v *
        ((Isometry.refl M).orthogonalSum hyperbolicPlaneSwap)⁻¹ =
      hyperbolicTransvectionOne M v :=
  Isometry.ext fun p ↦ by
    rw [orthogonalSum_refl_hyperbolicPlaneSwap_inv M, Isometry.mul_apply, Isometry.mul_apply,
      Isometry.orthogonalSum_apply, Isometry.refl_apply, hyperbolicPlaneSwap_apply,
      hyperbolicTransvectionZero_apply, Isometry.orthogonalSum_apply, Isometry.refl_apply,
      hyperbolicPlaneSwap_apply, hyperbolicTransvectionOne_apply]
    exact Prod.ext (by simp) (funext fun i ↦ by fin_cases i <;> simp)

/-- Swapping the two isotropic axes of `hyperbolicPlane` conjugates `ψ₁(v)` to `ψ₀(v)`. -/
@[simp] theorem hyperbolicPlaneSwap_conj_hyperbolicTransvectionOne (v : M.evenSubmodule) :
    ((Isometry.refl M).orthogonalSum hyperbolicPlaneSwap) * hyperbolicTransvectionOne M v *
        ((Isometry.refl M).orthogonalSum hyperbolicPlaneSwap)⁻¹ =
      hyperbolicTransvectionZero M v := by
  rw [mul_inv_eq_iff_eq_mul, ← eq_inv_mul_iff_mul_eq, ← mul_assoc,
    ← hyperbolicPlaneSwap_conj_hyperbolicTransvectionZero M v,
    orthogonalSum_refl_hyperbolicPlaneSwap_inv M]

end HyperbolicDiscriminantIsometry

/-! ## Concrete Nontrivial Witnesses -/

section ConcreteWitnesses

/-- The canonical root generator `1 ∈ a1`. -/
@[expose] noncomputable def a1UnitGenerator : a1 :=
  ⟨1, (mem_a1_carrier_iff 1).mpr ⟨1, by norm_num⟩⟩

/-- Subtype definition of `a1UnitGenerator`. -/
theorem a1UnitGenerator_def : a1UnitGenerator = ⟨1, (mem_a1_carrier_iff 1).mpr ⟨1, by norm_num⟩⟩ :=
  rfl

@[simp] theorem coe_a1UnitGenerator : (a1UnitGenerator : ℚ) = 1 := rfl

/-- On `a1 ⊥ U`, the hyperbolic Eichler transvection `ψ₀(1)` has infinite order. -/
theorem not_isOfFinOrder_a1_hyperbolicTransvectionZero :
    ¬ IsOfFinOrder (isEven_a1.hyperbolicTransvectionZero a1UnitGenerator) := by
  rw [IsEven.hyperbolicTransvectionZero_def, hyperbolicTransvectionZero_def]
  refine not_isOfFinOrder_eichlerTransvection (integralNorm_hyperbolicAxisZero a1)
    (form_hyperbolicAxisZero_ne_zero a1) ?_
  rw [Submodule.mem_span_singleton]
  rintro ⟨c, hc⟩
  have h1 := congrArg Prod.fst hc
  simp only [coe_hyperbolicAxisZero, Prod.smul_fst, smul_zero, coe_hyperbolicParameterZero,
    orthogonalSumInl_apply, coe_a1UnitGenerator] at h1
  norm_num at h1

/-- Concrete `[Nontrivial]` witness on `a1 ⊥ U`: `ψ₀(1)` belongs to `Õ(a1 ⊥ U) ⊓ SO(a1 ⊥ U)` and
has infinite order. -/
theorem exists_mem_discriminantKernel_and_not_isOfFinOrder_a1_hyperbolic :
    Nontrivial (ℚ × (Fin 2 → ℚ)) ∧
      ∃ g : Isometry (a1.orthogonalSum hyperbolicPlane) (a1.orthogonalSum hyperbolicPlane),
        g ∈ Isometry.discriminantKernel (a1.orthogonalSum hyperbolicPlane) ⊓
          (a1.orthogonalSum hyperbolicPlane).specialOrthogonalGroup ∧
        ¬ IsOfFinOrder g :=
  ⟨inferInstance, isEven_a1.hyperbolicTransvectionZero a1UnitGenerator,
    hyperbolicTransvectionZero_mem_discriminantKernel_inf_specialOrthogonalGroup a1 _,
    not_isOfFinOrder_a1_hyperbolicTransvectionZero⟩

/-- Negation on `rankOne 4` does not lie in `Õ(rankOne 4)`, since `A_{rankOne 4} ≃ ℤ/4ℤ` is not
`2`-elementary. -/
theorem neg_rankOne_four_notMem_discriminantKernel :
    Isometry.neg (rankOne 4) ∉ Isometry.discriminantKernel (rankOne 4) := by
  rw [Isometry.neg_mem_discriminantKernel_iff]
  intro h
  have heq := congrArg (rankOneDiscriminantEquiv 4) (h (rankOneClass 4))
  rw [rankOneDiscriminantEquiv_zsmul_rankOneClass, map_zero] at heq
  exact absurd heq (by decide)

/-- Concrete `[Nontrivial]` non-membership witness on `(rankOne 4) ⊥ U`: the lifted negation of
`rankOne 4` is a lattice self-isometry outside `Õ((rankOne 4) ⊥ U)`. -/
theorem hyperbolicOrthogonalLift_neg_rankOne_four_notMem_discriminantKernel :
    Nontrivial (ℚ × (Fin 2 → ℚ)) ∧
      hyperbolicOrthogonalLift (rankOne 4) (Isometry.neg (rankOne 4)) ∉
        Isometry.discriminantKernel ((rankOne 4).orthogonalSum hyperbolicPlane) :=
  ⟨inferInstance, mt (hyperbolicOrthogonalLift_mem_discriminantKernel_iff (rankOne 4)).mp
    neg_rankOne_four_notMem_discriminantKernel⟩

end ConcreteWitnesses

end TauCeti.IntegralLattice
