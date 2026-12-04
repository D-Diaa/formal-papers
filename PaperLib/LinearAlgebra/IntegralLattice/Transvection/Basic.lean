module

public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.OrthogonalGroup
public import TauCeti.LinearAlgebra.IntegralLattice.Examples
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Transvection
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum

/-!
# Discriminant Action of Eichler Transvections and Hyperbolic-Summand Families

For an integral symmetric lattice `L` in a rational vector space `V`, an isotropic vector `u : L`,
and `w : L.evenOrthogonal u`, the integral Eichler transvection `eichlerTransvection hu w` shifts
every dual vector `x : L.dualCarrier` by an explicit integer combination of `u` and `w` inside
`(ℤ ∙ u) ⊔ (ℤ ∙ w) ≤ L`. Thus `eichlerTransvection hu w` belongs to
`Isometry.discriminantKernel L ⊓ L.specialOrthogonalGroup` and acts trivially on
`L.DiscriminantGroup` and `L.discriminantQuadraticModule hL`. Moreover, `eichlerTransvection` is
natural under lattice isometries `e : Isometry L M` and conjugation in `Isometry L L`.

On `M.orthogonalSum hyperbolicPlane`, we record the nondegeneracy, unimodularity, and trivial
discriminant group of `hyperbolicPlane`, and define the primitive isotropic axes
`hyperbolicAxisZero` and `hyperbolicAxisOne` together with the injective Eichler transvection
families `hyperbolicTransvectionZero` and `hyperbolicTransvectionOne` on `M.evenSubmodule` (and
on `M` when `M.IsEven`), bundled as injective additive homomorphisms into
`Additive (Õ(M ⊥ U) ⊓ SO(M ⊥ U))`.

## Main declarations

- `TauCeti.IntegralLattice.eichlerTransvection_dualCarrier_sub`,
  `TauCeti.IntegralLattice.eichlerTransvection_dualCarrierEquiv_sub`,
  `TauCeti.IntegralLattice.eichlerTransvection_dualCarrier_sub_mem_sup_span`,
  `TauCeti.IntegralLattice.eichlerTransvection_mem_discriminantKernel`,
  `TauCeti.IntegralLattice.eichlerTransvection_mem_discriminantKernel_inf_specialOrthogonalGroup`,
  `TauCeti.IntegralLattice.discriminantGroupEquiv_eichlerTransvection`,
  `TauCeti.IntegralLattice.discriminantGroupHom_eichlerTransvection`,
  `TauCeti.IntegralLattice.discriminantOrthogonalHom_eichlerTransvection`:
  integral dual-difference formula and discriminant-kernel membership of Eichler transvections.
- `TauCeti.IntegralLattice.Isometry.evenSubmoduleEquiv`,
  `TauCeti.IntegralLattice.Isometry.evenOrthogonalEquiv`,
  `TauCeti.IntegralLattice.Isometry.map_eichlerTransvection`,
  `TauCeti.IntegralLattice.Isometry.conjMulEquiv_eichlerTransvection`,
  `TauCeti.IntegralLattice.conj_eichlerTransvection`:
  naturality and conjugation transport of Eichler transvections along lattice isometries.
- `TauCeti.IntegralLattice.instIsNondegenerateHyperbolicPlane`,
  `TauCeti.IntegralLattice.isUnimodular_hyperbolicPlane`,
  `TauCeti.IntegralLattice.instSubsingletonHyperbolicPlaneDiscriminantGroup`:
  nondegeneracy, unimodularity, and trivial discriminant group of `hyperbolicPlane`.
- `TauCeti.IntegralLattice.hyperbolicAxisZero`, `TauCeti.IntegralLattice.hyperbolicAxisOne`,
  `TauCeti.IntegralLattice.isPrimitive_hyperbolicAxisZero`,
  `TauCeti.IntegralLattice.isPrimitive_hyperbolicAxisOne`,
  `TauCeti.IntegralLattice.hyperbolicParameterZero`,
  `TauCeti.IntegralLattice.hyperbolicParameterOne`,
  `TauCeti.IntegralLattice.hyperbolicTransvectionZero`,
  `TauCeti.IntegralLattice.hyperbolicTransvectionOne`,
  `TauCeti.IntegralLattice.IsEven.hyperbolicTransvectionZero`,
  `TauCeti.IntegralLattice.IsEven.hyperbolicTransvectionOne`,
  `TauCeti.IntegralLattice.hyperbolicTransvectionZeroHom`,
  `TauCeti.IntegralLattice.hyperbolicTransvectionOneHom`,
  `TauCeti.IntegralLattice.IsEven.hyperbolicTransvectionZeroHom`,
  `TauCeti.IntegralLattice.IsEven.hyperbolicTransvectionOneHom`:
  hyperbolic isotropic axes, Eichler transvections, and bundled injective homomorphisms.
-/

@[expose] public section

namespace TauCeti.IntegralLattice

/-! ## Discriminant-Kernel Membership and Naturality of Eichler Transvections -/

section EichlerDiscriminantKernel

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {L : IntegralLattice V} {M : IntegralLattice W}

private theorem form_self_div_two_of_even {x : L} (hx : Even (L.integralNorm x)) :
    L.form x x / 2 = ((L.integralNorm x / 2 : ℤ) : ℚ) := by
  rw [← L.norm_apply, ← L.integralNorm_cast,
    Int.cast_div (even_iff_two_dvd.mp hx) (by norm_num), Int.cast_ofNat]

/-- For an isotropic vector `u : L`, an even vector `w : L.evenOrthogonal u` orthogonal to `u`, and
any dual vector `x : L.dualCarrier`, the ambient difference `eichlerTransvection hu w x - x` is the
integral combination `⟨x, u⟩ • w - (⟨x, w⟩ + (B_ℤ(w, w) / 2) * ⟨x, u⟩) • u` in `L`. -/
theorem eichlerTransvection_dualCarrier_sub {u : L} (hu : L.integralNorm u = 0)
    (w : L.evenOrthogonal u) (x : L.dualCarrier) :
    eichlerTransvection hu w (x : V) - (x : V) =
      ((L.dualPairing x u • (w : L) -
        (L.dualPairing x (w : L) + L.integralNorm (w : L) / 2 * L.dualPairing x u) • u :
          L) : V) := by
  rw [eichlerTransvection_apply, form_self_div_two_of_even (mem_evenOrthogonal_iff.mp w.2).2,
    ← L.dualPairing_cast x u, ← L.dualPairing_cast x (w : L)]
  simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℚ,
    Int.cast_add, Int.cast_mul]
  module

/-- On `L.dualCarrier`, `eichlerTransvection hu w` shifts every dual vector `x` by the embedded
lattice vector `⟨x, u⟩ • w - (⟨x, w⟩ + (B_ℤ(w, w) / 2) * ⟨x, u⟩) • u`. -/
theorem eichlerTransvection_dualCarrierEquiv_sub {u : L} (hu : L.integralNorm u = 0)
    (w : L.evenOrthogonal u) (x : L.dualCarrier) :
    (eichlerTransvection hu w).dualCarrierEquiv x - x =
      Submodule.inclusion L.le_dualCarrier
        (L.dualPairing x u • (w : L) -
          (L.dualPairing x (w : L) + L.integralNorm (w : L) / 2 * L.dualPairing x u) • u) :=
  Subtype.ext <| by
    simpa only [Submodule.coe_sub, Isometry.coe_dualCarrierEquiv_apply, Submodule.coe_inclusion]
      using eichlerTransvection_dualCarrier_sub hu w x

/-- For every dual vector `x : L.dualCarrier`, the difference `eichlerTransvection hu w x - x`
belongs to the two-generator sublattice `(ℤ ∙ (u : V)) ⊔ (ℤ ∙ ((w : L) : V))`. -/
theorem eichlerTransvection_dualCarrier_sub_mem_sup_span {u : L} (hu : L.integralNorm u = 0)
    (w : L.evenOrthogonal u) (x : L.dualCarrier) :
    eichlerTransvection hu w (x : V) - (x : V) ∈
      (ℤ ∙ (u : V)) ⊔ (ℤ ∙ ((w : L) : V)) := by
  rw [eichlerTransvection_dualCarrier_sub, Submodule.coe_sub, Submodule.coe_smul_of_tower,
    Submodule.coe_smul_of_tower]
  exact sub_mem
    (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
    (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))

/-- For every dual vector `x : L.dualCarrier`, `eichlerTransvection hu w x - x` lies in
`L.carrier`. -/
theorem eichlerTransvection_dualCarrier_sub_mem_carrier {u : L} (hu : L.integralNorm u = 0)
    (w : L.evenOrthogonal u) (x : L.dualCarrier) :
    eichlerTransvection hu w (x : V) - (x : V) ∈ L.carrier := by
  rw [eichlerTransvection_dualCarrier_sub]; exact Subtype.property _

/-- Every integral Eichler transvection belongs to `Isometry.discriminantKernel L`. -/
theorem eichlerTransvection_mem_discriminantKernel {u : L} (hu : L.integralNorm u = 0)
    (w : L.evenOrthogonal u) :
    eichlerTransvection hu w ∈ Isometry.discriminantKernel L :=
  Isometry.mem_discriminantKernel_iff.mpr fun x hx ↦
    eichlerTransvection_dualCarrier_sub_mem_carrier hu w ⟨x, hx⟩

/-- Every integral Eichler transvection belongs to `Õ(L) ⊓ SO(L)`. -/
theorem eichlerTransvection_mem_discriminantKernel_inf_specialOrthogonalGroup {u : L}
    (hu : L.integralNorm u = 0) (w : L.evenOrthogonal u) :
    eichlerTransvection hu w ∈ Isometry.discriminantKernel L ⊓ L.specialOrthogonalGroup :=
  ⟨eichlerTransvection_mem_discriminantKernel hu w,
    eichlerTransvection_mem_specialOrthogonalGroup hu w⟩

/-- Every integral Eichler transvection maps to `1` under `Isometry.discriminantGroupHom`. -/
@[simp high] theorem discriminantGroupHom_eichlerTransvection {u : L} (hu : L.integralNorm u = 0)
    (w : L.evenOrthogonal u) :
    Isometry.discriminantGroupHom L (eichlerTransvection hu w) = 1 := by
  rw [← MonoidHom.mem_ker, Isometry.ker_discriminantGroupHom]
  exact eichlerTransvection_mem_discriminantKernel hu w

/-- Every integral Eichler transvection induces the identity on `L.DiscriminantGroup`. -/
@[simp] theorem discriminantGroupEquiv_eichlerTransvection {u : L} (hu : L.integralNorm u = 0)
    (w : L.evenOrthogonal u) :
    (eichlerTransvection hu w).discriminantGroupEquiv = LinearEquiv.refl ℤ L.DiscriminantGroup :=
  LinearEquiv.ext fun a ↦ by
    simpa only [Isometry.discriminantGroupHom_apply, FunLike.coe_one_eq_id, id_eq,
      LinearEquiv.refl_apply] using
        LinearEquiv.congr_fun (discriminantGroupHom_eichlerTransvection hu w) a

/-- Every integral Eichler transvection induces the identity isometry on
`L.discriminantBilinearModule`. -/
@[simp] theorem discriminantBilinearIsometry_eichlerTransvection [L.IsNondegenerate] {u : L}
    (hu : L.integralNorm u = 0) (w : L.evenOrthogonal u) :
    (eichlerTransvection hu w).discriminantBilinearIsometry =
      FiniteBilinearModule.Isometry.refl L.discriminantBilinearModule := by
  apply FiniteBilinearModule.Isometry.toAddEquiv_injective
  rw [Isometry.discriminantBilinearIsometry_toAddEquiv,
    discriminantGroupEquiv_eichlerTransvection, FiniteBilinearModule.Isometry.refl_toAddEquiv]
  rfl

/-- Every integral Eichler transvection induces the identity isometry on
`L.discriminantQuadraticModule hL`. -/
@[simp]
theorem discriminantQuadraticIsometry_eichlerTransvection [L.IsNondegenerate] (hL : L.IsEven)
    {u : L} (hu : L.integralNorm u = 0) (w : L.evenOrthogonal u) :
    (eichlerTransvection hu w).discriminantQuadraticIsometry hL =
      QuadraticMap.IsometryEquiv.refl (L.discriminantQuadraticModule hL).quadratic := by
  apply DFunLike.ext
  intro (a : L.DiscriminantGroup)
  rw [Isometry.discriminantQuadraticIsometry_apply, discriminantGroupEquiv_eichlerTransvection,
    LinearEquiv.refl_apply]
  rfl

/-- Every integral Eichler transvection maps to `1` in the orthogonal group of
`L.discriminantQuadraticModule hL`. -/
@[simp] theorem discriminantOrthogonalHom_eichlerTransvection [L.IsNondegenerate] (hL : L.IsEven)
    {u : L} (hu : L.integralNorm u = 0) (w : L.evenOrthogonal u) :
    Isometry.discriminantOrthogonalHom L hL (eichlerTransvection hu w) = 1 := by
  rw [← MonoidHom.mem_ker, Isometry.ker_discriminantOrthogonalHom]
  exact eichlerTransvection_mem_discriminantKernel hu w

namespace Isometry

/-- A lattice isometry maps `L.evenSubmodule` onto `M.evenSubmodule`. -/
theorem map_evenSubmodule (e : Isometry L M) :
    L.evenSubmodule.map e.carrierEquiv.toLinearMap = M.evenSubmodule := by
  ext y
  rw [Submodule.mem_map_equiv, mem_evenSubmodule_iff, mem_evenSubmodule_iff,
    ← e.carrierEquiv_symm, e.symm.integralNorm_carrierEquiv]

/-- Restriction of `e : Isometry L M` to an integral linear equivalence between even submodules. -/
noncomputable def evenSubmoduleEquiv (e : Isometry L M) : L.evenSubmodule ≃ₗ[ℤ] M.evenSubmodule :=
  e.carrierEquiv.ofSubmodules L.evenSubmodule M.evenSubmodule e.map_evenSubmodule

/-- Underlying carrier restriction of `Isometry.evenSubmoduleEquiv`. -/
theorem evenSubmoduleEquiv_def (e : Isometry L M) :
    e.evenSubmoduleEquiv =
      e.carrierEquiv.ofSubmodules L.evenSubmodule M.evenSubmodule e.map_evenSubmodule := rfl

@[simp] theorem coe_evenSubmoduleEquiv_apply (e : Isometry L M) (v : L.evenSubmodule) :
    (e.evenSubmoduleEquiv v : M) = e.carrierEquiv (v : L) := rfl

@[simp] theorem coe_evenSubmoduleEquiv_symm_apply (e : Isometry L M) (v : M.evenSubmodule) :
    (e.evenSubmoduleEquiv.symm v : L) = e.carrierEquiv.symm (v : M) := rfl

/-- A lattice isometry maps `L.evenOrthogonal u` onto `M.evenOrthogonal (e.carrierEquiv u)`. -/
theorem map_evenOrthogonal (e : Isometry L M) (u : L) :
    (L.evenOrthogonal u).map e.carrierEquiv.toLinearMap = M.evenOrthogonal (e.carrierEquiv u) := by
  ext y
  rw [Submodule.mem_map_equiv, mem_evenOrthogonal_iff, mem_evenOrthogonal_iff,
    ← e.carrierEquiv_symm, e.symm.integralNorm_carrierEquiv]
  refine and_congr_left' ?_
  have hy : e.symm.carrierEquiv (e.carrierEquiv u) = u := by
    rw [e.carrierEquiv_symm, LinearEquiv.symm_apply_apply]
  rw [← e.symm.carrierEquiv_map_integralForm (e.carrierEquiv u) y, hy]

/-- Restriction of `e : Isometry L M` to an integral linear equivalence between Eichler parameter
submodules `L.evenOrthogonal u` and `M.evenOrthogonal (e.carrierEquiv u)`. -/
noncomputable def evenOrthogonalEquiv (e : Isometry L M) (u : L) :
    L.evenOrthogonal u ≃ₗ[ℤ] M.evenOrthogonal (e.carrierEquiv u) :=
  e.carrierEquiv.ofSubmodules _ _ (e.map_evenOrthogonal u)

/-- Underlying carrier restriction of `Isometry.evenOrthogonalEquiv`. -/
theorem evenOrthogonalEquiv_def (e : Isometry L M) (u : L) :
    e.evenOrthogonalEquiv u = e.carrierEquiv.ofSubmodules _ _ (e.map_evenOrthogonal u) := rfl

@[simp] theorem coe_evenOrthogonalEquiv_apply (e : Isometry L M) (u : L) (w : L.evenOrthogonal u) :
    (e.evenOrthogonalEquiv u w : M) = e.carrierEquiv (w : L) := rfl

@[simp] theorem coe_evenOrthogonalEquiv_symm_apply (e : Isometry L M) (u : L)
    (w : M.evenOrthogonal (e.carrierEquiv u)) :
    ((e.evenOrthogonalEquiv u).symm w : L) = e.carrierEquiv.symm (w : M) := rfl

/-- Naturality of integral Eichler transvections under a lattice isometry `e : Isometry L M`. -/
theorem map_eichlerTransvection (e : Isometry L M) {u : L} (hu : L.integralNorm u = 0)
    (w : L.evenOrthogonal u) (x : V) :
    e (eichlerTransvection hu w x) =
      eichlerTransvection ((e.integralNorm_carrierEquiv u).trans hu)
        (e.evenOrthogonalEquiv u w) (e x) := by
  rw [eichlerTransvection_apply, eichlerTransvection_apply, map_sub, map_sub, map_add,
    map_smul, map_smul, map_smul]
  simp only [coe_evenOrthogonalEquiv_apply, coe_carrierEquiv_apply, e.map_app]

/-- Transporting an integral Eichler transvection along `e.conjMulEquiv` transports both its
isotropic axis and its orthogonal even parameter. -/
@[simp] theorem conjMulEquiv_eichlerTransvection (e : Isometry L M) {u : L}
    (hu : L.integralNorm u = 0) (w : L.evenOrthogonal u) :
    e.conjMulEquiv (eichlerTransvection hu w) =
      eichlerTransvection ((e.integralNorm_carrierEquiv u).trans hu)
        (e.evenOrthogonalEquiv u w) :=
  Isometry.ext fun y ↦ by
    rw [conjMulEquiv_apply, e.map_eichlerTransvection hu w (e.symm y), e.apply_symm_apply]

end Isometry

/-- Conjugation of an integral Eichler transvection in `Isometry L L` transports both its isotropic
vector `u` and its parameter `w`. -/
theorem conj_eichlerTransvection (g : Isometry L L) {u : L} (hu : L.integralNorm u = 0)
    (w : L.evenOrthogonal u) :
    g * eichlerTransvection hu w * g⁻¹ =
      eichlerTransvection ((g.integralNorm_carrierEquiv u).trans hu)
        (g.evenOrthogonalEquiv u w) := by
  have hconj : g * eichlerTransvection hu w * g⁻¹ = g.conjMulEquiv (eichlerTransvection hu w) :=
    Isometry.ext fun x ↦ by
      rw [Isometry.mul_apply, Isometry.mul_apply, Isometry.inv_apply, Isometry.conjMulEquiv_apply]
  rw [hconj, g.conjMulEquiv_eichlerTransvection hu w]

end EichlerDiscriminantKernel

/-! ## Hyperbolic-Summand Eichler Transvections -/

section HyperbolicPlaneInvariants

/-- The standard hyperbolic plane `hyperbolicPlane` is nondegenerate. -/
instance instIsNondegenerateHyperbolicPlane : hyperbolicPlane.IsNondegenerate :=
  ⟨hyperbolicPlane.determinant_ne_zero_iff.mp (by simp)⟩

/-- The standard hyperbolic plane `hyperbolicPlane` is unimodular. -/
theorem isUnimodular_hyperbolicPlane : hyperbolicPlane.IsUnimodular :=
  hyperbolicPlane.isUnimodular_iff_discriminant_eq_one.mpr hyperbolicPlane_discriminant

/-- Because `hyperbolicPlane` is unimodular, its discriminant group is a subsingleton. -/
instance instSubsingletonHyperbolicPlaneDiscriminantGroup :
    Subsingleton hyperbolicPlane.DiscriminantGroup :=
  hyperbolicPlane.isUnimodular_iff_subsingleton_discriminantGroup.mp isUnimodular_hyperbolicPlane

@[simp] theorem integralNorm_hyperbolicPlaneBasis_zero :
    hyperbolicPlane.integralNorm (hyperbolicPlaneBasis 0) = 0 :=
  Int.cast_injective (α := ℚ) (by simp [coe_hyperbolicPlaneBasis])

@[simp] theorem integralNorm_hyperbolicPlaneBasis_one :
    hyperbolicPlane.integralNorm (hyperbolicPlaneBasis 1) = 0 :=
  Int.cast_injective (α := ℚ) (by simp [coe_hyperbolicPlaneBasis])

end HyperbolicPlaneInvariants

section HyperbolicTransvection

variable {W : Type*} [AddCommGroup W] [Module ℚ W] (M : IntegralLattice W)

/-- The first standard isotropic basis vector `(0, e₀)` of `M.orthogonalSum hyperbolicPlane`. -/
noncomputable def hyperbolicAxisZero : M.orthogonalSum hyperbolicPlane :=
  orthogonalSumInr M hyperbolicPlane (hyperbolicPlaneBasis 0)

/-- Second-summand inclusion formula for `hyperbolicAxisZero`. -/
theorem hyperbolicAxisZero_def :
    hyperbolicAxisZero M = orthogonalSumInr M hyperbolicPlane (hyperbolicPlaneBasis 0) := rfl

/-- The second standard isotropic basis vector `(0, e₁)` of `M.orthogonalSum hyperbolicPlane`. -/
noncomputable def hyperbolicAxisOne : M.orthogonalSum hyperbolicPlane :=
  orthogonalSumInr M hyperbolicPlane (hyperbolicPlaneBasis 1)

/-- Second-summand inclusion formula for `hyperbolicAxisOne`. -/
theorem hyperbolicAxisOne_def :
    hyperbolicAxisOne M = orthogonalSumInr M hyperbolicPlane (hyperbolicPlaneBasis 1) := rfl

@[simp] theorem coe_hyperbolicAxisZero :
    (hyperbolicAxisZero M : W × (Fin 2 → ℚ)) = (0, ![1, 0]) := by
  rw [hyperbolicAxisZero, orthogonalSumInr_apply]
  exact Prod.ext rfl (funext fun i ↦ by fin_cases i <;> simp [coe_hyperbolicPlaneBasis])

@[simp] theorem coe_hyperbolicAxisOne :
    (hyperbolicAxisOne M : W × (Fin 2 → ℚ)) = (0, ![0, 1]) := by
  rw [hyperbolicAxisOne, orthogonalSumInr_apply]
  exact Prod.ext rfl (funext fun i ↦ by fin_cases i <;> simp [coe_hyperbolicPlaneBasis])

@[simp] theorem orthogonalSumCarrierEquiv_hyperbolicAxisZero :
    M.orthogonalSumCarrierEquiv hyperbolicPlane (hyperbolicAxisZero M) =
      (0, hyperbolicPlaneBasis 0) := by
  rw [hyperbolicAxisZero, orthogonalSumCarrierEquiv_inr]

@[simp] theorem orthogonalSumCarrierEquiv_hyperbolicAxisOne :
    M.orthogonalSumCarrierEquiv hyperbolicPlane (hyperbolicAxisOne M) =
      (0, hyperbolicPlaneBasis 1) := by
  rw [hyperbolicAxisOne, orthogonalSumCarrierEquiv_inr]

/-- The first hyperbolic isotropic axis `(0, e₀)` has integral norm zero. -/
@[simp high] theorem integralNorm_hyperbolicAxisZero :
    (M.orthogonalSum hyperbolicPlane).integralNorm (hyperbolicAxisZero M) = 0 := by
  rw [hyperbolicAxisZero, integralNorm_orthogonalSum, orthogonalSumFst_inr, orthogonalSumSnd_inr,
    integralNorm_zero, integralNorm_hyperbolicPlaneBasis_zero, add_zero]

/-- The second hyperbolic isotropic axis `(0, e₁)` has integral norm zero. -/
@[simp high] theorem integralNorm_hyperbolicAxisOne :
    (M.orthogonalSum hyperbolicPlane).integralNorm (hyperbolicAxisOne M) = 0 := by
  rw [hyperbolicAxisOne, integralNorm_orthogonalSum, orthogonalSumFst_inr, orthogonalSumSnd_inr,
    integralNorm_zero, integralNorm_hyperbolicPlaneBasis_one, add_zero]

/-- The first hyperbolic isotropic axis `(0, e₀)` is primitive in `M ⊥ U`. -/
theorem isPrimitive_hyperbolicAxisZero : TauCeti.IsPrimitive (hyperbolicAxisZero M) := by
  refine TauCeti.IsPrimitive.of_map (g := orthogonalSumSnd M hyperbolicPlane) ?_
  rw [hyperbolicAxisZero, orthogonalSumSnd_inr]; exact hyperbolicPlaneBasis.isPrimitive 0

/-- The second hyperbolic isotropic axis `(0, e₁)` is primitive in `M ⊥ U`. -/
theorem isPrimitive_hyperbolicAxisOne : TauCeti.IsPrimitive (hyperbolicAxisOne M) := by
  refine TauCeti.IsPrimitive.of_map (g := orthogonalSumSnd M hyperbolicPlane) ?_
  rw [hyperbolicAxisOne, orthogonalSumSnd_inr]; exact hyperbolicPlaneBasis.isPrimitive 1

/-- Ambient pairing with `hyperbolicAxisZero` extracts the second hyperbolic coordinate. -/
theorem form_hyperbolicAxisZero (p : W × (Fin 2 → ℚ)) :
    (M.orthogonalSum hyperbolicPlane).form p (hyperbolicAxisZero M) = p.2 1 := by
  rw [coe_hyperbolicAxisZero, orthogonalSum_form, LinearMap.BilinForm.prod_apply, map_zero,
    zero_add, hyperbolicPlane_form_apply]
  simp

/-- Ambient pairing with `hyperbolicAxisOne` extracts the first hyperbolic coordinate. -/
theorem form_hyperbolicAxisOne (p : W × (Fin 2 → ℚ)) :
    (M.orthogonalSum hyperbolicPlane).form p (hyperbolicAxisOne M) = p.2 0 := by
  rw [coe_hyperbolicAxisOne, orthogonalSum_form, LinearMap.BilinForm.prod_apply, map_zero,
    zero_add, hyperbolicPlane_form_apply]
  simp

/-- The first hyperbolic isotropic axis `(0, e₀)` lies outside the radical of `M ⊥ U`. -/
theorem form_hyperbolicAxisZero_ne_zero :
    (M.orthogonalSum hyperbolicPlane).form (hyperbolicAxisZero M) ≠ 0 := fun h ↦ by
  have h1 := LinearMap.congr_fun h (0, ![0, 1])
  rw [(M.orthogonalSum hyperbolicPlane).isSymm.eq, form_hyperbolicAxisZero] at h1; norm_num at h1

/-- The second hyperbolic isotropic axis `(0, e₁)` lies outside the radical of `M ⊥ U`. -/
theorem form_hyperbolicAxisOne_ne_zero :
    (M.orthogonalSum hyperbolicPlane).form (hyperbolicAxisOne M) ≠ 0 := fun h ↦ by
  have h1 := LinearMap.congr_fun h (0, ![1, 0])
  rw [(M.orthogonalSum hyperbolicPlane).isSymm.eq, form_hyperbolicAxisOne] at h1; norm_num at h1

/-- Every vector of `M.evenSubmodule` included into the first summand of `M ⊥ U` lies in the
Eichler parameter submodule of any vector in the second summand. -/
theorem orthogonalSumInl_mem_evenOrthogonal_inr (v : M.evenSubmodule) (b : hyperbolicPlane) :
    orthogonalSumInl M hyperbolicPlane (v : M) ∈
      (M.orthogonalSum hyperbolicPlane).evenOrthogonal (orthogonalSumInr M hyperbolicPlane b) := by
  rw [mem_evenOrthogonal_iff, integralForm_orthogonalSum, orthogonalSumFst_inr,
    orthogonalSumSnd_inl, map_zero, LinearMap.zero_apply, map_zero, add_zero,
    integralNorm_orthogonalSum, orthogonalSumFst_inl, orthogonalSumSnd_inl, integralNorm_zero,
    add_zero]
  exact ⟨rfl, (M.mem_evenSubmodule_iff (v : M)).mp v.2⟩

/-- Linear embedding of `M.evenSubmodule` into the Eichler parameter submodule of `(0, e₀)`. -/
noncomputable def hyperbolicParameterZero :
    M.evenSubmodule →ₗ[ℤ]
      (M.orthogonalSum hyperbolicPlane).evenOrthogonal (hyperbolicAxisZero M) where
  toFun v := ⟨orthogonalSumInl M hyperbolicPlane (v : M),
    orthogonalSumInl_mem_evenOrthogonal_inr M v (hyperbolicPlaneBasis 0)⟩
  map_add' _ _ := Subtype.ext (by simp only [Submodule.coe_add, map_add])
  map_smul' _ _ := Subtype.ext (by simp only [SetLike.val_smul, map_smul, RingHom.id_apply])

/-- Underlying first-summand vector of `hyperbolicParameterZero`. -/
@[simp] theorem coe_hyperbolicParameterZero (v : M.evenSubmodule) :
    (hyperbolicParameterZero M v : M.orthogonalSum hyperbolicPlane) =
      orthogonalSumInl M hyperbolicPlane (v : M) := rfl

/-- Linear embedding of `M.evenSubmodule` into the Eichler parameter submodule of `(0, e₁)`. -/
noncomputable def hyperbolicParameterOne :
    M.evenSubmodule →ₗ[ℤ]
      (M.orthogonalSum hyperbolicPlane).evenOrthogonal (hyperbolicAxisOne M) where
  toFun v := ⟨orthogonalSumInl M hyperbolicPlane (v : M),
    orthogonalSumInl_mem_evenOrthogonal_inr M v (hyperbolicPlaneBasis 1)⟩
  map_add' _ _ := Subtype.ext (by simp only [Submodule.coe_add, map_add])
  map_smul' _ _ := Subtype.ext (by simp only [SetLike.val_smul, map_smul, RingHom.id_apply])

/-- Underlying first-summand vector of `hyperbolicParameterOne`. -/
@[simp] theorem coe_hyperbolicParameterOne (v : M.evenSubmodule) :
    (hyperbolicParameterOne M v : M.orthogonalSum hyperbolicPlane) =
      orthogonalSumInl M hyperbolicPlane (v : M) := rfl

/-- First hyperbolic Eichler transvection `ψ₀(v) = E_{(0, e₀), (v, 0)}` on `M ⊥ U` associated to an
even-norm vector `v : M.evenSubmodule`. -/
noncomputable def hyperbolicTransvectionZero (v : M.evenSubmodule) :
    Isometry (M.orthogonalSum hyperbolicPlane) (M.orthogonalSum hyperbolicPlane) :=
  eichlerTransvection (integralNorm_hyperbolicAxisZero M) (hyperbolicParameterZero M v)

/-- Eichler-transvection definition of `hyperbolicTransvectionZero`. -/
theorem hyperbolicTransvectionZero_def (v : M.evenSubmodule) :
    hyperbolicTransvectionZero M v =
      eichlerTransvection (integralNorm_hyperbolicAxisZero M) (hyperbolicParameterZero M v) := rfl

/-- Second hyperbolic Eichler transvection `ψ₁(v) = E_{(0, e₁), (v, 0)}` on `M ⊥ U` associated to
an even-norm vector `v : M.evenSubmodule`. -/
noncomputable def hyperbolicTransvectionOne (v : M.evenSubmodule) :
    Isometry (M.orthogonalSum hyperbolicPlane) (M.orthogonalSum hyperbolicPlane) :=
  eichlerTransvection (integralNorm_hyperbolicAxisOne M) (hyperbolicParameterOne M v)

/-- Eichler-transvection definition of `hyperbolicTransvectionOne`. -/
theorem hyperbolicTransvectionOne_def (v : M.evenSubmodule) :
    hyperbolicTransvectionOne M v =
      eichlerTransvection (integralNorm_hyperbolicAxisOne M) (hyperbolicParameterOne M v) := rfl

/-- Explicit coordinate action of `hyperbolicTransvectionZero M v` on `W × (Fin 2 → ℚ)`. -/
@[simp] theorem hyperbolicTransvectionZero_apply (v : M.evenSubmodule) (p : W × (Fin 2 → ℚ)) :
    hyperbolicTransvectionZero M v p =
      (p.1 + p.2 1 • ((v : M) : W),
        ![p.2 0 - M.form p.1 (v : M) - ((M.integralNorm (v : M) / 2 : ℤ) : ℚ) * p.2 1,
          p.2 1]) := by
  have hhalf := form_self_div_two_of_even ((M.mem_evenSubmodule_iff (v : M)).mp v.2)
  rw [hyperbolicTransvectionZero_def, eichlerTransvection_apply, form_hyperbolicAxisZero,
    coe_hyperbolicParameterZero, orthogonalSumInl_apply, orthogonalSum_form,
    LinearMap.BilinForm.prod_apply, LinearMap.BilinForm.prod_apply]
  simp only [hyperbolicPlane_form_apply, Pi.zero_apply, mul_zero, add_zero, hhalf,
    coe_hyperbolicAxisZero]
  refine Prod.ext (by simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_zero, sub_zero]) ?_
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Prod.snd_sub, Prod.snd_add, Pi.sub_apply, Pi.add_apply, Prod.smul_snd,
      Pi.smul_apply, Matrix.cons_val_zero, Pi.zero_apply, smul_eq_mul, mul_zero, add_zero, mul_one]
  · simp only [Fin.mk_one, Prod.snd_sub, Prod.snd_add, Pi.sub_apply, Pi.add_apply, Prod.smul_snd,
      Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply, smul_eq_mul,
      mul_zero, add_zero, sub_zero]

/-- Explicit coordinate action of `hyperbolicTransvectionOne M v` on `W × (Fin 2 → ℚ)`. -/
@[simp] theorem hyperbolicTransvectionOne_apply (v : M.evenSubmodule) (p : W × (Fin 2 → ℚ)) :
    hyperbolicTransvectionOne M v p =
      (p.1 + p.2 0 • ((v : M) : W),
        ![p.2 0,
          p.2 1 - M.form p.1 (v : M) - ((M.integralNorm (v : M) / 2 : ℤ) : ℚ) * p.2 0]) := by
  have hhalf := form_self_div_two_of_even ((M.mem_evenSubmodule_iff (v : M)).mp v.2)
  rw [hyperbolicTransvectionOne_def, eichlerTransvection_apply, form_hyperbolicAxisOne,
    coe_hyperbolicParameterOne, orthogonalSumInl_apply, orthogonalSum_form,
    LinearMap.BilinForm.prod_apply, LinearMap.BilinForm.prod_apply]
  simp only [hyperbolicPlane_form_apply, Pi.zero_apply, mul_zero, add_zero, hhalf,
    coe_hyperbolicAxisOne]
  refine Prod.ext (by simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_zero, sub_zero]) ?_
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Prod.snd_sub, Prod.snd_add, Pi.sub_apply, Pi.add_apply, Prod.smul_snd,
      Pi.smul_apply, Matrix.cons_val_zero, Pi.zero_apply, smul_eq_mul, mul_zero, add_zero, sub_zero]
  · simp only [Fin.mk_one, Prod.snd_sub, Prod.snd_add, Pi.sub_apply, Pi.add_apply, Prod.smul_snd,
      Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply, smul_eq_mul,
      mul_zero, add_zero, mul_one]

@[simp] theorem hyperbolicTransvectionZero_zero : hyperbolicTransvectionZero M 0 = 1 := by
  rw [hyperbolicTransvectionZero_def, map_zero, eichlerTransvection_zero]

@[simp] theorem hyperbolicTransvectionOne_zero : hyperbolicTransvectionOne M 0 = 1 := by
  rw [hyperbolicTransvectionOne_def, map_zero, eichlerTransvection_zero]

/-- Additivity of the first hyperbolic Eichler transvection: `ψ₀(u + v) = ψ₀(u) * ψ₀(v)`. -/
@[simp] theorem hyperbolicTransvectionZero_add (u v : M.evenSubmodule) :
    hyperbolicTransvectionZero M (u + v) =
      hyperbolicTransvectionZero M u * hyperbolicTransvectionZero M v := by
  rw [hyperbolicTransvectionZero_def, map_add, eichlerTransvection_add,
    ← hyperbolicTransvectionZero_def, ← hyperbolicTransvectionZero_def]

/-- Additivity of the second hyperbolic Eichler transvection: `ψ₁(u + v) = ψ₁(u) * ψ₁(v)`. -/
@[simp] theorem hyperbolicTransvectionOne_add (u v : M.evenSubmodule) :
    hyperbolicTransvectionOne M (u + v) =
      hyperbolicTransvectionOne M u * hyperbolicTransvectionOne M v := by
  rw [hyperbolicTransvectionOne_def, map_add, eichlerTransvection_add,
    ← hyperbolicTransvectionOne_def, ← hyperbolicTransvectionOne_def]

@[simp] theorem hyperbolicTransvectionZero_neg (v : M.evenSubmodule) :
    hyperbolicTransvectionZero M (-v) = (hyperbolicTransvectionZero M v)⁻¹ := by
  rw [hyperbolicTransvectionZero_def, map_neg, eichlerTransvection_neg,
    ← hyperbolicTransvectionZero_def]

@[simp] theorem hyperbolicTransvectionOne_neg (v : M.evenSubmodule) :
    hyperbolicTransvectionOne M (-v) = (hyperbolicTransvectionOne M v)⁻¹ := by
  rw [hyperbolicTransvectionOne_def, map_neg, eichlerTransvection_neg,
    ← hyperbolicTransvectionOne_def]

/-- Integer scalar multiples in `M.evenSubmodule` map to powers of `hyperbolicTransvectionZero`. -/
theorem hyperbolicTransvectionZero_zsmul (n : ℤ) (v : M.evenSubmodule) :
    hyperbolicTransvectionZero M (n • v) = hyperbolicTransvectionZero M v ^ n := by
  rw [hyperbolicTransvectionZero_def, map_smul, eichlerTransvection_zsmul,
    ← hyperbolicTransvectionZero_def]

/-- Integer scalar multiples in `M.evenSubmodule` map to powers of `hyperbolicTransvectionOne`. -/
theorem hyperbolicTransvectionOne_zsmul (n : ℤ) (v : M.evenSubmodule) :
    hyperbolicTransvectionOne M (n • v) = hyperbolicTransvectionOne M v ^ n := by
  rw [hyperbolicTransvectionOne_def, map_smul, eichlerTransvection_zsmul,
    ← hyperbolicTransvectionOne_def]

/-- Every `hyperbolicTransvectionZero M v` has determinant `1`. -/
@[simp] theorem det_hyperbolicTransvectionZero (v : M.evenSubmodule) :
    Isometry.det (M.orthogonalSum hyperbolicPlane) (hyperbolicTransvectionZero M v) = 1 :=
  det_eichlerTransvection _ _

/-- Every `hyperbolicTransvectionOne M v` has determinant `1`. -/
@[simp] theorem det_hyperbolicTransvectionOne (v : M.evenSubmodule) :
    Isometry.det (M.orthogonalSum hyperbolicPlane) (hyperbolicTransvectionOne M v) = 1 :=
  det_eichlerTransvection _ _

/-- Every `hyperbolicTransvectionZero M v` belongs to `Õ(M ⊥ U)`. -/
theorem hyperbolicTransvectionZero_mem_discriminantKernel (v : M.evenSubmodule) :
    hyperbolicTransvectionZero M v ∈
      Isometry.discriminantKernel (M.orthogonalSum hyperbolicPlane) :=
  eichlerTransvection_mem_discriminantKernel _ _

/-- Every `hyperbolicTransvectionOne M v` belongs to `Õ(M ⊥ U)`. -/
theorem hyperbolicTransvectionOne_mem_discriminantKernel (v : M.evenSubmodule) :
    hyperbolicTransvectionOne M v ∈
      Isometry.discriminantKernel (M.orthogonalSum hyperbolicPlane) :=
  eichlerTransvection_mem_discriminantKernel _ _

/-- Every `hyperbolicTransvectionZero M v` belongs to `SO(M ⊥ U)`. -/
theorem hyperbolicTransvectionZero_mem_specialOrthogonalGroup (v : M.evenSubmodule) :
    hyperbolicTransvectionZero M v ∈ (M.orthogonalSum hyperbolicPlane).specialOrthogonalGroup :=
  eichlerTransvection_mem_specialOrthogonalGroup _ _

/-- Every `hyperbolicTransvectionOne M v` belongs to `SO(M ⊥ U)`. -/
theorem hyperbolicTransvectionOne_mem_specialOrthogonalGroup (v : M.evenSubmodule) :
    hyperbolicTransvectionOne M v ∈ (M.orthogonalSum hyperbolicPlane).specialOrthogonalGroup :=
  eichlerTransvection_mem_specialOrthogonalGroup _ _

/-- Every `hyperbolicTransvectionZero M v` lies in `Õ(M ⊥ U) ⊓ SO(M ⊥ U)`. -/
theorem hyperbolicTransvectionZero_mem_discriminantKernel_inf_specialOrthogonalGroup
    (v : M.evenSubmodule) :
    hyperbolicTransvectionZero M v ∈
      Isometry.discriminantKernel (M.orthogonalSum hyperbolicPlane) ⊓
        (M.orthogonalSum hyperbolicPlane).specialOrthogonalGroup :=
  eichlerTransvection_mem_discriminantKernel_inf_specialOrthogonalGroup _ _

/-- Every `hyperbolicTransvectionOne M v` lies in `Õ(M ⊥ U) ⊓ SO(M ⊥ U)`. -/
theorem hyperbolicTransvectionOne_mem_discriminantKernel_inf_specialOrthogonalGroup
    (v : M.evenSubmodule) :
    hyperbolicTransvectionOne M v ∈
      Isometry.discriminantKernel (M.orthogonalSum hyperbolicPlane) ⊓
        (M.orthogonalSum hyperbolicPlane).specialOrthogonalGroup :=
  eichlerTransvection_mem_discriminantKernel_inf_specialOrthogonalGroup _ _

/-- The parameterization `v ↦ hyperbolicTransvectionZero M v` is injective on `M.evenSubmodule`. -/
theorem hyperbolicTransvectionZero_injective :
    Function.Injective (hyperbolicTransvectionZero M) := fun u v huv ↦ by
  have h := congrArg (fun g : Isometry (M.orthogonalSum hyperbolicPlane)
      (M.orthogonalSum hyperbolicPlane) ↦ (g (0, ![0, 1])).1) huv
  simp only [hyperbolicTransvectionZero_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    one_smul, zero_add] at h
  exact Subtype.ext (Subtype.ext h)

/-- The parameterization `v ↦ hyperbolicTransvectionOne M v` is injective on `M.evenSubmodule`. -/
theorem hyperbolicTransvectionOne_injective :
    Function.Injective (hyperbolicTransvectionOne M) := fun u v huv ↦ by
  have h := congrArg (fun g : Isometry (M.orthogonalSum hyperbolicPlane)
      (M.orthogonalSum hyperbolicPlane) ↦ (g (0, ![1, 0])).1) huv
  simp only [hyperbolicTransvectionOne_apply, Matrix.cons_val_zero, one_smul, zero_add] at h
  exact Subtype.ext (Subtype.ext h)

/-- Bundled additive homomorphism sending `v : M.evenSubmodule` to `hyperbolicTransvectionZero M v`
inside `Additive (Õ(M ⊥ U) ⊓ SO(M ⊥ U))`. -/
noncomputable def hyperbolicTransvectionZeroHom :
    M.evenSubmodule →+
      Additive (↥(Isometry.discriminantKernel (M.orthogonalSum hyperbolicPlane) ⊓
        (M.orthogonalSum hyperbolicPlane).specialOrthogonalGroup)) :=
  AddMonoidHom.mk' (fun v ↦ Additive.ofMul
    ⟨hyperbolicTransvectionZero M v,
      hyperbolicTransvectionZero_mem_discriminantKernel_inf_specialOrthogonalGroup M v⟩)
    fun u v ↦ Additive.toMul.injective (Subtype.ext (hyperbolicTransvectionZero_add M u v))

/-- Multiplicative subgroup value of `hyperbolicTransvectionZeroHom`. -/
theorem hyperbolicTransvectionZeroHom_def (v : M.evenSubmodule) :
    Additive.toMul (hyperbolicTransvectionZeroHom M v) =
      ⟨hyperbolicTransvectionZero M v,
        hyperbolicTransvectionZero_mem_discriminantKernel_inf_specialOrthogonalGroup M v⟩ := rfl

@[simp] theorem coe_toMul_hyperbolicTransvectionZeroHom (v : M.evenSubmodule) :
    ((Additive.toMul (hyperbolicTransvectionZeroHom M v) :
      ↥(Isometry.discriminantKernel (M.orthogonalSum hyperbolicPlane) ⊓
        (M.orthogonalSum hyperbolicPlane).specialOrthogonalGroup)) :
      Isometry (M.orthogonalSum hyperbolicPlane) (M.orthogonalSum hyperbolicPlane)) =
      hyperbolicTransvectionZero M v := rfl

/-- The bundled homomorphism `hyperbolicTransvectionZeroHom M` is injective. -/
theorem hyperbolicTransvectionZeroHom_injective :
    Function.Injective (hyperbolicTransvectionZeroHom M) := fun _ _ huv ↦
  hyperbolicTransvectionZero_injective M <| congrArg (fun a ↦ ((Additive.toMul a :
    ↥(Isometry.discriminantKernel (M.orthogonalSum hyperbolicPlane) ⊓
      (M.orthogonalSum hyperbolicPlane).specialOrthogonalGroup)) :
    Isometry (M.orthogonalSum hyperbolicPlane) (M.orthogonalSum hyperbolicPlane))) huv

/-- Bundled additive homomorphism sending `v : M.evenSubmodule` to `hyperbolicTransvectionOne M v`
inside `Additive (Õ(M ⊥ U) ⊓ SO(M ⊥ U))`. -/
noncomputable def hyperbolicTransvectionOneHom :
    M.evenSubmodule →+
      Additive (↥(Isometry.discriminantKernel (M.orthogonalSum hyperbolicPlane) ⊓
        (M.orthogonalSum hyperbolicPlane).specialOrthogonalGroup)) :=
  AddMonoidHom.mk' (fun v ↦ Additive.ofMul
    ⟨hyperbolicTransvectionOne M v,
      hyperbolicTransvectionOne_mem_discriminantKernel_inf_specialOrthogonalGroup M v⟩)
    fun u v ↦ Additive.toMul.injective (Subtype.ext (hyperbolicTransvectionOne_add M u v))

/-- Multiplicative subgroup value of `hyperbolicTransvectionOneHom`. -/
theorem hyperbolicTransvectionOneHom_def (v : M.evenSubmodule) :
    Additive.toMul (hyperbolicTransvectionOneHom M v) =
      ⟨hyperbolicTransvectionOne M v,
        hyperbolicTransvectionOne_mem_discriminantKernel_inf_specialOrthogonalGroup M v⟩ := rfl

@[simp] theorem coe_toMul_hyperbolicTransvectionOneHom (v : M.evenSubmodule) :
    ((Additive.toMul (hyperbolicTransvectionOneHom M v) :
      ↥(Isometry.discriminantKernel (M.orthogonalSum hyperbolicPlane) ⊓
        (M.orthogonalSum hyperbolicPlane).specialOrthogonalGroup)) :
      Isometry (M.orthogonalSum hyperbolicPlane) (M.orthogonalSum hyperbolicPlane)) =
      hyperbolicTransvectionOne M v := rfl

/-- The bundled homomorphism `hyperbolicTransvectionOneHom M` is injective. -/
theorem hyperbolicTransvectionOneHom_injective :
    Function.Injective (hyperbolicTransvectionOneHom M) := fun _ _ huv ↦
  hyperbolicTransvectionOne_injective M <| congrArg (fun a ↦ ((Additive.toMul a :
    ↥(Isometry.discriminantKernel (M.orthogonalSum hyperbolicPlane) ⊓
      (M.orthogonalSum hyperbolicPlane).specialOrthogonalGroup)) :
    Isometry (M.orthogonalSum hyperbolicPlane) (M.orthogonalSum hyperbolicPlane))) huv

section IsEven

variable {M}

/-- Every lattice vector of an even lattice `M` belongs to `M.evenSubmodule`. -/
theorem IsEven.mem_evenSubmodule (hM : M.IsEven) (v : M) : v ∈ M.evenSubmodule :=
  (M.mem_evenSubmodule_iff v).mpr ((M.even_integralNorm_iff v).mpr (hM.exists_norm_eq_two_mul v))

/-- First hyperbolic Eichler transvection `ψ₀(v)` for an arbitrary vector `v : M` of an even
lattice `M`. -/
noncomputable def IsEven.hyperbolicTransvectionZero (hM : M.IsEven) (v : M) :
    Isometry (M.orthogonalSum hyperbolicPlane) (M.orthogonalSum hyperbolicPlane) :=
  M.hyperbolicTransvectionZero ⟨v, hM.mem_evenSubmodule v⟩

/-- Specialization formula for `IsEven.hyperbolicTransvectionZero`. -/
theorem IsEven.hyperbolicTransvectionZero_def (hM : M.IsEven) (v : M) :
    hM.hyperbolicTransvectionZero v = M.hyperbolicTransvectionZero ⟨v, hM.mem_evenSubmodule v⟩ :=
  rfl

/-- Second hyperbolic Eichler transvection `ψ₁(v)` for an arbitrary vector `v : M` of an even
lattice `M`. -/
noncomputable def IsEven.hyperbolicTransvectionOne (hM : M.IsEven) (v : M) :
    Isometry (M.orthogonalSum hyperbolicPlane) (M.orthogonalSum hyperbolicPlane) :=
  M.hyperbolicTransvectionOne ⟨v, hM.mem_evenSubmodule v⟩

/-- Specialization formula for `IsEven.hyperbolicTransvectionOne`. -/
theorem IsEven.hyperbolicTransvectionOne_def (hM : M.IsEven) (v : M) :
    hM.hyperbolicTransvectionOne v = M.hyperbolicTransvectionOne ⟨v, hM.mem_evenSubmodule v⟩ :=
  rfl

@[simp] theorem IsEven.hyperbolicTransvectionZero_apply (hM : M.IsEven) (v : M)
    (p : W × (Fin 2 → ℚ)) :
    hM.hyperbolicTransvectionZero v p =
      (p.1 + p.2 1 • (v : W),
        ![p.2 0 - M.form p.1 v - ((M.integralNorm v / 2 : ℤ) : ℚ) * p.2 1, p.2 1]) :=
  M.hyperbolicTransvectionZero_apply ⟨v, hM.mem_evenSubmodule v⟩ p

@[simp] theorem IsEven.hyperbolicTransvectionOne_apply (hM : M.IsEven) (v : M)
    (p : W × (Fin 2 → ℚ)) :
    hM.hyperbolicTransvectionOne v p =
      (p.1 + p.2 0 • (v : W),
        ![p.2 0, p.2 1 - M.form p.1 v - ((M.integralNorm v / 2 : ℤ) : ℚ) * p.2 0]) :=
  M.hyperbolicTransvectionOne_apply ⟨v, hM.mem_evenSubmodule v⟩ p

/-- When `M` is even, `v ↦ hM.hyperbolicTransvectionZero v` is injective on `M`. -/
theorem IsEven.hyperbolicTransvectionZero_injective (hM : M.IsEven) :
    Function.Injective hM.hyperbolicTransvectionZero := fun _ _ huv ↦
  congrArg Subtype.val (M.hyperbolicTransvectionZero_injective huv)

/-- When `M` is even, `v ↦ hM.hyperbolicTransvectionOne v` is injective on `M`. -/
theorem IsEven.hyperbolicTransvectionOne_injective (hM : M.IsEven) :
    Function.Injective hM.hyperbolicTransvectionOne := fun _ _ huv ↦
  congrArg Subtype.val (M.hyperbolicTransvectionOne_injective huv)

/-- Bundled additive homomorphism `M →+ Additive (Õ(M ⊥ U) ⊓ SO(M ⊥ U))` sending `v` to `ψ₀(v)`
when `M` is even. -/
noncomputable def IsEven.hyperbolicTransvectionZeroHom (hM : M.IsEven) :
    M →+
      Additive (↥(Isometry.discriminantKernel (M.orthogonalSum hyperbolicPlane) ⊓
        (M.orthogonalSum hyperbolicPlane).specialOrthogonalGroup)) :=
  (M.hyperbolicTransvectionZeroHom).comp
    { toFun := fun v ↦ ⟨v, hM.mem_evenSubmodule v⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }

/-- Multiplicative subgroup value of `IsEven.hyperbolicTransvectionZeroHom`. -/
theorem IsEven.hyperbolicTransvectionZeroHom_def (hM : M.IsEven) (v : M) :
    Additive.toMul (hM.hyperbolicTransvectionZeroHom v) =
      ⟨hM.hyperbolicTransvectionZero v,
        M.hyperbolicTransvectionZero_mem_discriminantKernel_inf_specialOrthogonalGroup
          ⟨v, hM.mem_evenSubmodule v⟩⟩ := rfl

@[simp] theorem IsEven.coe_toMul_hyperbolicTransvectionZeroHom (hM : M.IsEven) (v : M) :
    ((Additive.toMul (hM.hyperbolicTransvectionZeroHom v) :
      ↥(Isometry.discriminantKernel (M.orthogonalSum hyperbolicPlane) ⊓
        (M.orthogonalSum hyperbolicPlane).specialOrthogonalGroup)) :
      Isometry (M.orthogonalSum hyperbolicPlane) (M.orthogonalSum hyperbolicPlane)) =
      hM.hyperbolicTransvectionZero v := rfl

/-- When `M` is even, `IsEven.hyperbolicTransvectionZeroHom` embeds `M` injectively into
`Õ(M ⊥ U) ⊓ SO(M ⊥ U)`. -/
theorem IsEven.hyperbolicTransvectionZeroHom_injective (hM : M.IsEven) :
    Function.Injective hM.hyperbolicTransvectionZeroHom :=
  (M.hyperbolicTransvectionZeroHom_injective).comp fun _ _ h ↦ congrArg Subtype.val h

/-- Bundled additive homomorphism `M →+ Additive (Õ(M ⊥ U) ⊓ SO(M ⊥ U))` sending `v` to `ψ₁(v)`
when `M` is even. -/
noncomputable def IsEven.hyperbolicTransvectionOneHom (hM : M.IsEven) :
    M →+
      Additive (↥(Isometry.discriminantKernel (M.orthogonalSum hyperbolicPlane) ⊓
        (M.orthogonalSum hyperbolicPlane).specialOrthogonalGroup)) :=
  (M.hyperbolicTransvectionOneHom).comp
    { toFun := fun v ↦ ⟨v, hM.mem_evenSubmodule v⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }

/-- Multiplicative subgroup value of `IsEven.hyperbolicTransvectionOneHom`. -/
theorem IsEven.hyperbolicTransvectionOneHom_def (hM : M.IsEven) (v : M) :
    Additive.toMul (hM.hyperbolicTransvectionOneHom v) =
      ⟨hM.hyperbolicTransvectionOne v,
        M.hyperbolicTransvectionOne_mem_discriminantKernel_inf_specialOrthogonalGroup
          ⟨v, hM.mem_evenSubmodule v⟩⟩ := rfl

@[simp] theorem IsEven.coe_toMul_hyperbolicTransvectionOneHom (hM : M.IsEven) (v : M) :
    ((Additive.toMul (hM.hyperbolicTransvectionOneHom v) :
      ↥(Isometry.discriminantKernel (M.orthogonalSum hyperbolicPlane) ⊓
        (M.orthogonalSum hyperbolicPlane).specialOrthogonalGroup)) :
      Isometry (M.orthogonalSum hyperbolicPlane) (M.orthogonalSum hyperbolicPlane)) =
      hM.hyperbolicTransvectionOne v := rfl

/-- When `M` is even, `IsEven.hyperbolicTransvectionOneHom` embeds `M` injectively into
`Õ(M ⊥ U) ⊓ SO(M ⊥ U)`. -/
theorem IsEven.hyperbolicTransvectionOneHom_injective (hM : M.IsEven) :
    Function.Injective hM.hyperbolicTransvectionOneHom :=
  (M.hyperbolicTransvectionOneHom_injective).comp fun _ _ h ↦ congrArg Subtype.val h

end IsEven

end HyperbolicTransvection

end TauCeti.IntegralLattice
