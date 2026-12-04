module

public import TauCeti.Analysis.Normed.Module.Finite.QuotientNorm
public import TauCeti.RingTheory.Affinoid.FiniteQuotient
public import TauCeti.RingTheory.Huber.ModuleTopology.NaturallyComplete
public import TauCeti.RingTheory.Huber.Normed

import TauCeti.RingTheory.Huber.FiniteModuleTopology
import TauCeti.RingTheory.Huber.ModuleTopology.Submodule
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Canonical Module Topology and Banach Quotient Norms on Finite Modules

Over a complete Hausdorff Noetherian Tate ring `A` — and in particular over any completely normed
affinoid `K`-algebra — every finite `A`-module `M` carries a canonical complete Hausdorff
first-countable nonarchimedean module topology (`moduleTopology A M`) without choosing a norm:
every `A`-submodule `S ≤ M` is closed and inherits `IsModuleTopology A S` as the subspace topology,
and every `A`-linear map into a finite `A`-module with its canonical topology is strict, inducing
`(M ⧸ ker u) ≃L[A] range u`. Over a completely normed affinoid `K`-algebra, every surjection
`p : (ι → A) →ₗ[A] M` out of a finite product realizes `moduleTopology A M` via the complete
ultrametric `K`-Banach quotient norm on `(ι → A) ⧸ ker p` (and transported directly onto `M`). All
results are proved under standard Lean axioms.

## Main declarations

* `Huber.IsTateRing.isNaturallyComplete_of_finite`,
  `Huber.IsTateRing.t2Space_of_isModuleTopology`,
  `Huber.IsTateRing.isClosed_submodule`,
  `Huber.IsTateRing.isModuleTopology_submodule`,
  `Huber.IsTateRing.isStrictMap_of_isModuleTopology`,
  `Huber.IsTateRing.quotKerContinuousLinearEquivRange`,
  `Huber.IsTateRing.quotKerContinuousLinearEquivRange_apply_mk`,
  `Huber.IsTateRing.quotKerContinuousLinearEquivRange_symm_apply`,
  `Huber.IsTateRing.toLinearEquiv_quotKerContinuousLinearEquivRange`.
* `IsAffinoidAlgebra.t2Space_moduleTopology`,
  `IsAffinoidAlgebra.isNaturallyComplete_of_finite`,
  `IsAffinoidAlgebra.isClosed_submodule`,
  `IsAffinoidAlgebra.isModuleTopology_submodule`,
  `IsAffinoidAlgebra.isStrictMap_of_isModuleTopology`,
  `IsAffinoidAlgebra.quotKerContinuousLinearEquivRange`,
  `IsAffinoidAlgebra.quotKerContinuousLinearEquivRange_apply_mk`,
  `IsAffinoidAlgebra.quotKerContinuousLinearEquivRange_symm_apply`,
  `IsAffinoidAlgebra.toLinearEquiv_quotKerContinuousLinearEquivRange`,
  `IsAffinoidAlgebra.isClosed_ker_pi`,
  `IsAffinoidAlgebra.quotKerNormedAddCommGroup`,
  `IsAffinoidAlgebra.quotKerNormedSpace`,
  `IsAffinoidAlgebra.completeSpace_and_isModuleTopology_quotKer`,
  `IsAffinoidAlgebra.quotKerContinuousLinearEquivOfSurjective`,
  `IsAffinoidAlgebra.quotKerContinuousLinearEquivOfSurjective_apply_mk`,
  `IsAffinoidAlgebra.quotKerContinuousLinearEquivOfSurjective_symm_apply`,
  `IsAffinoidAlgebra.finiteQuotientNormedSpace`,
  `IsAffinoidAlgebra.completeSpace_and_isModuleTopology_finiteQuotientNorm`.
-/

public section

open scoped Uniformity

namespace Huber

open TauCeti (completeSpace_moduleTopology firstCountableTopology_moduleTopology)
open TauCeti.Huber

section TateFiniteModule

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A]
  [T0Space A] [IsTopologicalRing A] [IsTateRing A] [IsNoetherianRing A]

section FiniteSource

variable {M : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M]

/-- Every finite module over a complete Hausdorff Noetherian Tate ring is naturally complete. -/
theorem IsTateRing.isNaturallyComplete_of_finite : IsNaturallyComplete A M := by
  have : (𝓤 A).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  exact isNaturallyComplete_iff_t2Space.mpr IsTateRing.t2Space_moduleTopology

variable [TopologicalSpace M] [IsModuleTopology A M]

include A in
/-- A finite module over a complete Hausdorff Noetherian Tate ring with `IsModuleTopology A M` is
Hausdorff. -/
theorem IsTateRing.t2Space_of_isModuleTopology : T2Space M :=
  eq_moduleTopology A M ▸ IsTateRing.t2Space_moduleTopology

/-- Every `A`-submodule of a finite `A`-module carrying `IsModuleTopology A M` over a complete
Hausdorff Noetherian Tate ring is closed. -/
theorem IsTateRing.isClosed_submodule (S : Submodule A M) : IsClosed (S : Set M) := by
  have : T2Space (M ⧸ S) := IsTateRing.t2Space_of_isModuleTopology (A := A)
  have : ContinuousAdd (M ⧸ S) := IsModuleTopology.toContinuousAdd A (M ⧸ S)
  convert (isClosed_singleton (x := (0 : M ⧸ S))).preimage
    (IsModuleTopology.continuous_of_linearMap S.mkQ) using 1
  ext x; simp [Submodule.Quotient.mk_eq_zero]

/-- The subspace topology on any `A`-submodule `S` of a finite `A`-module `M` carrying
`IsModuleTopology A M` over a complete Hausdorff Noetherian Tate ring is `IsModuleTopology A S`. -/
theorem IsTateRing.isModuleTopology_submodule (S : Submodule A M) : IsModuleTopology A S := by
  have hτ : ‹TopologicalSpace M› = moduleTopology A M := eq_moduleTopology A M
  let _ : IsTopologicalAddGroup M := IsModuleTopology.isTopologicalAddGroup A M
  let _ : UniformSpace M := IsTopologicalAddGroup.rightUniformSpace M
  have _ : IsUniformAddGroup M := isUniformAddGroup_of_addCommGroup
  have _ : FirstCountableTopology A :=
    have : (𝓤 A).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
    inferInstance
  have _ : CompleteSpace M := by subst hτ; exact completeSpace_moduleTopology
  have _ : FirstCountableTopology M := hτ ▸ firstCountableTopology_moduleTopology
  have _ : T2Space M := IsTateRing.t2Space_of_isModuleTopology (A := A)
  have _ : Module.Finite A S := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian S)
  exact S.isModuleTopology_of_apply_eq_zero (ContinuousLinearMap.id A M) fun _ _ h ↦ h

end FiniteSource

section LinearMap

variable {M M' : Type*} [AddCommGroup M] [Module A M] [TopologicalSpace M] [IsModuleTopology A M]
  [AddCommGroup M'] [Module A M'] [Module.Finite A M']
  [TopologicalSpace M'] [IsModuleTopology A M']

/-- Every `A`-linear map from an `A`-module with `IsModuleTopology A M` into a finite `A`-module
with `IsModuleTopology A M'` over a complete Hausdorff Noetherian Tate ring is strict. -/
theorem IsTateRing.isStrictMap_of_isModuleTopology (u : M →ₗ[A] M') : Topology.IsStrictMap u :=
  u.isStrictMap_of_isModuleTopology_range
    (IsTateRing.isModuleTopology_submodule (LinearMap.range u))

/-- Every `A`-linear map `u : M →ₗ[A] M'` from an `A`-module with `IsModuleTopology A M` into a
finite `A`-module with `IsModuleTopology A M'` over a complete Hausdorff Noetherian Tate ring
induces `(M ⧸ ker u) ≃L[A] range u`. -/
noncomputable def IsTateRing.quotKerContinuousLinearEquivRange (u : M →ₗ[A] M') :
    (M ⧸ LinearMap.ker u) ≃L[A] LinearMap.range u :=
  have := IsTateRing.isModuleTopology_submodule (LinearMap.range u)
  u.quotKerEquivRange.toContinuousLinearEquivOfIsModuleTopology

/-- Forward evaluation of `IsTateRing.quotKerContinuousLinearEquivRange u` on a quotient class. -/
@[simp, grind =]
theorem IsTateRing.quotKerContinuousLinearEquivRange_apply_mk (u : M →ₗ[A] M') (m : M) :
    IsTateRing.quotKerContinuousLinearEquivRange u (Submodule.Quotient.mk m) =
      ⟨u m, LinearMap.mem_range_self u m⟩ := by
  simp only [IsTateRing.quotKerContinuousLinearEquivRange,
    LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology]
  exact Subtype.ext (by simp)

/-- Inverse evaluation of `IsTateRing.quotKerContinuousLinearEquivRange u` on an image element. -/
@[simp, grind =]
theorem IsTateRing.quotKerContinuousLinearEquivRange_symm_apply (u : M →ₗ[A] M') (m : M) :
    (IsTateRing.quotKerContinuousLinearEquivRange u).symm ⟨u m, LinearMap.mem_range_self u m⟩ =
      Submodule.Quotient.mk m :=
  (IsTateRing.quotKerContinuousLinearEquivRange u).symm_apply_eq.mpr
    (IsTateRing.quotKerContinuousLinearEquivRange_apply_mk u m).symm

/-- The underlying linear equivalence of `IsTateRing.quotKerContinuousLinearEquivRange u` is
`u.quotKerEquivRange`. -/
@[simp, grind =]
theorem IsTateRing.toLinearEquiv_quotKerContinuousLinearEquivRange (u : M →ₗ[A] M') :
    (IsTateRing.quotKerContinuousLinearEquivRange u).toLinearEquiv = u.quotKerEquivRange := by
  simp [IsTateRing.quotKerContinuousLinearEquivRange]

end LinearMap

end TateFiniteModule

end Huber

namespace IsAffinoidAlgebra

open TauCeti (IsAffinoidAlgebra)
open TauCeti.Huber (IsNaturallyComplete)

section FiniteModuleTopology

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]

section FiniteSource

variable {M : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M]

/-- Over a completely normed affinoid `K`-algebra `A`, `moduleTopology A M` is Hausdorff on any
finite `A`-module `M`. -/
theorem t2Space_moduleTopology (hA : IsAffinoidAlgebra K A) : @T2Space M (moduleTopology A M) :=
  have := hA.isNoetherianRing
  have := TauCeti.Huber.IsTateRing.of_normedAlgebra K A
  TauCeti.Huber.IsTateRing.t2Space_moduleTopology

/-- Every finite module over a completely normed affinoid `K`-algebra `A` is naturally complete. -/
theorem isNaturallyComplete_of_finite (hA : IsAffinoidAlgebra K A) :
    IsNaturallyComplete A M :=
  have := hA.isNoetherianRing
  have := TauCeti.Huber.IsTateRing.of_normedAlgebra K A
  Huber.IsTateRing.isNaturallyComplete_of_finite

variable [TopologicalSpace M] [IsModuleTopology A M]

/-- Every `A`-submodule of a finite `A`-module with `IsModuleTopology A M` over a completely normed
affinoid `K`-algebra `A` is closed. -/
theorem isClosed_submodule (hA : IsAffinoidAlgebra K A) (S : Submodule A M) :
    IsClosed (S : Set M) :=
  have := hA.isNoetherianRing
  have := TauCeti.Huber.IsTateRing.of_normedAlgebra K A
  Huber.IsTateRing.isClosed_submodule S

/-- The subspace topology on any `A`-submodule `S` of a finite `A`-module `M` carrying
`IsModuleTopology A M` over a completely normed affinoid `K`-algebra `A` is `IsModuleTopology A S`.
-/
theorem isModuleTopology_submodule (hA : IsAffinoidAlgebra K A) (S : Submodule A M) :
    IsModuleTopology A S :=
  have := hA.isNoetherianRing
  have := TauCeti.Huber.IsTateRing.of_normedAlgebra K A
  Huber.IsTateRing.isModuleTopology_submodule S

end FiniteSource

section LinearMap

variable {M M' : Type*} [AddCommGroup M] [Module A M] [TopologicalSpace M] [IsModuleTopology A M]
  [AddCommGroup M'] [Module A M'] [Module.Finite A M']
  [TopologicalSpace M'] [IsModuleTopology A M']

/-- Every `A`-linear map from an `A`-module with `IsModuleTopology A M` into a finite `A`-module
with `IsModuleTopology A M'` over a completely normed affinoid `K`-algebra `A` is strict. -/
theorem isStrictMap_of_isModuleTopology (hA : IsAffinoidAlgebra K A) (u : M →ₗ[A] M') :
    Topology.IsStrictMap u :=
  have := hA.isNoetherianRing
  have := TauCeti.Huber.IsTateRing.of_normedAlgebra K A
  Huber.IsTateRing.isStrictMap_of_isModuleTopology u

/-- Every `A`-linear map `u : M →ₗ[A] M'` from an `A`-module with `IsModuleTopology A M` into a
finite `A`-module with `IsModuleTopology A M'` over a completely normed affinoid `K`-algebra `A`
induces `(M ⧸ ker u) ≃L[A] range u`. -/
noncomputable def quotKerContinuousLinearEquivRange (hA : IsAffinoidAlgebra K A)
    (u : M →ₗ[A] M') : (M ⧸ LinearMap.ker u) ≃L[A] LinearMap.range u :=
  have := hA.isNoetherianRing
  have := TauCeti.Huber.IsTateRing.of_normedAlgebra K A
  Huber.IsTateRing.quotKerContinuousLinearEquivRange u

/-- Forward evaluation of `IsAffinoidAlgebra.quotKerContinuousLinearEquivRange` on a quotient
class. -/
@[simp, grind =]
theorem quotKerContinuousLinearEquivRange_apply_mk (hA : IsAffinoidAlgebra K A)
    (u : M →ₗ[A] M') (m : M) :
    quotKerContinuousLinearEquivRange hA u (Submodule.Quotient.mk m) =
      ⟨u m, LinearMap.mem_range_self u m⟩ := by
  have := hA.isNoetherianRing
  have := TauCeti.Huber.IsTateRing.of_normedAlgebra K A
  exact Huber.IsTateRing.quotKerContinuousLinearEquivRange_apply_mk u m

/-- Inverse evaluation of `IsAffinoidAlgebra.quotKerContinuousLinearEquivRange` on an image
element. -/
@[simp, grind =]
theorem quotKerContinuousLinearEquivRange_symm_apply (hA : IsAffinoidAlgebra K A)
    (u : M →ₗ[A] M') (m : M) :
    (quotKerContinuousLinearEquivRange hA u).symm ⟨u m, LinearMap.mem_range_self u m⟩ =
      Submodule.Quotient.mk m :=
  (quotKerContinuousLinearEquivRange hA u).symm_apply_eq.mpr
    (quotKerContinuousLinearEquivRange_apply_mk hA u m).symm

/-- The underlying linear equivalence of `IsAffinoidAlgebra.quotKerContinuousLinearEquivRange hA u`
is `u.quotKerEquivRange`. -/
@[simp, grind =]
theorem toLinearEquiv_quotKerContinuousLinearEquivRange (hA : IsAffinoidAlgebra K A)
    (u : M →ₗ[A] M') :
    (quotKerContinuousLinearEquivRange hA u).toLinearEquiv = u.quotKerEquivRange := by
  simp [quotKerContinuousLinearEquivRange]

end LinearMap

end FiniteModuleTopology

section BanachQuotientNorm

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
  {M : Type*} [AddCommGroup M] [Module A M]

/-- Over a completely normed affinoid `K`-algebra `A`, the kernel of any `p : (ι → A) →ₗ[A] M` out
of a finite product `ι → A` is closed for the product topology. -/
theorem isClosed_ker_pi {ι : Type*} [Finite ι] (hA : IsAffinoidAlgebra K A)
    (p : (ι → A) →ₗ[A] M) : IsClosed (LinearMap.ker p : Set (ι → A)) :=
  isClosed_submodule hA (LinearMap.ker p)

variable {ι : Type*} [Fintype ι]

/-- The complete ultrametric Banach quotient norm on `(ι → A) ⧸ ker p` (in particular
`(Fin n → A) ⧸ ker p`) over a completely normed affinoid `K`-algebra `A`. -/
@[expose, instance_reducible]
noncomputable def quotKerNormedAddCommGroup (hA : IsAffinoidAlgebra K A) (p : (ι → A) →ₗ[A] M) :
    NormedAddCommGroup ((ι → A) ⧸ LinearMap.ker p) :=
  have : IsClosed (LinearMap.ker p : Set (ι → A)) := isClosed_ker_pi hA p
  Submodule.Quotient.normedAddCommGroup (LinearMap.ker p)

/-- Equipped with `quotKerNormedAddCommGroup`, `(ι → A) ⧸ ker p` is a normed `K`-vector space. -/
@[instance_reducible]
noncomputable def quotKerNormedSpace (hA : IsAffinoidAlgebra K A) (p : (ι → A) →ₗ[A] M) :
    @NormedSpace K ((ι → A) ⧸ LinearMap.ker p) _
      (quotKerNormedAddCommGroup hA p).toSeminormedAddCommGroup :=
  let _ := quotKerNormedAddCommGroup hA p
  inferInstance

/-- Completeness, ultrametricity, contractive `A`-action, and `IsModuleTopology A` of the Banach
quotient norm `quotKerNormedAddCommGroup` on `(ι → A) ⧸ ker p`. -/
theorem completeSpace_and_isModuleTopology_quotKer (hA : IsAffinoidAlgebra K A)
    (p : (ι → A) →ₗ[A] M) :
    let _instQ : NormedAddCommGroup ((ι → A) ⧸ LinearMap.ker p) := quotKerNormedAddCommGroup hA p
    CompleteSpace ((ι → A) ⧸ LinearMap.ker p) ∧
      IsUltrametricDist ((ι → A) ⧸ LinearMap.ker p) ∧
      IsBoundedSMul A ((ι → A) ⧸ LinearMap.ker p) ∧
      IsModuleTopology A ((ι → A) ⧸ LinearMap.ker p) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- **Banach quotient-norm realization (`((ι → A) ⧸ ker p) ≃L[A] M`).** For any surjective
`p : (ι → A) →ₗ[A] M` (in particular `p : (Fin n → A) →ₗ[A] M`) onto `M` with `IsModuleTopology A M`
over a completely normed affinoid `K`-algebra `A`, the Banach quotient `(ι → A) ⧸ ker p` is
topologically `A`-linearly isomorphic to `M`. -/
noncomputable def quotKerContinuousLinearEquivOfSurjective (hA : IsAffinoidAlgebra K A)
    [TopologicalSpace M] [IsModuleTopology A M] (p : (ι → A) →ₗ[A] M)
    (hp : Function.Surjective p) :
    @ContinuousLinearEquiv A A _ _ (RingHom.id A) (RingHom.id A) _ _
      ((ι → A) ⧸ LinearMap.ker p)
      (quotKerNormedAddCommGroup hA p).toUniformSpace.toTopologicalSpace _
      M ‹TopologicalSpace M› _ _ _ :=
  let _ := quotKerNormedAddCommGroup hA p
  p.quotKerContinuousLinearEquivOfSurjective hp

/-- Forward evaluation of `IsAffinoidAlgebra.quotKerContinuousLinearEquivOfSurjective hA p hp` on a
quotient class. -/
@[simp, grind =]
theorem quotKerContinuousLinearEquivOfSurjective_apply_mk (hA : IsAffinoidAlgebra K A)
    [TopologicalSpace M] [IsModuleTopology A M] (p : (ι → A) →ₗ[A] M)
    (hp : Function.Surjective p) (x : ι → A) :
    quotKerContinuousLinearEquivOfSurjective hA p hp (Submodule.Quotient.mk x) = p x := by
  let _ := quotKerNormedAddCommGroup hA p
  exact p.quotKerContinuousLinearEquivOfSurjective_apply_mk hp x

/-- Inverse evaluation of `IsAffinoidAlgebra.quotKerContinuousLinearEquivOfSurjective hA p hp` on
`p x`. -/
@[simp, grind =]
theorem quotKerContinuousLinearEquivOfSurjective_symm_apply (hA : IsAffinoidAlgebra K A)
    [TopologicalSpace M] [IsModuleTopology A M] (p : (ι → A) →ₗ[A] M)
    (hp : Function.Surjective p) (x : ι → A) :
    (quotKerContinuousLinearEquivOfSurjective hA p hp).symm (p x) = Submodule.Quotient.mk x := by
  let _ := quotKerNormedAddCommGroup hA p
  exact p.quotKerContinuousLinearEquivOfSurjective_symm_apply hp x

/-- Over a completely normed affinoid `K`-algebra `A`, for any `A`-module `M` forming a scalar
tower over `K` and `A` and any surjective `A`-linear presentation `p : (ι → A) →ₗ[A] M` out of a
finite product `ι → A`, the transported quotient norm `p.finiteQuotientNorm hp` makes `M` itself a
normed `K`-vector space. -/
@[instance_reducible]
noncomputable def finiteQuotientNormedSpace (hA : IsAffinoidAlgebra K A)
    [Module K M] [IsScalarTower K A M] (p : (ι → A) →ₗ[A] M) (hp : Function.Surjective p) :
    have := hA.isNoetherianRing
    have := TauCeti.Huber.IsTateRing.of_normedAlgebra K A
    @NormedSpace K M _ (p.finiteQuotientNorm hp).toSeminormedAddCommGroup := by
  have := hA.isNoetherianRing
  have := TauCeti.Huber.IsTateRing.of_normedAlgebra K A
  let _ : NormedAddCommGroup ((ι → A) ⧸ LinearMap.ker p) := quotKerNormedAddCommGroup hA p
  let _ : NormedSpace K ((ι → A) ⧸ LinearMap.ker p) := quotKerNormedSpace hA p
  let _ : NormedAddCommGroup M := (p.finiteQuotientNorm hp).toNormedAddCommGroup
  let e := p.finiteQuotientNormEquiv hp
  exact
    { norm_smul_le c m := by
        have hsmul : e (c • m) = c • e m := by
          rw [← algebraMap_smul A c m, map_smul, algebraMap_smul]
        simpa only [← e.norm_map, hsmul] using norm_smul_le c (e m) }

/-- Completeness, ultrametricity, contractive `A`-action, and `IsModuleTopology A M` of the
transported quotient norm `p.finiteQuotientNorm hp` directly on `M`. -/
theorem completeSpace_and_isModuleTopology_finiteQuotientNorm (hA : IsAffinoidAlgebra K A)
    (p : (ι → A) →ₗ[A] M) (hp : Function.Surjective p) :
    have := hA.isNoetherianRing
    have := TauCeti.Huber.IsTateRing.of_normedAlgebra K A
    let _instM : NormedAddCommGroup M := (p.finiteQuotientNorm hp).toNormedAddCommGroup
    CompleteSpace M ∧ IsUltrametricDist M ∧ IsBoundedSMul A M ∧ IsModuleTopology A M := by
  have := hA.isNoetherianRing
  have := TauCeti.Huber.IsTateRing.of_normedAlgebra K A
  exact ⟨p.completeSpace_finiteQuotientNorm hp, p.isUltrametricDist_finiteQuotientNorm hp,
    p.isBoundedSMul_finiteQuotientNorm hp, p.isModuleTopology_finiteQuotientNorm hp⟩

end BanachQuotientNorm

end IsAffinoidAlgebra

end
