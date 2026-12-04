module

public import PaperLib.AlgebraicGeometry.Rigid.Space
public import PaperLib.RingTheory.Dagger.CompletionAdjunction

import Mathlib.Algebra.DualNumber
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# Tate Acyclicity, Rigid-Analytic Varieties, and Grosse–Klönne Overconvergent Dagger Spaces

Develops the geometric interface over a complete nontrivially normed ultrametric field `K`
connecting Tate's sheaf acyclicity on strong affinoid Grothendieck `G`-topologies, quasi-compact
and reduced rigid-analytic varieties, and Grosse–Klönne overconvergent affinoid dagger spaces and
their rigidification functor into `TauCeti.LocallyGRingedSpace K`, proved under standard Lean
axioms:

1. **Tate acyclicity & quasi-compact / reduced rigid-analytic varieties
   (`PaperLib.AlgebraicGeometry.RigidAnalytic`)**:
   - Exposes Tate's acyclicity sheaf theorem for structure presheaves and finite-module presheaves
     on the strong affinoid Grothendieck `G`-topology (`tate_structure_isSheaf`,
     `tate_module_isSheaf`, `tate_global_sections_algEquiv`, `tate_global_module_linearEquiv`).
   - Introduces `IsQuasiCompactRigidSpace` (finite admissible affinoid covers),
     `IsReducedAffinoidSpace` (affinoid spaces with reduced coordinate rings), and
     `IsRigidAnalyticVariety` (locally reduced rigid-analytic spaces), proving isomorphism
     invariance, inclusion hierarchies, and reducedness criteria on `TauCeti.affinoidSpace K A`.
2. **Grosse–Klönne overconvergent dagger spectra, admissible opens, and rigidification
   (`PaperLib.AlgebraicGeometry.DaggerSpace`)**:
   - Packages the canonical classical-point equivalence
     `daggerCompletionPointEquiv : MaximalSpectrum (completion K A) ≃ MaximalSpectrum A`, point-norm
     preservation, and naturality under `K`-dagger algebra homomorphisms.
   - Defines strongly admissible overconvergent subsets `IsDaggerStrongOpen K A` of
     `MaximalSpectrum A` and establishes closure under empty, universe, binary intersection, and
     functorial preimage.
   - Constructs Grosse–Klönne's rigidification `daggerRigidification K A` (`Sp(Â)`), contravariant
     functoriality `daggerRigidificationMap`, isomorphism transport `daggerRigidificationIso`, the
     universal rigidification adjunction
     `daggerRigidificationHomEquiv : (affinoidSpace K B ⟶ daggerRigidification K A) ≃ (A →ₐ[K] B)`,
     faithfulness when `toCompletion K B` is injective, and concrete `ℚ_[p]` Monsky–Washnitzer vs
     dual-number separation theorems.

## Main declarations

* `PaperLib.AlgebraicGeometry.RigidAnalytic.tate_structure_isSheaf`,
  `PaperLib.AlgebraicGeometry.RigidAnalytic.tate_module_isSheaf`,
  `PaperLib.AlgebraicGeometry.RigidAnalytic.IsQuasiCompactRigidSpace`,
  `PaperLib.AlgebraicGeometry.RigidAnalytic.IsReducedAffinoidSpace`,
  `PaperLib.AlgebraicGeometry.RigidAnalytic.IsRigidAnalyticVariety`
* `PaperLib.AlgebraicGeometry.DaggerSpace.daggerCompletionPointEquiv`,
  `PaperLib.AlgebraicGeometry.DaggerSpace.IsDaggerStrongOpen`,
  `PaperLib.AlgebraicGeometry.DaggerSpace.daggerRigidification`,
  `PaperLib.AlgebraicGeometry.DaggerSpace.daggerRigidificationMap`,
  `PaperLib.AlgebraicGeometry.DaggerSpace.daggerRigidificationIso`,
  `PaperLib.AlgebraicGeometry.DaggerSpace.daggerRigidificationHomEquiv`, and
`PaperLib.AlgebraicGeometry.DaggerSpace.daggerRigidificationMap_injective_of_toCompletion_injective`
* `PaperLib.AlgebraicGeometry.DaggerSpace.washnitzer_padic_rigidification_separation` and
`PaperLib.AlgebraicGeometry.DaggerSpace.not_isReducedAffinoidSpace_daggerRigidification_dualNumber`
-/

public section

open CategoryTheory Opposite DualNumber

namespace PaperLib.AlgebraicGeometry

universe u

private lemma isReduced_of_ringEquiv {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S)
    [IsReduced R] : IsReduced S :=
  ⟨fun s ⟨n, hn⟩ ↦ by
    apply e.symm.injective
    rw [map_zero]
    exact IsReduced.eq_zero (e.symm s) ⟨n, by rw [← map_pow, hn, map_zero]⟩⟩

/-! ### 1. Tate Acyclicity and Quasi-Compact / Reduced Rigid-Analytic Varieties -/

namespace RigidAnalytic

section TateAcyclicity

variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (A : Type u) [CommRing A] [Algebra K A] [Fact (TauCeti.IsAffinoidAlgebra K A)]

/-- **Tate's Acyclicity Theorem (Structure Sheaf)**: for every affinoid `K`-algebra `A`, the strong
rational-affinoid structure presheaf on `MaximalSpectrum A` satisfies the Grothendieck sheaf
condition for `strongGTopology`. -/
theorem tate_structure_isSheaf :
    Presheaf.IsSheaf
      (TauCeti.RationalSubdomain.strongGTopology (K := K) (A := A)).grothendieckTopology
      (TauCeti.RationalSubdomain.strongStructureSheaf (K := K) (A := A)).obj :=
  (TauCeti.RationalSubdomain.strongStructureSheaf (K := K) (A := A)).property

/-- **Tate's Acyclicity Theorem (Associated Modules)**: for every module `M` over an affinoid
`K`-algebra `A`, the associated module presheaf satisfies the Grothendieck sheaf condition for
`strongGTopology`. -/
theorem tate_module_isSheaf (M : Type u) [AddCommGroup M] [Module A M] :
    Presheaf.IsSheaf
      (TauCeti.RationalSubdomain.strongGTopology (K := K) (A := A)).grothendieckTopology
      (TauCeti.RationalSubdomain.strongModuleSheaf (K := K) (A := A) M).obj :=
  (TauCeti.RationalSubdomain.strongModuleSheaf (K := K) (A := A) M).property

/-- Global sections of the strong affinoid structure sheaf recover `A` canonically as a
`K`-algebra. -/
@[expose] noncomputable def tateGlobalSectionsAlgEquiv :
    ((TauCeti.affinoidSpace K A).toGRingedSpace.sheaf.obj.obj (op ⊤) : Type u) ≃ₐ[K] A :=
  TauCeti.affinoidSpaceGlobalSectionsAlgEquiv K A

/-- Global sections of the strong module sheaf associated to an `A`-module `M` recover `M`
canonically as an `A`-module. -/
@[expose] noncomputable def tateGlobalModuleLinearEquiv (M : Type u) [AddCommGroup M] [Module A M] :
    ((TauCeti.RationalSubdomain.strongModuleSheaf (K := K) (A := A) M).obj.obj (op ⊤) :
      Type u) ≃ₗ[A] M :=
  TauCeti.RationalSubdomain.strongGlobalModuleSectionsLinearEquiv M

end TateAcyclicity

section QuasiCompactAndVarieties

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- A locally `G`-ringed space `X` over `K` is a *quasi-compact rigid-analytic space* if its top
open admits a finite admissible cover by affinoid open subspaces. -/
def IsQuasiCompactRigidSpace (X : TauCeti.LocallyGRingedSpace.{u, u} K) : Prop :=
  ∃ S : Set X.Opens, S.Finite ∧ X.gTopology.Covers ⊤ S ∧
    ∀ U ∈ S, TauCeti.IsAffinoidSpace (X.restrict U)

/-- Explicit definition of `IsQuasiCompactRigidSpace`. -/
theorem isQuasiCompactRigidSpace_def (X : TauCeti.LocallyGRingedSpace.{u, u} K) :
    IsQuasiCompactRigidSpace X ↔
      ∃ S : Set X.Opens, S.Finite ∧ X.gTopology.Covers ⊤ S ∧
        ∀ U ∈ S, TauCeti.IsAffinoidSpace (X.restrict U) :=
  Iff.rfl

/-- Unfolding equivalence for `IsQuasiCompactRigidSpace`. -/
@[grind =]
theorem isQuasiCompactRigidSpace_iff (X : TauCeti.LocallyGRingedSpace.{u, u} K) :
    IsQuasiCompactRigidSpace X ↔
      ∃ S : Set X.Opens, S.Finite ∧ X.gTopology.Covers ⊤ S ∧
        ∀ U ∈ S, TauCeti.IsAffinoidSpace (X.restrict U) :=
  Iff.rfl

/-- Every quasi-compact rigid-analytic space is a classical rigid-analytic space. -/
theorem IsQuasiCompactRigidSpace.isRigidAnalyticSpace {X : TauCeti.LocallyGRingedSpace.{u, u} K}
    (hX : IsQuasiCompactRigidSpace X) :
    TauCeti.IsRigidAnalyticSpace X := by
  obtain ⟨S, -, hcov, haff⟩ := hX
  exact (TauCeti.isRigidAnalyticSpace_def X).mpr ⟨S, hcov, haff⟩

/-- Every affinoid space over `K` is a quasi-compact rigid-analytic space over `K`. -/
theorem IsQuasiCompactRigidSpace.of_isAffinoidSpace {X : TauCeti.LocallyGRingedSpace.{u, u} K}
    (hX : TauCeti.IsAffinoidSpace X) :
    IsQuasiCompactRigidSpace X :=
  ⟨{⊤}, Set.finite_singleton ⊤, X.gTopology.identity ⊤, fun U hU ↦ by
    rw [Set.mem_singleton_iff] at hU; subst hU
    exact hX.of_iso (TauCeti.LocallyGRingedSpace.restrictTopIso X)⟩

/-- Every `TauCeti.affinoidSpace K A` is a quasi-compact rigid-analytic space. -/
theorem isQuasiCompactRigidSpace_affinoidSpace (A : Type u) [CommRing A] [Algebra K A]
    [Fact (TauCeti.IsAffinoidAlgebra K A)] :
    IsQuasiCompactRigidSpace (TauCeti.affinoidSpace K A) :=
  .of_isAffinoidSpace (TauCeti.isAffinoidSpace_affinoidSpace A)

/-- Quasi-compactness of rigid-analytic spaces is preserved under isomorphism in
`LocallyGRingedSpace K`. -/
theorem IsQuasiCompactRigidSpace.of_iso {X Y : TauCeti.LocallyGRingedSpace.{u, u} K}
    (hX : IsQuasiCompactRigidSpace X) (e : Y ≅ X) :
    IsQuasiCompactRigidSpace Y := by
  obtain ⟨S, hfin, hcov, haff⟩ := hX
  refine ⟨e.hom.toHom.base.comap '' S, hfin.image _, ?_, ?_⟩
  · have hcov' := e.hom.toHom.base.covers_comap hcov
    rwa [e.hom.toHom.base.comap_top] at hcov'
  · rintro _ ⟨U, hU, rfl⟩
    exact (haff U hU).of_iso (TauCeti.LocallyGRingedSpace.restrictComapIsoOfIso e U)

/-- Isomorphic locally `G`-ringed spaces over `K` are simultaneously quasi-compact rigid spaces or
not. -/
theorem isQuasiCompactRigidSpace_iff_of_iso {X Y : TauCeti.LocallyGRingedSpace.{u, u} K}
    (e : X ≅ Y) :
    IsQuasiCompactRigidSpace X ↔ IsQuasiCompactRigidSpace Y :=
  ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩

/-- A locally `G`-ringed space `X` over `K` is a *reduced affinoid space* if `X` is affinoid and
its `K`-algebra of global sections is reduced (`IsReduced`). -/
def IsReducedAffinoidSpace (X : TauCeti.LocallyGRingedSpace.{u, u} K) : Prop :=
  TauCeti.IsAffinoidSpace X ∧ IsReduced (X.toGRingedSpace.sheaf.obj.obj (op ⊤) : Type u)

/-- Explicit definition of `IsReducedAffinoidSpace`. -/
theorem isReducedAffinoidSpace_def (X : TauCeti.LocallyGRingedSpace.{u, u} K) :
    IsReducedAffinoidSpace X ↔
      TauCeti.IsAffinoidSpace X ∧ IsReduced (X.toGRingedSpace.sheaf.obj.obj (op ⊤) : Type u) :=
  Iff.rfl

/-- `affinoidSpace K A` is a reduced affinoid space if and only if the affinoid algebra `A` is
reduced. -/
@[simp, grind =]
theorem isReducedAffinoidSpace_affinoidSpace_iff (A : Type u) [CommRing A] [Algebra K A]
    [Fact (TauCeti.IsAffinoidAlgebra K A)] :
    IsReducedAffinoidSpace (TauCeti.affinoidSpace K A) ↔ IsReduced A := by
  rw [isReducedAffinoidSpace_def]
  refine ⟨fun ⟨_, hred⟩ ↦ ?_, fun hred ↦ ⟨TauCeti.isAffinoidSpace_affinoidSpace A, ?_⟩⟩
  · exact @isReduced_of_ringEquiv _ _ _ _
      (TauCeti.affinoidSpaceGlobalSectionsAlgEquiv K A).toRingEquiv hred
  · exact @isReduced_of_ringEquiv _ _ _ _
      (TauCeti.affinoidSpaceGlobalSectionsAlgEquiv K A).symm.toRingEquiv hred

/-- Being a reduced affinoid space is invariant under isomorphism in `LocallyGRingedSpace K`. -/
theorem IsReducedAffinoidSpace.of_iso {X Y : TauCeti.LocallyGRingedSpace.{u, u} K}
    (hX : IsReducedAffinoidSpace X) (e : Y ≅ X) :
    IsReducedAffinoidSpace Y :=
  ⟨hX.1.of_iso e,
    @isReduced_of_ringEquiv _ _ _ _
      (TauCeti.LocallyGRingedSpace.globalSectionsAlgEquivOfIso e).toRingEquiv hX.2⟩

/-- Isomorphism invariance equivalence for `IsReducedAffinoidSpace`. -/
theorem isReducedAffinoidSpace_iff_of_iso {X Y : TauCeti.LocallyGRingedSpace.{u, u} K}
    (e : X ≅ Y) :
    IsReducedAffinoidSpace X ↔ IsReducedAffinoidSpace Y :=
  ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩

/-- A locally `G`-ringed space `X` over `K` is a *rigid-analytic variety* (reduced rigid-analytic
space in the sense of Bosch–Güntzer–Remmert §9.3) if it admits an admissible cover by reduced
affinoid open subspaces. -/
def IsRigidAnalyticVariety (X : TauCeti.LocallyGRingedSpace.{u, u} K) : Prop :=
  ∃ S : Set X.Opens, X.gTopology.Covers ⊤ S ∧ ∀ U ∈ S, IsReducedAffinoidSpace (X.restrict U)

/-- Explicit definition of `IsRigidAnalyticVariety`. -/
theorem isRigidAnalyticVariety_def (X : TauCeti.LocallyGRingedSpace.{u, u} K) :
    IsRigidAnalyticVariety X ↔
      ∃ S : Set X.Opens, X.gTopology.Covers ⊤ S ∧
        ∀ U ∈ S, IsReducedAffinoidSpace (X.restrict U) :=
  Iff.rfl

/-- Every reduced affinoid space is a rigid-analytic variety. -/
theorem IsRigidAnalyticVariety.of_isReducedAffinoidSpace
    {X : TauCeti.LocallyGRingedSpace.{u, u} K} (hX : IsReducedAffinoidSpace X) :
    IsRigidAnalyticVariety X :=
  ⟨{⊤}, X.gTopology.identity ⊤, fun U hU ↦ by
    rw [Set.mem_singleton_iff] at hU; subst hU
    exact hX.of_iso (TauCeti.LocallyGRingedSpace.restrictTopIso X)⟩

/-- Every rigid-analytic variety is a classical rigid-analytic space. -/
theorem IsRigidAnalyticVariety.isRigidAnalyticSpace {X : TauCeti.LocallyGRingedSpace.{u, u} K}
    (hX : IsRigidAnalyticVariety X) :
    TauCeti.IsRigidAnalyticSpace X :=
  let ⟨S, hcov, hred⟩ := hX
  (TauCeti.isRigidAnalyticSpace_def X).mpr ⟨S, hcov, fun U hU ↦ (hred U hU).1⟩

/-- Being a rigid-analytic variety is invariant under isomorphism in `LocallyGRingedSpace K`. -/
theorem IsRigidAnalyticVariety.of_iso {X Y : TauCeti.LocallyGRingedSpace.{u, u} K}
    (hX : IsRigidAnalyticVariety X) (e : Y ≅ X) :
    IsRigidAnalyticVariety Y := by
  obtain ⟨S, hcov, hred⟩ := hX
  refine ⟨e.hom.toHom.base.comap '' S, ?_, ?_⟩
  · have hcov' := e.hom.toHom.base.covers_comap hcov
    rwa [e.hom.toHom.base.comap_top] at hcov'
  · rintro _ ⟨U, hU, rfl⟩
    exact (hred U hU).of_iso (TauCeti.LocallyGRingedSpace.restrictComapIsoOfIso e U)

/-- Isomorphism invariance equivalence for `IsRigidAnalyticVariety`. -/
theorem isRigidAnalyticVariety_iff_of_iso {X Y : TauCeti.LocallyGRingedSpace.{u, u} K}
    (e : X ≅ Y) :
    IsRigidAnalyticVariety X ↔ IsRigidAnalyticVariety Y :=
  ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩

/-- The one-point rational-function locally `G`-ringed space `TauCeti.ratFuncPointSpace K` is *not*
a rigid-analytic variety over `K`. -/
theorem not_isRigidAnalyticVariety_ratFuncPointSpace :
    ¬ IsRigidAnalyticVariety (TauCeti.ratFuncPointSpace K) :=
  fun h ↦ TauCeti.not_isRigidAnalyticSpace_ratFuncPointSpace K h.isRigidAnalyticSpace

end QuasiCompactAndVarieties

end RigidAnalytic

/-! ### 2. Grosse–Klönne Overconvergent Dagger Spectra and Rigidification -/

namespace DaggerSpace

section DaggerSpectrumAndRigidification

variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (A : Type u) [CommRing A] [Algebra K A] [TauCeti.Dagger.IsDaggerAlgebra K A]

/-- Canonical Grosse–Klönne bijection `MaximalSpectrum (completion K A) ≃ MaximalSpectrum A`
identifying the classical points of the affinoid completion `Â` with the classical points of the
overconvergent `K`-dagger algebra `A` along `toCompletion K A`. -/
@[expose] noncomputable def daggerCompletionPointEquiv :
    MaximalSpectrum (TauCeti.Dagger.completion K A) ≃ MaximalSpectrum A :=
  Equiv.ofBijective
    (TauCeti.Dagger.isAffinoidAlgebra_completion.maximalSpectrumComap
      (TauCeti.Dagger.toCompletion K A))
    TauCeti.Dagger.maximalSpectrumComap_toCompletion_bijective

/-- Forward evaluation of `daggerCompletionPointEquiv K A` is contraction along `toCompletion K A`.
-/
@[simp, grind =]
theorem daggerCompletionPointEquiv_apply
    (x : MaximalSpectrum (TauCeti.Dagger.completion K A)) :
    daggerCompletionPointEquiv K A x =
      TauCeti.Dagger.isAffinoidAlgebra_completion.maximalSpectrumComap
        (TauCeti.Dagger.toCompletion K A) x :=
  rfl

/-- Underlying maximal ideal of `daggerCompletionPointEquiv K A x`. -/
@[grind =]
theorem daggerCompletionPointEquiv_asIdeal
    (x : MaximalSpectrum (TauCeti.Dagger.completion K A)) :
    (daggerCompletionPointEquiv K A x).asIdeal =
      x.asIdeal.comap (TauCeti.Dagger.toCompletion K A) :=
  TauCeti.IsAffinoidAlgebra.maximalSpectrumComap_asIdeal _ _ _

/-- Pointwise spectral-norm compatibility between `A` and its affinoid completion `Â` across
`daggerCompletionPointEquiv K A`. -/
@[grind =]
theorem pointNorm_daggerCompletionPointEquiv
    (x : MaximalSpectrum (TauCeti.Dagger.completion K A)) (a : A) :
    TauCeti.pointNorm K (daggerCompletionPointEquiv K A x) a =
      TauCeti.pointNorm K x (TauCeti.Dagger.toCompletion K A a) :=
  TauCeti.Dagger.pointNorm_maximalSpectrumComap_toCompletion x a

variable {K A} in
/-- Functorial naturality of `daggerCompletionPointEquiv` with respect to a `K`-algebra homomorphism
`φ : A →ₐ[K] B` between `K`-dagger algebras. -/
theorem daggerCompletionPointEquiv_naturality {B : Type u} [CommRing B] [Algebra K B]
    [TauCeti.Dagger.IsDaggerAlgebra K B] (φ : A →ₐ[K] B)
    (y : MaximalSpectrum (TauCeti.Dagger.completion K B)) :
    (daggerCompletionPointEquiv K A
        (TauCeti.Dagger.isAffinoidAlgebra_completion.maximalSpectrumComap
          (TauCeti.Dagger.completionMap φ) y)).asIdeal =
      (daggerCompletionPointEquiv K B y).asIdeal.comap φ := by
  simp only [daggerCompletionPointEquiv_asIdeal,
    TauCeti.IsAffinoidAlgebra.maximalSpectrumComap_asIdeal]
  ext a
  simp [Ideal.mem_comap, TauCeti.Dagger.completionMap_toCompletion]

/-- A subset `V ⊆ MaximalSpectrum A` of the overconvergent affinoid dagger spectrum `Sp†(A)` is
*strongly admissible* (Grosse–Klönne §1) if its preimage in `MaximalSpectrum (completion K A)` is a
strongly admissible open for the Bosch–Güntzer–Remmert `G`-topology. -/
def IsDaggerStrongOpen (V : Set (MaximalSpectrum A)) : Prop :=
  TauCeti.IsStrongAdmissibleOpen K (daggerCompletionPointEquiv K A ⁻¹' V)

/-- Explicit definition of `IsDaggerStrongOpen`. -/
theorem isDaggerStrongOpen_def (V : Set (MaximalSpectrum A)) :
    IsDaggerStrongOpen K A V ↔
      TauCeti.IsStrongAdmissibleOpen K (daggerCompletionPointEquiv K A ⁻¹' V) :=
  Iff.rfl

/-- The empty subset of `MaximalSpectrum A` is a strongly admissible dagger open. -/
theorem isDaggerStrongOpen_empty : IsDaggerStrongOpen K A ∅ := by
  rw [isDaggerStrongOpen_def, Set.preimage_empty]
  exact TauCeti.isStrongAdmissibleOpen_empty K

/-- The whole dagger spectrum `Set.univ : Set (MaximalSpectrum A)` is strongly admissible. -/
theorem isDaggerStrongOpen_univ : IsDaggerStrongOpen K A Set.univ := by
  rw [isDaggerStrongOpen_def, Set.preimage_univ]
  exact TauCeti.isStrongAdmissibleOpen_univ K

variable {K A} in
/-- Strongly admissible dagger opens are closed under binary intersections. -/
theorem IsDaggerStrongOpen.inter {V₁ V₂ : Set (MaximalSpectrum A)}
    (h₁ : IsDaggerStrongOpen K A V₁) (h₂ : IsDaggerStrongOpen K A V₂) :
    IsDaggerStrongOpen K A (V₁ ∩ V₂) := by
  let _ : Fact (TauCeti.IsAffinoidAlgebra K (TauCeti.Dagger.completion K A)) :=
    ⟨TauCeti.Dagger.isAffinoidAlgebra_completion⟩
  rw [isDaggerStrongOpen_def, Set.preimage_inter]
  exact TauCeti.IsStrongAdmissibleOpen.inter h₁ h₂

variable {K A} in
/-- Preimages of strongly admissible dagger opens along a `K`-algebra homomorphism `φ : A →ₐ[K] B`
between `K`-dagger algebras are strongly admissible. -/
theorem IsDaggerStrongOpen.preimage {B : Type u} [CommRing B] [Algebra K B]
    [TauCeti.Dagger.IsDaggerAlgebra K B] {V : Set (MaximalSpectrum A)}
    (hV : IsDaggerStrongOpen K A V) (φ : A →ₐ[K] B) :
    IsDaggerStrongOpen K B
      ((fun z : MaximalSpectrum B ↦
          (⟨z.asIdeal.comap φ, TauCeti.Dagger.IsDaggerAlgebra.comap_isMaximal φ z.asIdeal⟩ :
            MaximalSpectrum A)) ⁻¹' V) := by
  rw [isDaggerStrongOpen_def]
  let hcompB : TauCeti.IsAffinoidAlgebra K (TauCeti.Dagger.completion K B) :=
    TauCeti.Dagger.isAffinoidAlgebra_completion
  have hpre : daggerCompletionPointEquiv K B ⁻¹'
        ((fun z : MaximalSpectrum B ↦
          (⟨z.asIdeal.comap φ, TauCeti.Dagger.IsDaggerAlgebra.comap_isMaximal φ z.asIdeal⟩ :
            MaximalSpectrum A)) ⁻¹' V) =
      hcompB.maximalSpectrumComap
        (TauCeti.Dagger.completionMap φ) ⁻¹' (daggerCompletionPointEquiv K A ⁻¹' V) := by
    ext y
    simp only [Set.mem_preimage]
    have heq : (⟨(daggerCompletionPointEquiv K B y).asIdeal.comap φ,
          TauCeti.Dagger.IsDaggerAlgebra.comap_isMaximal φ
            (daggerCompletionPointEquiv K B y).asIdeal⟩ : MaximalSpectrum A) =
        daggerCompletionPointEquiv K A
          (hcompB.maximalSpectrumComap (TauCeti.Dagger.completionMap φ) y) :=
      MaximalSpectrum.ext (daggerCompletionPointEquiv_naturality φ y).symm
    rw [heq]
  rw [hpre]
  exact @TauCeti.IsStrongAdmissibleOpen.preimage K _ _ _
    (TauCeti.Dagger.completion K A) _ _ (TauCeti.Dagger.completion K B) _ _ ⟨hcompB⟩
    (daggerCompletionPointEquiv K A ⁻¹' V) hV (TauCeti.Dagger.completionMap φ)

/-- **Grosse–Klönne rigidification** `(Sp† A)^rig` of a `K`-dagger algebra `A`, defined as the
classical affinoid rigid space `TauCeti.affinoidSpace K (completion K A)` associated to its
affinoid completion. -/
@[expose] noncomputable def daggerRigidification : TauCeti.LocallyGRingedSpace.{u, u} K :=
  let _ : Fact (TauCeti.IsAffinoidAlgebra K (TauCeti.Dagger.completion K A)) :=
    ⟨TauCeti.Dagger.isAffinoidAlgebra_completion⟩
  TauCeti.affinoidSpace K (TauCeti.Dagger.completion K A)

/-- Explicit definition of `daggerRigidification K A`. -/
theorem daggerRigidification_def
    [Fact (TauCeti.IsAffinoidAlgebra K (TauCeti.Dagger.completion K A))] :
    daggerRigidification K A = TauCeti.affinoidSpace K (TauCeti.Dagger.completion K A) :=
  rfl

/-- Every `daggerRigidification K A` is an affinoid locally `G`-ringed space. -/
theorem isAffinoidSpace_daggerRigidification :
    TauCeti.IsAffinoidSpace (daggerRigidification K A) := by
  let _ : Fact (TauCeti.IsAffinoidAlgebra K (TauCeti.Dagger.completion K A)) :=
    ⟨TauCeti.Dagger.isAffinoidAlgebra_completion⟩
  exact TauCeti.isAffinoidSpace_affinoidSpace (TauCeti.Dagger.completion K A)

/-- Every `daggerRigidification K A` is a quasi-compact rigid-analytic space. -/
theorem isQuasiCompactRigidSpace_daggerRigidification :
    RigidAnalytic.IsQuasiCompactRigidSpace (daggerRigidification K A) := by
  let _ : Fact (TauCeti.IsAffinoidAlgebra K (TauCeti.Dagger.completion K A)) :=
    ⟨TauCeti.Dagger.isAffinoidAlgebra_completion⟩
  exact RigidAnalytic.isQuasiCompactRigidSpace_affinoidSpace (TauCeti.Dagger.completion K A)

/-- Every `daggerRigidification K A` is a classical rigid-analytic space over `K`. -/
theorem isRigidAnalyticSpace_daggerRigidification :
    TauCeti.IsRigidAnalyticSpace (daggerRigidification K A) := by
  let _ : Fact (TauCeti.IsAffinoidAlgebra K (TauCeti.Dagger.completion K A)) :=
    ⟨TauCeti.Dagger.isAffinoidAlgebra_completion⟩
  exact TauCeti.isRigidAnalyticSpace_affinoidSpace (K := K) (TauCeti.Dagger.completion K A)

variable {K A} in
/-- Contravariant Grosse–Klönne rigidification morphism
`daggerRigidification K B ⟶ daggerRigidification K A` induced by a `K`-algebra homomorphism
`φ : A →ₐ[K] B` between `K`-dagger algebras. -/
@[expose] noncomputable def daggerRigidificationMap {B : Type u} [CommRing B] [Algebra K B]
    [TauCeti.Dagger.IsDaggerAlgebra K B] (φ : A →ₐ[K] B) :
    daggerRigidification K B ⟶ daggerRigidification K A :=
  let _ : Fact (TauCeti.IsAffinoidAlgebra K (TauCeti.Dagger.completion K A)) :=
    ⟨TauCeti.Dagger.isAffinoidAlgebra_completion⟩
  let _ : Fact (TauCeti.IsAffinoidAlgebra K (TauCeti.Dagger.completion K B)) :=
    ⟨TauCeti.Dagger.isAffinoidAlgebra_completion⟩
  TauCeti.affinoidSpaceMap (TauCeti.Dagger.completionMap φ)

/-- `daggerRigidificationMap` sends `AlgHom.id K A` to the identity morphism. -/
@[simp, grind =]
theorem daggerRigidificationMap_id :
    daggerRigidificationMap (AlgHom.id K A) = 𝟙 (daggerRigidification K A) := by
  let _ : Fact (TauCeti.IsAffinoidAlgebra K (TauCeti.Dagger.completion K A)) :=
    ⟨TauCeti.Dagger.isAffinoidAlgebra_completion⟩
  change TauCeti.affinoidSpaceMap (K := K) (A := TauCeti.Dagger.completion K A)
      (B := TauCeti.Dagger.completion K A)
      (TauCeti.Dagger.completionMap (K := K) (A := A) (A' := A) (AlgHom.id K A)) =
    𝟙 (TauCeti.affinoidSpace K (TauCeti.Dagger.completion K A))
  rw [TauCeti.Dagger.completionMap_id,
    TauCeti.affinoidSpaceMap_id (K := K) (A := TauCeti.Dagger.completion K A)]

variable {K A} in
/-- `daggerRigidificationMap` reverses composition of `K`-dagger algebra homomorphisms. -/
@[simp, grind =]
theorem daggerRigidificationMap_comp {B C : Type u} [CommRing B] [Algebra K B]
    [TauCeti.Dagger.IsDaggerAlgebra K B] [CommRing C] [Algebra K C]
    [TauCeti.Dagger.IsDaggerAlgebra K C] (φ : A →ₐ[K] B) (ψ : B →ₐ[K] C) :
    daggerRigidificationMap (ψ.comp φ) =
      daggerRigidificationMap ψ ≫ daggerRigidificationMap φ := by
  let _ : Fact (TauCeti.IsAffinoidAlgebra K (TauCeti.Dagger.completion K A)) :=
    ⟨TauCeti.Dagger.isAffinoidAlgebra_completion⟩
  let _ : Fact (TauCeti.IsAffinoidAlgebra K (TauCeti.Dagger.completion K B)) :=
    ⟨TauCeti.Dagger.isAffinoidAlgebra_completion⟩
  let _ : Fact (TauCeti.IsAffinoidAlgebra K (TauCeti.Dagger.completion K C)) :=
    ⟨TauCeti.Dagger.isAffinoidAlgebra_completion⟩
  change TauCeti.affinoidSpaceMap (K := K) (A := TauCeti.Dagger.completion K A)
      (B := TauCeti.Dagger.completion K C)
      (TauCeti.Dagger.completionMap (K := K) (A := A) (A' := C) (ψ.comp φ)) =
    TauCeti.affinoidSpaceMap (K := K) (A := TauCeti.Dagger.completion K B)
        (B := TauCeti.Dagger.completion K C)
        (TauCeti.Dagger.completionMap (K := K) (A := B) (A' := C) ψ) ≫
      TauCeti.affinoidSpaceMap (K := K) (A := TauCeti.Dagger.completion K A)
        (B := TauCeti.Dagger.completion K B)
        (TauCeti.Dagger.completionMap (K := K) (A := A) (A' := B) φ)
  rw [TauCeti.Dagger.completionMap_comp (K := K) ψ φ]
  exact TauCeti.affinoidSpaceMap_comp (K := K)
    (A := TauCeti.Dagger.completion K A) (B := TauCeti.Dagger.completion K B)
    (C := TauCeti.Dagger.completion K C)
    (TauCeti.Dagger.completionMap (K := K) (A := A) (A' := B) φ)
    (TauCeti.Dagger.completionMap (K := K) (A := B) (A' := C) ψ)

variable {K A} in
/-- Any `K`-algebra isomorphism `e : A ≃ₐ[K] B` between `K`-dagger algebras induces an isomorphism
`daggerRigidification K B ≅ daggerRigidification K A` in `LocallyGRingedSpace K`. -/
@[expose] noncomputable def daggerRigidificationIso {B : Type u} [CommRing B] [Algebra K B]
    [TauCeti.Dagger.IsDaggerAlgebra K B] (e : A ≃ₐ[K] B) :
    daggerRigidification K B ≅ daggerRigidification K A where
  hom := daggerRigidificationMap e.toAlgHom
  inv := daggerRigidificationMap e.symm.toAlgHom
  hom_inv_id := by
    rw [← daggerRigidificationMap_comp, e.comp_symm, daggerRigidificationMap_id]
  inv_hom_id := by
    rw [← daggerRigidificationMap_comp, e.symm_comp, daggerRigidificationMap_id]

/-- **Universal Adjunction of Grosse–Klönne Rigidification**: for any affinoid `K`-algebra `B`,
morphisms `affinoidSpace K B ⟶ daggerRigidification K A` in `LocallyGRingedSpace K` correspond
bijectively to `K`-algebra homomorphisms `A →ₐ[K] B`. -/
@[expose] noncomputable def daggerRigidificationHomEquiv (B : Type u) [CommRing B] [Algebra K B]
    [hB : Fact (TauCeti.IsAffinoidAlgebra K B)] :
    (TauCeti.affinoidSpace K B ⟶ daggerRigidification K A) ≃ (A →ₐ[K] B) :=
  let _ : Fact (TauCeti.IsAffinoidAlgebra K (TauCeti.Dagger.completion K A)) :=
    ⟨TauCeti.Dagger.isAffinoidAlgebra_completion⟩
  (TauCeti.affinoidSpaceHomEquiv
    (K := K) (A := TauCeti.Dagger.completion K A) (B := B)).trans
    (TauCeti.Dagger.completionAlgHomEquiv hB.out)

/-- Evaluating `daggerRigidificationHomEquiv` on `affinoidSpaceMap χ` yields
`χ.comp (toCompletion K A)`. -/
@[simp, grind =]
theorem daggerRigidificationHomEquiv_affinoidSpaceMap {B : Type u} [CommRing B] [Algebra K B]
    [Fact (TauCeti.IsAffinoidAlgebra K (TauCeti.Dagger.completion K A))]
    [Fact (TauCeti.IsAffinoidAlgebra K B)]
    (χ : TauCeti.Dagger.completion K A →ₐ[K] B) :
    daggerRigidificationHomEquiv K A B
        (TauCeti.affinoidSpaceMap (K := K) (A := TauCeti.Dagger.completion K A) (B := B) χ) =
      χ.comp (TauCeti.Dagger.toCompletion K A) := by
  change TauCeti.Dagger.completionAlgHomEquiv _
      (TauCeti.affinoidSpaceHomEquiv (K := K) (A := TauCeti.Dagger.completion K A) (B := B)
        (TauCeti.affinoidSpaceMap (K := K) (A := TauCeti.Dagger.completion K A) (B := B) χ)) = _
  rw [TauCeti.affinoidSpaceHomEquiv_apply, TauCeti.affinoidSpaceGlobalHom_affinoidSpaceMap,
    TauCeti.Dagger.completionAlgHomEquiv_apply]

variable {K A} in
/-- **Faithfulness of Grosse–Klönne rigidification into completion-injective targets**: whenever
`toCompletion K B : B →ₐ[K] completion K B` is injective (in particular on every Monsky–Washnitzer
algebra `W_n(K)`), `daggerRigidificationMap : (A →ₐ[K] B) → ...` is injective. -/
theorem daggerRigidificationMap_injective_of_toCompletion_injective {B : Type u} [CommRing B]
    [Algebra K B] [TauCeti.Dagger.IsDaggerAlgebra K B]
    (hinj : Function.Injective (TauCeti.Dagger.toCompletion K B)) :
    Function.Injective (daggerRigidificationMap (K := K) (A := A) (B := B)) := by
  let _ : Fact (TauCeti.IsAffinoidAlgebra K (TauCeti.Dagger.completion K A)) :=
    ⟨TauCeti.Dagger.isAffinoidAlgebra_completion⟩
  let _ : Fact (TauCeti.IsAffinoidAlgebra K (TauCeti.Dagger.completion K B)) :=
    ⟨TauCeti.Dagger.isAffinoidAlgebra_completion⟩
  intro φ₁ φ₂ hmap
  have hcomp : TauCeti.Dagger.completionMap φ₁ = TauCeti.Dagger.completionMap φ₂ :=
    (TauCeti.affinoidSpaceMap_injective
      (K := K) (A := TauCeti.Dagger.completion K A) (B := TauCeti.Dagger.completion K B)) hmap
  ext a
  apply hinj
  have h := AlgHom.congr_fun
    (congrArg (fun ψ : TauCeti.Dagger.completion K A →ₐ[K] TauCeti.Dagger.completion K B ↦
      ψ.comp (TauCeti.Dagger.toCompletion K A)) hcomp) a
  simpa only [TauCeti.Dagger.completionMap_comp_toCompletion, AlgHom.comp_apply] using h

end DaggerSpectrumAndRigidification

section PadicDaggerSeparation

/-- Over `ℚ_[p]`, the 1-variable Monsky–Washnitzer dagger algebra `W₁(ℚ_[p])` has injective dense
completion map into its rigidification coordinate ring (making `daggerRigidificationMap` faithful
into `W₁(ℚ_[p])`), its rigidification is a reduced affinoid rigid-analytic variety, and yet
`toCompletion` is strictly non-surjective (overconvergent series form a proper subalgebra of Tate
restricted series). -/
theorem washnitzer_padic_rigidification_separation (p : ℕ) [Fact p.Prime] :
    Function.Injective
      (TauCeti.Dagger.toCompletion ℚ_[p] (TauCeti.Dagger.washnitzerAlgebra (Fin 1) ℚ_[p])) ∧
    DenseRange
      (TauCeti.Dagger.toCompletion ℚ_[p] (TauCeti.Dagger.washnitzerAlgebra (Fin 1) ℚ_[p])) ∧
    ¬ Function.Surjective
      (TauCeti.Dagger.toCompletion ℚ_[p] (TauCeti.Dagger.washnitzerAlgebra (Fin 1) ℚ_[p])) ∧
    RigidAnalytic.IsRigidAnalyticVariety
      (daggerRigidification ℚ_[p] (TauCeti.Dagger.washnitzerAlgebra (Fin 1) ℚ_[p])) := by
  let _ : Fact (TauCeti.IsAffinoidAlgebra ℚ_[p]
      (TauCeti.Dagger.completion ℚ_[p] (TauCeti.Dagger.washnitzerAlgebra (Fin 1) ℚ_[p]))) :=
    ⟨TauCeti.Dagger.isAffinoidAlgebra_completion⟩
  obtain ⟨_, _, hinj, hdense⟩ := TauCeti.Dagger.washnitzerAlgebra_fin_one_witness (K := ℚ_[p])
  refine ⟨hinj, hdense.1, hdense.2, ?_⟩
  apply RigidAnalytic.IsRigidAnalyticVariety.of_isReducedAffinoidSpace
  rw [daggerRigidification_def, RigidAnalytic.isReducedAffinoidSpace_affinoidSpace_iff]
  have eqv := TauCeti.Dagger.completionWashnitzerEquiv ℚ_[p] 1
  exact @isReduced_of_ringEquiv _ _ _ _ eqv.toRingEquiv inferInstance

/-- Over `ℚ_[p]`, the dual-number dagger algebra `(ℚ_[p])[ε]` rigidifies to an affinoid rigid space
that is *not* a reduced affinoid space (`toCompletion` sends `ε` to a nonzero square-zero element).
-/
theorem not_isReducedAffinoidSpace_daggerRigidification_dualNumber (p : ℕ) [Fact p.Prime] :
    TauCeti.IsAffinoidSpace (daggerRigidification ℚ_[p] (ℚ_[p])[ε]) ∧
    ¬ RigidAnalytic.IsReducedAffinoidSpace (daggerRigidification ℚ_[p] (ℚ_[p])[ε]) := by
  let _ : Fact (TauCeti.IsAffinoidAlgebra ℚ_[p]
      (TauCeti.Dagger.completion ℚ_[p] (ℚ_[p])[ε])) :=
    ⟨TauCeti.Dagger.isAffinoidAlgebra_completion⟩
  refine ⟨isAffinoidSpace_daggerRigidification ℚ_[p] (ℚ_[p])[ε], ?_⟩
  rw [daggerRigidification_def, RigidAnalytic.isReducedAffinoidSpace_affinoidSpace_iff]
  obtain ⟨_, _, hne, _⟩ :=
    TauCeti.Dagger.dualNumber_eps_supSeminorm_and_toCompletion_ne_zero (K := ℚ_[p])
  intro hred
  have hnil : IsNilpotent (TauCeti.Dagger.toCompletion ℚ_[p] (ℚ_[p])[ε] (ε : (ℚ_[p])[ε])) :=
    ⟨2, by rw [← map_pow, sq, DualNumber.eps_mul_eps, map_zero]⟩
  exact hne (hred.eq_zero _ hnil)

end PadicDaggerSeparation

end DaggerSpace

end PaperLib.AlgebraicGeometry
