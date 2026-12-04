module

public import PaperLib.NumberTheory.ReducibleGMARibetExtension.ExtensionExtRealization
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree

/-!
# Profinite Cohomology Extraction and Bellaïche–Chenevier `R`-Factoring Isomorphism

Develops profinite continuous-cohomology extraction and the Bellaïche–Chenevier `R`-factoring
isomorphism for multi-block generalized matrix algebras over `ExtensionExtRealization`:

1. **Profinite continuous cohomology extraction (`ProfiniteCohomology`)**: locally constant and
   discrete-target continuous representations into `(multiBlockGMA d Aij hdiag hmul)ˣ` yield
   continuous `1`-cocycles and injective additive homomorphisms into
   `TauCeti.ContCohomology.H1` and Mathlib's `continuousCohomology 1`.
2. **Burnside–Nakayama injectivity and `R`-factoring (`BurnsideNakayamaAndRFactoring`)**:
   modulo-maximal-ideal surjectivity over a local ring implies injectivity in `H¹` and `Ext¹`,
   and the image of `multiBlockGMACocycleClass` coincides with the `R`-factoring submodule.

## Main declarations

* `GaloisDeformation.continuous_multiBlockGMACocycle_of_locallyConstant`,
  `GaloisDeformation.continuous_multiBlockGMACocycle_of_continuous_discrete`,
  `GaloisDeformation.multiBlockGMACocycleToProfiniteContH1`,
  `GaloisDeformation.multiBlockGMACocycleToProfiniteContH1_injective`,
  `GaloisDeformation.multiBlockGMACocycleToProfiniteContinuousCohomology`,
  `GaloisDeformation.multiBlockGMACocycleToProfiniteContinuousCohomology_apply`,
  `GaloisDeformation.multiBlockGMACocycleToProfiniteContinuousCohomology_injective`,
  `GaloisDeformation.isLocallyConstant_multiBlockGMACocycle_of_locallyConstant_mod`,
  `GaloisDeformation.continuous_multiBlockGMACocycle_of_locallyConstant_mod`,
  `GaloisDeformation.multiBlockGMACocycleToProfiniteContH1OfMod`,
  `GaloisDeformation.multiBlockGMACocycleToProfiniteContH1OfMod_injective`,
  `GaloisDeformation.multiBlockGMACocycleToProfiniteContinuousCohomologyOfMod`,
  `GaloisDeformation.multiBlockGMACocycleToProfiniteContinuousCohomologyOfMod_injective`.
* `GaloisDeformation.multiBlockGMACocycleClass_injective_of_mod_maximalIdeal`,
  `GaloisDeformation.multiBlockGMACocycleExtClass_injective_of_mod_maximalIdeal`,
  `GaloisDeformation.FactorsThroughMultiBlockGMACocycle`,
  `GaloisDeformation.FactorsThroughMultiBlockGMA`,
  `GaloisDeformation.FactorsThroughMultiBlockGMAExt`,
  `GaloisDeformation.factorsThroughMultiBlockGMACocycle_multiBlockGMACocycle`,
  `GaloisDeformation.exists_multiBlockGMACocycle_of_factorsThrough`,
  `GaloisDeformation.mem_range_multiBlockGMACocycleClass_iff_factorsThrough`,
  `GaloisDeformation.factorsThroughMultiBlockGMASubmodule`,
  `GaloisDeformation.multiBlockGMACocycleEquivFactorsThrough`,
  `GaloisDeformation.multiBlockGMACocycleEquivFactorsThrough_apply`,
  `GaloisDeformation.multiBlockGMACocycleEquivFactorsThrough_symm_apply`,
  `GaloisDeformation.mem_range_firstCohomologyToExt_multiBlockGMACocycleClass_iff_factorsThrough`.
-/

public section

open Matrix CategoryTheory CategoryTheory.Abelian
open scoped MonoidAlgebra TensorProduct

namespace GaloisDeformation
open Representation (ofMatrixGL ofMatrixGL_apply_apply)

universe uS uG u₁ uM wExt

/-! ### 1. Continuous cohomology extraction for general (profinite) topological groups -/

section ProfiniteCohomology
variable {A K S : Type*} {G : Type uG} [CommRing A] [CommRing K] [Algebra A K] [CommRing S]
  [Algebra A S] [Group G] [TopologicalSpace G] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] {Aij : ι → ι → Submodule A K}
  {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
  {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}

omit [TopologicalSpace G] in
private lemma multiBlockGMACocycle_eq_comp_unit {M : Type*} [AddCommGroup M] [Module S M]
    [Module A M] (hinj : Function.Injective (algebraMap A K)) {i j : ι} {I : Ideal A}
    (hIi : blockReducibilityIdeal Aij i ≤ I) (hIj : blockReducibilityIdeal Aij j ≤ I)
    (hIS : ∀ r ∈ I, algebraMap A S r = 0) (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
    (φ : (Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M) :
    multiBlockGMACocycle hinj hIi hIj hIS ρ φ = (fun u : (multiBlockGMA d Aij hdiag hmul)ˣ ↦
      ⟨matMulRight ((multiBlockGMAOffDiag (u : multiBlockGMA d Aij hdiag hmul) i j).map
        (φ.comp (compositeSubmodule Aij i j).mkQ))
        (((quotToBase hIS).mapMatrix.comp (multiBlockGMADiagMod hinj j hIj).toRingHom)
          ((u⁻¹ : (multiBlockGMA d Aij hdiag hmul)ˣ) : multiBlockGMA d Aij hdiag hmul))⟩) ∘
      ρ := by
  funext g; rw [Function.comp_apply, multiBlockGMACocycle_def]; congr 2; ext p q
  have hinv : (↑(multiBlockGMADiagRep hinj j hIj hIS ρ g)⁻¹ : Matrix (d j) (d j) S) p q =
      (multiBlockGMADiagRep hinj j hIj hIS ρ g⁻¹ : Matrix (d j) (d j) S) p q := by rw [map_inv]
  rw [hinv, coe_multiBlockGMADiagRep]
  simp only [RingHom.coe_comp, Function.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, multiBlockGMADiagMod_apply, quotToBase_mk, map_inv]

/-- Locally constant `ρ` yields a continuous `multiBlockGMACocycle`. -/
theorem continuous_multiBlockGMACocycle_of_locallyConstant (M : Type*) [AddCommGroup M] [Module S M]
    [Module A M] (hinj : Function.Injective (algebraMap A K)) {i j : ι} {I : Ideal A}
    (hIi : blockReducibilityIdeal Aij i ≤ I) (hIj : blockReducibilityIdeal Aij j ≤ I)
    (hIS : ∀ r ∈ I, algebraMap A S r = 0) (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
    (φ : (Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M)
    [TopologicalSpace (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
      (multiBlockGMADiagRep hinj j hIj hIS ρ) M)]
    (hloc : IsLocallyConstant (fun g ↦ (ρ g : multiBlockGMA d Aij hdiag hmul))) :
    Continuous (multiBlockGMACocycle hinj hIi hIj hIS ρ φ) := by
  have hloc_u : IsLocallyConstant ρ := IsLocallyConstant.desc
    (β := multiBlockGMA d Aij hdiag hmul) ρ (fun u ↦ (u : _)) hloc Units.val_injective
  rw [multiBlockGMACocycle_eq_comp_unit]; exact (hloc_u.comp _).continuous

/-- Continuous `ρ` into discrete `multiBlockGMA` yields continuous `multiBlockGMACocycle`. -/
theorem continuous_multiBlockGMACocycle_of_continuous_discrete (M : Type*) [AddCommGroup M]
    [Module S M] [Module A M] (hinj : Function.Injective (algebraMap A K)) {i j : ι} {I : Ideal A}
    (hIi : blockReducibilityIdeal Aij i ≤ I) (hIj : blockReducibilityIdeal Aij j ≤ I)
    (hIS : ∀ r ∈ I, algebraMap A S r = 0) (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
    (φ : (Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M)
    [TopologicalSpace (multiBlockGMA d Aij hdiag hmul)]
    [DiscreteTopology (multiBlockGMA d Aij hdiag hmul)]
    [TopologicalSpace (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
      (multiBlockGMADiagRep hinj j hIj hIS ρ) M)]
    (hcont : Continuous (fun g ↦ (ρ g : multiBlockGMA d Aij hdiag hmul))) :
    Continuous (multiBlockGMACocycle hinj hIi hIj hIS ρ φ) :=
  continuous_multiBlockGMACocycle_of_locallyConstant M hinj hIi hIj hIS ρ φ
    ((IsLocallyConstant.iff_continuous _).mpr hcont)

section ContH1
variable (M : Type*) [AddCommGroup M] [Module S M] [Module A M] [IsScalarTower A S M]
  (hinj : Function.Injective (algebraMap A K)) {i j : ι} (hij : i ≠ j) {I : Ideal A}
  (hIi : blockReducibilityIdeal Aij i ≤ I) (hIj : blockReducibilityIdeal Aij j ≤ I)
  (hIS : ∀ r ∈ I, algebraMap A S r = 0) (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
  (hloc : IsLocallyConstant (fun g ↦ (ρ g : multiBlockGMA d Aij hdiag hmul)))
  [TopologicalSpace (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
    (multiBlockGMADiagRep hinj j hIj hIS ρ) M)]
  [IsTopologicalAddGroup (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
    (multiBlockGMADiagRep hinj j hIj hIS ρ) M)]
  [ContinuousSMul G (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
    (multiBlockGMADiagRep hinj j hIj hIS ρ) M)]

/-- Profinite continuous cohomology extraction into `TauCeti.ContCohomology.H1`. -/
@[expose] noncomputable def multiBlockGMACocycleToProfiniteContH1 :
    ((Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M) →+ TauCeti.ContCohomology.H1 G
      (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
        (multiBlockGMADiagRep hinj j hIj hIS ρ) M) where
  toFun φ := TauCeti.ContCohomology.H1pi G _ ⟨multiBlockGMACocycle hinj hIi hIj hIS ρ φ,
    TauCeti.ContCohomology.mem_Z1_iff.mpr
      ⟨continuous_multiBlockGMACocycle_of_locallyConstant M hinj hIi hIj hIS ρ φ hloc,
        NumberTheory.isOneCocycle_iff_isCocycle₁.mp
          (isOneCocycle_multiBlockGMACocycle hinj hij hIi hIj hIS ρ φ)⟩⟩
  map_zero' := TauCeti.ContCohomology.H1pi_eq_zero_iff.mpr <| by
    have h0 : multiBlockGMACocycle hinj hIi hIj hIS ρ (0 : _ →ₗ[A] M) = 0 := by
      funext g; apply BlockGMAAdjoint.ext; ext p q; simp [toMatrix_multiBlockGMACocycle]
    change multiBlockGMACocycle hinj hIi hIj hIS ρ (0 : _ →ₗ[A] M) ∈ _; rw [h0]; exact zero_mem _
  map_add' φ₁ φ₂ := by
    rw [← map_add]; congr 1; apply Subtype.ext; funext g; apply BlockGMAAdjoint.ext; ext p q
    simp [toMatrix_multiBlockGMACocycle, smul_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem multiBlockGMACocycleToProfiniteContH1_apply
    (φ : (Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M) :
    multiBlockGMACocycleToProfiniteContH1 M hinj hij hIi hIj hIS ρ hloc φ =
      TauCeti.ContCohomology.H1pi G _ ⟨multiBlockGMACocycle hinj hIi hIj hIS ρ φ,
        TauCeti.ContCohomology.mem_Z1_iff.mpr
          ⟨continuous_multiBlockGMACocycle_of_locallyConstant M hinj hIi hIj hIS ρ φ hloc,
            NumberTheory.isOneCocycle_iff_isCocycle₁.mp
              (isOneCocycle_multiBlockGMACocycle hinj hij hIi hIj hIS ρ φ)⟩⟩ := rfl

/-- Injectivity of `multiBlockGMACocycleToProfiniteContH1` under `MonoidAlgebra` surjectivity. -/
theorem multiBlockGMACocycleToProfiniteContH1_injective [Nonempty (d i)] [Nonempty (d j)]
    (hsurj : Function.Surjective (MonoidAlgebra.lift A (multiBlockGMA d Aij hdiag hmul) G
      ((Units.coeHom (multiBlockGMA d Aij hdiag hmul)).comp ρ))) :
    Function.Injective (multiBlockGMACocycleToProfiniteContH1 M hinj hij hIi hIj hIS ρ hloc) := by
  rw [injective_iff_map_eq_zero]; intro φ hφ
  have hB := TauCeti.ContCohomology.H1pi_eq_zero_iff.mp
    ((multiBlockGMACocycleToProfiniteContH1_apply _ _ _ _ _ _ _ _ _).symm.trans hφ)
  have hcls : multiBlockGMACocycleClass M hinj hij hIi hIj hIS ρ φ = 0 := by
    rw [multiBlockGMACocycleClass_apply, NumberTheory.firstCohomologyMk_eq_zero_iff]
    exact NumberTheory.mem_oneCoboundaryAddSubgroup_iff_isCoboundary₁.mpr
      (TauCeti.ContCohomology.mem_B1_iff.mp hB)
  exact multiBlockGMACocycleClass_injective hinj hij hIi hIj hIS ρ hsurj
    (hcls.trans (map_zero _).symm)
end ContH1

section ProfiniteTop
variable [IsTopologicalGroup G] {d : ι → Type uG} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
  {Aij : ι → ι → Submodule A K} {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
  {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k} (M : Type uG) [AddCommGroup M] [Module S M]
  [Module A M] [IsScalarTower A S M] (hinj : Function.Injective (algebraMap A K)) {i j : ι}
  (hij : i ≠ j) {I : Ideal A} (hIi : blockReducibilityIdeal Aij i ≤ I)
  (hIj : blockReducibilityIdeal Aij j ≤ I) (hIS : ∀ r ∈ I, algebraMap A S r = 0)
  (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
  (hloc : IsLocallyConstant (fun g ↦ (ρ g : multiBlockGMA d Aij hdiag hmul)))
  [TopologicalSpace (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
    (multiBlockGMADiagRep hinj j hIj hIS ρ) M)]
  [DiscreteTopology (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
    (multiBlockGMADiagRep hinj j hIj hIS ρ) M)]
  [ContinuousSMul G (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
    (multiBlockGMADiagRep hinj j hIj hIS ρ) M)]

/-- Profinite extraction into Mathlib's `continuousCohomology 1`. -/
@[expose] noncomputable def multiBlockGMACocycleToProfiniteContinuousCohomology :
    ((Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M) →+ continuousCohomology 1
      (TauCeti.ofDiscreteModule ℤ G (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
        (multiBlockGMADiagRep hinj j hIj hIS ρ) M)) :=
  (TauCeti.ContCohomology.explicitH1AddEquivContinuousCohomology G _).toAddMonoidHom.comp
    (multiBlockGMACocycleToProfiniteContH1 M hinj hij hIi hIj hIS ρ hloc)

@[simp, grind =]
theorem multiBlockGMACocycleToProfiniteContinuousCohomology_apply
    (φ : (Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M) :
    multiBlockGMACocycleToProfiniteContinuousCohomology M hinj hij hIi hIj hIS ρ hloc φ =
      TauCeti.ContCohomology.explicitH1AddEquivContinuousCohomology G _
        (multiBlockGMACocycleToProfiniteContH1 M hinj hij hIi hIj hIS ρ hloc φ) := rfl

/-- Injectivity of `multiBlockGMACocycleToProfiniteContinuousCohomology`. -/
theorem multiBlockGMACocycleToProfiniteContinuousCohomology_injective
    [Nonempty (d i)] [Nonempty (d j)]
    (hsurj : Function.Surjective (MonoidAlgebra.lift A (multiBlockGMA d Aij hdiag hmul) G
      ((Units.coeHom (multiBlockGMA d Aij hdiag hmul)).comp ρ))) :
    Function.Injective
      (multiBlockGMACocycleToProfiniteContinuousCohomology M hinj hij hIi hIj hIS ρ hloc) :=
  (TauCeti.ContCohomology.explicitH1AddEquivContinuousCohomology G _).injective.comp
    (multiBlockGMACocycleToProfiniteContH1_injective M hinj hij hIi hIj hIS ρ hloc hsurj)
end ProfiniteTop

section ProfiniteMod

/-- If `ρ` has locally constant mod-`I` diagonal block `j` and off-diagonal `(i, j)` block modulo
`I • ⊤`, then `multiBlockGMACocycle hinj hIi hIj hIS ρ φ` is locally constant for every
`φ : (Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M`. -/
theorem isLocallyConstant_multiBlockGMACocycle_of_locallyConstant_mod
    (M : Type*) [AddCommGroup M] [Module S M] [Module A M] [IsScalarTower A S M]
    (hinj : Function.Injective (algebraMap A K)) {i j : ι} {I : Ideal A}
    (hIi : blockReducibilityIdeal Aij i ≤ I) (hIj : blockReducibilityIdeal Aij j ≤ I)
    (hIS : ∀ r ∈ I, algebraMap A S r = 0) (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
    (φ : (Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M)
    (hloc_diag : IsLocallyConstant (fun g ↦
      multiBlockGMADiagMod hinj j hIj (ρ g : multiBlockGMA d Aij hdiag hmul)))
    (hloc_off : IsLocallyConstant (fun g ↦
      (multiBlockGMAOffDiag (ρ g : multiBlockGMA d Aij hdiag hmul) i j).map
        (I • (⊤ : Submodule A (Aij i j))).mkQ)) :
    IsLocallyConstant (multiBlockGMACocycle hinj hIi hIj hIS ρ φ) := by
  have hker : I • (⊤ : Submodule A (Aij i j)) ≤
      LinearMap.ker (φ.comp (compositeSubmodule Aij i j).mkQ) := by
    rw [Submodule.smul_le]
    intro r hr x _
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_smul,
      map_smul, ← algebraMap_smul S r, hIS r hr, zero_smul]
  let ψ : (Aij i j ⧸ (I • (⊤ : Submodule A (Aij i j)))) →ₗ[A] M :=
    Submodule.liftQ _ (φ.comp (compositeSubmodule Aij i j).mkQ) hker
  rw [IsLocallyConstant.iff_exists_open]
  intro g₀
  obtain ⟨U₁, hU₁_open, hg₀U₁, hU₁_eq⟩ := hloc_off.exists_open g₀
  obtain ⟨U₂, hU₂_open, hg₀U₂, hU₂_eq⟩ := hloc_diag.exists_open g₀
  refine ⟨U₁ ∩ U₂, hU₁_open.inter hU₂_open, ⟨hg₀U₁, hg₀U₂⟩, fun g ⟨hgU₁, hgU₂⟩ ↦ ?_⟩
  have hoff_eq : ((multiBlockGMAOffDiag (ρ g : multiBlockGMA d Aij hdiag hmul) i j).map
      (φ.comp (compositeSubmodule Aij i j).mkQ)) =
      ((multiBlockGMAOffDiag (ρ g₀ : multiBlockGMA d Aij hdiag hmul) i j).map
      (φ.comp (compositeSubmodule Aij i j).mkQ)) := by
    ext p q
    have hq := congrArg (fun m : Matrix (d i) (d j) _ ↦ ψ (m p q)) (hU₁_eq g hgU₁)
    simpa [Matrix.map_apply, ψ] using hq
  have hdiag_eq : multiBlockGMADiagRep hinj j hIj hIS ρ g =
      multiBlockGMADiagRep hinj j hIj hIS ρ g₀ := by
    apply Units.ext; ext p q
    have hq := congrArg (fun m : Matrix (d j) (d j) (A ⧸ I) ↦ quotToBase hIS (m p q))
      (hU₂_eq g hgU₂)
    simpa [coe_multiBlockGMADiagRep, multiBlockGMADiagMod_apply, quotToBase_mk] using hq
  rw [multiBlockGMACocycle_def, multiBlockGMACocycle_def, hoff_eq, hdiag_eq]

/-- If `ρ` has locally constant mod-`I` diagonal block `j` and off-diagonal `(i, j)` block modulo
`I • ⊤`, then `multiBlockGMACocycle hinj hIi hIj hIS ρ φ` is continuous. -/
theorem continuous_multiBlockGMACocycle_of_locallyConstant_mod
    (M : Type*) [AddCommGroup M] [Module S M] [Module A M] [IsScalarTower A S M]
    (hinj : Function.Injective (algebraMap A K)) {i j : ι} {I : Ideal A}
    (hIi : blockReducibilityIdeal Aij i ≤ I) (hIj : blockReducibilityIdeal Aij j ≤ I)
    (hIS : ∀ r ∈ I, algebraMap A S r = 0) (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
    (φ : (Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M)
    [TopologicalSpace (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
      (multiBlockGMADiagRep hinj j hIj hIS ρ) M)]
    (hloc_diag : IsLocallyConstant (fun g ↦
      multiBlockGMADiagMod hinj j hIj (ρ g : multiBlockGMA d Aij hdiag hmul)))
    (hloc_off : IsLocallyConstant (fun g ↦
      (multiBlockGMAOffDiag (ρ g : multiBlockGMA d Aij hdiag hmul) i j).map
        (I • (⊤ : Submodule A (Aij i j))).mkQ)) :
    Continuous (multiBlockGMACocycle hinj hIi hIj hIS ρ φ) :=
  (isLocallyConstant_multiBlockGMACocycle_of_locallyConstant_mod M hinj hIi hIj hIS ρ φ
    hloc_diag hloc_off).continuous

section ModContH1
variable (M : Type*) [AddCommGroup M] [Module S M] [Module A M] [IsScalarTower A S M]
  (hinj : Function.Injective (algebraMap A K)) {i j : ι} (hij : i ≠ j) {I : Ideal A}
  (hIi : blockReducibilityIdeal Aij i ≤ I) (hIj : blockReducibilityIdeal Aij j ≤ I)
  (hIS : ∀ r ∈ I, algebraMap A S r = 0) (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
  (hloc_diag : IsLocallyConstant (fun g ↦
    multiBlockGMADiagMod hinj j hIj (ρ g : multiBlockGMA d Aij hdiag hmul)))
  (hloc_off : IsLocallyConstant (fun g ↦
    (multiBlockGMAOffDiag (ρ g : multiBlockGMA d Aij hdiag hmul) i j).map
      (I • (⊤ : Submodule A (Aij i j))).mkQ))
  [TopologicalSpace (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
    (multiBlockGMADiagRep hinj j hIj hIS ρ) M)]
  [IsTopologicalAddGroup (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
    (multiBlockGMADiagRep hinj j hIj hIS ρ) M)]
  [ContinuousSMul G (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
    (multiBlockGMADiagRep hinj j hIj hIS ρ) M)]

/-- Profinite continuous cohomology extraction into `TauCeti.ContCohomology.H1` when `ρ` is
locally constant modulo `I`. -/
@[expose] noncomputable def multiBlockGMACocycleToProfiniteContH1OfMod :
    ((Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M) →+ TauCeti.ContCohomology.H1 G
      (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
        (multiBlockGMADiagRep hinj j hIj hIS ρ) M) where
  toFun φ := TauCeti.ContCohomology.H1pi G _ ⟨multiBlockGMACocycle hinj hIi hIj hIS ρ φ,
    TauCeti.ContCohomology.mem_Z1_iff.mpr
      ⟨continuous_multiBlockGMACocycle_of_locallyConstant_mod M hinj hIi hIj hIS ρ φ hloc_diag
          hloc_off,
        NumberTheory.isOneCocycle_iff_isCocycle₁.mp
          (isOneCocycle_multiBlockGMACocycle hinj hij hIi hIj hIS ρ φ)⟩⟩
  map_zero' := TauCeti.ContCohomology.H1pi_eq_zero_iff.mpr <| by
    have h0 : multiBlockGMACocycle hinj hIi hIj hIS ρ (0 : _ →ₗ[A] M) = 0 := by
      funext g; apply BlockGMAAdjoint.ext; ext p q; simp [toMatrix_multiBlockGMACocycle]
    change multiBlockGMACocycle hinj hIi hIj hIS ρ (0 : _ →ₗ[A] M) ∈ _; rw [h0]; exact zero_mem _
  map_add' φ₁ φ₂ := by
    rw [← map_add]; congr 1; apply Subtype.ext; funext g; apply BlockGMAAdjoint.ext; ext p q
    simp [toMatrix_multiBlockGMACocycle, smul_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem multiBlockGMACocycleToProfiniteContH1OfMod_apply
    (φ : (Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M) :
    multiBlockGMACocycleToProfiniteContH1OfMod M hinj hij hIi hIj hIS ρ hloc_diag hloc_off φ =
      TauCeti.ContCohomology.H1pi G _ ⟨multiBlockGMACocycle hinj hIi hIj hIS ρ φ,
        TauCeti.ContCohomology.mem_Z1_iff.mpr
          ⟨continuous_multiBlockGMACocycle_of_locallyConstant_mod M hinj hIi hIj hIS ρ φ hloc_diag
              hloc_off,
            NumberTheory.isOneCocycle_iff_isCocycle₁.mp
              (isOneCocycle_multiBlockGMACocycle hinj hij hIi hIj hIS ρ φ)⟩⟩ := rfl

/-- Injectivity of `multiBlockGMACocycleToProfiniteContH1OfMod` under `MonoidAlgebra` surjectivity.
-/
theorem multiBlockGMACocycleToProfiniteContH1OfMod_injective [Nonempty (d i)] [Nonempty (d j)]
    (hsurj : Function.Surjective (MonoidAlgebra.lift A (multiBlockGMA d Aij hdiag hmul) G
      ((Units.coeHom (multiBlockGMA d Aij hdiag hmul)).comp ρ))) :
    Function.Injective
      (multiBlockGMACocycleToProfiniteContH1OfMod M hinj hij hIi hIj hIS ρ hloc_diag hloc_off) := by
  rw [injective_iff_map_eq_zero]; intro φ hφ
  have hB := TauCeti.ContCohomology.H1pi_eq_zero_iff.mp
    ((multiBlockGMACocycleToProfiniteContH1OfMod_apply _ _ _ _ _ _ _ _ _ _).symm.trans hφ)
  have hcls : multiBlockGMACocycleClass M hinj hij hIi hIj hIS ρ φ = 0 := by
    rw [multiBlockGMACocycleClass_apply, NumberTheory.firstCohomologyMk_eq_zero_iff]
    exact NumberTheory.mem_oneCoboundaryAddSubgroup_iff_isCoboundary₁.mpr
      (TauCeti.ContCohomology.mem_B1_iff.mp hB)
  exact multiBlockGMACocycleClass_injective hinj hij hIi hIj hIS ρ hsurj
    (hcls.trans (map_zero _).symm)
end ModContH1

section ModProfiniteTop
variable [IsTopologicalGroup G] {d : ι → Type uG} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
  {Aij : ι → ι → Submodule A K} {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
  {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k} (M : Type uG) [AddCommGroup M] [Module S M]
  [Module A M] [IsScalarTower A S M] (hinj : Function.Injective (algebraMap A K)) {i j : ι}
  (hij : i ≠ j) {I : Ideal A} (hIi : blockReducibilityIdeal Aij i ≤ I)
  (hIj : blockReducibilityIdeal Aij j ≤ I) (hIS : ∀ r ∈ I, algebraMap A S r = 0)
  (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
  (hloc_diag : IsLocallyConstant (fun g ↦
    multiBlockGMADiagMod hinj j hIj (ρ g : multiBlockGMA d Aij hdiag hmul)))
  (hloc_off : IsLocallyConstant (fun g ↦
    (multiBlockGMAOffDiag (ρ g : multiBlockGMA d Aij hdiag hmul) i j).map
      (I • (⊤ : Submodule A (Aij i j))).mkQ))
  [TopologicalSpace (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
    (multiBlockGMADiagRep hinj j hIj hIS ρ) M)]
  [DiscreteTopology (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
    (multiBlockGMADiagRep hinj j hIj hIS ρ) M)]
  [ContinuousSMul G (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
    (multiBlockGMADiagRep hinj j hIj hIS ρ) M)]

/-- Profinite extraction into Mathlib's `continuousCohomology 1` when `ρ` is locally constant
modulo `I`. -/
@[expose] noncomputable def multiBlockGMACocycleToProfiniteContinuousCohomologyOfMod :
    ((Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M) →+ continuousCohomology 1
      (TauCeti.ofDiscreteModule ℤ G (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
        (multiBlockGMADiagRep hinj j hIj hIS ρ) M)) :=
  (TauCeti.ContCohomology.explicitH1AddEquivContinuousCohomology G _).toAddMonoidHom.comp
    (multiBlockGMACocycleToProfiniteContH1OfMod M hinj hij hIi hIj hIS ρ hloc_diag hloc_off)

@[simp, grind =]
theorem multiBlockGMACocycleToProfiniteContinuousCohomologyOfMod_apply
    (φ : (Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M) :
    multiBlockGMACocycleToProfiniteContinuousCohomologyOfMod M hinj hij hIi hIj hIS ρ hloc_diag
        hloc_off φ =
      TauCeti.ContCohomology.explicitH1AddEquivContinuousCohomology G _
        (multiBlockGMACocycleToProfiniteContH1OfMod M hinj hij hIi hIj hIS ρ hloc_diag
          hloc_off φ) := rfl

/-- Injectivity of `multiBlockGMACocycleToProfiniteContinuousCohomologyOfMod`. -/
theorem multiBlockGMACocycleToProfiniteContinuousCohomologyOfMod_injective
    [Nonempty (d i)] [Nonempty (d j)]
    (hsurj : Function.Surjective (MonoidAlgebra.lift A (multiBlockGMA d Aij hdiag hmul) G
      ((Units.coeHom (multiBlockGMA d Aij hdiag hmul)).comp ρ))) :
    Function.Injective (multiBlockGMACocycleToProfiniteContinuousCohomologyOfMod M hinj hij hIi
      hIj hIS ρ hloc_diag hloc_off) :=
  (TauCeti.ContCohomology.explicitH1AddEquivContinuousCohomology G _).injective.comp
    (multiBlockGMACocycleToProfiniteContH1OfMod_injective M hinj hij hIi hIj hIS ρ hloc_diag
      hloc_off hsurj)

end ModProfiniteTop

end ProfiniteMod

end ProfiniteCohomology

/-! ### 2. Burnside–Nakayama injectivity and Bellaïche–Chenevier `R`-factoring isomorphism -/

section BurnsideNakayamaAndRFactoring

section BurnsideNakayama
variable {S : Type uS} {G : Type uG} {A K : Type*} [CommRing A] [IsLocalRing A] [CommRing K]
  [Algebra A K] [CommRing S] [Algebra A S] [Group G] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {d : ι → Type u₁} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] {Aij : ι → ι → Submodule A K}
  {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
  {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k} [Module.Finite A (multiBlockGMA d Aij hdiag hmul)]
  {i j : ι} [Nonempty (d i)] [Nonempty (d j)] (hij : i ≠ j) {I : Ideal A}
  (hIi : blockReducibilityIdeal Aij i ≤ I) (hIj : blockReducibilityIdeal Aij j ≤ I)
  (hIS : ∀ r ∈ I, algebraMap A S r = 0) (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
  (M : Type uM) [AddCommGroup M] [Module S M] [Module A M] [IsScalarTower A S M]
  (hinj : Function.Injective (algebraMap A K))

/-- **Burnside–Nakayama Injectivity in `H¹`**. -/
theorem multiBlockGMACocycleClass_injective_of_mod_maximalIdeal
    (hmod : ∀ x : multiBlockGMA d Aij hdiag hmul, ∃ w : MonoidAlgebra A G,
      x - MonoidAlgebra.lift A (multiBlockGMA d Aij hdiag hmul) G
        ((Units.coeHom (multiBlockGMA d Aij hdiag hmul)).comp ρ) w ∈
          IsLocalRing.maximalIdeal A • (⊤ : Submodule A (multiBlockGMA d Aij hdiag hmul))) :
    Function.Injective (multiBlockGMACocycleClass M hinj hij hIi hIj hIS ρ) :=
  multiBlockGMACocycleClass_injective hinj hij hIi hIj hIS ρ
    (surjective_monoidAlgebraLift_of_mod_maximalIdeal ρ hmod)

/-- **Burnside–Nakayama Injectivity in `Ext¹`**. -/
theorem multiBlockGMACocycleExtClass_injective_of_mod_maximalIdeal
    [HasExt.{wExt} (Rep.{max uS u₁ u₁ uM} S G)]
    (hmod : ∀ x : multiBlockGMA d Aij hdiag hmul, ∃ w : MonoidAlgebra A G,
      x - MonoidAlgebra.lift A (multiBlockGMA d Aij hdiag hmul) G
        ((Units.coeHom (multiBlockGMA d Aij hdiag hmul)).comp ρ) w ∈
          IsLocalRing.maximalIdeal A • (⊤ : Submodule A (multiBlockGMA d Aij hdiag hmul))) :
    Function.Injective (multiBlockGMACocycleExtClass hij hIi hIj hIS ρ M hinj :
      ((Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M) →ₛₗ[algebraMap A S] Ext.{wExt}
        (uliftRep.{uS, uG, max u₁ uM} (matrixGLRep (multiBlockGMADiagRep hinj j hIj hIS ρ)))
        (uliftRep.{uS, uG, u₁} (matrixRepTensor (M := M) (multiBlockGMADiagRep hinj i hIi hIS ρ)))
        1) :=
  multiBlockGMACocycleExtClass_injective hij hIi hIj hIS ρ M hinj
    (surjective_monoidAlgebraLift_of_mod_maximalIdeal ρ hmod)
end BurnsideNakayama

section RFactoringBase
variable {S : Type uS} {G : Type uG} {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]
  [CommRing S] [Algebra A S] [Group G] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {d : ι → Type u₁} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] {Aij : ι → ι → Submodule A K}
  {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
  {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k} {M : Type uM} [AddCommGroup M] [Module S M]
  (hinj : Function.Injective (algebraMap A K)) {i j : ι} {I : Ideal A}
  (hIi : blockReducibilityIdeal Aij i ≤ I) (hIj : blockReducibilityIdeal Aij j ≤ I)
  (hIS : ∀ r ∈ I, algebraMap A S r = 0) (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)

/-- Cocycle-level `R`-factoring predicate on `extensionRep c`. -/
@[expose] def FactorsThroughMultiBlockGMACocycle (c : NumberTheory.oneCocycleAddSubgroup G
    (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
      (multiBlockGMADiagRep hinj j hIj hIS ρ) M)) : Prop :=
  ∃ α : multiBlockGMA d Aij hdiag hmul →+* Module.End S (extensionRep c).V,
    (∀ a : A, α (algebraMap A _ a) = algebraMap A S a • LinearMap.id) ∧
    (∀ g : G, α (ρ g : multiBlockGMA d Aij hdiag hmul) = (extensionRep c).ρ g) ∧
    (∀ (x : multiBlockGMA d Aij hdiag hmul) (u : ULift.{u₁} ((d i → S) ⊗[S] M)),
      α x (u, 0) = (ULift.up.{u₁} (((multiBlockGMADiag x i).map
        (algebraMap A S)).mulVecLin.rTensor M u.down), 0)) ∧
    (∀ (x : multiBlockGMA d Aij hdiag hmul) (z : (extensionRep c).V),
      (α x z).2 = ULift.up.{max u₁ uM} (((multiBlockGMADiag x j).map (algebraMap A S)) *ᵥ
        z.2.down))

@[simp, grind =]
theorem factorsThroughMultiBlockGMACocycle_iff (c : NumberTheory.oneCocycleAddSubgroup G
    (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
      (multiBlockGMADiagRep hinj j hIj hIS ρ) M)) :
    FactorsThroughMultiBlockGMACocycle hinj hIi hIj hIS ρ c ↔
      ∃ α : multiBlockGMA d Aij hdiag hmul →+* Module.End S (extensionRep c).V,
        (∀ a : A, α (algebraMap A _ a) = algebraMap A S a • LinearMap.id) ∧
        (∀ g : G, α (ρ g : multiBlockGMA d Aij hdiag hmul) = (extensionRep c).ρ g) ∧
        (∀ (x : multiBlockGMA d Aij hdiag hmul) (u : ULift.{u₁} ((d i → S) ⊗[S] M)),
          α x (u, 0) = (ULift.up.{u₁} (((multiBlockGMADiag x i).map
            (algebraMap A S)).mulVecLin.rTensor M u.down), 0)) ∧
        (∀ (x : multiBlockGMA d Aij hdiag hmul) (z : (extensionRep c).V),
          (α x z).2 = ULift.up.{max u₁ uM} (((multiBlockGMADiag x j).map (algebraMap A S)) *ᵥ
            z.2.down)) :=
  Iff.rfl

/-- Cohomology-class `R`-factoring predicate on `H¹(G, BlockGMAAdjoint ρ_i ρ_j M)`. -/
@[expose] def FactorsThroughMultiBlockGMA (ξ : NumberTheory.FirstCohomology G
    (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
      (multiBlockGMADiagRep hinj j hIj hIS ρ) M)) : Prop :=
  ∃ c : NumberTheory.oneCocycleAddSubgroup G (BlockGMAAdjoint
      (multiBlockGMADiagRep hinj i hIi hIS ρ) (multiBlockGMADiagRep hinj j hIj hIS ρ) M),
    NumberTheory.firstCohomologyMk G _ c = ξ ∧
      FactorsThroughMultiBlockGMACocycle hinj hIi hIj hIS ρ c

@[simp, grind =]
theorem factorsThroughMultiBlockGMA_iff (ξ : NumberTheory.FirstCohomology G
    (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
      (multiBlockGMADiagRep hinj j hIj hIS ρ) M)) :
    FactorsThroughMultiBlockGMA hinj hIi hIj hIS ρ ξ ↔
      ∃ c : NumberTheory.oneCocycleAddSubgroup G (BlockGMAAdjoint
          (multiBlockGMADiagRep hinj i hIi hIS ρ) (multiBlockGMADiagRep hinj j hIj hIS ρ) M),
        NumberTheory.firstCohomologyMk G _ c = ξ ∧
          FactorsThroughMultiBlockGMACocycle hinj hIi hIj hIS ρ c :=
  Iff.rfl

/-- `Ext¹`-level `R`-factoring predicate. -/
@[expose] def FactorsThroughMultiBlockGMAExt [HasExt.{wExt} (Rep.{max uS u₁ u₁ uM} S G)]
    (α : Ext.{wExt} (uliftRep.{uS, uG, max u₁ uM}
        (matrixGLRep (multiBlockGMADiagRep hinj j hIj hIS ρ)))
      (uliftRep.{uS, uG, u₁} (matrixRepTensor (M := M) (multiBlockGMADiagRep hinj i hIi hIS ρ)))
      1) : Prop :=
  ∃ ξ, FactorsThroughMultiBlockGMA hinj hIi hIj hIS ρ ξ ∧
    firstCohomologyToExt (ρ₁ := multiBlockGMADiagRep hinj i hIi hIS ρ)
      (ρ₂ := multiBlockGMADiagRep hinj j hIj hIS ρ) M ξ = α

@[simp, grind =]
theorem factorsThroughMultiBlockGMAExt_iff [HasExt.{wExt} (Rep.{max uS u₁ u₁ uM} S G)]
    (α : Ext.{wExt} (uliftRep.{uS, uG, max u₁ uM}
        (matrixGLRep (multiBlockGMADiagRep hinj j hIj hIS ρ)))
      (uliftRep.{uS, uG, u₁} (matrixRepTensor (M := M) (multiBlockGMADiagRep hinj i hIi hIS ρ)))
      1) :
    FactorsThroughMultiBlockGMAExt (M := M) hinj hIi hIj hIS ρ α ↔
      ∃ ξ, FactorsThroughMultiBlockGMA hinj hIi hIj hIS ρ ξ ∧
        firstCohomologyToExt (ρ₁ := multiBlockGMADiagRep hinj i hIi hIS ρ)
          (ρ₂ := multiBlockGMADiagRep hinj j hIj hIS ρ) M ξ = α :=
  Iff.rfl

private abbrev ExtProd (di dj : Type u₁) :=
  ULift.{u₁} ((di → S) ⊗[S] M) × ULift.{max u₁ uM} (dj → S)

private def extEquiv {c : NumberTheory.oneCocycleAddSubgroup G (BlockGMAAdjoint
    (multiBlockGMADiagRep hinj i hIi hIS ρ) (multiBlockGMADiagRep hinj j hIj hIS ρ) M)} :
    (extensionRep c).V ≃ₗ[S] ExtProd (S := S) (M := M) (d i) (d j) where
  toFun z := z; invFun z := z; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

private def conjEnd {R V W : Type*} [Ring R] [AddCommGroup V] [Module S V] [AddCommGroup W]
    [Module S W] (e : V ≃ₗ[S] W) (α : R →+* Module.End S V) : R →+* Module.End S W where
  toFun x := e.toLinearMap ∘ₗ α x ∘ₗ e.symm.toLinearMap
  map_one' := LinearMap.ext fun _ ↦ by simp
  map_zero' := LinearMap.ext fun _ ↦ by simp
  map_mul' _ _ := LinearMap.ext fun _ ↦ by simp [Module.End.mul_eq_comp]
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp

private lemma matMulLeft_homTensor {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁]
    [DecidableEq n₂] {ρ₁ : G →* Matrix.GeneralLinearGroup n₁ S}
    {ρ₂ : G →* Matrix.GeneralLinearGroup n₂ S} (B : Matrix n₁ n₁ S)
    (X : BlockGMAAdjoint (G := G) ρ₁ ρ₂ M) (v : n₂ → S) :
    blockGMAAdjointEquivHomTensor M (⟨matMulLeft B X.toMatrix⟩ : BlockGMAAdjoint ρ₁ ρ₂ M) v =
      (Matrix.mulVecLin B).rTensor M (blockGMAAdjointEquivHomTensor M X v) := by
  rw [blockGMAAdjointEquivHomTensor_apply, blockGMAAdjointEquivHomTensor_apply, map_sum]
  have h1 : ∀ p q, (v q • Pi.single p (1 : S)) ⊗ₜ[S] (∑ k, B p k • X.toMatrix k q) =
      ∑ k, ((B p k * v q) • Pi.single p (1 : S)) ⊗ₜ[S] X.toMatrix k q := fun p q ↦ by
    rw [TensorProduct.tmul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← TensorProduct.smul_tmul, smul_smul]
  have hmv : ∀ (k : n₁) (c : S), B.mulVecLin (c • Pi.single k (1 : S)) =
      ∑ p, (B p k * c) • Pi.single p (1 : S) := fun k c ↦ by
    ext p; simp [Pi.single_apply, Finset.sum_apply, mul_comm]
  change ∑ p, ∑ q, (v q • Pi.single p (1 : S)) ⊗ₜ[S] (∑ k, B p k • X.toMatrix k q) = _
  simp_rw [h1]; rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm,
    Finset.sum_comm]
  simp only [map_sum, LinearMap.rTensor_tmul, hmv, TensorProduct.sum_tmul]

private lemma matMulRight_homTensor {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁]
    [DecidableEq n₂] {ρ₁ : G →* Matrix.GeneralLinearGroup n₁ S}
    {ρ₂ : G →* Matrix.GeneralLinearGroup n₂ S} (X : BlockGMAAdjoint (G := G) ρ₁ ρ₂ M)
    (D : Matrix n₂ n₂ S) (v : n₂ → S) :
    blockGMAAdjointEquivHomTensor M (⟨matMulRight X.toMatrix D⟩ : BlockGMAAdjoint ρ₁ ρ₂ M) v =
      blockGMAAdjointEquivHomTensor M X (D *ᵥ v) := by
  rw [blockGMAAdjointEquivHomTensor_apply, blockGMAAdjointEquivHomTensor_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have h1 : ∀ q, (v q • Pi.single p (1 : S)) ⊗ₜ[S] matMulRight X.toMatrix D p q =
      ∑ k, ((D k q * v q) • Pi.single p (1 : S)) ⊗ₜ[S] X.toMatrix p k := fun q ↦ by
    rw [matMulRight_apply, TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← TensorProduct.smul_tmul, smul_smul]
  simp_rw [h1]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← TensorProduct.sum_tmul, ← Finset.sum_smul]; rfl

private lemma prod_idem_actions (hinj : Function.Injective (algebraMap A K)) (hij : i ≠ j)
    {β : multiBlockGMA d Aij hdiag hmul →+* Module.End S (ExtProd (S := S) (M := M) (d i) (d j))}
    (hsub : ∀ x u, β x (u, 0) = (ULift.up.{u₁} (((multiBlockGMADiag x i).map
      (algebraMap A S)).mulVecLin.rTensor M u.down), 0))
    (hquot : ∀ x z, (β x z).2 = ULift.up.{max u₁ uM} (((multiBlockGMADiag x j).map
      (algebraMap A S)) *ᵥ z.2.down)) :
    (∀ u, β (multiBlockIdem d hdiag hmul i) (u, 0) = (u, 0)) ∧
    (∀ z, (β (multiBlockIdem d hdiag hmul i) z).2 = 0) ∧
    (∀ u, β (multiBlockIdem d hdiag hmul j) (u, 0) = 0) ∧
    (∀ z, (β (multiBlockIdem d hdiag hmul j) z).2 = z.2) ∧
    (β (multiBlockIdem d hdiag hmul i) + β (multiBlockIdem d hdiag hmul j) = LinearMap.id) ∧
    (∀ k : ι, k ≠ i → k ≠ j → β (multiBlockIdem d hdiag hmul k) = 0) := by
  have hmap1 : ∀ m [Fintype m] [DecidableEq m], Matrix.map (1 : Matrix m m A) (algebraMap A S) =
      1 := fun m _ _ ↦ by ext p q; by_cases hpq : p = q <;> [subst hpq; skip] <;> simp [*]
  have hei_s : ∀ u, β (multiBlockIdem d hdiag hmul i) (u, 0) = (u, 0) := fun u ↦ by
    rw [hsub, multiBlockIdem_def, multiBlockGMADiag_multiBlockGMAMk hinj]; simp only [↓reduceIte]
    exact Prod.ext (ULift.ext (by rw [hmap1, Matrix.mulVecLin_one, LinearMap.rTensor_id]; rfl)) rfl
  have hei_q : ∀ z, (β (multiBlockIdem d hdiag hmul i) z).2 = 0 := fun z ↦ by
    rw [hquot, multiBlockIdem_def, multiBlockGMADiag_multiBlockGMAMk hinj]
    exact ULift.ext (by simp [hij.symm])
  have hej_s : ∀ u, β (multiBlockIdem d hdiag hmul j) (u, 0) = 0 := fun u ↦ by
    rw [hsub, multiBlockIdem_def, multiBlockGMADiag_multiBlockGMAMk hinj]
    exact Prod.ext (ULift.ext (by simp [hij])) rfl
  have hej_q : ∀ z, (β (multiBlockIdem d hdiag hmul j) z).2 = z.2 := fun z ↦ by
    rw [hquot, multiBlockIdem_def, multiBlockGMADiag_multiBlockGMAMk hinj]; simp only [↓reduceIte]
    exact ULift.ext (by rw [hmap1, Matrix.one_mulVec])
  have hsum : β (multiBlockIdem d hdiag hmul i) + β (multiBlockIdem d hdiag hmul j) =
      LinearMap.id := LinearMap.ext fun z ↦ by
    let Fv := (β (multiBlockIdem d hdiag hmul j) (0, z.2)).1
    have hej_z2 : β (multiBlockIdem d hdiag hmul j) (0, z.2) = (Fv, z.2) :=
      Prod.ext rfl (hej_q (0, z.2))
    have h0 : β (multiBlockIdem d hdiag hmul i) (β (multiBlockIdem d hdiag hmul j) (0, z.2)) =
        0 := by
      rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul,
        multiBlockIdem_mul_ne d hdiag hmul hij, map_zero, LinearMap.zero_apply]
    rw [hej_z2, show (Fv, z.2) = (Fv, (0 : ULift.{max u₁ uM} (d j → S))) + (0, z.2) from
      Prod.ext (add_zero _).symm (zero_add _).symm, map_add, hei_s Fv] at h0
    have hei_z2 : β (multiBlockIdem d hdiag hmul i) (0, z.2) = (-Fv, 0) := by
      simpa using eq_neg_of_add_eq_zero_right h0
    rw [LinearMap.add_apply]; conv_lhs =>
      rw [show z = (z.1, 0) + (0, z.2) from Prod.ext (add_zero _).symm (zero_add _).symm,
        map_add, map_add, hei_s, hej_s, hei_z2, hej_z2]
    exact Prod.ext (by simp) (by simp)
  exact ⟨hei_s, hei_q, hej_s, hej_q, hsum, fun k hki hkj ↦ by
    calc β (multiBlockIdem d hdiag hmul k)
        = β (multiBlockIdem d hdiag hmul k) *
            (β (multiBlockIdem d hdiag hmul i) + β (multiBlockIdem d hdiag hmul j)) := by
          rw [hsum, Module.End.mul_eq_comp, LinearMap.comp_id]
      _ = 0 := by
          simp only [mul_add, ← map_mul, multiBlockIdem_mul_ne d hdiag hmul hki,
            multiBlockIdem_mul_ne d hdiag hmul hkj, map_zero, add_zero]⟩

/-- Compatibility of `α` with the block idempotents `e_i, e_j, e_k`. -/
theorem FactorsThroughMultiBlockGMACocycle.idem_actions (hij : i ≠ j)
    {c : NumberTheory.oneCocycleAddSubgroup G (BlockGMAAdjoint
      (multiBlockGMADiagRep hinj i hIi hIS ρ) (multiBlockGMADiagRep hinj j hIj hIS ρ) M)}
    {α : multiBlockGMA d Aij hdiag hmul →+* Module.End S (extensionRep c).V}
    (hsub : ∀ (x : multiBlockGMA d Aij hdiag hmul) (u : ULift.{u₁} ((d i → S) ⊗[S] M)),
      α x (u, 0) = (ULift.up.{u₁} (((multiBlockGMADiag x i).map
        (algebraMap A S)).mulVecLin.rTensor M u.down), 0))
    (hquot : ∀ (x : multiBlockGMA d Aij hdiag hmul) (z : (extensionRep c).V),
      (α x z).2 = ULift.up.{max u₁ uM} (((multiBlockGMADiag x j).map (algebraMap A S)) *ᵥ
        z.2.down)) :
    (∀ u, α (multiBlockIdem d hdiag hmul i) (u, 0) = (u, 0)) ∧
    (∀ z, (α (multiBlockIdem d hdiag hmul i) z).2 = 0) ∧
    (∀ u, α (multiBlockIdem d hdiag hmul j) (u, 0) = 0) ∧
    (∀ z, (α (multiBlockIdem d hdiag hmul j) z).2 = z.2) ∧
    (α (multiBlockIdem d hdiag hmul i) + α (multiBlockIdem d hdiag hmul j) = LinearMap.id) ∧
    (∀ k : ι, k ≠ i → k ≠ j → α (multiBlockIdem d hdiag hmul k) = 0) := by
  let e := extEquiv hinj hIi hIj hIS ρ (c := c)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := prod_idem_actions hinj hij (β := conjEnd e α)
    (fun x u ↦ congrArg e (hsub x u)) (fun x z ↦ hquot x (e.symm z))
  exact ⟨fun u ↦ congrArg e.symm (h1 u), h2, fun u ↦ congrArg e.symm (h3 u), h4,
    LinearMap.ext fun z ↦ congrArg e.symm (congrArg (· (e z)) h5),
    fun k hki hkj ↦ LinearMap.ext fun z ↦ congrArg e.symm (congrArg (· (e z)) (h6 k hki hkj))⟩

/-- Under `MonoidAlgebra` surjectivity, compatibility with `ρ` forces
`FactorsThroughMultiBlockGMACocycle`. -/
theorem factorsThroughMultiBlockGMACocycle_of_compat_rho_of_surjective
    (hsurj : Function.Surjective (MonoidAlgebra.lift A (multiBlockGMA d Aij hdiag hmul) G
      ((Units.coeHom (multiBlockGMA d Aij hdiag hmul)).comp ρ)))
    (c : NumberTheory.oneCocycleAddSubgroup G (BlockGMAAdjoint
      (multiBlockGMADiagRep hinj i hIi hIS ρ) (multiBlockGMADiagRep hinj j hIj hIS ρ) M))
    (α : multiBlockGMA d Aij hdiag hmul →+* Module.End S (extensionRep c).V)
    (hA : ∀ a : A, α (algebraMap A _ a) = algebraMap A S a • LinearMap.id)
    (hρ : ∀ g : G, α (ρ g : multiBlockGMA d Aij hdiag hmul) = (extensionRep c).ρ g) :
    FactorsThroughMultiBlockGMACocycle hinj hIi hIj hIS ρ c := by
  let e := extEquiv hinj hIi hIj hIS ρ (c := c); let β := conjEnd e α
  let R := multiBlockGMA d Aij hdiag hmul
  let L := MonoidAlgebra.lift A R G ((Units.coeHom R).comp ρ)
  have hsmulA : ∀ (a : A) (x : R), β (a • x) = algebraMap A S a • β x := fun a x ↦
      LinearMap.ext fun z ↦ by
    have hAx := congrArg (· * α x) (hA a); rw [← map_mul, ← Algebra.smul_def] at hAx
    change e (α (a • x) (e.symm z)) = algebraMap A S a • e (α x (e.symm z))
    rw [hAx, Module.End.mul_eq_comp, LinearMap.smul_comp, LinearMap.id_comp,
      LinearMap.smul_apply, map_smul]
  have hmap_add : ∀ k (x y : R), (multiBlockGMADiag (x + y) k).map (algebraMap A S) =
      (multiBlockGMADiag x k).map (algebraMap A S) + (multiBlockGMADiag y k).map (algebraMap A S) :=
    fun k x y ↦ by ext p q; simp [multiBlockGMADiag_add hinj]
  have hmap_smul : ∀ k (a : A) (x : R), (multiBlockGMADiag (a • x) k).map (algebraMap A S) =
      algebraMap A S a • (multiBlockGMADiag x k).map (algebraMap A S) := fun k a x ↦ by
    ext p q; simp [multiBlockGMADiag_smul hinj]
  have hind : ∀ w : MonoidAlgebra A G,
      (∀ u : ULift.{u₁} ((d i → S) ⊗[S] M), β (L w) (u, 0) = (ULift.up.{u₁}
        (((multiBlockGMADiag (L w) i).map (algebraMap A S)).mulVecLin.rTensor M u.down), 0)) ∧
      (∀ z : ExtProd (S := S) (M := M) (d i) (d j), (β (L w) z).2 = ULift.up.{max u₁ uM}
        (((multiBlockGMADiag (L w) j).map (algebraMap A S)) *ᵥ z.2.down)) := fun w ↦ by
    induction w using MonoidAlgebra.induction_linear with
    | zero => exact ⟨fun u ↦ Prod.ext (ULift.ext (by simp [multiBlockGMADiag_zero hinj]))
        (ULift.ext (by simp)), fun z ↦ ULift.ext (by simp [multiBlockGMADiag_zero hinj])⟩
    | add w₁ w₂ hw₁ hw₂ =>
      refine ⟨fun u ↦ ?_, fun z ↦ ?_⟩
      · simp only [map_add, LinearMap.add_apply, hw₁.1, hw₂.1]
        refine Prod.ext (ULift.ext ?_) (by simp)
        rw [hmap_add, show ((multiBlockGMADiag (L w₁) i).map (algebraMap A S) +
          (multiBlockGMADiag (L w₂) i).map (algebraMap A S)).mulVecLin =
          Matrix.mulVecLin _ + Matrix.mulVecLin _ from LinearMap.ext fun _ ↦
            Matrix.add_mulVec _ _ _, LinearMap.rTensor_add, LinearMap.add_apply]; rfl
      · simp only [map_add, LinearMap.add_apply, Prod.snd_add, hw₁.2, hw₂.2]
        exact ULift.ext (by rw [hmap_add, Matrix.add_mulVec]; rfl)
    | single g a =>
      rw [MonoidAlgebra.lift_single]; dsimp only [MonoidHom.comp_apply, Units.coeHom_apply]
      rw [hsmulA]; refine ⟨fun u ↦ ?_, fun z ↦ ?_⟩
      · rw [LinearMap.smul_apply]; change algebraMap A S a • e (α (ρ g : R) (e.symm (u, 0))) = _
        rw [hρ g]
        have hbg : e ((extensionRep c).ρ g (e.symm (u, 0))) = (ULift.up.{u₁}
            (((multiBlockGMADiag (ρ g : R) i).map (algebraMap A S)).mulVecLin.rTensor M
              u.down), 0) := by
          refine Prod.ext (ULift.ext ?_)
            (ULift.ext (by change ofMatrixGL _ g 0 = 0; simp))
          change (ofMatrixGL _).tprod (Representation.trivial S G M) g u.down +
              blockGMAAdjointEquivHomTensor M _ (ofMatrixGL _ g 0) = _
          have hm : (multiBlockGMADiagRep hinj i hIi hIS ρ g : Matrix (d i) (d i) S) =
              (multiBlockGMADiag (ρ g : R) i).map (algebraMap A S) :=
            Matrix.ext fun p q ↦ coe_multiBlockGMADiagRep hinj i hIi hIS ρ g p q
          rw [map_zero, map_zero, add_zero, show (ofMatrixGL _).tprod
            (Representation.trivial S G M) g = ((multiBlockGMADiag (ρ g : R) i).map
              (algebraMap A S)).mulVecLin.rTensor M from by ext v w; simp [hm]]
        rw [hbg]; refine Prod.ext (ULift.ext ?_) (by simp)
        rw [hmap_smul, show (algebraMap A S a • (multiBlockGMADiag (ρ g : R) i).map
          (algebraMap A S)).mulVecLin = algebraMap A S a • Matrix.mulVecLin _ from
          LinearMap.ext fun _ ↦ Matrix.smul_mulVec _ _ _, LinearMap.rTensor_smul]; rfl
      · rw [LinearMap.smul_apply]
        have h2 : (β (ρ g : R) z).2 = ULift.up.{max u₁ uM}
            (((multiBlockGMADiag (ρ g : R) j).map (algebraMap A S)) *ᵥ z.2.down) := by
          change (e (α (ρ g : R) (e.symm z))).2 = _; rw [hρ g]; apply ULift.ext
          change ofMatrixGL _ g z.2.down = _; rw [ofMatrixGL_apply_apply]
          exact congrArg (· *ᵥ z.2.down)
            (Matrix.ext fun p q ↦ coe_multiBlockGMADiagRep hinj j hIj hIS ρ g p q)
        rw [show (algebraMap A S a • β (ρ g : R) z).2 = algebraMap A S a • (β (ρ g : R) z).2
          from rfl, h2]
        exact ULift.ext (by rw [hmap_smul, Matrix.smul_mulVec]; rfl)
  exact ⟨α, hA, hρ, fun x u ↦ by obtain ⟨w, rfl⟩ := hsurj x; exact congrArg e.symm ((hind w).1 u),
    fun x z ↦ by obtain ⟨w, rfl⟩ := hsurj x; exact (hind w).2 (e z)⟩

private lemma coboundary_conj
    {c₁ c₂ : NumberTheory.oneCocycleAddSubgroup G (BlockGMAAdjoint
      (multiBlockGMADiagRep hinj i hIi hIS ρ) (multiBlockGMADiagRep hinj j hIj hIS ρ) M)}
    (Y : BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
      (multiBlockGMADiagRep hinj j hIj hIS ρ) M)
    (hcY : ∀ g : G, c₁.1 g + Y = c₂.1 g + g • Y)
    (α₁ : multiBlockGMA d Aij hdiag hmul →+* Module.End S (extensionRep c₁).V)
    (hA₁ : ∀ a : A, α₁ (algebraMap A _ a) = algebraMap A S a • LinearMap.id)
    (hρ₁ : ∀ g : G, α₁ (ρ g : multiBlockGMA d Aij hdiag hmul) = (extensionRep c₁).ρ g)
    (hsub₁ : ∀ (x : multiBlockGMA d Aij hdiag hmul) (u : ULift.{u₁} ((d i → S) ⊗[S] M)),
      α₁ x (u, 0) = (ULift.up.{u₁} (((multiBlockGMADiag x i).map
        (algebraMap A S)).mulVecLin.rTensor M u.down), 0))
    (hquot₁ : ∀ (x : multiBlockGMA d Aij hdiag hmul) (z : (extensionRep c₁).V),
      (α₁ x z).2 = ULift.up.{max u₁ uM} (((multiBlockGMADiag x j).map (algebraMap A S)) *ᵥ
        z.2.down)) :
    ∃ α₂ : multiBlockGMA d Aij hdiag hmul →+* Module.End S (extensionRep c₂).V,
      (∀ x (v : ULift.{max u₁ uM} (d j → S)),
        let z₀ : (extensionRep c₁).V := (extEquiv hinj hIi hIj hIS ρ).symm
          (-ULift.up.{u₁} (blockGMAAdjointEquivHomTensor M Y v.down), v)
        (extEquiv hinj hIi hIj hIS ρ (α₂ x (0, v))).1.down =
          (extEquiv hinj hIi hIj hIS ρ (α₁ x z₀)).1.down +
            blockGMAAdjointEquivHomTensor M Y ((extEquiv hinj hIi hIj hIS ρ (α₁ x z₀)).2.down)) ∧
      (∀ a : A, α₂ (algebraMap A _ a) = algebraMap A S a • LinearMap.id) ∧
      (∀ g : G, α₂ (ρ g : multiBlockGMA d Aij hdiag hmul) = (extensionRep c₂).ρ g) ∧
      (∀ x u, α₂ x (u, 0) = (ULift.up.{u₁} (((multiBlockGMADiag x i).map
        (algebraMap A S)).mulVecLin.rTensor M u.down), 0)) ∧
      (∀ x z, (α₂ x z).2 = ULift.up.{max u₁ uM} (((multiBlockGMADiag x j).map
        (algebraMap A S)) *ᵥ z.2.down)) := by
  let e₁ := extEquiv hinj hIi hIj hIS ρ (c := c₁)
  let e₂ := extEquiv hinj hIi hIj hIS ρ (c := c₂)
  let τProd : ExtProd (S := S) (M := M) (d i) (d j) ≃ₗ[S] ExtProd (S := S) (M := M) (d i) (d j) :=
    { toFun z := (z.1 + ULift.up.{u₁} (blockGMAAdjointEquivHomTensor M Y z.2.down), z.2)
      invFun z := (z.1 - ULift.up.{u₁} (blockGMAAdjointEquivHomTensor M Y z.2.down), z.2)
      left_inv z := Prod.ext (by simp) rfl, right_inv z := Prod.ext (by simp) rfl
      map_add' _ _ := Prod.ext (ULift.ext (by simp [map_add]; abel)) rfl
      map_smul' _ _ := Prod.ext (ULift.ext (by simp [map_smul, smul_add])) rfl }
  let τ := e₁.trans (τProd.trans e₂.symm)
  let ρi := multiBlockGMADiagRep hinj i hIi hIS ρ; let ρj := multiBlockGMADiagRep hinj j hIj hIS ρ
  refine ⟨conjEnd τ α₁, fun x v ↦ ?_, fun a ↦ LinearMap.ext fun z ↦ ?_,
    fun g ↦ LinearMap.ext fun z ↦ ?_, fun x u ↦ ?_, fun x z ↦ hquot₁ x (τ.symm z)⟩
  · change (τProd (e₁ (α₁ x (e₁.symm (τProd.symm (0, v)))))).1.down = _
    dsimp only [τProd]; simp [zero_sub]; rfl
  · change τ (α₁ (algebraMap A _ a) (τ.symm z)) = algebraMap A S a • z
    rw [hA₁ a, LinearMap.smul_apply, LinearMap.id_apply, map_smul, τ.apply_symm_apply]
  · change τ (α₁ (ρ g : multiBlockGMA d Aij hdiag hmul) (τ.symm z)) = (extensionRep c₂).ρ g z
    rw [hρ₁ g]; refine congrArg e₂.symm (Prod.ext (ULift.ext ?_) rfl)
    have hsm : (ofMatrixGL ρi).tprod (Representation.trivial S G M) g
        (blockGMAAdjointEquivHomTensor M Y (e₂ z).2.down) =
        blockGMAAdjointEquivHomTensor M (g • Y) (ofMatrixGL ρj g (e₂ z).2.down) := by
      rw [blockGMAAdjointEquivHomTensor_smul_group]
      rw [show ofMatrixGL ρj g⁻¹ (ofMatrixGL ρj g (e₂ z).2.down) =
        (e₂ z).2.down from by rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul,
          inv_mul_cancel, map_one, one_apply_eq_self]]; rfl
    have hadd := congrArg (fun Z ↦ blockGMAAdjointEquivHomTensor M Z
      (ofMatrixGL ρj g (e₂ z).2.down)) (hcY g)
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply] at hadd
    change ((ofMatrixGL ρi).tprod (Representation.trivial S G M) g
        ((e₂ z).1.down - blockGMAAdjointEquivHomTensor M Y (e₂ z).2.down) +
        blockGMAAdjointEquivHomTensor M (c₁.1 g) (ofMatrixGL ρj g (e₂ z).2.down)) +
        blockGMAAdjointEquivHomTensor M Y (ofMatrixGL ρj g (e₂ z).2.down) =
      (ofMatrixGL ρi).tprod (Representation.trivial S G M) g (e₂ z).1.down +
        blockGMAAdjointEquivHomTensor M (c₂.1 g) (ofMatrixGL ρj g (e₂ z).2.down)
    rw [map_sub, hsm]; calc
      _ = (ofMatrixGL ρi).tprod (Representation.trivial S G M) g (e₂ z).1.down +
          (blockGMAAdjointEquivHomTensor M (c₁.1 g) _ + blockGMAAdjointEquivHomTensor M Y _) -
          blockGMAAdjointEquivHomTensor M (g • Y) _ := by abel
      _ = _ := by rw [hadd]; abel
  · have h0 : τProd.symm (u, 0) = (u, 0) :=
      Prod.ext (ULift.ext (by dsimp [τProd]; simp)) (ULift.ext rfl)
    change e₂.symm (τProd (e₁ (α₁ x (e₁.symm (τProd.symm (u, 0)))))) = _
    rw [h0, show e₁.symm (u, 0) = (u, 0) from rfl, hsub₁ x u]
    refine congrArg e₂.symm (Prod.ext (ULift.ext ?_) (ULift.ext rfl))
    dsimp only [τProd, e₁, extEquiv]; change _ + blockGMAAdjointEquivHomTensor M Y 0 = _
    rw [map_zero, add_zero]; rfl

/-- `FactorsThroughMultiBlockGMACocycle` is invariant under cohomology equivalence. -/
theorem factorsThroughMultiBlockGMACocycle_iff_of_cohomologous
    {c₁ c₂ : NumberTheory.oneCocycleAddSubgroup G (BlockGMAAdjoint
      (multiBlockGMADiagRep hinj i hIi hIS ρ) (multiBlockGMADiagRep hinj j hIj hIS ρ) M)}
    (hcoh : NumberTheory.firstCohomologyMk G _ c₁ = NumberTheory.firstCohomologyMk G _ c₂) :
    FactorsThroughMultiBlockGMACocycle hinj hIi hIj hIS ρ c₁ ↔
      FactorsThroughMultiBlockGMACocycle hinj hIi hIj hIS ρ c₂ := by
  have hdir : ∀ {a b : NumberTheory.oneCocycleAddSubgroup G (BlockGMAAdjoint
      (multiBlockGMADiagRep hinj i hIi hIS ρ) (multiBlockGMADiagRep hinj j hIj hIS ρ) M)},
      NumberTheory.firstCohomologyMk G _ a = NumberTheory.firstCohomologyMk G _ b →
      FactorsThroughMultiBlockGMACocycle hinj hIi hIj hIS ρ a →
      FactorsThroughMultiBlockGMACocycle hinj hIi hIj hIS ρ b := by
    intro a b hab ⟨α, hA, hρ, hsub, hquot⟩
    rw [NumberTheory.firstCohomologyMk_eq_iff, NumberTheory.mem_oneCoboundaryAddSubgroup_iff] at hab
    obtain ⟨Y, hY⟩ := hab
    have hcY : ∀ g, a.1 g + Y = b.1 g + g • Y := fun g ↦ by
      have hg : g • Y - Y = a.1 g - b.1 g := by
        simpa [NumberTheory.principalOneCoboundary_apply] using congrFun hY g
      calc a.1 g + Y = (a.1 g - b.1 g) + b.1 g + Y := by abel
        _ = (g • Y - Y) + b.1 g + Y := by rw [hg]
        _ = b.1 g + g • Y := by abel
    obtain ⟨α₂, -, hA₂, hρ₂, hsub₂, hquot₂⟩ :=
      coboundary_conj hinj hIi hIj hIS ρ Y hcY α hA hρ hsub hquot
    exact ⟨α₂, hA₂, hρ₂, hsub₂, hquot₂⟩
  exact ⟨hdir hcoh, hdir hcoh.symm⟩
end RFactoringBase

section RFactoringIso
variable {S : Type uS} {G : Type uG} {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]
  [CommRing S] [Algebra A S] [Group G] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {d : ι → Type u₁} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] {Aij : ι → ι → Submodule A K}
  {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
  {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}
  {M : Type uM} [AddCommGroup M] [Module S M] [Module A M] [IsScalarTower A S M]
  (hinj : Function.Injective (algebraMap A K)) {i j : ι} {I : Ideal A}
  (hIi : blockReducibilityIdeal Aij i ≤ I) (hIj : blockReducibilityIdeal Aij j ≤ I)
  (hIS : ∀ r ∈ I, algebraMap A S r = 0) (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)

private lemma quot_diagMod_eq (k : ι) (hIk : blockReducibilityIdeal Aij k ≤ I)
    (x : multiBlockGMA d Aij hdiag hmul) :
    ((quotToBase hIS).mapMatrix.comp (multiBlockGMADiagMod hinj k hIk).toRingHom) x =
      (multiBlockGMADiag x k).map (algebraMap A S) := by
  ext p q; simp [multiBlockGMADiagMod_apply, quotToBase_mk]

private lemma offDiag_mul_sub_mem {i j : ι} (hij : i ≠ j)
    (x y : multiBlockGMA d Aij hdiag hmul) (p : d i) (q : d j) :
    multiBlockGMAOffDiag (x * y) i j p q -
      ((∑ r : d i, multiBlockGMADiag x i p r • multiBlockGMAOffDiag y i j r q) +
        (∑ r : d j, multiBlockGMADiag y j r q • multiBlockGMAOffDiag x i j p r)) ∈
      compositeSubmodule Aij i j := by
  rw [mem_compositeSubmodule_iff, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_sum,
    Submodule.coe_sum, coe_multiBlockGMAOffDiag]; simp_rw [Submodule.coe_smul_of_tower]
  have hxy : (x * y).1 ⟨i, p⟩ ⟨j, q⟩ =
      (∑ r : d i, x.1 ⟨i, p⟩ ⟨i, r⟩ * y.1 ⟨i, r⟩ ⟨j, q⟩) +
      (∑ r : d j, x.1 ⟨i, p⟩ ⟨j, r⟩ * y.1 ⟨j, r⟩ ⟨j, q⟩) +
      ∑ k ∈ (Finset.univ.erase i).erase j, ∑ r : d k, x.1 ⟨i, p⟩ ⟨k, r⟩ * y.1 ⟨k, r⟩ ⟨j, q⟩ := by
    simp only [Subalgebra.coe_mul, Matrix.mul_apply, Fintype.sum_sigma]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      add_assoc, add_comm (∑ r : d j, _) _, ← add_assoc]
  have h1 : (∑ r : d i, (multiBlockGMADiag x i p r • multiBlockGMAOffDiag y i j r q : K)) =
      ∑ r : d i, x.1 ⟨i, p⟩ ⟨i, r⟩ * y.1 ⟨i, r⟩ ⟨j, q⟩ :=
    Finset.sum_congr rfl fun r _ ↦ by simp [Algebra.smul_def]
  have h2 : (∑ r : d j, (multiBlockGMADiag y j r q • multiBlockGMAOffDiag x i j p r : K)) =
      ∑ r : d j, x.1 ⟨i, p⟩ ⟨j, r⟩ * y.1 ⟨j, r⟩ ⟨j, q⟩ :=
    Finset.sum_congr rfl fun r _ ↦ by simp [Algebra.smul_def, mul_comm]
  rw [hxy, h1, h2, add_sub_cancel_left]
  exact Submodule.sum_mem _ fun k hk ↦ Submodule.sum_mem _ fun r _ ↦
    Submodule.mem_iSup_of_mem k <| Submodule.mem_iSup_of_mem (Finset.mem_erase.mp
      (Finset.mem_erase.mp hk).2).1 <| Submodule.mem_iSup_of_mem (Finset.mem_erase.mp hk).1 <|
        Submodule.mul_mem_mul ((mem_multiBlockGMA_iff.mp x.2) i k p r)
          ((mem_multiBlockGMA_iff.mp y.2) k j r q)

private noncomputable def triEnd (B : Matrix (d i) (d i) S) (C : Matrix (d j) (d j) S)
    (F : BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
      (multiBlockGMADiagRep hinj j hIj hIS ρ) M) : Module.End S (ExtProd (S := S) (M :=
        M) (d i) (d j)) where
  toFun z := (ULift.up.{u₁} (B.mulVecLin.rTensor M z.1.down +
    blockGMAAdjointEquivHomTensor M F z.2.down), ULift.up.{max u₁ uM} (C *ᵥ z.2.down))
  map_add' z₁ z₂ := Prod.ext (ULift.ext (by
    change (B.mulVecLin.rTensor M) (z₁.1.down + z₂.1.down) +
      blockGMAAdjointEquivHomTensor M F (z₁.2.down + z₂.2.down) = _
    rw [map_add, map_add, add_add_add_comm]; rfl)) (ULift.ext (Matrix.mulVec_add _ _ _))
  map_smul' s z := Prod.ext (ULift.ext (by
    change B.mulVecLin.rTensor M (s • z.1.down) + blockGMAAdjointEquivHomTensor M F (s • z.2.down) =
      s • (B.mulVecLin.rTensor M z.1.down + blockGMAAdjointEquivHomTensor M F z.2.down)
    rw [map_smul, map_smul, smul_add])) (ULift.ext (Matrix.mulVec_smul _ _ _))

private noncomputable def offDiagAction (hij : i ≠ j)
    (φ : (Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M) :
    multiBlockGMA d Aij hdiag hmul →+* Module.End S (ExtProd (S := S) (M := M) (d i) (d j)) :=
  let δi := (quotToBase hIS).mapMatrix.comp (multiBlockGMADiagMod hinj i hIi).toRingHom
  let δj := (quotToBase hIS).mapMatrix.comp (multiBlockGMADiagMod hinj j hIj).toRingHom
  let φ' : Aij i j →ₗ[A] M := φ.comp (compositeSubmodule Aij i j).mkQ
  { toFun x := triEnd hinj hIi hIj hIS ρ (δi x) (δj x) ⟨(multiBlockGMAOffDiag x i j).map φ'⟩
    map_one' := LinearMap.ext fun z ↦ by
      have h1 : (multiBlockGMAOffDiag (1 : multiBlockGMA d Aij hdiag hmul) i j).map φ' = 0 := by
        ext p q; have h0 : multiBlockGMAOffDiag (1 : multiBlockGMA d Aij hdiag hmul) i j p q = 0 :=
          Subtype.ext (by simp [coe_multiBlockGMAOffDiag, Matrix.one_apply_ne, hij]); simp [h0]
      refine Prod.ext (ULift.ext ?_) (ULift.ext (by change δj 1 *ᵥ _ = _; simp))
      change (δi 1).mulVecLin.rTensor M z.1.down + blockGMAAdjointEquivHomTensor M ⟨_⟩ z.2.down = _
      rw [map_one, h1, Matrix.mulVecLin_one, LinearMap.rTensor_id]
      change z.1.down + blockGMAAdjointEquivHomTensor M 0 z.2.down = z.1.down; simp
    map_mul' x y := by
      let ρi := multiBlockGMADiagRep hinj i hIi hIS ρ
      let ρj := multiBlockGMADiagRep hinj j hIj hIS ρ
      have hm : (multiBlockGMAOffDiag (x * y) i j).map φ' =
          matMulLeft (δi x) ((multiBlockGMAOffDiag y i j).map φ') +
          matMulRight ((multiBlockGMAOffDiag x i j).map φ') (δj y) := by
        ext p q
        have hker : φ' (multiBlockGMAOffDiag (x * y) i j p q -
            ((∑ r : d i, multiBlockGMADiag x i p r • multiBlockGMAOffDiag y i j r q) +
              (∑ r : d j, multiBlockGMADiag y j r q • multiBlockGMAOffDiag x i j p r))) = 0 := by
          rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr
            (offDiag_mul_sub_mem hij x y p q), map_zero]
        rw [map_sub, sub_eq_zero] at hker; simp only [Matrix.map_apply, Matrix.add_apply,
          matMulLeft_apply, matMulRight_apply]
        rw [hker, map_add, map_sum, map_sum]; congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ ?_
        · rw [map_smul, quot_diagMod_eq hinj hIS i hIi x, Matrix.map_apply, algebraMap_smul]
        · rw [map_smul, quot_diagMod_eq hinj hIS j hIj y, Matrix.map_apply, algebraMap_smul]
      refine LinearMap.ext fun z ↦ Prod.ext (ULift.ext ?_) (ULift.ext ?_)
      · change (δi (x * y)).mulVecLin.rTensor M z.1.down + blockGMAAdjointEquivHomTensor M ⟨_⟩
            z.2.down = (δi x).mulVecLin.rTensor M ((δi y).mulVecLin.rTensor M z.1.down +
            blockGMAAdjointEquivHomTensor M ⟨(multiBlockGMAOffDiag y i j).map φ'⟩ z.2.down) +
            blockGMAAdjointEquivHomTensor M ⟨(multiBlockGMAOffDiag x i j).map φ'⟩ (δj y *ᵥ z.2.down)
        rw [map_mul, Matrix.mulVecLin_mul, LinearMap.rTensor_comp, LinearMap.comp_apply, map_add,
          hm]; change _ + blockGMAAdjointEquivHomTensor M (⟨matMulLeft _ _⟩ + ⟨matMulRight _ _⟩ :
          BlockGMAAdjoint ρi ρj M) z.2.down = _
        rw [map_add, LinearMap.add_apply, matMulLeft_homTensor (ρ₁ := ρi) (ρ₂ := ρj),
          matMulRight_homTensor (ρ₁ := ρi) (ρ₂ := ρj)]; abel
      · change δj (x * y) *ᵥ z.2.down =
        δj x *ᵥ (δj y *ᵥ z.2.down); rw [map_mul, Matrix.mulVec_mulVec]
    map_zero' := LinearMap.ext fun z ↦ by
      have h0 : (multiBlockGMAOffDiag (0 : multiBlockGMA d Aij hdiag hmul) i j).map φ' = 0 := by
        ext p q; have hz : multiBlockGMAOffDiag (0 : multiBlockGMA d Aij hdiag hmul) i j p q = 0 :=
          Subtype.ext (by simp [coe_multiBlockGMAOffDiag]); simp [hz]
      refine Prod.ext (ULift.ext ?_) (ULift.ext (by change δj 0 *ᵥ _ = _; simp))
      change (δi 0).mulVecLin.rTensor M z.1.down + blockGMAAdjointEquivHomTensor M ⟨_⟩ z.2.down = 0
      rw [map_zero, h0, Matrix.mulVecLin_zero, LinearMap.rTensor_zero]
      change 0 + blockGMAAdjointEquivHomTensor M 0 z.2.down = 0; simp
    map_add' x y := LinearMap.ext fun z ↦ by
      have hadd : (multiBlockGMAOffDiag (x + y) i j).map φ' =
          (multiBlockGMAOffDiag x i j).map φ' + (multiBlockGMAOffDiag y i j).map φ' := by
        ext p q; simp only [Matrix.map_apply, Matrix.add_apply]; rw [← map_add]; congr 1
        exact Subtype.ext (by simp [coe_multiBlockGMAOffDiag])
      refine Prod.ext (ULift.ext ?_) (ULift.ext (by
        change δj (x + y) *ᵥ z.2.down = _; rw [map_add, Matrix.add_mulVec]; rfl))
      change (δi (x + y)).mulVecLin.rTensor M z.1.down + blockGMAAdjointEquivHomTensor M ⟨_⟩
          z.2.down = ((δi x).mulVecLin.rTensor M z.1.down + blockGMAAdjointEquivHomTensor M ⟨_⟩
          z.2.down) + ((δi y).mulVecLin.rTensor M z.1.down + blockGMAAdjointEquivHomTensor M ⟨_⟩
          z.2.down)
      rw [map_add δi, show (δi x + δi y).mulVecLin = Matrix.mulVecLin (δi x) + Matrix.mulVecLin
        (δi y) from LinearMap.ext fun _ ↦ Matrix.add_mulVec _ _ _, LinearMap.rTensor_add,
        LinearMap.add_apply, hadd]
      change _ + blockGMAAdjointEquivHomTensor M (⟨_⟩ + ⟨_⟩) z.2.down = _
      rw [map_add, LinearMap.add_apply]; abel }

/-- Every extracted Bellaïche–Chenevier cocycle satisfies `FactorsThroughMultiBlockGMACocycle`. -/
theorem factorsThroughMultiBlockGMACocycle_multiBlockGMACocycle (hij : i ≠ j)
    (φ : (Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M) :
    FactorsThroughMultiBlockGMACocycle hinj hIi hIj hIS ρ
      ⟨multiBlockGMACocycle hinj hIi hIj hIS ρ φ,
        NumberTheory.mem_oneCocycleAddSubgroup_iff.mpr
          (isOneCocycle_multiBlockGMACocycle hinj hij hIi hIj hIS ρ φ)⟩ := by
  let ρi := multiBlockGMADiagRep hinj i hIi hIS ρ; let ρj := multiBlockGMADiagRep hinj j hIj hIS ρ
  let c : NumberTheory.oneCocycleAddSubgroup G (BlockGMAAdjoint ρi ρj M) :=
    ⟨multiBlockGMACocycle hinj hIi hIj hIS ρ φ, NumberTheory.mem_oneCocycleAddSubgroup_iff.mpr
      (isOneCocycle_multiBlockGMACocycle hinj hij hIi hIj hIS ρ φ)⟩
  let e := extEquiv hinj hIi hIj hIS ρ (c := c)
  let φ' : Aij i j →ₗ[A] M := φ.comp (compositeSubmodule Aij i j).mkQ
  refine ⟨conjEnd e.symm (offDiagAction hinj hIi hIj hIS ρ hij φ),
    fun a ↦ LinearMap.ext fun z ↦ ?_, fun g ↦ LinearMap.ext fun z ↦ ?_,
    fun x u ↦ Prod.ext (ULift.ext ?_) (ULift.ext (by change _ *ᵥ 0 = 0; simp)),
    fun x z ↦ ULift.ext (by
      change _ *ᵥ (e z).2.down = _; rw [quot_diagMod_eq hinj hIS j hIj x]; rfl)⟩
  · have ha_off : (multiBlockGMAOffDiag (algebraMap A (multiBlockGMA d Aij hdiag hmul) a)
        i j).map φ' = 0 := by
      ext p q; exact (congrArg φ' (Subtype.ext (by
        rw [coe_multiBlockGMAOffDiag, Algebra.algebraMap_eq_smul_one, SetLike.val_smul,
          Subalgebra.coe_one, Matrix.smul_apply,
          Matrix.one_apply_ne (fun h ↦ hij (congrArg Sigma.fst h)), smul_zero]; rfl))).trans
        (map_zero φ')
    have hδ : ∀ k hIk, ((quotToBase hIS).mapMatrix.comp (multiBlockGMADiagMod hinj k hIk).toRingHom)
        (algebraMap A (multiBlockGMA d Aij hdiag hmul) a) = algebraMap A S a • 1 := fun k hIk ↦ by
      rw [quot_diagMod_eq hinj hIS k hIk, Algebra.algebraMap_eq_smul_one,
        multiBlockGMADiag_smul hinj, multiBlockGMADiag_one hinj]
      ext p q; by_cases hpq : p = q <;> [subst hpq; skip] <;> simp [Matrix.one_apply_ne, *]
    refine congrArg e.symm (Prod.ext (ULift.ext ?_) (ULift.ext ?_))
    · change (Matrix.mulVecLin _).rTensor M (e z).1.down +
          blockGMAAdjointEquivHomTensor M ⟨_⟩ (e z).2.down = algebraMap A S a • (e z).1.down
      rw [hδ i hIi, ha_off, show (algebraMap A S a • (1 : Matrix (d i) (d i) S)).mulVecLin =
          algebraMap A S a • Matrix.mulVecLin 1 from LinearMap.ext fun _ ↦ Matrix.smul_mulVec _ _ _,
        Matrix.mulVecLin_one, LinearMap.rTensor_smul, LinearMap.rTensor_id]; simp
    · change _ *ᵥ (e z).2.down = algebraMap A S a • (e z).2.down
      rw [hδ j hIj, Matrix.smul_mulVec, Matrix.one_mulVec]
  · refine Prod.ext (ULift.ext ?_) (ULift.ext ?_)
    · change (Matrix.mulVecLin _).rTensor M (e z).1.down + blockGMAAdjointEquivHomTensor M
          ⟨(multiBlockGMAOffDiag (ρ g : multiBlockGMA d Aij hdiag hmul) i j).map φ'⟩
          (e z).2.down = (ofMatrixGL ρi).tprod (Representation.trivial S G M) g
          (e z).1.down + blockGMAAdjointEquivHomTensor M (c.1 g) (ofMatrixGL ρj g
            (e z).2.down)
      have hmat : (ρi g : Matrix (d i) (d i) S) =
          (multiBlockGMADiag (ρ g : multiBlockGMA d Aij hdiag hmul) i).map (algebraMap A S) :=
        Matrix.ext fun p q ↦ coe_multiBlockGMADiagRep hinj i hIi hIS ρ g p q
      rw [show (ofMatrixGL ρi).tprod (Representation.trivial S G M) g =
          (Matrix.mulVecLin (ρi g : Matrix (d i) (d i) S)).rTensor M from
          TensorProduct.ext' fun _ _ ↦ rfl, hmat, quot_diagMod_eq hinj hIS i hIi]
      have hcg : c.1 g = ⟨matMulRight ((multiBlockGMAOffDiag
          (ρ g : multiBlockGMA d Aij hdiag hmul) i j).map φ') (↑(ρj g)⁻¹ : Matrix (d j) (d j) S)⟩ :=
        BlockGMAAdjoint.ext (toMatrix_multiBlockGMACocycle hinj hIi hIj hIS ρ φ g)
      rw [hcg, matMulRight_homTensor, ofMatrixGL_apply_apply, Matrix.mulVec_mulVec,
        Units.inv_mul, Matrix.one_mulVec]
    · change _ *ᵥ (e z).2.down = ofMatrixGL ρj g (e z).2.down
      rw [quot_diagMod_eq hinj hIS j hIj, ofMatrixGL_apply_apply]
      exact congrArg (· *ᵥ (e z).2.down)
        (Matrix.ext fun p q ↦ (coe_multiBlockGMADiagRep hinj j hIj hIS ρ g p q).symm)
  · change (Matrix.mulVecLin _).rTensor M u.down +
        blockGMAAdjointEquivHomTensor M ⟨(multiBlockGMAOffDiag x i j).map φ'⟩ 0 = _
    rw [map_zero, add_zero, quot_diagMod_eq hinj hIS i hIi x]

private lemma elem_mul_left (x : multiBlockGMA d Aij hdiag hmul) (a₀ b₀ : Σ k, d k) (c : K)
    (y : multiBlockGMA d Aij hdiag hmul)
    (hx : ∀ u v, x.1 u v = if u = a₀ ∧ v = b₀ then c else 0) (u v : Σ k, d k) :
    (x * y).1 u v = if u = a₀ then c * y.1 b₀ v else 0 := by
  rw [Subalgebra.coe_mul, Matrix.mul_apply]; simp_rw [hx]; by_cases hu : u = a₀
  · subst hu; simp only [true_and, ↓reduceIte]
    rw [Finset.sum_eq_single b₀ (fun _ _ hw ↦ by simp [hw]) (by simp)]; simp
  · simp [hu]

private lemma elem_mul_right (x : multiBlockGMA d Aij hdiag hmul) (a₀ b₀ : Σ k, d k) (c : K)
    (y : multiBlockGMA d Aij hdiag hmul)
    (hy : ∀ u v, y.1 u v = if u = a₀ ∧ v = b₀ then c else 0) (u v : Σ k, d k) :
    (x * y).1 u v = if v = b₀ then x.1 u a₀ * c else 0 := by
  rw [Subalgebra.coe_mul, Matrix.mul_apply]; simp_rw [hy]; by_cases hv : v = b₀
  · subst hv; simp only [and_true, ↓reduceIte]
    rw [Finset.sum_eq_single a₀ (fun _ _ hw ↦ by simp [hw]) (by simp)]; simp
  · simp [hv]

private def diagSingle {k : ι} (p q : d k) (a : A) : multiBlockGMA d Aij hdiag hmul :=
  multiBlockGMAMk (fun u ↦ if h : u = k then h ▸ Matrix.single p q a else 0) (fun _ _ _ ↦ 0)

private lemma coe_diagSingle {k : ι} (p q : d k) (a : A) (u v : Σ w, d w) :
    (diagSingle (hdiag := hdiag) (hmul := hmul) p q a : Matrix (Σ w, d w) (Σ w, d w) K) u v =
      if u = ⟨k, p⟩ ∧ v = ⟨k, q⟩ then algebraMap A K a else 0 := by
  rcases u with ⟨wu, ru⟩; rcases v with ⟨wv, rv⟩; rw [diagSingle, coe_multiBlockGMAMk]
  by_cases huw : wu = wv
  · subst huw; by_cases hwk : wu = k
    · subst hwk; simp only [↓reduceDIte, Matrix.single_apply]
      by_cases hrp : ru = p <;> by_cases hsq : rv = q <;> simp [hrp, hsq, eq_comm]
    · simp only [hwk, ↓reduceDIte, Matrix.zero_apply]
      split_ifs with h <;> [exact absurd (congrArg Sigma.fst h.1) hwk; simp]
  · simp only [huw, ↓reduceDIte, ZeroMemClass.coe_zero, Matrix.zero_apply]
    split_ifs with h <;>
      [exact absurd ((congrArg Sigma.fst h.1).trans (congrArg Sigma.fst h.2).symm) huw; simp]

private lemma coe_idem_mul (k : ι) (y : multiBlockGMA d Aij hdiag hmul) (u v : Σ w, d w) :
    (multiBlockIdem d hdiag hmul k * y : multiBlockGMA d Aij hdiag hmul).1 u v =
      if u.1 = k then y.1 u v else 0 := by
  rcases u with ⟨wu, ru⟩; rw [Subalgebra.coe_mul, Matrix.mul_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single wu (fun w _ hw ↦ Finset.sum_eq_zero fun t _ ↦ by
      rw [coe_multiBlockIdem_of_ne (hne := fun h ↦ hw h.1.symm), zero_mul]) (by simp),
    Finset.sum_eq_single ru (fun t _ ht ↦ by
      by_cases hwi : wu = k <;> simp [coe_multiBlockIdem, hwi, ht.symm]) (by simp)]
  by_cases hwi : wu = k <;> simp [coe_multiBlockIdem, hwi]

private lemma coe_mul_idem (k : ι) (y : multiBlockGMA d Aij hdiag hmul) (u v : Σ w, d w) :
    (y * multiBlockIdem d hdiag hmul k : multiBlockGMA d Aij hdiag hmul).1 u v =
      if v.1 = k then y.1 u v else 0 := by
  rcases v with ⟨wv, rv⟩; rw [Subalgebra.coe_mul, Matrix.mul_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single wv (fun w _ hw ↦ Finset.sum_eq_zero fun t _ ↦ by
      rw [coe_multiBlockIdem_of_ne (hne := fun h ↦ hw h.1), mul_zero]) (by simp),
    Finset.sum_eq_single rv (fun t _ ht ↦ by
      by_cases hwj : wv = k <;> simp [coe_multiBlockIdem, hwj, ht]) (by simp)]
  by_cases hwj : wv = k <;> simp [coe_multiBlockIdem, hwj]

private lemma idem_mul_self_mul_idem_eq_sum_single {i j : ι} (hij : i ≠ j)
    (x : multiBlockGMA d Aij hdiag hmul) :
    multiBlockIdem d hdiag hmul i * x * multiBlockIdem d hdiag hmul j =
      ∑ p : d i, ∑ q : d j, multiBlockSingle (hdiag := hdiag) (hmul := hmul) i j hij p q
        (multiBlockGMAOffDiag x i j p q) := by
  apply Subtype.ext; ext ⟨u, r⟩ ⟨v, s⟩
  have hsum : ∀ {β} (s : Finset β) (f : β → multiBlockGMA d Aij hdiag hmul),
      (∑ x ∈ s, f x : multiBlockGMA _ _ _ _).1 = ∑ x ∈ s, (f x : Matrix _ _ K) :=
    fun s f ↦ map_sum (Subalgebra.val _) f s
  rw [coe_mul_idem, coe_idem_mul, hsum]; simp_rw [hsum, Matrix.sum_apply, coe_multiBlockSingle]
  by_cases h : u = i ∧ v = j
  · rcases h with ⟨rfl, rfl⟩; simp only [↓reduceIte]
    rw [Finset.sum_eq_single r (fun p _ hp ↦ Finset.sum_eq_zero fun q _ ↦ by
        simp [Sigma.ext_iff, hp.symm]) (by simp),
      Finset.sum_eq_single s (fun q _ hq ↦ by simp [Sigma.ext_iff, hq.symm]) (by simp)]
    simp [coe_multiBlockGMAOffDiag]
  · rw [show (if v = j then if u = i then x.1 ⟨u, r⟩ ⟨v, s⟩ else 0 else 0) = 0 by
      split_ifs with hv hu <;> [exact absurd ⟨hu, hv⟩ h; rfl; rfl]]
    exact (Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ by
      split_ifs with hc <;>
        [exact absurd ⟨congrArg Sigma.fst hc.1, congrArg Sigma.fst hc.2⟩ h; rfl]).symm

private lemma single_mulVec_rTensor {n : Type*} [Fintype n] [DecidableEq n] (p p₀ : n)
    (z : (n → S) ⊗[S] M) :
    (Matrix.mulVecLin (Matrix.single p p₀ (1 : S))).rTensor M z =
      (Pi.single p (1 : S)) ⊗ₜ[S] (TensorProduct.lid S M ((LinearMap.proj p₀).rTensor M z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul u m =>
    have hmv : Matrix.single p p₀ (1 : S) *ᵥ u = u p₀ • Pi.single p (1 : S) := by
      ext r; rw [Matrix.mulVec_apply, dotProduct,
        Finset.sum_eq_single p₀ (fun x _ hx ↦ by simp [hx.symm]) (by simp)]
      simp [Matrix.single_apply, Pi.single_apply, eq_comm]
    simp [hmv, TensorProduct.smul_tmul]
  | add x y hx hy => simp [map_add, TensorProduct.tmul_add, hx, hy]

private lemma single_mulVec_single_vec {n : Type*} [Fintype n] [DecidableEq n] (a b c : n) :
    Matrix.single a b (1 : S) *ᵥ Pi.single c (1 : S) =
      if b = c then Pi.single a (1 : S) else 0 := by
  ext r; rw [Matrix.mulVec_apply, dotProduct,
    Finset.sum_eq_single c (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx]) (by simp)]
  by_cases hbc : b = c <;> by_cases hra : r = a <;> try subst hbc
  · subst hra; simp
  · simp [hra, Ne.symm hra]
  · subst hra; simp [hbc]
  · simp [hbc, Ne.symm hra]

private lemma single_mul_idem_mul_single {i j k : ι} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (p₀ : d i) (t : d k) (q₀ : d j) (u : Aij i k) (v : Aij k j)
    (huv : (u : K) * (v : K) ∈ Aij i j) :
    multiBlockSingle (hdiag := hdiag) (hmul := hmul) i j hij p₀ q₀ ⟨(u : K) * v, huv⟩ =
      multiBlockSingle i k hki.symm p₀ t u * multiBlockIdem d hdiag hmul k *
        multiBlockSingle k j hkj t q₀ v := by
  apply Subtype.ext; ext a b
  have h1 : (multiBlockSingle (hdiag := hdiag) (hmul := hmul) i k hki.symm p₀ t u *
      multiBlockIdem d hdiag hmul k).1 =
      (multiBlockSingle (hdiag := hdiag) (hmul := hmul) i k hki.symm p₀ t u).1 := by
    ext a' b'; rw [coe_mul_idem, coe_multiBlockSingle]
    by_cases hb' : b'.1 = k <;> simp only [hb', ↓reduceIte]
    exact right_eq_ite_iff.mpr fun ⟨_, h2⟩ ↦ absurd (congrArg Sigma.fst h2) hb'
  rw [Subalgebra.coe_mul, h1, ← Subalgebra.coe_mul,
    elem_mul_left _ ⟨i, p₀⟩ ⟨k, t⟩ (u : K) _ (coe_multiBlockSingle i k hki.symm p₀ t u),
    coe_multiBlockSingle]
  by_cases ha : a = ⟨i, p₀⟩
  · subst ha; simp only [true_and, coe_multiBlockSingle]
    split_ifs with hb <;> [subst hb; skip] <;> simp_all
  · simp [ha]

private lemma diagSingle_mul_single_mul_diagSingle {i j : ι} (hij : i ≠ j)
    (p₁ p₂ : d i) (q₁ q₂ : d j) (b : Aij i j) :
    diagSingle (hdiag := hdiag) (hmul := hmul) p₁ p₂ (1 : A) *
      multiBlockSingle i j hij p₂ q₁ b * diagSingle q₁ q₂ (1 : A) =
      multiBlockSingle i j hij p₁ q₂ b := by
  apply Subtype.ext; ext a b'
  rw [elem_mul_right _ ⟨j, q₁⟩ ⟨j, q₂⟩ (algebraMap A K 1) _ (coe_diagSingle q₁ q₂ 1),
    elem_mul_left _ ⟨i, p₁⟩ ⟨i, p₂⟩ (algebraMap A K 1) _ (coe_diagSingle p₁ p₂ 1),
    coe_multiBlockSingle, coe_multiBlockSingle]; split_ifs with h1 h2 <;> simp_all

private lemma ulift_down_sum {α β : Type*} [AddCommMonoid α] (s : Finset β) (f : β → ULift α) :
    (∑ x ∈ s, f x).down = ∑ x ∈ s, (f x).down :=
  map_sum ({ toFun := ULift.down, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } : ULift α →+ α) f s

private lemma single_action_of_normalized (hij : i ≠ j) (hk_ne : ∀ k : ι, Nonempty (d k))
    (β' : multiBlockGMA d Aij hdiag hmul →+* Module.End S (ExtProd (S := S) (M := M) (d i) (d j)))
    (hβ'_A : ∀ a : A, β' (algebraMap A _ a) = algebraMap A S a • LinearMap.id)
    (hsub : ∀ x u, β' x (u, 0) = (ULift.up.{u₁} (((multiBlockGMADiag x i).map
      (algebraMap A S)).mulVecLin.rTensor M u.down), 0))
    (hquot : ∀ x z, (β' x z).2 = ULift.up.{max u₁ uM} (((multiBlockGMADiag x j).map
      (algebraMap A S)) *ᵥ z.2.down))
    (hej_sub : ∀ u, β' (multiBlockIdem d hdiag hmul j) (u, 0) = 0)
    (hej_pure : ∀ v, β' (multiBlockIdem d hdiag hmul j) (0, v) = (0, v))
    (hei_proj : ∀ z : ExtProd (S := S) (M := M) (d i) (d j),
      β' (multiBlockIdem d hdiag hmul i) z = (z.1, 0))
    (hek : ∀ k : ι, k ≠ i → k ≠ j → β' (multiBlockIdem d hdiag hmul k) = 0) :
    ∃ φ : (Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M,
      ∀ (x : multiBlockGMA d Aij hdiag hmul) (v : d j → S),
        (β' x (0, ULift.up.{max u₁ uM} v)).1.down =
          blockGMAAdjointEquivHomTensor (G := G) (ρ₁ := multiBlockGMADiagRep hinj i hIi hIS ρ)
            (ρ₂ := multiBlockGMADiagRep hinj j hIj hIS ρ) M
            ⟨(multiBlockGMAOffDiag x i j).map (φ.comp (compositeSubmodule Aij i j).mkQ)⟩ v := by
  classical
  have : Nonempty (d i) := hk_ne i; have : Nonempty (d j) := hk_ne j
  let p₀ : d i := Classical.arbitrary (d i); let q₀ : d j := Classical.arbitrary (d j)
  let φ' : Aij i j →ₗ[A] M :=
    { toFun b := TensorProduct.lid S M ((LinearMap.proj p₀).rTensor M
        (β' (multiBlockSingle (hdiag := hdiag) (hmul := hmul) i j hij p₀ q₀ b)
          (0, ULift.up.{max u₁ uM} (Pi.single q₀ (1 : S)))).1.down)
      map_add' b₁ b₂ := by
        have hadd : multiBlockSingle (hdiag := hdiag) (hmul := hmul) i j hij p₀ q₀ (b₁ + b₂) =
            multiBlockSingle i j hij p₀ q₀ b₁ + multiBlockSingle i j hij p₀ q₀ b₂ :=
          Subtype.ext <| Matrix.ext fun u v ↦ by
            simp only [coe_multiBlockSingle, Subalgebra.coe_add, Matrix.add_apply]
            split_ifs <;> simp
        rw [hadd, map_add, LinearMap.add_apply, Prod.fst_add, ULift.add_down, map_add, map_add]
      map_smul' a b := by
        have hsm : multiBlockSingle (hdiag := hdiag) (hmul := hmul) i j hij p₀ q₀ (a • b) =
            a • multiBlockSingle i j hij p₀ q₀ b := by
          apply Subtype.ext; ext u v; simp only [coe_multiBlockSingle, SetLike.val_smul,
            Matrix.smul_apply]; split_ifs <;> simp
        change TensorProduct.lid S M ((LinearMap.proj p₀).rTensor M (β' _ _).1.down) = _
        rw [hsm, Algebra.smul_def, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply,
          hβ'_A a, LinearMap.smul_apply, LinearMap.id_apply]
        change TensorProduct.lid S M ((LinearMap.proj p₀).rTensor M
          (algebraMap A S a • (β' _ _).1.down)) = _
        rw [map_smul, map_smul, algebraMap_smul]; rfl }
  have hker_comp : ∀ x ∈ compositeSubmodule Aij i j, φ' x = 0 := fun x hx ↦ by
    have hle : (⨆ (k : ι) (_ : k ≠ i) (_ : k ≠ j), Aij i k * Aij k j) ≤
        (LinearMap.ker φ').map (Aij i j).subtype :=
      iSup_le fun k ↦ iSup_le fun hki ↦ iSup_le fun hkj ↦ Submodule.mul_le.mpr fun u hu v hv ↦ by
        have huv : u * v ∈ Aij i j := hmul i k j (Submodule.mul_mem_mul hu hv)
        refine ⟨⟨u * v, huv⟩, ?_, rfl⟩; change φ' ⟨u * v, huv⟩ = 0
        have hβ0 : β' (multiBlockSingle (hdiag := hdiag) (hmul := hmul) i j hij p₀ q₀
            ⟨u * v, huv⟩) = 0 := by
          rw [single_mul_idem_mul_single hij hki hkj p₀ (Classical.arbitrary (d k)) q₀ ⟨u, hu⟩
            ⟨v, hv⟩ huv, map_mul, map_mul, hek k hki hkj, mul_zero, zero_mul]
        change TensorProduct.lid S M ((LinearMap.proj p₀).rTensor M
          ((β' _ (0, ULift.up.{max u₁ uM} (Pi.single q₀ (1 : S)))).1.down)) = 0; rw [hβ0]; simp
    rw [mem_compositeSubmodule_iff] at hx; obtain ⟨y, hy, hyx⟩ := hle hx
    rw [show x = y from Subtype.ext hyx.symm]; exact hy
  let φ : (Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M :=
    Submodule.liftQ (compositeSubmodule Aij i j) φ' hker_comp
  have hdmap : ∀ {k} (p₁ p₂ : d k), (multiBlockGMADiag (diagSingle (hdiag := hdiag) (hmul := hmul)
      p₁ p₂ (1 : A)) k).map (algebraMap A S) = Matrix.single p₁ p₂ (1 : S) := fun p₁ p₂ ↦ by
    rw [diagSingle, multiBlockGMADiag_multiBlockGMAMk hinj]; simp only [↓reduceDIte]
    ext r s; simp [Matrix.single_apply]
  have hej_all : ∀ z : ExtProd (S := S) (M := M) (d i) (d j),
      β' (multiBlockIdem d hdiag hmul j) z = (0, z.2) := fun z ↦ by
    conv_lhs => rw [show z = (z.1, 0) + (0, z.2) from Prod.ext (add_zero _).symm (zero_add _).symm]
    rw [map_add, hej_sub, zero_add, hej_pure]
  have hdiagR : ∀ q₁ q₂ : d j, ∀ w : d j → S,
      β' (diagSingle (hdiag := hdiag) (hmul := hmul) q₁ q₂ (1 : A)) (0, ULift.up.{max u₁ uM} w) =
        (0, ULift.up.{max u₁ uM} (Matrix.single q₁ q₂ (1 : S) *ᵥ w)) := fun q₁ q₂ w ↦ by
    have him : multiBlockIdem d hdiag hmul j * diagSingle (hdiag := hdiag) (hmul := hmul)
        q₁ q₂ (1 : A) = diagSingle q₁ q₂ (1 : A) := by
      apply Subtype.ext; ext ⟨wa, _⟩ _; rw [coe_idem_mul, coe_diagSingle]
      by_cases hwa : wa = j <;> simp [hwa]
    rw [← him, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, hej_all]
    exact Prod.ext rfl (hquot _ _ ▸ by rw [hdmap])
  have hsingle_act : ∀ (p : d i) (q : d j) (b : Aij i j) (v : d j → S),
      (β' (multiBlockSingle (hdiag := hdiag) (hmul := hmul) i j hij p q b)
        (0, ULift.up.{max u₁ uM} v)).1.down = (v q • Pi.single p (1 : S)) ⊗ₜ[S] φ' b :=
          fun p q b v ↦ by
    have hs0 : β' (multiBlockSingle i j hij p₀ q₀ b)
        (0, ULift.up.{max u₁ uM} (Pi.single q₀ (1 : S))) =
        ((β' (multiBlockSingle i j hij p₀ q₀ b)
          (0, ULift.up.{max u₁ uM} (Pi.single q₀ (1 : S)))).1, 0) :=
      Prod.ext rfl ((hquot _ _).trans (ULift.ext (by
        simp [multiBlockGMADiag_multiBlockSingle hinj])))
    have hcalc : ∀ q' : d j,
        (β' (multiBlockSingle (hdiag := hdiag) (hmul := hmul) i j hij p q b)
          (0, ULift.up.{max u₁ uM} (Pi.single q' (1 : S)))).1.down =
          if q' = q then Pi.single p (1 : S) ⊗ₜ[S] φ' b else 0 := fun q' ↦ by
      rw [← diagSingle_mul_single_mul_diagSingle hij p p₀ q₀ q b, map_mul, map_mul,
        Module.End.mul_eq_comp, LinearMap.comp_apply, Module.End.mul_eq_comp, LinearMap.comp_apply,
        hdiagR, single_mulVec_single_vec]
      by_cases hqq' : q' = q
      · subst hqq'; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hs0, hsub, hdmap,
          single_mulVec_rTensor]; simp only [↓reduceIte]; rfl
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hqq']; change (β' _ (β' _ 0)).1.down = _
        rw [map_zero, map_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hqq']; rfl
    have hsum_v : ((0 : ULift.{u₁} ((d i → S) ⊗[S] M)), ULift.up.{max u₁ uM} v) =
        ∑ q' : d j, v q' • ((0 : ULift.{u₁} ((d i → S) ⊗[S] M)),
          ULift.up.{max u₁ uM} (Pi.single q' (1 : S))) := by
      refine Prod.ext (ULift.ext (by rw [Prod.fst_sum, ulift_down_sum]; simp))
        (ULift.ext (by rw [Prod.snd_sum, ulift_down_sum]; ext r; simp [Finset.sum_apply,
          Pi.single_apply]))
    rw [hsum_v, map_sum, Prod.fst_sum, ulift_down_sum]
    have hterm : ∀ q' : d j, (β' (multiBlockSingle i j hij p q b)
        (v q' • (0, ULift.up.{max u₁ uM} (Pi.single q' (1 : S))))).1.down =
        if q' = q then v q' • (Pi.single p (1 : S) ⊗ₜ[S] φ' b) else 0 := fun q' ↦ by
      rw [map_smul]; change v q' • (β' _ _).1.down = _; rw [hcalc q']; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun q' _ ↦ hterm q', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, TensorProduct.smul_tmul']
  refine ⟨φ, fun x v ↦ ?_⟩
  have heq : (β' x (0, ULift.up.{max u₁ uM} v)).1 =
      (β' (multiBlockIdem d hdiag hmul i * x * multiBlockIdem d hdiag hmul j)
        (0, ULift.up.{max u₁ uM} v)).1 := by
    rw [map_mul, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, Module.End.mul_eq_comp,
      LinearMap.comp_apply, hej_pure, hei_proj]
  rw [heq, idem_mul_self_mul_idem_eq_sum_single hij x, map_sum, LinearMap.sum_apply,
    Prod.fst_sum, ulift_down_sum]
  refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans (blockGMAAdjointEquivHomTensor_apply _ _ _).symm
  rw [map_sum, LinearMap.sum_apply, Prod.fst_sum, ulift_down_sum]
  exact Finset.sum_congr rfl fun q _ ↦ hsingle_act p q _ v

/-- Every `R`-factoring 1-cocycle is cohomologous to `multiBlockGMACocycle ... φ`. -/
theorem exists_multiBlockGMACocycle_of_factorsThrough
    (hij : i ≠ j) (hk_ne : ∀ k : ι, Nonempty (d k))
    {c : NumberTheory.oneCocycleAddSubgroup G (BlockGMAAdjoint
      (multiBlockGMADiagRep hinj i hIi hIS ρ) (multiBlockGMADiagRep hinj j hIj hIS ρ) M)}
    (hc : FactorsThroughMultiBlockGMACocycle hinj hIi hIj hIS ρ c) :
    ∃ φ : (Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M,
      NumberTheory.firstCohomologyMk G _ c =
        multiBlockGMACocycleClass M hinj hij hIi hIj hIS ρ φ := by
  let ρi := multiBlockGMADiagRep hinj i hIi hIS ρ; let ρj := multiBlockGMADiagRep hinj j hIj hIS ρ
  obtain ⟨α, hA, hρ, hsub, hquot⟩ := hc
  let e := extEquiv hinj hIi hIj hIS ρ (c := c); let β := conjEnd e α
  let F : (d j → S) →ₗ[S] ((d i → S) ⊗[S] M) :=
    { toFun v := (β (multiBlockIdem d hdiag hmul j) (0, ULift.up.{max u₁ uM} v)).1.down
      map_add' v₁ v₂ := by
        rw [show ((0 : ULift.{u₁} ((d i → S) ⊗[S] M)), ULift.up.{max u₁ uM} (v₁ + v₂)) =
          (0, ULift.up v₁) + (0, ULift.up v₂) from by ext <;> simp, map_add]; rfl
      map_smul' s v := by
        rw [show ((0 : ULift.{u₁} ((d i → S) ⊗[S] M)), ULift.up.{max u₁ uM} (s • v)) =
          s • (0, ULift.up v) from by ext <;> simp, map_smul]; rfl }
  let Y : BlockGMAAdjoint ρi ρj M := (blockGMAAdjointEquivHomTensor M).symm F
  let c' : NumberTheory.oneCocycleAddSubgroup G (BlockGMAAdjoint ρi ρj M) :=
    c + ⟨NumberTheory.principalOneCoboundary G Y,
      NumberTheory.isOneCocycle_principalOneCoboundary Y⟩
  have hcoh : NumberTheory.firstCohomologyMk G _ c = NumberTheory.firstCohomologyMk G _ c' := by
    have hp : NumberTheory.firstCohomologyMk G (BlockGMAAdjoint ρi ρj M)
        ⟨NumberTheory.principalOneCoboundary G Y,
          NumberTheory.isOneCocycle_principalOneCoboundary Y⟩ = 0 :=
      NumberTheory.firstCohomologyMk_eq_zero_iff.mpr
        (NumberTheory.mem_oneCoboundaryAddSubgroup_iff.mpr ⟨Y, rfl⟩)
    rw [eq_comm, map_add, hp, add_zero]
  have hcY : ∀ g : G, c.1 g + (-Y) = c'.1 g + g • (-Y) := fun g ↦ by
    change c.1 g + (-Y) = (c.1 g + (g • Y - Y)) + g • (-Y); rw [smul_neg]; abel
  have hFY : ∀ w, blockGMAAdjointEquivHomTensor M (-Y) w = -F w := fun w ↦ by
    dsimp only [Y]; rw [map_neg, LinearEquiv.apply_symm_apply]; rfl
  obtain ⟨α', hα'_0v, hA', hρ', hsub', hquot'⟩ :=
    coboundary_conj hinj hIi hIj hIS ρ (-Y) hcY α hA hρ hsub hquot
  let e' := extEquiv hinj hIi hIj hIS ρ (c := c'); let β' := conjEnd e' α'
  obtain ⟨hei_s, _, hej_s, hej_q, _, hek⟩ := prod_idem_actions hinj hij (β := β')
    (fun x u ↦ congrArg e' (hsub' x u)) (fun x z ↦ hquot' x (e'.symm z))
  obtain ⟨_, _, hej_s0, hej_q0, _, _⟩ := prod_idem_actions hinj hij (β := β)
    (fun x u ↦ congrArg e (hsub x u)) (fun x z ↦ hquot x (e.symm z))
  have hej_pure : ∀ v, β' (multiBlockIdem d hdiag hmul j) (0, v) = (0, v) := fun v ↦ by
    refine Prod.ext (ULift.ext ?_) (hej_q (0, v))
    change (e' (α' (multiBlockIdem d hdiag hmul j) (0, v))).1.down = 0; rw [hα'_0v]
    have hsp : (e.symm (-ULift.up.{u₁} (blockGMAAdjointEquivHomTensor M (-Y) v.down), v) :
        (extensionRep c).V) = e.symm ((ULift.up.{u₁} (F v.down), 0) + (0, v)) :=
      congrArg e.symm (Prod.ext (ULift.ext (by rw [ULift.neg_down, ULift.up_down, hFY, neg_neg,
        Prod.fst_add, ULift.add_down, ULift.up_down, ULift.zero_down, add_zero]))
        (ULift.ext (zero_add _).symm))
    have hq := congrArg (fun u ↦ e (α (multiBlockIdem d hdiag hmul j) u)) hsp
    change _ = β (multiBlockIdem d hdiag hmul j) ((ULift.up.{u₁} (F v.down), 0) + (0, v)) at hq
    rw [map_add, hej_s0, zero_add] at hq
    rw [congrArg (fun p ↦ p.1.down) hq, congrArg (fun p ↦ p.2.down) hq, hej_q0 (0, v), hFY]
    exact add_neg_cancel _
  have hei_proj : ∀ z : ExtProd (S := S) (M := M) (d i) (d j),
      β' (multiBlockIdem d hdiag hmul i) z = (z.1, 0) := fun z ↦ by
    have hz : z = (z.1, 0) + (0, z.2) := Prod.ext (add_zero _).symm (zero_add _).symm
    have h0 : β' (multiBlockIdem d hdiag hmul i)
        (β' (multiBlockIdem d hdiag hmul j) (0, z.2)) = 0 := by
      rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul,
        multiBlockIdem_mul_ne d hdiag hmul hij, map_zero, LinearMap.zero_apply]
    rw [hej_pure] at h0; conv_lhs => rw [hz, map_add, hei_s z.1, h0, add_zero]
  have hβ'_A : ∀ a : A, β' (algebraMap A _ a) = algebraMap A S a • LinearMap.id := fun a ↦
    LinearMap.ext fun z ↦ by
      change e' (α' (algebraMap A _ a) (e'.symm z)) = algebraMap A S a • z
      rw [hA' a, LinearMap.smul_apply, LinearMap.id_apply, map_smul, e'.apply_symm_apply]
  obtain ⟨φ, hact_x⟩ := single_action_of_normalized hinj hIi hIj hIS ρ hij hk_ne β' hβ'_A
    (fun x u ↦ congrArg e' (hsub' x u)) (fun x z ↦ hquot' x (e'.symm z))
    hej_s hej_pure hei_proj hek
  refine ⟨φ, hcoh.trans ?_⟩; rw [multiBlockGMACocycleClass_apply]; congr 1
  apply Subtype.ext; funext g; apply (blockGMAAdjointEquivHomTensor M).injective
  apply LinearMap.ext; intro v
  have h1 := hact_x (ρ g : multiBlockGMA d Aij hdiag hmul) (↑(ρj g)⁻¹ *ᵥ v)
  have h3 : (β' (ρ g : multiBlockGMA d Aij hdiag hmul)
      (0, ULift.up.{max u₁ uM} (↑(ρj g)⁻¹ *ᵥ v))).1.down =
      blockGMAAdjointEquivHomTensor M (c'.1 g) v := by
    change (e' (α' (ρ g : _) (e'.symm (0, ULift.up.{max u₁ uM} (↑(ρj g)⁻¹ *ᵥ v))))).1.down = _
    rw [hρ' g]; change (ofMatrixGL ρi).tprod (Representation.trivial S G M) g 0 +
      blockGMAAdjointEquivHomTensor M (c'.1 g) (ofMatrixGL ρj g (↑(ρj g)⁻¹ *ᵥ v)) = _
    rw [map_zero, zero_add, ofMatrixGL_apply_apply, Matrix.mulVec_mulVec, Units.mul_inv,
      Matrix.one_mulVec]
  rw [← h3, h1, ← matMulRight_homTensor (ρ₁ := ρi) (ρ₂ := ρj)]
  congr 1; apply LinearEquiv.congr_arg; apply BlockGMAAdjoint.ext
  exact (toMatrix_multiBlockGMACocycle hinj hIi hIj hIS ρ φ g).symm

/-- **Exact `R`-Factoring Characterization**. -/
theorem mem_range_multiBlockGMACocycleClass_iff_factorsThrough (hij : i ≠ j)
    (hk_ne : ∀ k : ι, Nonempty (d k))
    (ξ : NumberTheory.FirstCohomology G (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
      (multiBlockGMADiagRep hinj j hIj hIS ρ) M)) :
    ξ ∈ LinearMap.range (multiBlockGMACocycleClass M hinj hij hIi hIj hIS ρ) ↔
      FactorsThroughMultiBlockGMA hinj hIi hIj hIS ρ ξ := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨_, (multiBlockGMACocycleClass_apply hinj hij hIi hIj hIS ρ φ).symm,
      factorsThroughMultiBlockGMACocycle_multiBlockGMACocycle hinj hIi hIj hIS ρ hij φ⟩
  · rintro ⟨c, rfl, hc⟩
    obtain ⟨φ, hφ⟩ := exists_multiBlockGMACocycle_of_factorsThrough hinj hIi hIj hIS ρ hij hk_ne hc
    exact ⟨φ, hφ.symm⟩

/-- The `A`-submodule of `R`-factoring cohomology classes inside
`H¹(G, BlockGMAAdjoint ρ_i ρ_j M)`. -/
noncomputable def factorsThroughMultiBlockGMASubmodule (hij : i ≠ j)
    (hk_ne : ∀ k : ι, Nonempty (d k)) :
    Submodule A (NumberTheory.FirstCohomology G
      (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
        (multiBlockGMADiagRep hinj j hIj hIS ρ) M)) where
  carrier := {ξ | FactorsThroughMultiBlockGMA hinj hIi hIj hIS ρ ξ}
  zero_mem' := (mem_range_multiBlockGMACocycleClass_iff_factorsThrough
    hinj hIi hIj hIS ρ hij hk_ne 0).mp (zero_mem _)
  add_mem' {_ _} h₁ h₂ :=
    let mem := mem_range_multiBlockGMACocycleClass_iff_factorsThrough hinj hIi hIj hIS ρ hij hk_ne
    (mem _).mp (Submodule.add_mem _ ((mem _).mpr h₁) ((mem _).mpr h₂))
  smul_mem' a _ hξ :=
    let mem := mem_range_multiBlockGMACocycleClass_iff_factorsThrough hinj hIi hIj hIS ρ hij hk_ne
    (mem _).mp (Submodule.smul_mem _ a ((mem _).mpr hξ))

@[simp, grind =]
theorem mem_factorsThroughMultiBlockGMASubmodule_iff (hij : i ≠ j)
    (hk_ne : ∀ k : ι, Nonempty (d k))
    (ξ : NumberTheory.FirstCohomology G (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
      (multiBlockGMADiagRep hinj j hIj hIS ρ) M)) :
    ξ ∈ factorsThroughMultiBlockGMASubmodule (M := M) hinj hIi hIj hIS ρ hij hk_ne ↔
      FactorsThroughMultiBlockGMA hinj hIi hIj hIS ρ ξ := Iff.rfl

/-- **Bellaïche–Chenevier `R`-Factoring Isomorphism (Thm 1.5.5)**. -/
noncomputable def multiBlockGMACocycleEquivFactorsThrough (hij : i ≠ j)
    (hk_ne : ∀ k : ι, Nonempty (d k))
    (hsurj : Function.Surjective (MonoidAlgebra.lift A (multiBlockGMA d Aij hdiag hmul) G
      ((Units.coeHom (multiBlockGMA d Aij hdiag hmul)).comp ρ))) :
    ((Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M) ≃ₗ[A]
      factorsThroughMultiBlockGMASubmodule (M := M) hinj hIi hIj hIS ρ hij hk_ne :=
  have : Nonempty (d i) := hk_ne i; have : Nonempty (d j) := hk_ne j
  LinearEquiv.ofBijective
    ((multiBlockGMACocycleClass M hinj hij hIi hIj hIS ρ).codRestrict
      (factorsThroughMultiBlockGMASubmodule hinj hIi hIj hIS ρ hij hk_ne) fun φ ↦
      (mem_range_multiBlockGMACocycleClass_iff_factorsThrough
        hinj hIi hIj hIS ρ hij hk_ne _).mp ⟨φ, rfl⟩)
    ⟨fun _ _ h ↦ multiBlockGMACocycleClass_injective hinj hij hIi hIj hIS ρ hsurj
      (congrArg Subtype.val h), fun ⟨ξ, hξ⟩ ↦ by
      obtain ⟨φ, hφ⟩ := (mem_range_multiBlockGMACocycleClass_iff_factorsThrough
        hinj hIi hIj hIS ρ hij hk_ne ξ).mpr hξ
      exact ⟨φ, Subtype.ext hφ⟩⟩

@[simp, grind =]
theorem multiBlockGMACocycleEquivFactorsThrough_apply (hij : i ≠ j)
    (hk_ne : ∀ k : ι, Nonempty (d k))
    (hsurj : Function.Surjective (MonoidAlgebra.lift A (multiBlockGMA d Aij hdiag hmul) G
      ((Units.coeHom (multiBlockGMA d Aij hdiag hmul)).comp ρ)))
    (φ : (Aij i j ⧸ compositeSubmodule Aij i j) →ₗ[A] M) :
    ((multiBlockGMACocycleEquivFactorsThrough (M := M) hinj hIi hIj hIS ρ hij hk_ne hsurj φ :
        factorsThroughMultiBlockGMASubmodule (M := M) hinj hIi hIj hIS ρ hij hk_ne) :
      NumberTheory.FirstCohomology G (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIS ρ)
        (multiBlockGMADiagRep hinj j hIj hIS ρ) M)) =
      multiBlockGMACocycleClass M hinj hij hIi hIj hIS ρ φ := by
  rfl

theorem multiBlockGMACocycleEquivFactorsThrough_symm_apply (hij : i ≠ j)
    (hk_ne : ∀ k : ι, Nonempty (d k))
    (hsurj : Function.Surjective (MonoidAlgebra.lift A (multiBlockGMA d Aij hdiag hmul) G
      ((Units.coeHom (multiBlockGMA d Aij hdiag hmul)).comp ρ)))
    (ξ : factorsThroughMultiBlockGMASubmodule (M := M) hinj hIi hIj hIS ρ hij hk_ne) :
    multiBlockGMACocycleClass M hinj hij hIi hIj hIS ρ
        ((multiBlockGMACocycleEquivFactorsThrough (M := M) hinj hIi hIj hIS ρ hij hk_ne
          hsurj).symm ξ) = (ξ : NumberTheory.FirstCohomology G (BlockGMAAdjoint
      (multiBlockGMADiagRep hinj i hIi hIS ρ) (multiBlockGMADiagRep hinj j hIj hIS ρ) M)) :=
  (multiBlockGMACocycleEquivFactorsThrough_apply (M := M) hinj hIi hIj hIS ρ hij hk_ne
    hsurj _).symm.trans (congrArg Subtype.val ((multiBlockGMACocycleEquivFactorsThrough (M := M)
      hinj hIi hIj hIS ρ hij hk_ne hsurj).apply_symm_apply ξ))

/-- **Exact `R`-Factoring Characterization in `Ext¹`**. -/
theorem mem_range_firstCohomologyToExt_multiBlockGMACocycleClass_iff_factorsThrough
    [HasExt.{wExt} (Rep.{max uS u₁ u₁ uM} S G)] (hij : i ≠ j) (hk_ne : ∀ k : ι, Nonempty (d k))
    (α : Ext.{wExt} (uliftRep.{uS, uG, max u₁ uM}
        (matrixGLRep (multiBlockGMADiagRep hinj j hIj hIS ρ)))
      (uliftRep.{uS, uG, u₁} (matrixRepTensor (M := M) (multiBlockGMADiagRep hinj i hIi hIS ρ)))
      1) :
    α ∈ Set.range (fun φ ↦ firstCohomologyToExt
      (ρ₁ := multiBlockGMADiagRep hinj i hIi hIS ρ)
      (ρ₂ := multiBlockGMADiagRep hinj j hIj hIS ρ) M
      (multiBlockGMACocycleClass M hinj hij hIi hIj hIS ρ φ)) ↔
      FactorsThroughMultiBlockGMAExt (M := M) hinj hIi hIj hIS ρ α := by
  constructor
  · rintro ⟨φ, rfl⟩; exact ⟨multiBlockGMACocycleClass M hinj hij hIi hIj hIS ρ φ,
      (mem_range_multiBlockGMACocycleClass_iff_factorsThrough
        hinj hIi hIj hIS ρ hij hk_ne _).mp ⟨φ, rfl⟩, rfl⟩
  · rintro ⟨ξ, hξ, rfl⟩
    obtain ⟨φ, hφ⟩ := (mem_range_multiBlockGMACocycleClass_iff_factorsThrough
      hinj hIi hIj hIS ρ hij hk_ne ξ).mpr hξ
    exact ⟨φ, congrArg (firstCohomologyToExt M) hφ⟩
end RFactoringIso

end BurnsideNakayamaAndRFactoring

end GaloisDeformation

