module

public import PaperLib.RingTheory.Affinoid.Kaehler.Basic
public import TauCeti.Topology.Algebra.Module.ModuleTopology

import TauCeti.RingTheory.Affinoid.Pushout.CompletedTensor
import TauCeti.RingTheory.Affinoid.QuotientNorm
import TauCeti.RingTheory.Huber.StrictMorphism

/-!
# Comparison with Huber's Continuous Kähler Differentials on Affinoid Algebras

For a completely normed affinoid `K`-algebra `A`, this module proves that `A ⊗̂_K A` is affinoid
(hence Noetherian), that Huber's continuous Kähler differential module
`ContinuousKaehlerDifferential K A` is finitely generated and spanned algebraically by `D K A`,
and constructs the canonical `A`-linear homeomorphism
`Omega K A ≃L[A] ContinuousKaehlerDifferential K A` together with the free coordinate basis
`(D Xᵢ)_{i ∈ σ}` on Tate algebras.

## Main declarations

* `IsAffinoidAlgebra.completedTensor_self`,
  `IsAffinoidAlgebra.isNoetherianRing_completedTensor_self`: affinoid and Noetherian structure on
  `CompletedTensor K A A`.
* `IsAffinoidAlgebra.finite_continuousKaehlerDifferential`,
  `IsAffinoidAlgebra.span_range_continuousKaehlerDifferential_D`: finite generation and algebraic
  spanning of `ContinuousKaehlerDifferential K A`.
* `IsAffinoidAlgebra.omegaLinearEquiv`,
  `IsAffinoidAlgebra.existsUnique_omega_to_continuousKaehlerDifferential`,
  `IsAffinoidAlgebra.omegaContinuousLinearEquiv`: canonical `A`-linear isomorphism and
  homeomorphism `Omega K A ≃L[A] ContinuousKaehlerDifferential K A`.
* `Huber.ContinuousKaehlerDifferential.tateBasis`,
  `Huber.ContinuousKaehlerDifferential.tate_D_eq_sum`,
  `Huber.ContinuousKaehlerDifferential.finrank_tate`: free coordinate basis, coordinate expansion,
  and rank of `ContinuousKaehlerDifferential K K⟨X_σ⟩`.
* `Dagger.Omega.nontrivial_padic_two_tate_one`: concrete `2`-adic `[Nontrivial]` witness.
-/

public section

open scoped Uniformity Huber.IsAdicHom

/-! ### Canonical isomorphism with Huber's continuous Kähler differentials -/

namespace IsAffinoidAlgebra

open _root_.MvPowerSeries TauCeti TauCeti.MvPowerSeries TauCeti.Huber

section ContinuousComparison

variable {K A : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]

/-- For a completely normed affinoid `K`-algebra `A`, the separated completed tensor ring
`A ⊗̂_K A = CompletedTensor K A A` is an affinoid `K`-algebra (and therefore Noetherian). -/
theorem completedTensor_self (hA : TauCeti.IsAffinoidAlgebra K A) :
    TauCeti.IsAffinoidAlgebra K (CompletedTensor K A A) := by
  obtain ⟨n, π, hπ⟩ := (isAffinoidAlgebra_iff K A).mp hA
  let T := IsRestricted.subring (R := K) (fun _ : Fin n ↦ 1)
  have _ : IsNoetherianRing T := isAffinoidAlgebra_tate.isNoetherianRing
  let I : Ideal T := RingHom.ker π
  have _ : IsAdicHom (algebraMap K (T ⧸ I)) :=
    isAdicHom_algebraMap_isRestrictedSubring_quotient K I
  let e₁ : AffinoidPushout I I ≃A[K] CompletedTensor K (T ⧸ I) (T ⧸ I) :=
    AffinoidPushout.completedTensorEquiv I I isAffinoidAlgebra_self
  let eQ : (T ⧸ I) ≃A[K] A := hA.quotientKerContinuousAlgEquiv π hπ
  have hsq : eQ.toRingHom.comp (algebraMap K (T ⧸ I)) = (algebraMap K A).comp (RingHom.id K) :=
    RingHom.ext eQ.commutes
  have hsq_symm : eQ.symm.toRingHom.comp (algebraMap K A) =
      (algebraMap K (T ⧸ I)).comp (RingHom.id K) := RingHom.ext eQ.symm.commutes
  have heQ_cont : Continuous (eQ.toRingHom : (T ⧸ I) → A) := eQ.continuous
  have heQ_symm_cont : Continuous (eQ.symm.toRingHom : A → (T ⧸ I)) := eQ.symm.continuous
  let F := CompletedTensor.map (RingHom.id K) eQ.toRingHom eQ.toRingHom
    hsq hsq heQ_cont heQ_cont
  let G := CompletedTensor.map (RingHom.id K) eQ.symm.toRingHom eQ.symm.toRingHom
    hsq_symm hsq_symm heQ_symm_cont heQ_symm_cont
  have hFG : F.comp G = RingHom.id _ := by
    refine CompletedTensor.hom_ext
      ((CompletedTensor.continuous_map ..).comp (CompletedTensor.continuous_map ..))
      continuous_id ?_ ?_ <;> (ext a; simp [F, G])
  have hF_surj : Function.Surjective F := fun z ↦ ⟨G z, RingHom.congr_fun hFG z⟩
  let F_alg : CompletedTensor K (T ⧸ I) (T ⧸ I) →ₐ[K] CompletedTensor K A A :=
    { F with
      commutes' := fun k ↦ by
        have hF_inl : F (CompletedTensor.inl K (T ⧸ I) (T ⧸ I) (algebraMap K (T ⧸ I) k)) =
            CompletedTensor.inl K A A (eQ.toRingHom (algebraMap K (T ⧸ I) k)) :=
          CompletedTensor.map_inl (RingHom.id K) eQ.toRingHom eQ.toRingHom
            hsq hsq heQ_cont heQ_cont (algebraMap K (T ⧸ I) k)
        exact hF_inl.trans ((congrArg (CompletedTensor.inl K A A) (eQ.commutes k)).trans
          (CompletedTensor.inl_algebraMap K A A k)) }
  have hsurj_comp : Function.Surjective (F_alg.comp e₁.toAlgHom) := fun z ↦ by
    obtain ⟨y, rfl⟩ := hF_surj z
    obtain ⟨x, hx⟩ := e₁.surjective y
    exact ⟨x, congrArg F hx⟩
  exact (AffinoidPushout.isAffinoidAlgebra I I isAffinoidAlgebra_self).of_surjective
    (F_alg.comp e₁.toAlgHom) hsurj_comp

/-- For a completely normed affinoid `K`-algebra `A`, `CompletedTensor K A A` is Noetherian. -/
theorem isNoetherianRing_completedTensor_self (hA : TauCeti.IsAffinoidAlgebra K A) :
    IsNoetherianRing (CompletedTensor K A A) :=
  (completedTensor_self hA).isNoetherianRing

/-- For a completely normed affinoid `K`-algebra `A`, Huber's module of continuous Kähler
differentials `ContinuousKaehlerDifferential K A` is a finitely generated `A`-module. -/
theorem finite_continuousKaehlerDifferential (hA : TauCeti.IsAffinoidAlgebra K A) :
    Module.Finite A (ContinuousKaehlerDifferential K A) := by
  let R₂ := CompletedTensor K A A
  let Ωc := ContinuousKaehlerDifferential K A
  have _ : IsNoetherianRing R₂ := isNoetherianRing_completedTensor_self hA
  have _ : Module.Finite R₂ (ContinuousKaehlerDifferential.ideal K A) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have hΩR₂ : Module.Finite R₂ Ωc :=
    Module.Finite.of_surjective (ContinuousKaehlerDifferential.fromIdeal K A)
      (ContinuousKaehlerDifferential.fromIdeal_surjective K A)
  obtain ⟨s, hs⟩ := hΩR₂.fg_top
  have hmemA (ω : Ωc) (hω : ω ∈ Submodule.span R₂ (s : Set Ωc)) :
      ω ∈ Submodule.span A (s : Set Ωc) := by
    induction hω using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | add _ _ _ _ hx hy => exact add_mem hx hy
    | smul z _ _ hy =>
      rw [ContinuousKaehlerDifferential.smul_eq_mulRingHom_smul]
      exact Submodule.smul_mem _ _ hy
  exact Module.Finite.of_fg_top ⟨s, eq_top_iff.mpr fun ω _ ↦ hmemA ω (hs ▸ Submodule.mem_top)⟩

/-- On a completely normed affinoid `K`-algebra `A`, the continuous differentials `D K A a` span
`ContinuousKaehlerDifferential K A` as an `A`-module (without topological closure). -/
theorem span_range_continuousKaehlerDifferential_D (hA : TauCeti.IsAffinoidAlgebra K A) :
    Submodule.span A (Set.range (ContinuousKaehlerDifferential.D K A)) = ⊤ := by
  let R₂ := CompletedTensor K A A
  let Ωc := ContinuousKaehlerDifferential K A
  have _ : IsNoetherianRing R₂ := isNoetherianRing_completedTensor_self hA
  have _ : IsNoetherianRing A := hA.isNoetherianRing
  have _ : IsTateRing A := IsTateRing.of_normedAlgebra K A
  have _ : Module.Finite R₂ (ContinuousKaehlerDifferential.ideal K A) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have _ : Module.Finite R₂ Ωc :=
    Module.Finite.of_surjective (ContinuousKaehlerDifferential.fromIdeal K A)
      (ContinuousKaehlerDifferential.fromIdeal_surjective K A)
  have _ : Module.Finite A Ωc := finite_continuousKaehlerDifferential hA
  let _ : UniformSpace Ωc := IsTopologicalAddGroup.rightUniformSpace Ωc
  have _ : IsUniformAddGroup Ωc := isUniformAddGroup_of_addCommGroup
  have _ : FirstCountableTopology Ωc := TauCeti.firstCountableTopology_moduleTopology (A := A)
  have _ : (𝓤 Ωc).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have _ : CompleteSpace Ωc := TauCeti.completeSpace_moduleTopology (A := A)
  have _ : T2Space Ωc := IsTateRing.t2Space_moduleTopology (A := A)
  have _ : (𝓤 R₂).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have _ : CompleteSpace (ContinuousKaehlerDifferential.ideal K A) :=
    (ContinuousKaehlerDifferential.isClosed_ideal K A).completeSpace_coe
  have _ : ContinuousSMul R₂ Ωc :=
    ⟨by
      have heq : (fun p : R₂ × Ωc ↦ p.1 • p.2) =
          (fun p : R₂ × Ωc ↦ CompletedTensor.mulRingHom K A p.1 • p.2) :=
        funext fun ⟨z, ω⟩ ↦ ContinuousKaehlerDifferential.smul_eq_mulRingHom_smul z ω
      rw [heq]
      exact ((CompletedTensor.continuous_mulRingHom K A).comp continuous_fst).smul continuous_snd⟩
  have hcont_fromIdeal : Continuous (ContinuousKaehlerDifferential.fromIdeal K A) :=
    (LinearMap.isStrictMap_of_module_finite (A := R₂)
      (ContinuousKaehlerDifferential.fromIdeal K A)).continuous
  let S : Submodule A Ωc := Submodule.span A (Set.range (ContinuousKaehlerDifferential.D K A))
  have hS_closed : IsClosed (S : Set Ωc) := isClosed_of_isNoetherian (A := A) S
  have hS_dense : Dense (S : Set Ωc) := by
    refine ((ContinuousKaehlerDifferential.fromIdeal_surjective K A).denseRange.comp
      (ContinuousKaehlerDifferential.denseRange_idealFromKaehler K A) hcont_fromIdeal).mono ?_
    rintro _ ⟨x, rfl⟩
    have hx : ContinuousKaehlerDifferential.fromIdeal K A
        (ContinuousKaehlerDifferential.idealFromKaehler K A x) =
        ContinuousKaehlerDifferential.fromKaehler K A (KaehlerDifferential.fromIdeal K A x) :=
      (ContinuousKaehlerDifferential.fromKaehler_fromIdeal K A x).symm
    rw [Function.comp_apply, hx]
    have hle : LinearMap.range (ContinuousKaehlerDifferential.fromKaehler K A) ≤ S := by
      rw [← Submodule.map_top, ← KaehlerDifferential.span_range_derivation, Submodule.map_span]
      refine Submodule.span_mono ?_
      rintro y ⟨w, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, (ContinuousKaehlerDifferential.fromKaehler_D K A a).symm⟩
    exact hle ⟨_, rfl⟩
  exact SetLike.coe_injective (hS_closed.closure_eq.symm.trans hS_dense.closure_eq)

/-- Canonical `A`-linear isomorphism `Omega K A ≃ₗ[A] ContinuousKaehlerDifferential K A` sending
`Omega.d K A a` to `ContinuousKaehlerDifferential.D K A a` on a completely normed affinoid
`K`-algebra `A`. -/
noncomputable def omegaLinearEquiv (hA : TauCeti.IsAffinoidAlgebra K A) :
    TauCeti.Dagger.Omega K A ≃ₗ[A] ContinuousKaehlerDifferential K A := by
  have _ : IsNoetherianRing A := hA.isNoetherianRing
  have _ : IsTateRing A := IsTateRing.of_normedAlgebra K A
  have _ : Module.Finite A (TauCeti.Dagger.Omega K A) := finite_omega hA
  have _ : Module.Finite A (ContinuousKaehlerDifferential K A) :=
    finite_continuousKaehlerDifferential hA
  let fwd : TauCeti.Dagger.Omega K A →ₗ[A] ContinuousKaehlerDifferential K A :=
    TauCeti.Dagger.Omega.lift (ContinuousKaehlerDifferential.D K A)
  let _ : TopologicalSpace (TauCeti.Dagger.Omega K A) :=
    moduleTopology A (TauCeti.Dagger.Omega K A)
  have _ : IsModuleTopology A (TauCeti.Dagger.Omega K A) := ⟨rfl⟩
  let _ : IsTopologicalAddGroup (TauCeti.Dagger.Omega K A) :=
    IsModuleTopology.isTopologicalAddGroup A (TauCeti.Dagger.Omega K A)
  let _ : UniformSpace (TauCeti.Dagger.Omega K A) :=
    IsTopologicalAddGroup.rightUniformSpace (TauCeti.Dagger.Omega K A)
  have _ : IsUniformAddGroup (TauCeti.Dagger.Omega K A) := isUniformAddGroup_of_addCommGroup
  have _ : NonarchimedeanAddGroup (TauCeti.Dagger.Omega K A) :=
    TauCeti.nonarchimedeanAddGroup_moduleTopology (A := A)
  have _ : CompleteSpace (TauCeti.Dagger.Omega K A) :=
    TauCeti.completeSpace_moduleTopology (A := A)
  have _ : T2Space (TauCeti.Dagger.Omega K A) := IsTateRing.t2Space_moduleTopology (A := A)
  let inv : ContinuousKaehlerDifferential K A →ₗ[A] TauCeti.Dagger.Omega K A :=
    ContinuousKaehlerDifferential.lift (continuous_derivation hA (TauCeti.Dagger.Omega.d K A))
  exact LinearEquiv.ofLinearMap fwd inv
    (LinearMap.ext_on_range (span_range_continuousKaehlerDifferential_D hA) fun a ↦ by
      simp [fwd, inv])
    (TauCeti.Dagger.Omega.hom_ext fun a ↦ by simp [fwd, inv])

/-- `IsAffinoidAlgebra.omegaLinearEquiv` sends `TauCeti.Dagger.Omega.d K A a` to
`ContinuousKaehlerDifferential.D K A a`. -/
@[simp, grind =]
theorem omegaLinearEquiv_d (hA : TauCeti.IsAffinoidAlgebra K A) (a : A) :
    omegaLinearEquiv hA (TauCeti.Dagger.Omega.d K A a) = ContinuousKaehlerDifferential.D K A a := by
  have _ : IsNoetherianRing A := hA.isNoetherianRing
  have _ : Module.Finite A (ContinuousKaehlerDifferential K A) :=
    finite_continuousKaehlerDifferential hA
  exact TauCeti.Dagger.Omega.lift_d (ContinuousKaehlerDifferential.D K A) a

/-- The inverse of `IsAffinoidAlgebra.omegaLinearEquiv` sends
`ContinuousKaehlerDifferential.D K A a` to `TauCeti.Dagger.Omega.d K A a`. -/
@[simp, grind =]
theorem omegaLinearEquiv_symm_D (hA : TauCeti.IsAffinoidAlgebra K A) (a : A) :
    (omegaLinearEquiv hA).symm (ContinuousKaehlerDifferential.D K A a) =
      TauCeti.Dagger.Omega.d K A a := by
  apply (omegaLinearEquiv hA).injective
  simp

/-- Uniqueness of the `A`-linear comparison `Omega K A →ₗ[A] ContinuousKaehlerDifferential K A`
intertwining the universal derivations. -/
theorem existsUnique_omega_to_continuousKaehlerDifferential (hA : TauCeti.IsAffinoidAlgebra K A) :
    ∃! L : TauCeti.Dagger.Omega K A →ₗ[A] ContinuousKaehlerDifferential K A,
      ∀ a : A, L (TauCeti.Dagger.Omega.d K A a) = ContinuousKaehlerDifferential.D K A a :=
  ⟨(omegaLinearEquiv hA).toLinearMap, omegaLinearEquiv_d hA, fun _ hL ↦
    TauCeti.Dagger.Omega.hom_ext fun a ↦ (hL a).trans (omegaLinearEquiv_d hA a).symm⟩

/-- Topological `A`-linear isomorphism `Omega K A ≃L[A] ContinuousKaehlerDifferential K A` when
`Omega K A` carries `IsModuleTopology A (Omega K A)`. -/
@[expose]
noncomputable def omegaContinuousLinearEquiv (hA : TauCeti.IsAffinoidAlgebra K A)
    [TopologicalSpace (TauCeti.Dagger.Omega K A)]
    [IsModuleTopology A (TauCeti.Dagger.Omega K A)] :
    TauCeti.Dagger.Omega K A ≃L[A] ContinuousKaehlerDifferential K A :=
  (omegaLinearEquiv hA).toContinuousLinearEquivOfIsModuleTopology

/-- Explicit formula for `IsAffinoidAlgebra.omegaContinuousLinearEquiv` via
`LinearEquiv.toContinuousLinearEquivOfIsModuleTopology`. -/
theorem omegaContinuousLinearEquiv_def (hA : TauCeti.IsAffinoidAlgebra K A)
    [TopologicalSpace (TauCeti.Dagger.Omega K A)]
    [IsModuleTopology A (TauCeti.Dagger.Omega K A)] :
    omegaContinuousLinearEquiv hA =
      (omegaLinearEquiv hA).toContinuousLinearEquivOfIsModuleTopology := rfl

/-- The underlying linear equivalence of `IsAffinoidAlgebra.omegaContinuousLinearEquiv` is
`IsAffinoidAlgebra.omegaLinearEquiv`. -/
@[simp, grind =]
theorem toLinearEquiv_omegaContinuousLinearEquiv (hA : TauCeti.IsAffinoidAlgebra K A)
    [TopologicalSpace (TauCeti.Dagger.Omega K A)]
    [IsModuleTopology A (TauCeti.Dagger.Omega K A)] :
    (omegaContinuousLinearEquiv hA).toLinearEquiv = omegaLinearEquiv hA := by
  rw [omegaContinuousLinearEquiv_def,
    LinearEquiv.toLinearEquiv_toContinuousLinearEquivOfIsModuleTopology]

/-- `IsAffinoidAlgebra.omegaContinuousLinearEquiv` sends `TauCeti.Dagger.Omega.d K A a` to
`ContinuousKaehlerDifferential.D K A a`. -/
@[simp, grind =]
theorem omegaContinuousLinearEquiv_d (hA : TauCeti.IsAffinoidAlgebra K A)
    [TopologicalSpace (TauCeti.Dagger.Omega K A)]
    [IsModuleTopology A (TauCeti.Dagger.Omega K A)] (a : A) :
    omegaContinuousLinearEquiv hA (TauCeti.Dagger.Omega.d K A a) =
      ContinuousKaehlerDifferential.D K A a := by
  rw [omegaContinuousLinearEquiv_def, LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology,
    omegaLinearEquiv_d]

/-- The inverse of `IsAffinoidAlgebra.omegaContinuousLinearEquiv` sends
`ContinuousKaehlerDifferential.D K A a` to `TauCeti.Dagger.Omega.d K A a`. -/
@[simp, grind =]
theorem omegaContinuousLinearEquiv_symm_D (hA : TauCeti.IsAffinoidAlgebra K A)
    [TopologicalSpace (TauCeti.Dagger.Omega K A)]
    [IsModuleTopology A (TauCeti.Dagger.Omega K A)] (a : A) :
    (omegaContinuousLinearEquiv hA).symm (ContinuousKaehlerDifferential.D K A a) =
      TauCeti.Dagger.Omega.d K A a := by
  rw [omegaContinuousLinearEquiv_def, LinearEquiv.symm_toContinuousLinearEquivOfIsModuleTopology,
    LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology, omegaLinearEquiv_symm_D]

end ContinuousComparison

end IsAffinoidAlgebra

namespace Huber.ContinuousKaehlerDifferential

open _root_.MvPowerSeries TauCeti.MvPowerSeries
open TauCeti.Huber (ContinuousKaehlerDifferential)

section TateBasis

variable (σ K : Type*) [Finite σ] [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K]

local notation "Tate " τ:max => IsRestricted.subring (R := K) (fun _ : τ ↦ 1)

/-- On a finite-variable Tate algebra `T = K⟨X_σ⟩`, Huber's continuous Kähler differential module
`ContinuousKaehlerDifferential K T` is free with basis `(D K T Xᵢ)_{i ∈ σ}`. -/
noncomputable def tateBasis :
    Module.Basis σ (Tate σ) (ContinuousKaehlerDifferential K (Tate σ)) :=
  (TauCeti.Dagger.Omega.tateBasis σ K).map
    (IsAffinoidAlgebra.omegaLinearEquiv TauCeti.isAffinoidAlgebra_tate)

/-- `ContinuousKaehlerDifferential K K⟨X_σ⟩` is a free `K⟨X_σ⟩`-module. -/
scoped instance instModuleFreeTate :
    Module.Free (Tate σ) (ContinuousKaehlerDifferential K (Tate σ)) :=
  .of_basis (tateBasis σ K)

/-- `ContinuousKaehlerDifferential K K⟨X_σ⟩` is a finitely generated `K⟨X_σ⟩`-module. -/
scoped instance instModuleFiniteTate :
    Module.Finite (Tate σ) (ContinuousKaehlerDifferential K (Tate σ)) :=
  .of_basis (tateBasis σ K)

variable {σ K}

/-- The `i`-th basis vector of `Huber.ContinuousKaehlerDifferential.tateBasis σ K` is
`D K _ Xᵢ`. -/
@[simp, grind =]
theorem tateBasis_apply (i : σ) :
    tateBasis σ K i =
      TauCeti.Huber.ContinuousKaehlerDifferential.D K _ ⟨X i, isRestricted_X _ i⟩ := by
  simp [tateBasis]

/-- The `i`-th coordinate of `D K _ f` in `Huber.ContinuousKaehlerDifferential.tateBasis σ K` is
`restrictedPDeriv i f`. -/
@[simp, grind =]
theorem tateBasis_repr_D (f : Tate σ) (i : σ) :
    (tateBasis σ K).repr (TauCeti.Huber.ContinuousKaehlerDifferential.D K _ f) i =
      restrictedPDeriv i f := by
  simp [tateBasis]

end TateBasis

section TateFintype

variable (σ K : Type*) [Fintype σ] [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K]

local notation "Tate " τ:max => IsRestricted.subring (R := K) (fun _ : τ ↦ 1)

variable {σ K} in
/-- Coordinate expansion of Huber's continuous universal differential on `K⟨X_σ⟩`:
`D f = ∑ i, ∂ᵢf • D Xᵢ`. -/
theorem tate_D_eq_sum (f : Tate σ) :
    TauCeti.Huber.ContinuousKaehlerDifferential.D K _ f =
      ∑ i : σ, restrictedPDeriv i f •
        TauCeti.Huber.ContinuousKaehlerDifferential.D K _ ⟨X i, isRestricted_X _ i⟩ := by
  conv_lhs =>
    rw [← (tateBasis σ K).sum_repr (TauCeti.Huber.ContinuousKaehlerDifferential.D K _ f)]
  simp

/-- The `K⟨X_σ⟩`-module rank `finrank` of `ContinuousKaehlerDifferential K K⟨X_σ⟩` equals
`Fintype.card σ`. -/
theorem finrank_tate :
    Module.finrank (Tate σ) (ContinuousKaehlerDifferential K (Tate σ)) = Fintype.card σ :=
  Module.finrank_eq_card_basis (tateBasis σ K)

end TateFintype

end Huber.ContinuousKaehlerDifferential

/-! ### Non-vacuity witness -/

namespace Dagger.Omega

open _root_.MvPowerSeries TauCeti.MvPowerSeries

/-- Concrete `2`-adic `[Nontrivial]` witness: `Omega ℚ_[2] ℚ_[2]⟨X₁⟩` and
`ContinuousKaehlerDifferential ℚ_[2] ℚ_[2]⟨X₁⟩` are nontrivial free rank-`1` modules. -/
theorem nontrivial_padic_two_tate_one :
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    Nontrivial (TauCeti.Dagger.Omega ℚ_[2]
        (IsRestricted.subring (R := ℚ_[2]) (fun _ : Fin 1 ↦ 1))) ∧
      Nontrivial (TauCeti.Huber.ContinuousKaehlerDifferential ℚ_[2]
        (IsRestricted.subring (R := ℚ_[2]) (fun _ : Fin 1 ↦ 1))) ∧
      Module.finrank (IsRestricted.subring (R := ℚ_[2]) (fun _ : Fin 1 ↦ 1))
        (TauCeti.Dagger.Omega ℚ_[2]
          (IsRestricted.subring (R := ℚ_[2]) (fun _ : Fin 1 ↦ 1))) = 1 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨⟨_, 0, d_X_ne_zero (0 : Fin 1)⟩, ?_, ?_⟩
  · refine ⟨Huber.ContinuousKaehlerDifferential.tateBasis (Fin 1) ℚ_[2] 0, 0, ?_⟩
    exact (Huber.ContinuousKaehlerDifferential.tateBasis (Fin 1) ℚ_[2]).ne_zero 0
  · rw [finrank_tate, Fintype.card_fin]

end Dagger.Omega
