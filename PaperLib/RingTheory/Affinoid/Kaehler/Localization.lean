module

public import TauCeti.RingTheory.Affinoid.Subdomain.Basic
public import TauCeti.RingTheory.Dagger.Omega.Basic

import PaperLib.RingTheory.Affinoid.Kaehler.Basic
import Mathlib.RingTheory.Finiteness.Prod
import TauCeti.RingTheory.Affinoid.Integral.Basic
import TauCeti.RingTheory.Derivation.TrivSqZeroExt
import TauCeti.RingTheory.Ideal.KrullIntersection

/-!
# Functoriality and Subdomain Localization of Universally Finite Differentials

For affinoid `K`-algebras over a complete nontrivially normed ultrametric field `K`, this module
constructs semilinear functoriality `mapOmega : Omega K A →ₛₗ[φ.toRingHom] Omega K B` for any
`K`-algebra homomorphism `φ : A →ₐ[K] B` into an affinoid target `B`, proves unique extension of
derivations into finite modules along arbitrary affinoid subdomain embeddings `φ : A →ₐ[K] B`, and
establishes the subdomain localization isomorphism `B ⊗[A] Omega K A ≃ₗ[B] Omega K B`.

## Main declarations

* `IsAffinoidAlgebra.mapOmega`, `IsAffinoidAlgebra.mapOmega_d`, `IsAffinoidAlgebra.mapOmega_id`,
  `IsAffinoidAlgebra.mapOmega_comp_apply`: functoriality of `TauCeti.Dagger.Omega` into affinoid
  targets.
* `IsAffinoidSubdomainMap.existsUnique_derivation_comp`,
  `IsAffinoidSubdomainMap.derivationLinearEquiv`,
  `IsAffinoidSubdomainMap.derivationLinearEquiv_apply`,
  `IsAffinoidSubdomainMap.derivationLinearEquiv_symm_compAlgebraMap`: unique extension of
  `K`-derivations into finite `B`-modules along an affinoid subdomain `A → B`.
* `IsAffinoidSubdomainMap.omegaBaseChangeLinearEquiv`,
  `IsAffinoidSubdomainMap.omegaBaseChangeLinearEquiv_tmul_d`,
  `IsAffinoidSubdomainMap.omegaBaseChangeLinearEquiv_symm_d_algebraMap`,
  `IsAffinoidSubdomainMap.omegaBaseChangeAlgHomLinearEquiv`,
  `IsAffinoidSubdomainMap.omegaBaseChangeAlgHomLinearEquiv_tmul_d`,
  `IsAffinoidSubdomainMap.omegaBaseChangeAlgHomLinearEquiv_symm_d_apply`: subdomain localization
  `B ⊗[A] Omega K A ≃ₗ[B] Omega K B`.
-/

public section

open TensorProduct

/-! ### Functoriality into affinoid targets and localization along affinoid subdomains -/

namespace IsAffinoidAlgebra

open TauCeti

section Functoriality

variable {K A B : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

private theorem existsUnique_omega_lift_of_finite (hB : TauCeti.IsAffinoidAlgebra K B)
    (φ : A →ₐ[K] B) {Q : Type*} [AddCommGroup Q] [Module K Q] [Module B Q] [IsScalarTower K B Q]
    [Module A Q] [IsScalarTower K A Q]
    (hsmul : ∀ (a : A) (q : Q), a • q = φ a • q) [Module.Finite B Q]
    (δ : Derivation K A Q) :
    ∃! L : TauCeti.Dagger.Omega K A →ₗ[A] Q, ∀ a : A, L (TauCeti.Dagger.Omega.d K A a) = δ a := by
  have _ : IsNoetherianRing B := hB.isNoetherianRing
  let f : Ω[A⁄K] →ₗ[A] Q := δ.liftKaehlerDifferential
  have hker : LinearMap.ker (TauCeti.Dagger.Omega.ofKaehler K A) ≤ LinearMap.ker f := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    suffices f x ∈ (⨅ (n : Ideal B) (_ : n.IsMaximal) (k : ℕ) (_ : 0 < k),
        n ^ k • ⊤ : Submodule B Q) by
      rwa [Ideal.iInf_isMaximal_pow_smul_eq_bot, Submodule.mem_bot] at this
    simp only [Submodule.mem_iInf]
    intro n hn k _
    let _ := hn
    let IB : Ideal B := n ^ k
    let NQ : Submodule B Q := IB • ⊤
    have _ : Module.Finite K (B ⧸ IB) := hB.finite_quotient_pow n k
    obtain ⟨m, pQ, hpQ_surj⟩ := Module.Finite.exists_fin' B Q
    have _ : Module.Finite K (Fin m → B ⧸ IB) := inferInstance
    let gCoordB : Fin m → (B ⧸ IB →ₗ[B] (Q ⧸ NQ)) := fun i ↦
      IB.liftQ
        { toFun := fun b ↦ b • NQ.mkQ (pQ (Pi.single i 1))
          map_add' := fun b₁ b₂ ↦ by simp [add_smul]
          map_smul' := fun b₁ b₂ ↦ by simp [mul_smul] }
        (fun b hb ↦ (Submodule.Quotient.mk_eq_zero NQ).mpr
          (Submodule.smul_mem_smul hb Submodule.mem_top))
    have hgCoordB_mk (i : Fin m) (b : B) :
        gCoordB i (Ideal.Quotient.mk IB b) = NQ.mkQ (b • pQ (Pi.single i 1)) := by
      rw [NQ.mkQ.map_smul]
      rfl
    let pQ_quot : (Fin m → B ⧸ IB) →ₗ[K] (Q ⧸ NQ) :=
      ∑ i : Fin m,
        ((gCoordB i).restrictScalars K).comp
          (LinearMap.proj (R := K) (φ := fun _ : Fin m ↦ B ⧸ IB) i)
    have hpQ_quot_surj : Function.Surjective pQ_quot := fun y ↦ by
      obtain ⟨q, rfl⟩ := NQ.mkQ_surjective y
      obtain ⟨v, rfl⟩ := hpQ_surj q
      refine ⟨fun i ↦ Ideal.Quotient.mk IB (v i), ?_⟩
      have hv : v = ∑ i : Fin m, v i • Pi.single i 1 := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv, map_sum, map_sum]
      simp only [pQ_quot, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        LinearMap.restrictScalars_apply, hgCoordB_mk, pQ.map_smul]
    have _ : Module.Finite K (Q ⧸ NQ) := Module.Finite.of_surjective pQ_quot hpQ_quot_surj
    let NQA : Submodule A Q :=
      { carrier := NQ
        add_mem' := NQ.add_mem
        zero_mem' := NQ.zero_mem
        smul_mem' := fun a {q} hq ↦ by rw [hsmul]; exact NQ.smul_mem (φ a) hq }
    let eK : (Q ⧸ NQ) ≃ₗ[K] (Q ⧸ NQA) :=
      LinearEquiv.ofLinearMap
        ((NQ.restrictScalars K).liftQ (NQA.mkQ.restrictScalars K) fun q hq ↦
          LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero NQA).mpr hq))
        ((NQA.restrictScalars K).liftQ (NQ.mkQ.restrictScalars K) fun q hq ↦
          LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero NQ).mpr hq))
        (LinearMap.ext fun z ↦ by obtain ⟨q, rfl⟩ := NQA.mkQ_surjective z; rfl)
        (LinearMap.ext fun z ↦ by obtain ⟨q, rfl⟩ := NQ.mkQ_surjective z; rfl)
    have _ : Module.Finite K (Q ⧸ NQA) := Module.Finite.equiv eK
    let u : Ω[A⁄K] →ₗ[A] (Q ⧸ NQA) := NQA.mkQ.comp f
    have hrangeK : Module.Finite K (LinearMap.range (u.restrictScalars K)) :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    obtain ⟨s, hs⟩ := hrangeK.fg_top
    let j : LinearMap.range (u.restrictScalars K) → LinearMap.range u := fun z ↦ ⟨z.1, z.2⟩
    have hmemA (w : LinearMap.range (u.restrictScalars K))
        (hw : w ∈ Submodule.span K (s : Set (LinearMap.range (u.restrictScalars K)))) :
        j w ∈ Submodule.span A (j '' (s : Set _)) := by
      induction hw using Submodule.span_induction with
      | mem z hz => exact Submodule.subset_span ⟨z, hz, rfl⟩
      | zero => exact zero_mem _
      | add _ _ _ _ hz₁ hz₂ => exact add_mem hz₁ hz₂
      | smul r z _ hz =>
        rw [(Subtype.ext (algebraMap_smul A r z.1).symm : j (r • z) = algebraMap K A r • j z)]
        exact Submodule.smul_mem _ _ hz
    classical
    have hrangeA : Module.Finite A (LinearMap.range u) :=
      Module.Finite.of_fg_top ⟨s.image j, eq_top_iff.mpr fun y _ ↦ by
        rw [Finset.coe_image]; exact hmemA ⟨y.1, y.2⟩ (hs ▸ Submodule.mem_top)⟩
    have hquotA : Module.Finite A (Ω[A⁄K] ⧸ LinearMap.ker u) :=
      Module.Finite.equiv u.quotKerEquivRange.symm
    exact (Submodule.Quotient.mk_eq_zero NQA).mp
      (LinearMap.mem_ker.mp
        ((TauCeti.Dagger.Omega.ofKaehler_eq_zero_iff.mp hx) (LinearMap.ker u) hquotA))
  let L : TauCeti.Dagger.Omega K A →ₗ[A] Q :=
    (TauCeti.Dagger.Omega.ofKaehler K A).liftOfSurjective
      (TauCeti.Dagger.Omega.ofKaehler_surjective K A) ⟨f, hker⟩
  have hLd : ∀ a : A, L (TauCeti.Dagger.Omega.d K A a) = δ a := fun a ↦ by
    rw [← TauCeti.Dagger.Omega.ofKaehler_D, LinearMap.equivOfSurjective_apply]
    exact δ.liftKaehlerDifferential_comp_D a
  exact ⟨L, hLd, fun L' hL' ↦ TauCeti.Dagger.Omega.hom_ext fun a ↦ (hL' a).trans (hLd a).symm⟩

/-- Any `K`-algebra homomorphism `φ : A →ₐ[K] B` into an affinoid `K`-algebra `B` induces a
`φ`-semilinear map `Omega K A →ₛₗ[φ.toRingHom] Omega K B` sending `d K A a` to `d K B (φ a)` (with
no Noetherian or affinoid hypothesis needed on `A`). -/
noncomputable def mapOmega (hB : TauCeti.IsAffinoidAlgebra K B) (φ : A →ₐ[K] B) :
    TauCeti.Dagger.Omega K A →ₛₗ[φ.toRingHom] TauCeti.Dagger.Omega K B := by
  let _ : Algebra A B := φ.toRingHom.toAlgebra
  have _ : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  let _ : Module A (TauCeti.Dagger.Omega K B) :=
    Module.compHom (TauCeti.Dagger.Omega K B) φ.toRingHom
  have _ : IsScalarTower K A (TauCeti.Dagger.Omega K B) :=
    IsScalarTower.of_algebraMap_smul fun r ω ↦ by
      change φ (algebraMap K A r) • ω = r • ω; rw [φ.commutes, algebraMap_smul]
  have _ : IsScalarTower A B (TauCeti.Dagger.Omega K B) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have _ : Module.Finite B (TauCeti.Dagger.Omega K B) := IsAffinoidAlgebra.finite_omega hB
  let hEx := existsUnique_omega_lift_of_finite hB φ (fun _ _ ↦ rfl)
    ((TauCeti.Dagger.Omega.d K B).compAlgebraMap A)
  exact { toFun := hEx.exists.choose, map_add' := hEx.exists.choose.map_add,
          map_smul' := fun a ω ↦ hEx.exists.choose.map_smul a ω }

/-- `IsAffinoidAlgebra.mapOmega` sends `TauCeti.Dagger.Omega.d K A a` to
`TauCeti.Dagger.Omega.d K B (φ a)`. -/
@[simp, grind =]
theorem mapOmega_d (hB : TauCeti.IsAffinoidAlgebra K B) (φ : A →ₐ[K] B) (a : A) :
    mapOmega hB φ (TauCeti.Dagger.Omega.d K A a) = TauCeti.Dagger.Omega.d K B (φ a) := by
  let _ : Algebra A B := φ.toRingHom.toAlgebra
  have _ : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  let _ : Module A (TauCeti.Dagger.Omega K B) :=
    Module.compHom (TauCeti.Dagger.Omega K B) φ.toRingHom
  have _ : IsScalarTower K A (TauCeti.Dagger.Omega K B) :=
    IsScalarTower.of_algebraMap_smul fun r ω ↦ by
      change φ (algebraMap K A r) • ω = r • ω; rw [φ.commutes, algebraMap_smul]
  have _ : IsScalarTower A B (TauCeti.Dagger.Omega K B) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have _ : Module.Finite B (TauCeti.Dagger.Omega K B) := IsAffinoidAlgebra.finite_omega hB
  exact (existsUnique_omega_lift_of_finite hB φ (fun _ _ ↦ rfl)
    ((TauCeti.Dagger.Omega.d K B).compAlgebraMap A)).exists.choose_spec a

/-- Functorial identity law: `mapOmega` of `AlgHom.id K A` is `LinearMap.id`. -/
@[simp, grind =]
theorem mapOmega_id (hA : TauCeti.IsAffinoidAlgebra K A) :
    mapOmega hA (AlgHom.id K A) = LinearMap.id :=
  TauCeti.Dagger.Omega.hom_ext (mapOmega_d hA (AlgHom.id K A))

/-- Functorial composition law for `IsAffinoidAlgebra.mapOmega`. -/
@[simp, grind =]
theorem mapOmega_comp_apply {C : Type*} [CommRing C] [Algebra K C]
    (hB : TauCeti.IsAffinoidAlgebra K B) (hC : TauCeti.IsAffinoidAlgebra K C)
    (φ : A →ₐ[K] B) (ψ : B →ₐ[K] C) (ω : TauCeti.Dagger.Omega K A) :
    mapOmega hC ψ (mapOmega hB φ ω) = mapOmega hC (ψ.comp φ) ω := by
  let _ : Module A (TauCeti.Dagger.Omega K C) :=
    Module.compHom (TauCeti.Dagger.Omega K C) (ψ.comp φ).toRingHom
  let lhs : TauCeti.Dagger.Omega K A →ₗ[A] TauCeti.Dagger.Omega K C :=
    { toFun := fun z ↦ mapOmega hC ψ (mapOmega hB φ z)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun a z ↦ by rw [RingHom.id_apply, map_smulₛₗ, map_smulₛₗ]; rfl }
  let rhs : TauCeti.Dagger.Omega K A →ₗ[A] TauCeti.Dagger.Omega K C :=
    { toFun := mapOmega hC (ψ.comp φ)
      map_add' := map_add _
      map_smul' := fun a z ↦ by rw [RingHom.id_apply, map_smulₛₗ]; rfl }
  have heq : lhs = rhs := TauCeti.Dagger.Omega.hom_ext fun a ↦ by
    change mapOmega hC ψ (mapOmega hB φ (TauCeti.Dagger.Omega.d K A a)) =
      mapOmega hC (ψ.comp φ) (TauCeti.Dagger.Omega.d K A a)
    rw [mapOmega_d hB φ a, mapOmega_d hC ψ (φ a), mapOmega_d hC (ψ.comp φ) a, AlgHom.comp_apply]
  exact LinearMap.congr_fun heq ω

end Functoriality

end IsAffinoidAlgebra

namespace IsAffinoidSubdomainMap

open TauCeti

universe u

section SubdomainDerivation

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {φ : A →ₐ[K] B} {U : Set (MaximalSpectrum A)}

private theorem existsUnique_derivation_comp_sameUniv
    (hφ : TauCeti.IsAffinoidSubdomainMap φ U)
    {M : Type u} [AddCommGroup M] [Module K M] [Module B M] [IsScalarTower K B M]
    [Module A M]
    (hsmul : ∀ (a : A) (m : M), a • m = φ a • m) [Module.Finite B M]
    (δ : Derivation K A M) :
    ∃! D : Derivation K B M, ∀ a : A, D (φ a) = δ a := by
  let _ : Algebra A B := φ.toRingHom.toAlgebra
  have _ : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  have _ : IsScalarTower A B M := IsScalarTower.of_algebraMap_smul fun a m ↦ (hsmul a m).symm
  let _ : Module Bᵐᵒᵖ M := TrivSqZeroExt.symmOpModule B M
  have _ : IsCentralScalar B M := TrivSqZeroExt.isCentralScalar_symmOpModule B M
  have _ : IsScalarTower K Bᵐᵒᵖ M :=
    IsScalarTower.of_algebraMap_smul fun r m ↦ by
      change MulOpposite.unop (algebraMap K Bᵐᵒᵖ r) • m = r • m
      rw [MulOpposite.algebraMap_apply, MulOpposite.unop_op, algebraMap_smul]
  have _ : IsScalarTower A Bᵐᵒᵖ M :=
    IsScalarTower.of_algebraMap_smul fun a m ↦ by
      change MulOpposite.unop (algebraMap A Bᵐᵒᵖ a) • m = a • m
      rw [MulOpposite.algebraMap_apply, MulOpposite.unop_op]
      exact (hsmul a m).symm
  let C : Type u := TrivSqZeroExt B M
  have _ : Module.Finite B C :=
    Module.Finite.equiv
      { toFun := fun p : B × M ↦ (p.1, p.2)
        invFun := fun x ↦ (x.1, x.2)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun b p ↦ TrivSqZeroExt.ext (Algebra.smul_def b p.1).symm rfl }
  have hB : TauCeti.IsAffinoidAlgebra K B := hφ.isAffinoidAlgebra
  have hC : TauCeti.IsAffinoidAlgebra K C := hB.of_finite (A := B) (B := C)
  let eA := derivationToTrivSqZeroExtEquivLift K A B (M := M)
  let eB := derivationToTrivSqZeroExtEquivLift K B B (M := M)
  let ψ := eA δ
  have hφ_eq : IsScalarTower.toAlgHom K A B = φ := AlgHom.ext fun _ ↦ rfl
  have hψU : Set.range (hC.maximalSpectrumComap ψ.1) ⊆ U := by
    rintro _ ⟨P, rfl⟩
    let n_pt : MaximalSpectrum B := hC.maximalSpectrumComap (IsScalarTower.toAlgHom K B C) P
    have hz_mem (z : C) : z ∈ P.asIdeal ↔ TrivSqZeroExt.inl (TrivSqZeroExt.fst z) ∈ P.asIdeal := by
      have hsq0 : (z - TrivSqZeroExt.inl (TrivSqZeroExt.fst z)) ^ 2 = 0 := by
        have hdiff : z - TrivSqZeroExt.inl (TrivSqZeroExt.fst z) =
            TrivSqZeroExt.inr (TrivSqZeroExt.snd z) :=
          TrivSqZeroExt.ext (sub_self z.1) (sub_zero z.2)
        rw [hdiff, sq, TrivSqZeroExt.inr_mul_inr]
      have hmem_sub : z - TrivSqZeroExt.inl (TrivSqZeroExt.fst z) ∈ P.asIdeal :=
        P.isMaximal.isPrime.mem_of_pow_mem 2 (hsq0.symm ▸ P.asIdeal.zero_mem)
      exact ⟨fun hz ↦ by simpa using P.asIdeal.sub_mem hz hmem_sub,
        fun hinl ↦ by simpa using P.asIdeal.add_mem hinl hmem_sub⟩
    have hpt_eq : hC.maximalSpectrumComap ψ.1 P = hB.maximalSpectrumComap φ n_pt := by
      apply MaximalSpectrum.ext; ext a
      simp only [TauCeti.IsAffinoidAlgebra.maximalSpectrumComap_asIdeal, Ideal.mem_comap]
      rw [hz_mem (ψ.1 a)]
      have hfst : TrivSqZeroExt.fst (ψ.1 a) = φ a :=
        derivationToTrivSqZeroExtEquivLift_apply_fst δ a
      rw [hfst]
      have halg_inl : (algebraMap B C) (φ a) = TrivSqZeroExt.inl (φ a) := rfl
      simp [n_pt, halg_inl]
    exact hpt_eq ▸ hφ.range_maximalSpectrumComap_subset ⟨n_pt, rfl⟩
  let χ : B →ₐ[K] C := hφ.lift hC ψ.1 hψU
  have hχ_fst : (TrivSqZeroExt.fstHom K B M).comp χ = IsScalarTower.toAlgHom K B B := by
    apply hφ.algHom_ext hB
    rw [AlgHom.comp_assoc, hφ.lift_comp, ψ.2, hφ_eq]
    ext; rfl
  let D₀ : Derivation K B M := eB.symm ⟨χ, hχ_fst⟩
  refine ⟨D₀, fun a ↦ ?_, fun D hD ↦ ?_⟩
  · simp only [D₀, eB, derivationToTrivSqZeroExtEquivLift_symm_apply, χ, hφ.lift_apply, ψ, eA]
    exact derivationToTrivSqZeroExtEquivLift_apply_snd δ a
  · have hcomp_fst :
        (TrivSqZeroExt.fstHom K B M).comp ((eB D).1.comp φ) = IsScalarTower.toAlgHom K A B := by
      rw [← AlgHom.comp_assoc, (eB D).2, hφ_eq]; ext; rfl
    have hcomp_eq : (⟨(eB D).1.comp φ, hcomp_fst⟩ :
        {θ : A →ₐ[K] C // (TrivSqZeroExt.fstHom K B M).comp θ = IsScalarTower.toAlgHom K A B}) =
        ψ := by
      apply eA.symm.injective; ext a
      rw [derivationToTrivSqZeroExtEquivLift_symm_apply, Equiv.symm_apply_apply, AlgHom.comp_apply,
        derivationToTrivSqZeroExtEquivLift_apply_snd]
      exact hD a
    have hSub : eB D = ⟨χ, hχ_fst⟩ :=
      Subtype.ext (hφ.eq_lift hC ψ.1 hψU (congrArg Subtype.val hcomp_eq))
    exact eB.symm_apply_apply D ▸ congrArg eB.symm hSub

/-- **Extension of derivations along an affinoid subdomain**: for any finitely generated `B`-module
`M` viewed as an `A`-module via `φ : A →ₐ[K] B`, every `K`-derivation `δ : A → M` extends
uniquely to a `K`-derivation `D : B → M` satisfying `D (φ a) = δ a` for all `a ∈ A`. -/
theorem existsUnique_derivation_comp (hφ : TauCeti.IsAffinoidSubdomainMap φ U)
    {M : Type*} [AddCommGroup M] [Module K M] [Module B M] [IsScalarTower K B M]
    [Module A M]
    (hsmul : ∀ (a : A) (m : M), a • m = φ a • m) [Module.Finite B M]
    (δ : Derivation K A M) :
    ∃! D : Derivation K B M, ∀ a : A, D (φ a) = δ a := by
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' B M
  let M₀ : Type u := (Fin n → B) ⧸ LinearMap.ker p
  let eB : M₀ ≃ₗ[B] M := p.quotKerEquivOfSurjective hp
  let _ : Module A M₀ := Module.compHom M₀ φ.toRingHom
  have _ : Module.Finite B M₀ := Module.Finite.equiv eB.symm
  let δ₀ : Derivation K A M₀ :=
    { toLinearMap := (eB.symm.toLinearMap.restrictScalars K).comp δ.toLinearMap
      map_one_eq_zero' := by change eB.symm (δ 1) = 0; rw [δ.map_one_eq_zero, map_zero]
      leibniz' := fun a₁ a₂ ↦ by
        change eB.symm (δ (a₁ * a₂)) = a₁ • eB.symm (δ a₂) + a₂ • eB.symm (δ a₁)
        rw [δ.leibniz, map_add, hsmul, hsmul, map_smul, map_smul]
        rfl }
  obtain ⟨D₀, hD₀, huniq₀⟩ := existsUnique_derivation_comp_sameUniv hφ (fun _ _ ↦ rfl) δ₀
  refine ⟨eB.toLinearMap.compDer D₀, fun a ↦ ?_, fun D hD ↦ ?_⟩
  · change eB (D₀ (φ a)) = δ a
    rw [hD₀]
    exact eB.apply_symm_apply (δ a)
  · have hD' : eB.symm.toLinearMap.compDer D = D₀ :=
      huniq₀ _ fun a ↦ congrArg eB.symm (hD a)
    ext b
    exact (eB.apply_symm_apply (D b)).symm.trans (congrArg eB (DFunLike.congr_fun hD' b))

/-- Restriction along an affinoid subdomain `A → B` (given as a scalar tower `K → A → B`) induces a
`B`-linear isomorphism `Der_K(B, M) ≃ₗ[B] Der_K(A, M)` for every finitely generated `B`-module
`M`. -/
noncomputable def derivationLinearEquiv [Algebra A B] [IsScalarTower K A B]
    (hφ : TauCeti.IsAffinoidSubdomainMap (IsScalarTower.toAlgHom K A B) U)
    (M : Type*) [AddCommGroup M] [Module K M] [Module A M] [Module B M]
    [IsScalarTower K B M] [IsScalarTower A B M] [Module.Finite B M] :
    Derivation K B M ≃ₗ[B] Derivation K A M :=
  let resLin : Derivation K B M →ₗ[B] Derivation K A M :=
    { toFun := fun D ↦ D.compAlgebraMap A
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun b D ↦ Derivation.ext fun a ↦ smul_apply D b (algebraMap A B a) }
  LinearEquiv.ofBijective resLin
    ⟨fun _ D₂ h ↦
        (existsUnique_derivation_comp hφ (fun a m ↦ (IsScalarTower.algebraMap_smul B a m).symm)
          (D₂.compAlgebraMap A)).unique (fun a ↦ DFunLike.congr_fun h a) (fun _ ↦ rfl),
      fun δ ↦
        let ⟨D, hD, _⟩ := existsUnique_derivation_comp hφ
          (fun a m ↦ (IsScalarTower.algebraMap_smul B a m).symm) δ
        ⟨D, Derivation.ext hD⟩⟩

/-- Applying `IsAffinoidSubdomainMap.derivationLinearEquiv` restricts a `K`-derivation on `B`
along `algebraMap A B`. -/
@[simp, grind =]
theorem derivationLinearEquiv_apply [Algebra A B] [IsScalarTower K A B]
    (hφ : TauCeti.IsAffinoidSubdomainMap (IsScalarTower.toAlgHom K A B) U)
    {M : Type*} [AddCommGroup M] [Module K M] [Module A M] [Module B M]
    [IsScalarTower K B M] [IsScalarTower A B M] [Module.Finite B M]
    (D : Derivation K B M) :
    derivationLinearEquiv hφ M D = D.compAlgebraMap A := by ext; rfl

/-- The unique extension `(derivationLinearEquiv hφ M).symm δ` agrees with `δ` on
`algebraMap A B a`. -/
@[simp, grind =]
theorem derivationLinearEquiv_symm_compAlgebraMap [Algebra A B] [IsScalarTower K A B]
    (hφ : TauCeti.IsAffinoidSubdomainMap (IsScalarTower.toAlgHom K A B) U)
    {M : Type*} [AddCommGroup M] [Module K M] [Module A M] [Module B M]
    [IsScalarTower K B M] [IsScalarTower A B M] [Module.Finite B M]
    (δ : Derivation K A M) (a : A) :
    (derivationLinearEquiv hφ M).symm δ (algebraMap A B a) = δ a :=
  DFunLike.congr_fun ((derivationLinearEquiv hφ M).apply_symm_apply δ) a

end SubdomainDerivation

section SubdomainOmega

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [Algebra A B] [IsScalarTower K A B] {U : Set (MaximalSpectrum A)}

private noncomputable def omegaSubdomainBaseChangeMap (hB : TauCeti.IsAffinoidAlgebra K B) :
    B ⊗[A] TauCeti.Dagger.Omega K A →ₗ[B] TauCeti.Dagger.Omega K B := by
  let _ : Module A (TauCeti.Dagger.Omega K B) :=
    Module.compHom (TauCeti.Dagger.Omega K B) (algebraMap A B)
  have _ : IsScalarTower A B (TauCeti.Dagger.Omega K B) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let f₀ : TauCeti.Dagger.Omega K A →ₗ[A] TauCeti.Dagger.Omega K B :=
    { toFun := IsAffinoidAlgebra.mapOmega hB (IsScalarTower.toAlgHom K A B)
      map_add' := map_add _
      map_smul' := fun a ω ↦ by rw [RingHom.id_apply, map_smulₛₗ]; rfl }
  exact TensorProduct.AlgebraTensorModule.lift
    { toFun := fun b ↦
        { toFun := fun ω ↦ b • f₀ ω
          map_add' := fun ω₁ ω₂ ↦ by rw [map_add, smul_add]
          map_smul' := fun a ω ↦ by rw [RingHom.id_apply, f₀.map_smul, smul_comm] }
      map_add' := fun b₁ b₂ ↦ LinearMap.ext fun ω ↦ add_smul b₁ b₂ (f₀ ω)
      map_smul' := fun b₁ b₂ ↦ LinearMap.ext fun ω ↦ mul_smul b₁ b₂ (f₀ ω) }

private theorem omegaSubdomainBaseChangeMap_tmul_d (hB : TauCeti.IsAffinoidAlgebra K B)
    (b : B) (a : A) :
    omegaSubdomainBaseChangeMap hB (b ⊗ₜ[A] TauCeti.Dagger.Omega.d K A a) =
      b • TauCeti.Dagger.Omega.d K B (algebraMap A B a) := by
  change b • IsAffinoidAlgebra.mapOmega hB (IsScalarTower.toAlgHom K A B)
    (TauCeti.Dagger.Omega.d K A a) = _
  rw [IsAffinoidAlgebra.mapOmega_d, IsScalarTower.coe_toAlgHom']

/-- **Subdomain localization of universally finite differentials**: for an affinoid `K`-algebra `A`
and an affinoid subdomain `A → B` (given as a scalar tower `K → A → B`), base change induces a
canonical `B`-linear isomorphism `B ⊗[A] Omega K A ≃ₗ[B] Omega K B` sending `b ⊗ₜ d K A a` to
`b • d K B (algebraMap A B a)`. -/
noncomputable def omegaBaseChangeLinearEquiv (hA : TauCeti.IsAffinoidAlgebra K A)
    (hφ : TauCeti.IsAffinoidSubdomainMap (IsScalarTower.toAlgHom K A B) U) :
    B ⊗[A] TauCeti.Dagger.Omega K A ≃ₗ[B] TauCeti.Dagger.Omega K B := by
  have hB : TauCeti.IsAffinoidAlgebra K B := hφ.isAffinoidAlgebra
  have _ : IsNoetherianRing B := hB.isNoetherianRing
  have _ : Module.Finite A (TauCeti.Dagger.Omega K A) := IsAffinoidAlgebra.finite_omega hA
  have _ : Module.Finite B (B ⊗[A] TauCeti.Dagger.Omega K A) := inferInstance
  have _ : Module.Finite B (TauCeti.Dagger.Omega K B) := IsAffinoidAlgebra.finite_omega hB
  let _ : Module A (TauCeti.Dagger.Omega K B) :=
    Module.compHom (TauCeti.Dagger.Omega K B) (algebraMap A B)
  have _ : IsScalarTower A B (TauCeti.Dagger.Omega K B) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let P := B ⊗[A] TauCeti.Dagger.Omega K A
  let Q := TauCeti.Dagger.Omega K B
  let Φ : P →ₗ[B] Q := omegaSubdomainBaseChangeMap hB
  let δP : Derivation K A P :=
    (TensorProduct.mk A B (TauCeti.Dagger.Omega K A) 1).compDer (TauCeti.Dagger.Omega.d K A)
  let D₀ : Derivation K B P := (derivationLinearEquiv hφ P).symm δP
  let Ψ : Q →ₗ[B] P := TauCeti.Dagger.Omega.lift D₀
  have hΨ_d_alg (a : A) : Ψ (TauCeti.Dagger.Omega.d K B (algebraMap A B a)) =
      (1 : B) ⊗ₜ[A] TauCeti.Dagger.Omega.d K A a := by
    change TauCeti.Dagger.Omega.lift D₀ (TauCeti.Dagger.Omega.d K B (algebraMap A B a)) = _
    rw [TauCeti.Dagger.Omega.lift_d]
    exact derivationLinearEquiv_symm_compAlgebraMap hφ δP a
  exact LinearEquiv.ofLinearMap Φ Ψ
    (TauCeti.Dagger.Omega.hom_ext fun b ↦ by
      have hΦD₀ : Φ.compDer D₀ = TauCeti.Dagger.Omega.d K B := by
        apply (derivationLinearEquiv hφ Q).injective; ext a
        rw [derivationLinearEquiv_apply, derivationLinearEquiv_apply,
          Derivation.compAlgebraMap_apply, Derivation.compAlgebraMap_apply]
        change Φ (D₀ (algebraMap A B a)) = TauCeti.Dagger.Omega.d K B (algebraMap A B a)
        rw [derivationLinearEquiv_symm_compAlgebraMap hφ δP a]
        change omegaSubdomainBaseChangeMap hB (1 ⊗ₜ[A] TauCeti.Dagger.Omega.d K A a) =
          TauCeti.Dagger.Omega.d K B (algebraMap A B a)
        rw [omegaSubdomainBaseChangeMap_tmul_d, one_smul]
      change Φ (TauCeti.Dagger.Omega.lift D₀ (TauCeti.Dagger.Omega.d K B b)) =
        TauCeti.Dagger.Omega.d K B b
      rw [TauCeti.Dagger.Omega.lift_d]
      exact DFunLike.congr_fun hΦD₀ b)
    (LinearMap.ext fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul b ω =>
        obtain ⟨x, rfl⟩ := TauCeti.Dagger.Omega.ofKaehler_surjective K A ω
        have h1 (y : Ω[A⁄K]) : Ψ (Φ (1 ⊗ₜ[A] TauCeti.Dagger.Omega.ofKaehler K A y)) =
            1 ⊗ₜ[A] TauCeti.Dagger.Omega.ofKaehler K A y := by
          let lhs : Ω[A⁄K] →ₗ[A] P :=
            (Ψ.restrictScalars A).comp
              ((Φ.restrictScalars A).comp
                ((TensorProduct.mk A B (TauCeti.Dagger.Omega K A) 1).comp
                  (TauCeti.Dagger.Omega.ofKaehler K A)))
          let rhs : Ω[A⁄K] →ₗ[A] P :=
            (TensorProduct.mk A B (TauCeti.Dagger.Omega K A) 1).comp
              (TauCeti.Dagger.Omega.ofKaehler K A)
          have hlhs_rhs : lhs = rhs :=
            LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation K A) fun a ↦ by
              change Ψ (Φ (1 ⊗ₜ[A] TauCeti.Dagger.Omega.ofKaehler K A
                (KaehlerDifferential.D K A a))) =
                1 ⊗ₜ[A] TauCeti.Dagger.Omega.ofKaehler K A (KaehlerDifferential.D K A a)
              rw [TauCeti.Dagger.Omega.ofKaehler_D, omegaSubdomainBaseChangeMap_tmul_d hB 1 a,
                one_smul, hΨ_d_alg]
          exact LinearMap.congr_fun hlhs_rhs y
        have hb : b ⊗ₜ[A] TauCeti.Dagger.Omega.ofKaehler K A x =
            b • ((1 : B) ⊗ₜ[A] TauCeti.Dagger.Omega.ofKaehler K A x) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [LinearMap.comp_apply, LinearMap.id_apply, hb, map_smul, map_smul, h1]
      | add x y hx hy => simp [map_add, hx, hy])

/-- `omegaBaseChangeLinearEquiv` maps `b ⊗ₜ[A] d K A a` to `b • d K B (algebraMap A B a)`. -/
@[simp, grind =]
theorem omegaBaseChangeLinearEquiv_tmul_d (hA : TauCeti.IsAffinoidAlgebra K A)
    (hφ : TauCeti.IsAffinoidSubdomainMap (IsScalarTower.toAlgHom K A B) U) (b : B) (a : A) :
    omegaBaseChangeLinearEquiv hA hφ (b ⊗ₜ[A] TauCeti.Dagger.Omega.d K A a) =
      b • TauCeti.Dagger.Omega.d K B (algebraMap A B a) :=
  omegaSubdomainBaseChangeMap_tmul_d hφ.isAffinoidAlgebra b a

/-- The inverse of `omegaBaseChangeLinearEquiv` sends `d K B (algebraMap A B a)` to
`1 ⊗ₜ[A] d K A a`. -/
@[simp, grind =]
theorem omegaBaseChangeLinearEquiv_symm_d_algebraMap (hA : TauCeti.IsAffinoidAlgebra K A)
    (hφ : TauCeti.IsAffinoidSubdomainMap (IsScalarTower.toAlgHom K A B) U) (a : A) :
    (omegaBaseChangeLinearEquiv hA hφ).symm
        (TauCeti.Dagger.Omega.d K B (algebraMap A B a)) =
      1 ⊗ₜ[A] TauCeti.Dagger.Omega.d K A a := by
  apply (omegaBaseChangeLinearEquiv hA hφ).injective
  simp

end SubdomainOmega

section SubdomainOmegaAlgHom

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {φ : A →ₐ[K] B} {U : Set (MaximalSpectrum A)} [Algebra A B]

/-- Map-explicit form of `omegaBaseChangeLinearEquiv` for an affinoid `K`-algebra `A` and an
arbitrary `K`-algebra homomorphism `φ : A →ₐ[K] B` representing an affinoid subdomain `U ⊆ Sp(A)`
compatible with `[Algebra A B]` (`algebraMap A B = φ.toRingHom`). -/
noncomputable def omegaBaseChangeAlgHomLinearEquiv (hA : TauCeti.IsAffinoidAlgebra K A)
    (hφ : TauCeti.IsAffinoidSubdomainMap φ U) (halg : algebraMap A B = φ.toRingHom) :
    B ⊗[A] TauCeti.Dagger.Omega K A ≃ₗ[B] TauCeti.Dagger.Omega K B :=
  have _ : IsScalarTower K A B :=
    IsScalarTower.of_algebraMap_eq fun r ↦
      (congrArg (· (algebraMap K A r)) halg).trans (φ.commutes r) |>.symm
  have hφ' : TauCeti.IsAffinoidSubdomainMap (IsScalarTower.toAlgHom K A B) U :=
    (AlgHom.ext fun a ↦ congrArg (· a) halg : IsScalarTower.toAlgHom K A B = φ) ▸ hφ
  omegaBaseChangeLinearEquiv hA hφ'

/-- `omegaBaseChangeAlgHomLinearEquiv` maps `b ⊗ₜ[A] d K A a` to `b • d K B (φ a)`. -/
@[simp, grind =]
theorem omegaBaseChangeAlgHomLinearEquiv_tmul_d (hA : TauCeti.IsAffinoidAlgebra K A)
    (hφ : TauCeti.IsAffinoidSubdomainMap φ U) (halg : algebraMap A B = φ.toRingHom)
    (b : B) (a : A) :
    omegaBaseChangeAlgHomLinearEquiv hA hφ halg (b ⊗ₜ[A] TauCeti.Dagger.Omega.d K A a) =
      b • TauCeti.Dagger.Omega.d K B (φ a) := by
  have _ : IsScalarTower K A B :=
    IsScalarTower.of_algebraMap_eq fun r ↦
      (congrArg (· (algebraMap K A r)) halg).trans (φ.commutes r) |>.symm
  have hφ' : TauCeti.IsAffinoidSubdomainMap (IsScalarTower.toAlgHom K A B) U :=
    (AlgHom.ext fun x ↦ congrArg (· x) halg : IsScalarTower.toAlgHom K A B = φ) ▸ hφ
  have ha : algebraMap A B a = φ a := congrArg (· a) halg
  exact (omegaBaseChangeLinearEquiv_tmul_d hA hφ' b a).trans
    (congrArg (b • TauCeti.Dagger.Omega.d K B ·) ha)

/-- The inverse of `omegaBaseChangeAlgHomLinearEquiv` sends `d K B (φ a)` to `1 ⊗ₜ[A] d K A a`. -/
@[simp, grind =]
theorem omegaBaseChangeAlgHomLinearEquiv_symm_d_apply (hA : TauCeti.IsAffinoidAlgebra K A)
    (hφ : TauCeti.IsAffinoidSubdomainMap φ U) (halg : algebraMap A B = φ.toRingHom) (a : A) :
    (omegaBaseChangeAlgHomLinearEquiv hA hφ halg).symm (TauCeti.Dagger.Omega.d K B (φ a)) =
      1 ⊗ₜ[A] TauCeti.Dagger.Omega.d K A a := by
  apply (omegaBaseChangeAlgHomLinearEquiv hA hφ halg).injective
  simp

end SubdomainOmegaAlgHom

end IsAffinoidSubdomainMap
