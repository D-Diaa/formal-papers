module

public import PaperLib.AlgebraicGeometry.Cohomology.Acyclicity
public import PaperLib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Basic
public import Mathlib.Algebra.DualNumber
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine

import PaperLib.AlgebraicGeometry.Modules.Coherent.Oka
import PaperLib.Topology.Sets.SpecializationClosure.Noetherian
import Mathlib.RingTheory.MvPolynomial.Ideal
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport

/-!
# Serre's Noetherian Affineness Criterion and Cohomological Reductions

This module establishes the full Noetherian Serre affineness criterion (Hartshorne Theorem III.3.7;
EGA II, Thm. 5.2.1) together with the annihilator-pushforward acyclicity lemma, the nilpotent-
thickening affineness criterion (Hartshorne Exercise III.3.1), the reduced and general
irreducible-component affineness criteria (Hartshorne Exercise III.3.2), and concrete
`[Nontrivial]` separation witnesses:

1. **Annihilator-pushforward acyclicity** (`isIso_unit_app_of_annihilates`,
   `isCohomologicallyAcyclic_of_annihilates`): if an ideal sheaf `J : X.IdealSheafData` annihilates
   a quasi-coherent module `Q` on affine opens, then the pullback–pushforward adjunction unit
   `Q ⟶ J.subschemeι_* (J.subschemeι^* Q)` is an isomorphism; when `J.subscheme` is affine, `Q`
   is cohomologically acyclic.
2. **Noetherian Serre affineness criterion** (`isAffine_tfae_of_isNoetherian` and direct `iff`
   equivalences): on a Noetherian scheme `X`, affineness, `HasQuasicoherentCohomologicalDim 0`,
   higher cohomology vanishing for all quasi-coherent modules, higher cohomology vanishing for all
   coherent modules, higher cohomology vanishing for all coherent ideal sheaves, and vanishing of
   `H¹(X, I.sheaf)` for every `I : X.IdealSheafData` are all equivalent.
3. **Nilpotent-thickening affineness criterion** (`isAffine_of_pow_eq_bot_of_isAffine_subscheme`,
   `isAffine_iff_isAffine_reduction`): a Noetherian scheme `X` is affine if `J ^ k = ⊥` and
   `IsAffine J.subscheme` for some `J : X.IdealSheafData` and `k : ℕ`; in particular, `X` is affine
   if and only if its canonical reduction `((⊥ : X.IdealSheafData).radical).subscheme` is affine.
4. **Irreducible-component affineness criteria**
   (`isAffine_iff_forall_isAffine_irreducibleComponent_of_isNoetherian_of_isReduced`,
   `isAffine_iff_forall_isAffine_subscheme_vanishingIdeal_of_isNoetherian`): a reduced Noetherian
   scheme is affine if and only if each `X.irreducibleComponent Z hZ` is affine, and an arbitrary
   Noetherian scheme is affine if and only if each reduced irreducible component
   `(IdealSheafData.vanishingIdeal ⟨Z, _⟩).subscheme` is affine.
5. **Concrete `[Nontrivial]` witnesses**: `Spec (.of (DualNumber ℚ))` and
   `Spec (.of (DualNumber ℚ[X]))` (non-reduced thickenings), `Spec (.of (ℚ[X, Y] / (X * Y)))` and
   `Spec (.of CrossRing)` (reducible reduced/non-reduced affine curves), and `ℙ¹_ℚ` (with
   `H¹(𝒪) = 0` yet `H¹(I.sheaf) ≠ 0` for a two-point ideal sheaf `I`).

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.isIso_unit_app_of_annihilates`,
  `AlgebraicGeometry.Scheme.Modules.isCohomologicallyAcyclic_of_annihilates`.
* `AlgebraicGeometry.Scheme.isAffine_tfae_of_isNoetherian`,
  `AlgebraicGeometry.Scheme.isAffine_iff_hasQuasicoherentCohomologicalDim_zero_of_isNoetherian`,
  `AlgebraicGeometry.Scheme.isAffine_iff_forall_isQuasicoherent_cohomology_of_isNoetherian`,
  `AlgebraicGeometry.Scheme.isAffine_iff_forall_isCoherent_cohomology_of_isNoetherian`,
  `AlgebraicGeometry.Scheme.isAffine_iff_forall_idealSheaf_isCoherent_cohomology_of_isNoetherian`,
  `AlgebraicGeometry.Scheme.isAffine_iff_forall_idealSheaf_cohomology_one_of_isNoetherian`.
* `AlgebraicGeometry.Scheme.isAffine_of_pow_eq_bot_of_isAffine_subscheme`,
  `AlgebraicGeometry.Scheme.isAffine_iff_isAffine_reduction`.
* Affine irreducible-component criteria (`AlgebraicGeometry.Scheme`):
  `isAffine_iff_forall_isAffine_irreducibleComponent_of_isNoetherian_of_isReduced`,
  `isAffine_iff_forall_isAffine_subscheme_vanishingIdeal_of_isNoetherian`.
* `AlgebraicGeometry.Scheme.dualNumber_rat_witness`,
  `AlgebraicGeometry.Scheme.dualNumber_polynomial_rat_witness`,
  `AlgebraicGeometry.Scheme.nodalPlaneCross_rat_witness`,
  `AlgebraicGeometry.Scheme.crossRing_rat_witness`,
  `AlgebraicGeometry.Scheme.projectiveLine_rat_idealSheaf_witness`.
-/

@[expose] public section

open CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyFunctor)

universe u

/-! ### 1. Annihilator-Pushforward Isomorphism, Acyclicity, and Filtration Helpers -/

namespace AlgebraicGeometry.Scheme.Modules

section AnnihilatorAcyclicity

private noncomputable abbrev unitModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

private noncomputable abbrev idealSheafι {X : Scheme.{u}} (I : X.IdealSheafData) :
    I.sheaf ⟶ unitModule X := I.sheafι

private noncomputable def unitToRing {X : Scheme.{u}} (U : X.Opens) :
    Γ(unitModule X, U) →+ Γ(X, U) := AddMonoidHom.id _

private noncomputable def ringToUnit {X : Scheme.{u}} (U : X.Opens) :
    Γ(X, U) →+ Γ(unitModule X, U) := AddMonoidHom.id _

/-- If an ideal sheaf `J : X.IdealSheafData` annihilates a quasi-coherent `𝒪_X`-module `Q` on
every affine open `U` (`a • s = 0` for `a ∈ J.ideal U`, `s : Γ(Q, U)`), then the adjunction unit
`Q ⟶ (pushforward J.subschemeι).obj ((pullback J.subschemeι).obj Q)` is an isomorphism. -/
theorem isIso_unit_app_of_annihilates {X : Scheme.{u}} (J : X.IdealSheafData)
    (Q : X.Modules) [Q.IsQuasicoherent]
    (hQ : ∀ (U : X.affineOpens), ∀ a ∈ J.ideal U, ∀ (s : Γ(Q, U)), a • s = 0) :
    IsIso ((pullbackPushforwardAdjunction J.subschemeι).unit.app Q) := by
  refine isIso_unit_app_of_ker_ideal_le_annihilator J.subschemeι Q fun U ↦ ?_
  rw [J.ker_subschemeι]; exact fun a ha ↦ Module.mem_annihilator.mpr fun s ↦ hQ U a ha s

/-- If an ideal sheaf `J : X.IdealSheafData` with affine closed subscheme `J.subscheme` annihilates
a quasi-coherent `𝒪_X`-module `Q` on affine opens, then `Q` is cohomologically acyclic. -/
theorem isCohomologicallyAcyclic_of_annihilates {X : Scheme.{u}} (J : X.IdealSheafData)
    [IsAffine J.subscheme] (Q : X.Modules) [Q.IsQuasicoherent]
    (hQ : ∀ (U : X.affineOpens), ∀ a ∈ J.ideal U, ∀ (s : Γ(Q, U)), a • s = 0) :
    Q.IsCohomologicallyAcyclic := by
  have : IsIso ((pullbackPushforwardAdjunction J.subschemeι).unit.app Q) :=
    isIso_unit_app_of_annihilates J Q hQ
  have : ((pullback J.subschemeι).obj Q).IsQuasicoherent := isQuasicoherent_pullback J.subschemeι Q
  have hacyc : ((pushforward J.subschemeι).obj
      ((pullback J.subschemeι).obj Q)).IsCohomologicallyAcyclic :=
    (isCohomologicallyAcyclic_pushforward_iff_of_isClosedImmersion J.subschemeι _).mpr
      (isCohomologicallyAcyclic_of_isAffine _)
  exact (isCohomologicallyAcyclic_congr
    (asIso ((pullbackPushforwardAdjunction J.subschemeι).unit.app Q))).mpr hacyc

private lemma mono_app_injective_aux {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N) [Mono f]
    (U : X.Opens) : Function.Injective (f.app U) := by
  have : Mono (C := _root_.SheafOfModules X.ringCatSheaf) f :=
    inferInstanceAs (Mono (C := X.Modules) f)
  exact (ModuleCat.mono_iff_injective _).mp
    ((_root_.SheafOfModules.evaluation X.ringCatSheaf (.op U)).map_mono f)

private lemma epi_unit_of_isClosedImmersion_aux {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (M : X.Modules) [M.IsQuasicoherent] :
    Epi ((pullbackPushforwardAdjunction i).unit.app M) := by
  refine Hom.epi_of_surjective_on_affineOpens _ fun U hU ↦ ?_
  have hV : IsAffineOpen (i ⁻¹ᵁ U) := hU.preimage i
  let _ := (i.app U).hom.toAlgebra
  have hsurj := TensorProduct.mk_surjective Γ(X, U) Γ(M, U) Γ(Z, i ⁻¹ᵁ U) (i.app_surjective U hU)
  let e := i.pullbackSectionsEquiv M hU hV
  have hp : Function.Surjective (i.pullbackSections M U) := fun y ↦ by
    obtain ⟨x, hx⟩ := hsurj (e.symm y)
    refine ⟨x, e.symm.injective ?_⟩
    rw [i.pullbackSectionsEquiv_symm_pullbackSections M hU hV x]; exact hx
  rwa [show ⇑(i.pullbackSections M U) = _ from funext (i.pullbackSections_apply M U)] at hp

private lemma annihilator_kernel_unit_of_mul_ker_le_aux {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (M : X.Modules) [M.IsQuasicoherent] (K : X.IdealSheafData)
    (hK : ∀ U : X.affineOpens, K.ideal U * i.ker.ideal U ≤ Module.annihilator Γ(X, U) Γ(M, U)) :
    ∀ (U : X.affineOpens), ∀ a ∈ K.ideal U,
      ∀ (s : Γ(kernel ((pullbackPushforwardAdjunction i).unit.app M), U)), a • s = 0 := by
  let η := (pullbackPushforwardAdjunction i).unit.app M
  intro U r hr s
  apply mono_app_injective_aux (kernel.ι η) U.1
  rw [map_zero, Hom.app_smul]
  set x : Γ(M, U) := (kernel.ι η).app U.1 s
  have hηx : η.app U.1 x = 0 := congrArg (fun φ : kernel η ⟶ _ ↦ φ.app U.1 s) (kernel.condition η)
  have hV : IsAffineOpen (i ⁻¹ᵁ U.1) := U.2.preimage i
  let _ := (i.app U.1).hom.toAlgebra
  have hpb0 : i.pullbackSections M U.1 x = 0 := by rw [i.pullbackSections_apply M U.1]; exact hηx
  have htmul0 : (1 : Γ(Z, i ⁻¹ᵁ U.1)) ⊗ₜ[Γ(X, U)] x = 0 := by
    have h1 := i.pullbackSectionsEquiv_symm_pullbackSections M U.2 hV x
    rw [hpb0, map_zero] at h1; exact h1.symm
  let J : Ideal Γ(X, U) := RingHom.ker (Algebra.ofId Γ(X, U) Γ(Z, i ⁻¹ᵁ U.1))
  let e₀ := (Ideal.quotientKerAlgEquivOfSurjective
    (f := Algebra.ofId Γ(X, U) Γ(Z, i ⁻¹ᵁ U.1)) (i.app_surjective U.1 U.2)).symm
  let ψ : TensorProduct Γ(X, U) Γ(Z, i ⁻¹ᵁ U.1) Γ(M, U) →ₗ[Γ(X, U)]
      Γ(M, U) ⧸ (J • (⊤ : Submodule Γ(X, U) Γ(M, U))) :=
    (TensorProduct.quotTensorEquivQuotSMul Γ(M, U) J).toLinearMap ∘ₗ
      e₀.toLinearEquiv.toLinearMap.rTensor Γ(M, U)
  have hψx : Submodule.Quotient.mk (p := J • (⊤ : Submodule Γ(X, U) Γ(M, U))) x = 0 := by
    have h0 := congrArg ψ htmul0; rw [map_zero] at h0
    have h1 : ψ (1 ⊗ₜ[Γ(X, U)] x) = Submodule.Quotient.mk x := by
      change TensorProduct.quotTensorEquivQuotSMul Γ(M, U) J
        ((e₀ (1 : Γ(Z, i ⁻¹ᵁ U.1))) ⊗ₜ[Γ(X, U)] x) = Submodule.Quotient.mk x
      rw [map_one, TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]
    exact h1.symm.trans h0
  have hxJ : x ∈ J • (⊤ : Submodule Γ(X, U) Γ(M, U)) := (Submodule.Quotient.mk_eq_zero _).mp hψx
  have hrx : r • x ∈ (K.ideal U * i.ker.ideal U) • (⊤ : Submodule Γ(X, U) Γ(M, U)) := by
    rw [← (i.ker_apply U).symm, mul_smul]; exact Submodule.smul_mem_smul hr hxJ
  have hann_bot : (K.ideal U * i.ker.ideal U) • (⊤ : Submodule Γ(X, U) Γ(M, U)) = ⊥ :=
    eq_bot_iff.mpr <| (Submodule.smul_mono_left (hK U)).trans_eq <| by
      rw [← Submodule.annihilator_top, Submodule.annihilator_smul]
  rw [hann_bot] at hrx; exact (Submodule.mem_bot Γ(X, U)).mp hrx

private def optionLtEquiv {r k : ℕ} (hk : k < r) :
    Option {j : Fin r // j.1 < k} ≃ {j : Fin r // j.1 < k + 1} where
  toFun
    | none => ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩
    | some j => ⟨j.1, Nat.lt_succ_of_lt j.2⟩
  invFun j := if hj : j.1 < k then some ⟨j.1, hj⟩ else none
  left_inv
    | none => by simp
    | some j => by simp [j.2]
  right_inv j := by
    rcases j with ⟨⟨j, hjr⟩, hjk⟩
    by_cases h : j < k
    · simp [h]
    · have hjk' : j < k + 1 := hjk
      have hj_eq : j = k := by omega
      subst hj_eq
      simp

private lemma isCohomologicallyAcyclic_of_partialProd_annihilates {X : Scheme.{u}} {r : ℕ}
    (P : Fin r → X.IdealSheafData) (haff : ∀ j, IsAffine (P j).subscheme) :
    ∀ k ≤ r, ∀ (M : X.Modules) [M.IsQuasicoherent],
      (∀ (U : X.affineOpens), ∀ a ∈ (∏ j : {j : Fin r // j.1 < k}, P j.1).ideal U,
        ∀ (s : Γ(M, U)), a • s = 0) →
      M.IsCohomologicallyAcyclic
  | 0, _, M, _, hM => by
    have hzero : IsZero M := by
      rw [IsZero.iff_id_eq_zero]
      refine hom_ext _ _ fun V ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
      refine TopCat.Presheaf.IsSheaf.section_ext M.isSheaf fun x hxV ↦ ?_
      obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open hxV V.isOpen
      refine ⟨U, hUV, hxU, ?_⟩
      have htop : (∏ j : {j : Fin r // j.1 < 0}, P j.1) = ⊤ := by
        have : IsEmpty {j : Fin r // j.1 < 0} := ⟨fun j ↦ Nat.not_lt_zero _ j.2⟩
        rw [Finset.univ_eq_empty, Finset.prod_empty]; rfl
      have h1 : (1 : Γ(X, U)) ∈ (∏ j : {j : Fin r // j.1 < 0}, P j.1).ideal ⟨U, hU⟩ := by
        rw [htop, Scheme.IdealSheafData.ideal_top]
        exact Submodule.mem_top
      have hs0 := hM ⟨U, hU⟩ 1 h1 (M.presheaf.map (homOfLE hUV).op s)
      rw [one_smul] at hs0
      rw [Modules.Hom.id_app, ConcreteCategory.id_apply, Modules.Hom.zero_app,
        AddCommGrpCat.zero_apply, map_zero]
      exact hs0
    exact isCohomologicallyAcyclic_iff.mpr fun i ↦
      AddCommGrpCat.subsingleton_of_isZero ((cohomologyFunctor X (i + 1)).map_isZero hzero)
  | k + 1, hkr, M, _, hM => by
    let Pm := P ⟨k, hkr⟩
    have : IsAffine Pm.subscheme := haff ⟨k, hkr⟩
    let Q : X.Modules := (pushforward Pm.subschemeι).obj ((pullback Pm.subschemeι).obj M)
    let η : M ⟶ Q := (pullbackPushforwardAdjunction Pm.subschemeι).unit.app M
    have : Epi η := epi_unit_of_isClosedImmersion_aux Pm.subschemeι M
    have : ((pullback Pm.subschemeι).obj M).IsQuasicoherent :=
      isQuasicoherent_pullback Pm.subschemeι M
    have : Q.IsQuasicoherent := isQuasicoherent_pushforward _ Pm.subschemeι
    have : (kernel η).IsQuasicoherent := isQuasicoherent_kernel η
    let S : ShortComplex X.Modules := ShortComplex.mk (kernel.ι η) η (kernel.condition η)
    have hS : S.ShortExact := ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_f_is_kernel S (kernelIsKernel η)) inferInstance inferInstance
    have hQ : Q.IsCohomologicallyAcyclic := by
      refine isCohomologicallyAcyclic_of_annihilates Pm Q fun U a ha s ↦ ?_
      exact Module.mem_annihilator.mp
        (Pm.subschemeι.ker_ideal_le_annihilator_pushforward _ U (Pm.ker_subschemeι.symm ▸ ha)) s
    let Qk := ∏ j : {j : Fin r // j.1 < k}, P j.1
    have hprod : (∏ j : {j : Fin r // j.1 < k + 1}, P j.1) = Qk * Pm := by
      rw [← Fintype.prod_equiv (optionLtEquiv hkr) (fun x ↦ match x with
          | none => Pm | some j => P j.1) (fun j ↦ P j.1) (by
        rintro (j | _) <;> rfl), Fintype.prod_option, mul_comm]
    have hK_ann : ∀ (U : X.affineOpens), ∀ a ∈ Qk.ideal U,
        ∀ (s : Γ(kernel η, U)), a • s = 0 := by
      refine annihilator_kernel_unit_of_mul_ker_le_aux Pm.subschemeι M Qk fun U ↦ ?_
      rw [Pm.ker_subschemeι, ← Pi.mul_apply, ← Scheme.IdealSheafData.ideal_mul, ← hprod]
      exact fun a ha ↦ Module.mem_annihilator.mpr fun s ↦ hM U a ha s
    exact IsCohomologicallyAcyclic.X₂ hS
      (isCohomologicallyAcyclic_of_partialProd_annihilates P haff k (Nat.le_of_succ_le hkr)
        (kernel η) hK_ann) hQ

/-- If a finite product `∏ j : Fin r, P j` of ideal sheaves equals `⊥` on `X` and each
`(P j).subscheme` is affine, then every quasi-coherent `𝒪_X`-module `M` is cohomologically
acyclic. -/
theorem isCohomologicallyAcyclic_of_prod_eq_bot_of_isAffine_subscheme {X : Scheme.{u}} {r : ℕ}
    (P : Fin r → X.IdealSheafData) (haff : ∀ j, IsAffine (P j).subscheme)
    (hprod : ∏ j, P j = ⊥) (M : X.Modules) [M.IsQuasicoherent] :
    M.IsCohomologicallyAcyclic := by
  refine isCohomologicallyAcyclic_of_partialProd_annihilates P haff r le_rfl M fun U a ha s ↦ ?_
  let e : {j : Fin r // j.1 < r} ≃ Fin r :=
    ⟨Subtype.val, fun j ↦ ⟨j, j.2⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  have htop : (∏ j : {j : Fin r // j.1 < r}, P j.1) = ⊥ := by
    rw [Fintype.prod_equiv e (fun j ↦ P j.1) P (fun _ ↦ rfl), hprod]
  rw [htop, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply, Ideal.mem_bot] at ha
  rw [ha, zero_smul]

end AnnihilatorAcyclicity

end AlgebraicGeometry.Scheme.Modules

/-! ### 2. Full Noetherian Serre Affineness Criterion -/

namespace AlgebraicGeometry.Scheme

section NoetherianSerreProof

private lemma idealSheaf_inclusion_sheaf {X : Scheme.{u}} {I' I : X.IdealSheafData} (h : I' ≤ I)
    {W : X.Opens} {t : Γ(I'.sheaf, W)} :
    (Modules.idealSheafι I').app W t ∈ I.sections W := by
  refine I.mem_sections_of_forall_exists fun x hxW ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUW⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxW W.isOpen
  refine ⟨U, homOfLE hUW, hxU, ?_⟩
  rw [I.sections_eq_ideal ⟨U, hU⟩]
  have hmem := I'.map_mem_sections (homOfLE hUW) (I'.sheafι_app_mem W t)
  rw [I'.sections_eq_ideal ⟨U, hU⟩] at hmem
  exact IdealSheafData.le_def.mp h ⟨U, hU⟩ hmem

private lemma shortExact_of_affineOpens {X : Scheme.{u}} (S : ShortComplex X.Modules)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent]
    (hinj : ∀ U : X.affineOpens, Function.Injective (S.f.app U.1))
    (hsurj : ∀ U : X.affineOpens, Function.Surjective (S.g.app U.1))
    (hex : ∀ U : X.affineOpens, Function.Exact (S.f.app U.1) (S.g.app U.1)) :
    S.ShortExact := by
  have hEpi : Epi S.g := Modules.Hom.epi_of_surjective_on_affineOpens S.g fun U hU ↦ hsurj ⟨U, hU⟩
  have : (kernel S.g).IsQuasicoherent := Modules.isQuasicoherent_kernel S.g
  let k : S.X₁ ⟶ kernel S.g := kernel.lift S.g S.f S.zero
  have hk_iso : IsIso k := by
    refine Modules.Hom.isIso_of_bijective_app k (U := fun U : X.affineOpens ↦ U.1)
      (fun U ↦ U.2) (iSup_affineOpens_eq_top X) fun U ↦ ⟨fun x₁ x₂ hx ↦ hinj U ?_, fun z ↦ ?_⟩
    · have h1 : (kernel.ι S.g).app U.1 (k.app U.1 x₁) = S.f.app U.1 x₁ := by
        rw [← ConcreteCategory.comp_apply, ← Modules.Hom.comp_app, kernel.lift_ι]
      have h2 : (kernel.ι S.g).app U.1 (k.app U.1 x₂) = S.f.app U.1 x₂ := by
        rw [← ConcreteCategory.comp_apply, ← Modules.Hom.comp_app, kernel.lift_ι]
      rw [← h1, ← h2, hx]
    · have hy0 : S.g.app U.1 ((kernel.ι S.g).app U.1 z) = 0 := by
        change (kernel.ι S.g ≫ S.g).app U.1 z = 0; rw [kernel.condition, Modules.Hom.zero_app]; rfl
      obtain ⟨x, hx⟩ := (hex U _).mp hy0
      refine ⟨x, Modules.mono_app_injective_aux (kernel.ι S.g) U.1 ?_⟩
      rw [← ConcreteCategory.comp_apply, ← Modules.Hom.comp_app, kernel.lift_ι]; exact hx
  have hMono : Mono S.f := by rw [← kernel.lift_ι S.g S.f S.zero]; exact mono_comp k (kernel.ι S.g)
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel S (IsLimit.ofIsoLimit
    (kernelIsKernel S.g) (Fork.ext (asIso k) (kernel.lift_ι S.g S.f S.zero)).symm)) hMono hEpi

private lemma isClosed_singleton_of_nonempty_closed {X : Scheme.{u}} [NoetherianSpace X]
    {Z : Set X} (hZc : IsClosed Z) (hZne : Z.Nonempty) :
    ∃ x ∈ Z, IsClosed ({x} : Set X) := by
  obtain ⟨x, hxZ, hmax⟩ :=
    PaperLib.TopologicalSpace.exists_specializationMaximal_of_nonempty hZne
  refine ⟨x, hxZ, ?_⟩
  rw [← closure_eq_iff_isClosed]
  refine subset_antisymm (fun y hy ↦ ?_) subset_closure
  exact hmax y ((hZc.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hxZ)) hy) hy

private lemma exists_basicOpen_mem_isAffineOpen_of_isClosed_singleton {X : Scheme.{u}}
    (h6 : ∀ I : X.IdealSheafData, Subsingleton (Cohomology I.sheaf 1))
    {x : X} (hx : IsClosed ({x} : Set X)) (U : X.affineOpens) (hxU : x ∈ U.1) :
    ∃ f : Γ(X, ⊤), x ∈ X.basicOpen f ∧ IsAffineOpen (X.basicOpen f) := by
  let Z₀ : Closeds X := ⟨(U.1 : Set X)ᶜ, U.1.isOpen.isClosed_compl⟩
  let Zₓ : Closeds X := ⟨{x}, hx⟩
  let Z₁ : Closeds X := Z₀ ⊔ Zₓ
  let I : X.IdealSheafData := IdealSheafData.vanishingIdeal Z₀
  let I' : X.IdealSheafData := IdealSheafData.vanishingIdeal Z₁
  have hI'I : I' ≤ I := IdealSheafData.vanishingIdeal_antimono le_sup_left
  let ι : I'.sheaf ⟶ I.sheaf := I.sheafLift I'.sheafι fun _ _ ↦ idealSheaf_inclusion_sheaf hI'I
  have hι_fac : ι ≫ Modules.idealSheafι I = Modules.idealSheafι I' := I.sheafLift_ι _ _
  have : Mono ι := mono_of_mono_fac (I.sheafLift_ι _ _)
  let Q := cokernel ι
  let π : I.sheaf ⟶ Q := cokernel.π ι
  have hS : (ShortComplex.mk ι π (cokernel.condition ι)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel ι))
      inferInstance inferInstance
  have : Q.IsQuasicoherent := Modules.isQuasicoherent_cokernel ι
  have h1U : (1 : Γ(X, U.1)) ∈ I.sections U.1 := by
    rw [I.sections_eq_ideal U, IdealSheafData.vanishingIdeal_ideal]
    rw [PrimeSpectrum.mem_vanishingIdeal]
    exact fun p hp ↦ (hp (U.2.range_fromSpec.subset ⟨p, rfl⟩)).elim
  let sU : Γ(I.sheaf, U.1) := I.sectionMk 1 h1U
  let V : X.Opens := Zₓ.compl
  have hUV_top : U.1 ⊔ V = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    by_cases hyU : y ∈ U.1
    · exact Opens.mem_sup.mpr (Or.inl hyU)
    · exact Opens.mem_sup.mpr (Or.inr fun (hyx : y ∈ ({x} : Set X)) ↦ hyU (hyx ▸ hxU))
  have hQ_sub : ∀ B : X.affineOpens, B.1 ≤ V → Subsingleton Γ(Q, B.1) := fun B hBV ↦
    subsingleton_of_forall_eq 0 fun q ↦ by
      obtain ⟨y, rfl⟩ := Modules.Hom.app_surjective_of_epi_of_isAffineOpen π B.1 B.2 q
      have hBI : I.ideal B = I'.ideal B := by
        rw [IdealSheafData.vanishingIdeal_ideal, IdealSheafData.vanishingIdeal_ideal]
        congr 1; ext p
        simp only [Closeds.coe_sup, Z₁, Zₓ]
        exact ⟨fun h ↦ Or.inl h, fun h ↦ h.resolve_right fun hpx ↦
          (hBV ((hpx : B.2.fromSpec p ∈ ({x} : Set X)) ▸
            B.2.range_fromSpec.subset ⟨p, rfl⟩)) rfl⟩
      have hy' : ((Modules.idealSheafι I).app B.1 y : Γ(X, B.1)) ∈ I'.sections B.1 := by
        rw [I'.sections_eq_ideal B, ← hBI, ← I.sections_eq_ideal B]
        exact I.sheafι_app_mem B.1 y
      let t : Γ(I'.sheaf, B.1) := I'.sectionMk _ hy'
      have hyt : ι.app B.1 t = y := I.sheafι_app_injective B.1 <| by
        have happ := congrArg (fun φ : I'.sheaf ⟶ Modules.unitModule X ↦ φ.app B.1 t) hι_fac
        rw [Modules.Hom.comp_app, ConcreteCategory.comp_apply] at happ
        exact happ.trans (I'.sheafι_app_sectionMk _ hy')
      rw [← hyt, ← ConcreteCategory.comp_apply, ← Modules.Hom.comp_app, cokernel.condition]; rfl
  let cov : Fin 2 → X.Opens := ![U.1, V]
  let sec : ∀ i : Fin 2, Γ(Q, cov i) := Fin.cases (π.app U.1 sU) (fun _ ↦ 0)
  have hcomp_cov : TopCat.Presheaf.IsCompatible Q.presheaf cov sec := fun i j ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · refine Modules.sections_ext_of_isAffineOpen fun B hB hB' ↦
        @Subsingleton.elim _ (hQ_sub ⟨B, hB⟩ (hB'.trans inf_le_right)) _ _
    · refine Modules.sections_ext_of_isAffineOpen fun B hB hB' ↦
        @Subsingleton.elim _ (hQ_sub ⟨B, hB⟩ (hB'.trans inf_le_left)) _ _
    · rfl
  let Qsh : TopCat.Sheaf AddCommGrpCat X := ⟨Q.presheaf, Q.isSheaf⟩
  obtain ⟨q, hq_eq, -⟩ := Qsh.existsUnique_gluing' cov ⊤ (fun i ↦ homOfLE le_top)
    (hUV_top ▸ sup_le (le_iSup cov 0) (le_iSup cov 1)) sec hcomp_cov
  obtain ⟨s, hs⟩ := TauCeti.AlgebraicGeometry.Scheme.Modules.sections_surjective hS (h6 I') q
  let f : Γ(X, ⊤) := (Modules.idealSheafι I).app ⊤ s
  have hle : X.basicOpen f ≤ U.1 := fun y hy ↦ by
    by_contra hyU
    have hyI : y ∈ (I.support : Set X) := by
      rw [IdealSheafData.coe_support_vanishingIdeal]; exact hyU
    obtain ⟨_, ⟨W, hW, rfl⟩, hyW, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
    have hfW : X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op f ∈ I.ideal ⟨W, hW⟩ := by
      rw [← I.sections_eq_ideal ⟨W, hW⟩]
      exact I.map_mem_sections (homOfLE le_top) (I.sheafι_app_mem ⊤ s)
    exact (X.mem_zeroLocus_iff _ _).mp ((I.mem_support_iff_of_mem (U := ⟨W, hW⟩) hyW).mp hyI)
      _ hfW (by rw [Scheme.basicOpen_res]; exact ⟨hyW, hy⟩)
  have hxf : x ∈ X.basicOpen f := by
    by_contra hxf_not
    have hs_eq : π.app U.1 (I.sheaf.presheaf.map U.1.leTop.op s - sU) = 0 := by
      rw [map_sub, sub_eq_zero]
      have hnat := ConcreteCategory.congr_hom (π.mapPresheaf.naturality U.1.leTop.op) s
      change π.app U.1 (I.sheaf.presheaf.map U.1.leTop.op s) =
        Q.presheaf.map U.1.leTop.op (π.app ⊤ s) at hnat
      rw [hnat, hs]; exact hq_eq 0
    have hex_U : Function.Exact (ι.app U.1) (π.app U.1) := by
      let E := Modules.sectionsFunctor U.1
      have : PreservesFiniteLimits E := inferInstanceAs (PreservesFiniteLimits
        (SheafOfModules.forget X.ringCatSheaf ⋙ PresheafOfModules.evaluation _ (op U.1)))
      have : E.Additive := E.additive_of_preserves_binary_products
      have hleft := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono E).mp
        inferInstance (ShortComplex.mk ι π (cokernel.condition ι)) hS
      exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
        ((ShortComplex.mk ι π (cokernel.condition ι)).map E)).mp hleft.1
    obtain ⟨t, ht⟩ := (hex_U _).mp hs_eq
    have hmem : X.presheaf.map U.1.leTop.op f - 1 ∈ I'.ideal U := by
      rw [← I'.sections_eq_ideal U]
      have h1 : ((Modules.idealSheafι I').app U.1 t : Γ(X, U.1)) =
          ((Modules.idealSheafι I).app U.1 (I.sheaf.presheaf.map U.1.leTop.op s - sU) :
            Γ(X, U.1)) := by
        have happ := congrArg (fun φ : I'.sheaf ⟶ Modules.unitModule X ↦ φ.app U.1 t) hι_fac
        rw [Modules.Hom.comp_app, ConcreteCategory.comp_apply, ht] at happ
        exact happ.symm
      have h2 : ((Modules.idealSheafι I).app U.1 (I.sheaf.presheaf.map U.1.leTop.op s - sU) :
            Γ(X, U.1)) =
          X.presheaf.map U.1.leTop.op f - (1 : Γ(X, U.1)) := by
        rw [map_sub, IdealSheafData.sheafι_app_map, IdealSheafData.sheafι_app_sectionMk]; rfl
      rw [← h2, ← h1]; exact I'.sheafι_app_mem U.1 t
    obtain ⟨p, hp⟩ : x ∈ Set.range U.2.fromSpec := U.2.range_fromSpec.symm ▸ hxU
    have hpZ₁ : p ∈ U.2.fromSpec ⁻¹' (Z₁ : Set X) := by
      change U.2.fromSpec p ∈ (Z₀ ⊔ Zₓ : Closeds X); rw [hp]; exact Or.inr rfl
    have hsub_p : X.presheaf.map U.1.leTop.op f - 1 ∈ p.asIdeal := by
      rw [IdealSheafData.vanishingIdeal_ideal] at hmem
      exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp hmem p hpZ₁
    have hf_p : X.presheaf.map U.1.leTop.op f ∈ p.asIdeal := by
      by_contra hf_not
      have hp_basic : p ∈ PrimeSpectrum.basicOpen (X.presheaf.map U.1.leTop.op f) := hf_not
      rw [← U.2.fromSpec_preimage_basicOpen] at hp_basic
      change U.2.fromSpec p ∈ X.basicOpen (X.presheaf.map U.1.leTop.op f) at hp_basic
      rw [hp, Scheme.basicOpen_res] at hp_basic
      exact hxf_not hp_basic.2
    exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
      (by simpa using p.asIdeal.sub_mem hf_p hsub_p) isUnit_one)
  refine ⟨f, hxf, ?_⟩
  rw [show X.basicOpen f = X.basicOpen (X.presheaf.map U.1.leTop.op f) from by
    rw [Scheme.basicOpen_res, inf_eq_right.mpr hle]]
  exact U.2.basicOpen _

private lemma exists_fin_basicOpen_cover_isAffineOpen {X : Scheme.{u}} [IsNoetherian X]
    (h6 : ∀ I : X.IdealSheafData, Subsingleton (Cohomology I.sheaf 1)) :
    ∃ (r : ℕ) (f : Fin r → Γ(X, ⊤)),
      (∀ j, IsAffineOpen (X.basicOpen (f j))) ∧ ⨆ j, X.basicOpen (f j) = ⊤ := by
  let S := {f : Γ(X, ⊤) // IsAffineOpen (X.basicOpen f)}
  have hsup : ⨆ p : S, X.basicOpen p.1 = ⊤ := by
    by_contra hne
    have hZne : ((⨆ p : S, X.basicOpen p.1 : X.Opens) : Set X)ᶜ.Nonempty := by
      rw [Set.nonempty_compl]; exact fun huniv ↦ hne (Opens.ext huniv)
    obtain ⟨x, hxZ, hxcl⟩ := isClosed_singleton_of_nonempty_closed
      (⨆ p : S, X.basicOpen p.1).isOpen.isClosed_compl hZne
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
    obtain ⟨f, hxf, hfaff⟩ := exists_basicOpen_mem_isAffineOpen_of_isClosed_singleton h6 hxcl
      ⟨U, hU⟩ hxU
    exact hxZ (Opens.mem_iSup.mpr ⟨⟨f, hfaff⟩, hxf⟩)
  have hcov : (Set.univ : Set X) ⊆ ⋃ p : S, (X.basicOpen p.1 : Set X) := fun x _ ↦
    Set.mem_iUnion.mpr (Opens.mem_iSup.mp (hsup.symm ▸ trivial))
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun p : S ↦ (X.basicOpen p.1 : Set X)) (fun p ↦ (X.basicOpen p.1).isOpen) hcov
  let e := t.equivFin
  refine ⟨t.card, fun j ↦ (e.symm j).1.1, fun j ↦ (e.symm j).1.2, eq_top_iff.mpr fun x _ ↦ ?_⟩
  obtain ⟨p, hpt, hxp⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact Opens.mem_iSup.mpr ⟨e ⟨p, hpt⟩, by simpa using hxp⟩

private lemma biproduct_π_app_sum_ι {X : Scheme.{u}} [HasFiniteBiproducts X.Modules]
    {ι : Type*} [Fintype ι] (F : ι → X.Modules) (U : X.Opens) (c : ∀ i, Γ(F i, U)) (j : ι) :
    (biproduct.π F j).app U (∑ i : ι, (biproduct.ι F i).app U (c i)) = c j := by
  classical
  rw [map_sum, Finset.sum_eq_single j]
  · rw [← ConcreteCategory.comp_apply, ← Modules.Hom.comp_app, biproduct.ι_π]
    split_ifs
    · rw [eqToHom_refl, Modules.Hom.id_app, ConcreteCategory.id_apply]
    · contradiction
  · intro i _ hij
    rw [← ConcreteCategory.comp_apply, ← Modules.Hom.comp_app, biproduct.ι_π]
    split_ifs with h
    · exact False.elim (hij h)
    · rw [Modules.Hom.zero_app, AddCommGrpCat.zero_apply]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma biproduct_sum_comp_app {X : Scheme.{u}} {M N : X.Modules} {ι : Type*}
    (s : Finset ι) (g : ι → (M ⟶ N)) (U : X.Opens) (x : Γ(M, U)) :
    (∑ j ∈ s, g j).app U x = ∑ j ∈ s, (g j).app U x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Modules.Hom.zero_app]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (g a).app U x + (∑ j ∈ s, g j).app U x = _
    rw [ih]

private lemma biproduct_app_eq_sum_ι_π {X : Scheme.{u}} [HasFiniteBiproducts X.Modules]
    {ι : Type*} [Fintype ι] (F : ι → X.Modules) (U : X.Opens) (x : Γ(⨁ F, U)) :
    x = ∑ j : ι, (biproduct.ι F j).app U ((biproduct.π F j).app U x) := by
  have htot := congrArg (fun φ : (⨁ F) ⟶ (⨁ F) ↦ φ.app U x) (biproduct.total (f := F)).symm
  change x = (∑ j : ι, biproduct.π F j ≫ biproduct.ι F j).app U x at htot
  conv_lhs => rw [htot, biproduct_sum_comp_app]
  rfl

private lemma biproduct_section_sum_eq {X : Scheme.{u}} [HasFiniteBiproducts X.Modules]
    {ι : Type*} [Fintype ι] (I : X.IdealSheafData) (f : ι → Γ(X, ⊤))
    (ψ : ι → (Modules.unitModule X ⟶ I.sheaf))
    (hψ : ∀ j, ψ j ≫ Modules.idealSheafι I =
      Modules.globalSectionsSmul (Modules.unitModule X) (f j))
    (Φ : (⨁ fun _ : ι ↦ Modules.unitModule X) ⟶ I.sheaf) (hΦ : Φ = biproduct.desc ψ)
    (U : X.Opens) (x : Γ(⨁ fun _ : ι ↦ Modules.unitModule X, U)) :
    Modules.unitToRing U ((Modules.idealSheafι I).app U (Φ.app U x)) =
      ∑ j : ι, X.presheaf.map U.leTop.op (f j) *
        Modules.unitToRing U ((biproduct.π (fun _ : ι ↦ Modules.unitModule X) j).app U x) := by
  let O := Modules.unitModule X
  conv_lhs => rw [biproduct_app_eq_sum_ι_π (fun _ : ι ↦ O) U x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcomp : biproduct.ι (fun _ : ι ↦ O) j ≫ Φ ≫ Modules.idealSheafι I =
      Modules.globalSectionsSmul O (f j) := by rw [hΦ, biproduct.ι_desc_assoc, hψ j]
  have hev := congrArg
    (fun φ : O ⟶ O ↦ Modules.unitToRing U (φ.app U ((biproduct.π (fun _ : ι ↦ O) j).app U x)))
    hcomp
  rw [Modules.Hom.comp_app, Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, Modules.globalSectionsSmul_app] at hev
  exact hev

private lemma exists_kernel_section_of_app_eq_zero {X : Scheme.{u}} {M N : X.Modules}
    (Φ : M ⟶ N) (U : X.Opens) (z : Γ(M, U)) (hz : Φ.app U z = 0) :
    ∃ x : Γ(kernel Φ, U), (kernel.ι Φ).app U x = z := by
  let E := Modules.sectionsFunctor U
  have : PreservesFiniteLimits E := inferInstanceAs (PreservesFiniteLimits
    (SheafOfModules.forget X.ringCatSheaf ⋙ PresheafOfModules.evaluation _ (op U)))
  let kIso := PreservesKernel.iso E Φ ≪≫ ModuleCat.kernelIsoKer (E.map Φ)
  refine ⟨kIso.inv ⟨z, hz⟩, ?_⟩
  have hcomp : kIso.hom ≫ ModuleCat.ofHom (E.map Φ).hom.ker.subtype = E.map (kernel.ι Φ) := by
    simp only [kIso, Iso.trans_hom, Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype,
      PreservesKernel.iso_hom, kernelComparison_comp_ι]
  have hki : kIso.hom (kIso.inv ⟨z, hz⟩) = ⟨z, hz⟩ := by
    simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using
      ConcreteCategory.congr_hom kIso.inv_hom_id ⟨z, hz⟩
  have h1 : (kIso.hom ≫ ModuleCat.ofHom (E.map Φ).hom.ker.subtype) (kIso.inv ⟨z, hz⟩) = z := by
    rw [ConcreteCategory.comp_apply, hki]; rfl
  exact (hcomp ▸ h1 : E.map (kernel.ι Φ) (kIso.inv ⟨z, hz⟩) = z)

private lemma isAffine_of_forall_idealSheaf_cohomology_one {X : Scheme.{u}} [IsNoetherian X]
    (h6 : ∀ I : X.IdealSheafData, Subsingleton (Cohomology I.sheaf 1)) :
    IsAffine X := by
  classical
  have : HasFiniteBiproducts X.Modules := .of_hasFiniteProducts
  obtain ⟨r, f, haff, hcover⟩ := exists_fin_basicOpen_cover_isAffineOpen h6
  let J : ℕ → Ideal Γ(X, ⊤) := fun k ↦ Ideal.span (f '' {j : Fin r | j.1 < k})
  let I : ℕ → X.IdealSheafData := fun k ↦ IdealSheafData.ofIdealTop (J k)
  let F (k : ℕ) : {j : Fin r // j.1 < k} → X.Modules := fun _ ↦ Modules.unitModule X
  have hqc_F : ∀ k : ℕ, (⨁ F k).IsQuasicoherent := fun k ↦
    TauCeti.AlgebraicGeometry.isQuasicoherent_of_isColimit (K := Discrete.functor (F k))
      (fun _ ↦ inferInstanceAs (Modules.unitModule X).IsQuasicoherent) (biproduct.isColimit (F k))
  have hmem_I : ∀ (k : ℕ) (j : Fin r) (_ : j.1 < k) (V : X.Opens) (s : Γ(Modules.unitModule X, V)),
      Modules.unitToRing V ((Modules.globalSectionsSmul (Modules.unitModule X) (f j)).app V s) ∈
        (I k).sections V := fun k j hjk V s ↦
    (I k).mem_sections_of_forall_exists fun y hy ↦ by
      obtain ⟨_, ⟨W, hW, rfl⟩, hyW, hWV⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open hy V.isOpen
      refine ⟨W, homOfLE hWV, hyW, ?_⟩
      rw [(I k).sections_eq_ideal ⟨W, hW⟩, IdealSheafData.ofIdealTop_ideal]
      have hnat := ConcreteCategory.congr_hom
        ((Modules.globalSectionsSmul (Modules.unitModule X) (f j)).mapPresheaf.naturality
          (homOfLE hWV).op) s
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
      have hnat' : X.presheaf.map (homOfLE hWV).op
          (Modules.unitToRing V
            ((Modules.globalSectionsSmul (Modules.unitModule X) (f j)).app V s)) =
          X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (f j) *
            X.presheaf.map (homOfLE hWV).op (Modules.unitToRing V s) := by
        refine hnat.symm.trans ?_
        change Modules.unitToRing W ((Modules.globalSectionsSmul (Modules.unitModule X) (f j)).app W
          (X.presheaf.map (homOfLE hWV).op (Modules.unitToRing V s))) = _
        rw [Modules.globalSectionsSmul_app]; rfl
      change X.presheaf.map (homOfLE hWV).op _ ∈
        (J k).map (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom
      rw [hnat']
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, hjk, rfl⟩))
  let ψ : ∀ (k : ℕ) (j : {j : Fin r // j.1 < k}), Modules.unitModule X ⟶ (I k).sheaf :=
    fun k j ↦ (I k).sheafLift (Modules.globalSectionsSmul _ (f j.1)) (hmem_I k j.1 j.2)
  have hψ : ∀ (k : ℕ) (j : {j : Fin r // j.1 < k}),
      ψ k j ≫ Modules.idealSheafι (I k) = Modules.globalSectionsSmul _ (f j.1) :=
    fun k j ↦ (I k).sheafLift_ι _ _
  let Φ : ∀ k : ℕ, (⨁ F k) ⟶ (I k).sheaf := fun k ↦ biproduct.desc (ψ k)
  have hEpiΦ : ∀ k : ℕ, Epi (Φ k) := fun k ↦
    Modules.Hom.epi_of_surjective_on_affineOpens (Φ k) fun U hU y ↦ by
      have hy : Modules.unitToRing U ((Modules.idealSheafι (I k)).app U y) ∈ (I k).sections U :=
        (I k).sheafι_app_mem U y
      rw [(I k).sections_eq_ideal ⟨U, hU⟩, IdealSheafData.ofIdealTop_ideal, Ideal.map_span] at hy
      let res := (X.presheaf.map U.leTop.op).hom
      have hspan : Modules.unitToRing U ((Modules.idealSheafι (I k)).app U y) ∈
          Submodule.span Γ(X, U) (Set.range fun j : {j : Fin r // j.1 < k} ↦ res (f j.1)) := by
        convert hy using 2; ext a; simp only [Set.mem_range, Set.mem_image, Subtype.exists]
        exact ⟨fun ⟨j, hj, hja⟩ ↦ ⟨f j, ⟨j, hj, rfl⟩, hja⟩,
          fun ⟨_, ⟨j, hj, rjb⟩, hba⟩ ↦ ⟨j, hj, rjb ▸ hba⟩⟩
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Γ(X, U)).mp hspan
      let c' : ∀ j : {j : Fin r // j.1 < k}, Γ(F k j, U) := fun j ↦ Modules.ringToUnit U (c j)
      let x : Γ(⨁ F k, U) := ∑ j : {j : Fin r // j.1 < k}, (biproduct.ι (F k) j).app U (c' j)
      refine ⟨x, (I k).sheafι_app_injective U ?_⟩
      change Modules.unitToRing U ((Modules.idealSheafι (I k)).app U ((Φ k).app U x)) =
        Modules.unitToRing U ((Modules.idealSheafι (I k)).app U y)
      rw [biproduct_section_sum_eq (I k) _ (ψ k) (hψ k) (Φ k) rfl U x]
      have hπ : ∀ j : {j : Fin r // j.1 < k},
          (biproduct.π (fun _ ↦ Modules.unitModule X) j).app U x = c' j :=
        fun j ↦ biproduct_π_app_sum_ι (F k) U c' j
      simp_rw [hπ]; rw [← hc]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul, mul_comm]; rfl
  have hK_van : ∀ k ≤ r, Subsingleton (Cohomology (kernel (Φ k)) 1) := by
    intro k; induction k with
    | zero =>
      intro _
      have h0 : IsZero (⨁ F 0) := by
        rw [IsZero.iff_id_eq_zero]; apply biproduct.hom_ext'; intro j
        exact (Nat.not_lt_zero _ j.2).elim
      have hK0 : IsZero (kernel (Φ 0)) := by
        rw [IsZero.iff_id_eq_zero, ← cancel_mono (kernel.ι (Φ 0))]; exact h0.eq_of_tgt _ _
      exact AddCommGrpCat.subsingleton_of_isZero ((cohomologyFunctor X 1).map_isZero hK0)
    | succ k ih =>
      intro hkr
      have hk_lt : k < r := hkr
      let fk := f ⟨k, hk_lt⟩
      let Lk := IdealSheafData.ofIdealTop (Ideal.span {fk})
      let Ck := (I k).colon Lk
      have : (I k).sheaf.IsQuasicoherent := IdealSheafData.isQuasicoherent_sheaf (I k)
      have : (I (k + 1)).sheaf.IsQuasicoherent := IdealSheafData.isQuasicoherent_sheaf (I (k + 1))
      have : Ck.sheaf.IsQuasicoherent := IdealSheafData.isQuasicoherent_sheaf Ck
      have : (⨁ F k).IsQuasicoherent := hqc_F k
      have : (⨁ F (k + 1)).IsQuasicoherent := hqc_F (k + 1)
      have : (kernel (Φ k)).IsQuasicoherent := Modules.isQuasicoherent_kernel (Φ k)
      have : (kernel (Φ (k + 1))).IsQuasicoherent := Modules.isQuasicoherent_kernel (Φ (k + 1))
      have hIk_le : I k ≤ I (k + 1) := IdealSheafData.le_def.mpr fun U ↦ by
        rw [IdealSheafData.ofIdealTop_ideal, IdealSheafData.ofIdealTop_ideal]
        exact Ideal.map_mono (Ideal.span_mono (Set.image_mono fun _ hj ↦ Nat.lt_succ_of_lt hj))
      let incI : (I k).sheaf ⟶ (I (k + 1)).sheaf :=
        (I (k + 1)).sheafLift (I k).sheafι fun _ _ ↦ idealSheaf_inclusion_sheaf hIk_le
      have hincI_fac : incI ≫ Modules.idealSheafι (I (k + 1)) = Modules.idealSheafι (I k) :=
        (I (k + 1)).sheafLift_ι _ _
      let incB : (⨁ F k) ⟶ (⨁ F (k + 1)) :=
        biproduct.desc fun j ↦ biproduct.ι (F (k + 1)) ⟨j.1, Nat.lt_succ_of_lt j.2⟩
      have hincB_Φ : incB ≫ Φ (k + 1) = Φ k ≫ incI := by
        apply biproduct.hom_ext'; intro j
        rw [← cancel_mono (Modules.idealSheafι (I (k + 1))), Category.assoc, Category.assoc,
          Category.assoc, biproduct.ι_desc_assoc, biproduct.ι_desc_assoc, hψ (k + 1),
          Category.assoc, hincI_fac, biproduct.ι_desc_assoc, hψ k]
      let α : kernel (Φ k) ⟶ kernel (Φ (k + 1)) := kernel.lift (Φ (k + 1)) (kernel.ι (Φ k) ≫ incB)
        (by rw [Category.assoc, hincB_Φ, kernel.condition_assoc, zero_comp])
      have hα_fac : α ≫ kernel.ι (Φ (k + 1)) = kernel.ι (Φ k) ≫ incB := kernel.lift_ι _ _ _
      have : Lk.sheaf.IsFiniteType := IdealSheafData.isFiniteType_sheaf_ofIdealTop_of_fg
        (Submodule.fg_span (Set.finite_singleton _))
      have hCk_ideal (U : X.affineOpens) :
          Ck.ideal U = ((I k).ideal U).colon (Ideal.span {X.presheaf.map U.1.leTop.op fk}) := by
        have hLk : Lk.ideal U = Ideal.span {X.presheaf.map U.1.leTop.op fk} := by
          rw [IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton]; rfl
        rw [IdealSheafData.ideal_colon_of_isFiniteType_sheaf (I k) Lk U, hLk]
      let kIdx : {j : Fin r // j.1 < k + 1} := ⟨⟨k, hk_lt⟩, Nat.lt_succ_self k⟩
      let eOpt := Modules.optionLtEquiv hk_lt
      have hβ_mem : ∀ (V : X.Opens) (x : Γ(kernel (Φ (k + 1)), V)),
          Modules.unitToRing V ((kernel.ι (Φ (k + 1)) ≫ biproduct.π (F (k + 1)) kIdx).app V x) ∈
            Ck.sections V := fun V x ↦
        Ck.mem_sections_of_forall_exists fun y hy ↦ by
          obtain ⟨_, ⟨U, hU, rfl⟩, hyU, hUV⟩ :=
            X.isBasis_affineOpens.exists_subset_of_mem_open hy V.isOpen
          have hUV' : U ≤ V := hUV
          refine ⟨U, homOfLE hUV', hyU, ?_⟩
          rw [Ck.sections_eq_ideal ⟨U, hU⟩, hCk_ideal ⟨U, hU⟩, Submodule.mem_colon]
          rintro p hp; obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
          let xU := (kernel (Φ (k + 1))).presheaf.map (homOfLE hUV').op x
          let zU := (kernel.ι (Φ (k + 1))).app U xU
          have hz0 : Modules.unitToRing U ((Modules.idealSheafι (I (k + 1))).app U
              ((Φ (k + 1)).app U zU)) = 0 := by
            have hc := congrArg (fun φ : kernel (Φ (k + 1)) ⟶ (I (k + 1)).sheaf ↦ φ.app U xU)
              (kernel.condition (Φ (k + 1)))
            change (Φ (k + 1)).app U zU = 0 at hc; rw [hc, map_zero, map_zero]
          rw [biproduct_section_sum_eq (I (k + 1)) _ (ψ (k + 1)) (hψ (k + 1)) (Φ (k + 1)) rfl U zU,
            ← Fintype.sum_equiv eOpt (fun a ↦ X.presheaf.map U.leTop.op (f (eOpt a).1) *
              Modules.unitToRing U ((biproduct.π (F (k + 1)) (eOpt a)).app U zU))
              (fun j ↦ X.presheaf.map U.leTop.op (f j.1) *
                Modules.unitToRing U ((biproduct.π (F (k + 1)) j).app U zU)) (fun _ ↦ rfl),
            Fintype.sum_option] at hz0
          have hnat : X.presheaf.map (homOfLE hUV').op (Modules.unitToRing V
              ((kernel.ι (Φ (k + 1)) ≫ biproduct.π (F (k + 1)) kIdx).app V x)) =
              Modules.unitToRing U ((biproduct.π (F (k + 1)) kIdx).app U zU) :=
            (ConcreteCategory.congr_hom
              ((kernel.ι (Φ (k + 1)) ≫ biproduct.π (F (k + 1)) kIdx).mapPresheaf.naturality
                (homOfLE hUV').op) x).symm
          change X.presheaf.map (homOfLE hUV').op _ • (X.presheaf.map U.leTop.op fk * q) ∈
            (I k).ideal ⟨U, hU⟩
          have hz0' : X.presheaf.map U.leTop.op fk *
              Modules.unitToRing U ((biproduct.π (F (k + 1)) kIdx).app U zU) +
              ∑ j : {j : Fin r // j.1 < k}, X.presheaf.map U.leTop.op (f j.1) *
                Modules.unitToRing U ((biproduct.π (F (k + 1))
                  ⟨j.1, Nat.lt_succ_of_lt j.2⟩).app U zU) = 0 := hz0
          rw [hnat, smul_eq_mul, ← mul_assoc, mul_comm _ (X.presheaf.map U.leTop.op fk),
            eq_neg_of_add_eq_zero_left hz0', neg_mul]
          refine neg_mem (Ideal.mul_mem_right q ((I k).ideal ⟨U, hU⟩)
            (Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_right _ ((I k).ideal ⟨U, hU⟩) ?_))
          rw [IdealSheafData.ofIdealTop_ideal]
          exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j.1, j.2, rfl⟩)
      let β : kernel (Φ (k + 1)) ⟶ Ck.sheaf :=
        Ck.sheafLift (kernel.ι (Φ (k + 1)) ≫ biproduct.π (F (k + 1)) kIdx) hβ_mem
      have hβ_fac : β ≫ Modules.idealSheafι Ck =
          kernel.ι (Φ (k + 1)) ≫ biproduct.π (F (k + 1)) kIdx := Ck.sheafLift_ι _ _
      have hαβ : α ≫ β = 0 := by
        rw [← cancel_mono (Modules.idealSheafι Ck), zero_comp, Category.assoc, hβ_fac,
          reassoc_of% hα_fac]
        have hcomp0 : incB ≫ biproduct.π (F (k + 1)) kIdx = 0 := by
          apply biproduct.hom_ext'; intro j
          rw [biproduct.ι_desc_assoc, biproduct.ι_π]
          split_ifs with heq
          · exact False.elim (Nat.ne_of_lt j.2
              (congrArg (fun t : {j : Fin r // j.1 < k + 1} ↦ t.1.1) heq))
          · exact comp_zero.symm
        rw [hcomp0, comp_zero]
      have hShort : (ShortComplex.mk α β hαβ).ShortExact := by
        refine shortExact_of_affineOpens (ShortComplex.mk α β hαβ) ?_ ?_ ?_
        · intro U
          have hsp : SplitMono incB := ⟨biproduct.lift fun j ↦
            biproduct.π (F (k + 1)) ⟨j.1, Nat.lt_succ_of_lt j.2⟩, by
            apply biproduct.hom_ext'; intro j; apply biproduct.hom_ext; intro j'
            dsimp only [incB]
            rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, biproduct.ι_π,
              Category.comp_id, biproduct.ι_π]
            by_cases hjj' : j = j'
            · subst hjj'; simp [F]
            · have hne : (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : {j : Fin r // j.1 < k + 1}) ≠
                  ⟨j'.1, Nat.lt_succ_of_lt j'.2⟩ :=
                fun h ↦ hjj' (Subtype.ext (congrArg (fun t : {j : Fin r // j.1 < k + 1} ↦ t.1) h))
              simp [hjj', hne]⟩
          have : IsSplitMono incB := ⟨⟨hsp⟩⟩
          have : Mono incB := IsSplitMono.mono incB
          have : Mono (kernel.ι (Φ k) ≫ incB) := mono_comp _ _
          have : Mono α := mono_of_mono_fac hα_fac
          exact Modules.mono_app_injective_aux α U.1
        · intro U y
          let gk : Γ(X, U.1) := Modules.unitToRing U.1 ((Modules.idealSheafι Ck).app U.1 y)
          have hy : gk ∈ Ck.sections U.1 := Ck.sheafι_app_mem U.1 y
          rw [Ck.sections_eq_ideal U, hCk_ideal U] at hy
          have hy_mul : X.presheaf.map U.1.leTop.op fk * gk ∈ (I k).ideal U := by
            rw [mul_comm, ← smul_eq_mul]; exact Submodule.mem_colon.mp hy _ (Ideal.subset_span rfl)
          let res := (X.presheaf.map U.1.leTop.op).hom
          have hmem_Ik : -(res fk * gk) ∈ Submodule.span Γ(X, U.1)
              (Set.range fun j : {j : Fin r // j.1 < k} ↦ res (f j.1)) := by
            have hneg : -(res fk * gk) ∈ (I k).ideal U := neg_mem hy_mul
            rw [IdealSheafData.ofIdealTop_ideal, Ideal.map_span] at hneg
            change -(res fk * gk) ∈ Ideal.span (res '' (f '' {j : Fin r | j.1 < k})) at hneg
            convert hneg using 2; ext a; simp only [Set.mem_range, Set.mem_image, Subtype.exists]
            exact ⟨fun ⟨j, hj, hja⟩ ↦ ⟨f j, ⟨j, hj, rfl⟩, hja⟩,
              fun ⟨_, ⟨j, hj, rjb⟩, hba⟩ ↦ ⟨j, hj, rjb ▸ hba⟩⟩
          obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Γ(X, U.1)).mp hmem_Ik
          let c' : ∀ j : {j : Fin r // j.1 < k + 1}, Γ(F (k + 1) j, U.1) := fun j ↦
            if hj : j.1 < k then Modules.ringToUnit U.1 (c ⟨j.1, hj⟩) else Modules.ringToUnit U.1 gk
          let z : Γ(⨁ F (k + 1), U.1) :=
            ∑ j : {j : Fin r // j.1 < k + 1}, (biproduct.ι (F (k + 1)) j).app U.1 (c' j)
          have hz_ker : (Φ (k + 1)).app U.1 z = 0 := by
            apply (I (k + 1)).sheafι_app_injective U.1
            change Modules.unitToRing U.1 ((Modules.idealSheafι (I (k + 1))).app U.1
                ((Φ (k + 1)).app U.1 z)) =
              Modules.unitToRing U.1 ((Modules.idealSheafι (I (k + 1))).app U.1 0)
            rw [map_zero, map_zero, biproduct_section_sum_eq (I (k + 1)) _ (ψ (k + 1))
              (hψ (k + 1)) (Φ (k + 1)) rfl U.1 z]
            have hπ : ∀ j : {j : Fin r // j.1 < k + 1},
                (biproduct.π (fun _ ↦ Modules.unitModule X) j).app U.1 z = c' j :=
              fun j ↦ biproduct_π_app_sum_ι (F (k + 1)) U.1 c' j
            simp_rw [hπ]
            rw [← Fintype.sum_equiv eOpt
              (fun a ↦ res (f (eOpt a).1) * Modules.unitToRing U.1 (c' (eOpt a)))
              (fun j ↦ res (f j.1) * Modules.unitToRing U.1 (c' j)) (fun _ ↦ rfl),
              Fintype.sum_option]
            have hsum_k : (∑ j : {j : Fin r // j.1 < k}, res (f j.1) * c j) = -(res fk * gk) := by
              rw [← hc]; exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul, mul_comm]
            have hc'_none : Modules.unitToRing U.1 (c' (eOpt none)) = gk := by
              dsimp only [c', eOpt, Modules.optionLtEquiv]
              split_ifs with h
              · exact absurd h (Nat.lt_irrefl k)
              · rfl
            have hc'_some : ∀ j : {j : Fin r // j.1 < k},
                Modules.unitToRing U.1 (c' (eOpt (some j))) = c j := fun j ↦ by
              dsimp only [c', eOpt, Modules.optionLtEquiv]
              split_ifs with h
              · rfl
              · exact absurd j.2 h
            rw [hc'_none]; simp_rw [hc'_some]
            change res fk * gk + ∑ j : {j : Fin r // j.1 < k}, res (f j.1) * c j = 0
            rw [hsum_k]; ring
          obtain ⟨x, hx⟩ := exists_kernel_section_of_app_eq_zero (Φ (k + 1)) U.1 z hz_ker
          refine ⟨x, Ck.sheafι_app_injective U.1 ?_⟩
          have happ := congrArg (fun φ : kernel (Φ (k + 1)) ⟶ Modules.unitModule X ↦ φ.app U.1 x)
            hβ_fac
          rw [Modules.Hom.comp_app, Modules.Hom.comp_app, ConcreteCategory.comp_apply,
            ConcreteCategory.comp_apply, hx] at happ
          change (Modules.idealSheafι Ck).app U.1 (β.app U.1 x) =
            (biproduct.π (F (k + 1)) kIdx).app U.1 z at happ
          rw [happ, biproduct_π_app_sum_ι (F (k + 1)) U.1 c' kIdx]
          change (if h : k < k then Modules.ringToUnit U.1 (c ⟨⟨k, hk_lt⟩, h⟩) else
            Modules.ringToUnit U.1 gk) = (Modules.idealSheafι Ck).app U.1 y
          split_ifs with h
          · exact False.elim (Nat.lt_irrefl k h)
          · rfl
        · intro U x
          refine ⟨fun hx ↦ ?_, fun ⟨w, hw⟩ ↦ by
            rw [← hw, ← ConcreteCategory.comp_apply, ← Modules.Hom.comp_app, hαβ,
              Modules.Hom.zero_app, AddCommGrpCat.zero_apply]⟩
          let z := (kernel.ι (Φ (k + 1))).app U.1 x
          have hzk : (biproduct.π (F (k + 1)) kIdx).app U.1 z = 0 := by
            have happ := congrArg
              (fun φ : kernel (Φ (k + 1)) ⟶ Modules.unitModule X ↦ φ.app U.1 x) hβ_fac
            rw [Modules.Hom.comp_app, Modules.Hom.comp_app, ConcreteCategory.comp_apply,
              ConcreteCategory.comp_apply, hx, map_zero] at happ
            exact happ.symm
          let z₀ : Γ(⨁ F k, U.1) := ∑ j : {j : Fin r // j.1 < k},
            (biproduct.ι (F k) j).app U.1
              ((biproduct.π (F (k + 1)) ⟨j.1, Nat.lt_succ_of_lt j.2⟩).app U.1 z)
          have hincB_z₀ : incB.app U.1 z₀ = z := by
            have hincB_z₀_sum : incB.app U.1 z₀ = ∑ j : {j : Fin r // j.1 < k},
                (biproduct.ι (F (k + 1)) ⟨j.1, Nat.lt_succ_of_lt j.2⟩).app U.1
                  ((biproduct.π (F (k + 1)) ⟨j.1, Nat.lt_succ_of_lt j.2⟩).app U.1 z) := by
              rw [map_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by
                rw [← ConcreteCategory.comp_apply, ← Modules.Hom.comp_app, biproduct.ι_desc]
            rw [biproduct_app_eq_sum_ι_π (F (k + 1)) U.1 (incB.app U.1 z₀)]
            conv_rhs => rw [biproduct_app_eq_sum_ι_π (F (k + 1)) U.1 z]
            refine Finset.sum_congr rfl fun j' _ ↦ congrArg _ ?_
            rw [hincB_z₀_sum, map_sum]
            have hπ_zero (j'' : {j : Fin r // j.1 < k}) (j₀ : {j : Fin r // j.1 < k + 1})
                (hne : (⟨j''.1, Nat.lt_succ_of_lt j''.2⟩ : {j : Fin r // j.1 < k + 1}) ≠ j₀)
                (u : Γ(F (k + 1) ⟨j''.1, Nat.lt_succ_of_lt j''.2⟩, U.1)) :
                (biproduct.π (F (k + 1)) j₀).app U.1
                  ((biproduct.ι (F (k + 1)) ⟨j''.1, Nat.lt_succ_of_lt j''.2⟩).app U.1 u) = 0 := by
              rw [← ConcreteCategory.comp_apply, ← Modules.Hom.comp_app, biproduct.ι_π]
              split_ifs with h
              · exact absurd h hne
              · rw [Modules.Hom.zero_app, AddCommGrpCat.zero_apply]
            by_cases hj' : j'.1 < k
            · rw [Finset.sum_eq_single ⟨j'.1, hj'⟩]
              · rw [← ConcreteCategory.comp_apply, ← Modules.Hom.comp_app, biproduct.ι_π]
                split_ifs
                · rw [eqToHom_refl, Modules.Hom.id_app, ConcreteCategory.id_apply]
                · contradiction
              · exact fun j'' _ hj'' ↦ hπ_zero j'' j'
                  (fun heq ↦ hj'' (Subtype.ext (Fin.ext (congrArg (fun t ↦ t.1.1) heq)))) _
              · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
            · have heq : j' = kIdx := Subtype.ext (Fin.ext (Nat.le_antisymm
                (Nat.lt_succ_iff.mp j'.2) (Nat.le_of_not_lt hj')))
              rw [heq, hzk]
              exact Finset.sum_eq_zero fun j'' _ ↦ hπ_zero j'' kIdx
                (fun heq' ↦ Nat.ne_of_lt j''.2 (congrArg (fun t ↦ t.1.1) heq')) _
          have hz₀_ker : (Φ k).app U.1 z₀ = 0 := by
            apply (I k).sheafι_app_injective U.1; rw [map_zero]
            have happ1 := congrArg (fun φ : (⨁ F k) ⟶ Modules.unitModule X ↦ φ.app U.1 z₀)
              (by rw [← Category.assoc, hincB_Φ, Category.assoc, hincI_fac] :
                incB ≫ Φ (k + 1) ≫ Modules.idealSheafι (I (k + 1)) =
                  Φ k ≫ Modules.idealSheafι (I k))
            rw [Modules.Hom.comp_app, Modules.Hom.comp_app, Modules.Hom.comp_app,
              ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
              ConcreteCategory.comp_apply, hincB_z₀] at happ1
            have hc := congrArg (fun φ : kernel (Φ (k + 1)) ⟶ (I (k + 1)).sheaf ↦ φ.app U.1 x)
              (kernel.condition (Φ (k + 1)))
            change (Φ (k + 1)).app U.1 z = 0 at hc
            rw [hc, map_zero] at happ1; exact happ1.symm
          obtain ⟨w, hw⟩ := exists_kernel_section_of_app_eq_zero (Φ k) U.1 z₀ hz₀_ker
          refine ⟨w, Modules.mono_app_injective_aux (kernel.ι (Φ (k + 1))) U.1 ?_⟩
          rw [← ConcreteCategory.comp_apply, ← Modules.Hom.comp_app, hα_fac, Modules.Hom.comp_app,
            ConcreteCategory.comp_apply, hw, hincB_z₀]
      exact TauCeti.AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_X₂ hShort 1
        (ih (Nat.le_of_succ_le hk_lt)) (h6 Ck)
  have hIr_top : I r = ⊤ := by
    rw [← IdealSheafData.support_eq_bot_iff]; ext y
    simp only [Closeds.coe_bot, Set.mem_empty_iff_false, iff_false]
    intro hy
    have hy0 : y ∈ (I r).support := hy
    change y ∈ X.zeroLocus (U := ⊤) (J r) at hy0
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hcover.symm ▸ trivial : y ∈ ⨆ j, X.basicOpen (f j))
    exact (X.mem_zeroLocus_iff _ _).mp hy0 (f j) (Ideal.subset_span ⟨j, j.2, rfl⟩) hj
  have : IsIso (Modules.idealSheafι (I r)) := by
    change IsIso (I r).sheafι; rw [hIr_top]; infer_instance
  let Φ' : (⨁ F r) ⟶ Modules.unitModule X := Φ r ≫ Modules.idealSheafι (I r)
  have : Epi (Φ r) := hEpiΦ r
  have : Epi Φ' := epi_comp _ _
  have : (⨁ F r).IsQuasicoherent := hqc_F r
  have : (kernel Φ').IsQuasicoherent := Modules.isQuasicoherent_kernel Φ'
  let eK : kernel (Φ r) ≅ kernel Φ' := (kernelCompMono (Φ r) (Modules.idealSheafι (I r))).symm
  have hK'_van : Subsingleton (Cohomology (kernel Φ') 1) :=
    ((cohomologyFunctor X 1).mapIso eK).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp
      (hK_van r le_rfl)
  let S' : ShortComplex X.Modules := ShortComplex.mk (kernel.ι Φ') Φ' (kernel.condition Φ')
  have hS' : S'.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_f_is_kernel S' (kernelIsKernel Φ')) inferInstance inferInstance
  obtain ⟨w, hw⟩ := TauCeti.AlgebraicGeometry.Scheme.Modules.sections_surjective hS' hK'_van
    (Modules.ringToUnit ⊤ 1)
  let g : Fin r → Γ(X, ⊤) := fun j ↦ Modules.unitToRing ⊤ ((biproduct.π (F r) ⟨j, j.2⟩).app ⊤ w)
  have hsum_one : ∑ j : Fin r, f j * g j = 1 := by
    have hev := biproduct_section_sum_eq (I r) (fun j : {j : Fin r // j.1 < r} ↦ f j.1)
      (ψ r) (hψ r) (Φ r) rfl ⊤ w
    change Modules.unitToRing ⊤ (Φ'.app ⊤ w) = _ at hev; rw [hw] at hev
    have htop_id : ∀ a : Γ(X, ⊤), X.presheaf.map (⊤ : X.Opens).leTop.op a = a := fun a ↦ by
      rw [Subsingleton.elim (⊤ : X.Opens).leTop.op (𝟙 _), X.presheaf.map_id, CommRingCat.id_apply]
    simp_rw [htop_id] at hev
    change (1 : Γ(X, ⊤)) = ∑ j : {j : Fin r // j.1 < r}, f j.1 *
      Modules.unitToRing ⊤ ((biproduct.π (F r) j).app ⊤ w) at hev
    let eFin : {j : Fin r // j.1 < r} ≃ Fin r :=
      ⟨Subtype.val, fun j ↦ ⟨j, j.2⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.sum_equiv eFin
      (fun j ↦ f j.1 * Modules.unitToRing ⊤ ((biproduct.π (F r) j).app ⊤ w))
      (fun j ↦ f j * g j) (fun j ↦ by congr 2)] at hev
    exact hev.symm
  have hspan_top : Ideal.span (Set.range f) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hsum_one]
    exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)
  exact isAffine_of_isAffineOpen_basicOpen (Set.range f) hspan_top fun _ ⟨j, hj⟩ ↦ hj ▸ haff j

/-- **Serre's Noetherian affineness criterion** (Hartshorne Theorem III.3.7; EGA II, Thm. 5.2.1):
for a Noetherian scheme `X`, the following six conditions are equivalent:
1. `X` is affine;
2. `X` has quasi-coherent cohomological dimension at most `0`;
3. `Hⁱ(X, M) = 0` for every quasi-coherent `𝒪_X`-module `M` and every `i > 0`;
4. `Hⁱ(X, M) = 0` for every coherent `𝒪_X`-module `M` and every `i > 0`;
5. `Hⁱ(X, I.sheaf) = 0` for every coherent ideal sheaf `I` on `X` and every `i > 0`;
6. `H¹(X, I.sheaf) = 0` for every `I : X.IdealSheafData`. -/
theorem isAffine_tfae_of_isNoetherian (X : Scheme.{u}) [IsNoetherian X] :
    List.TFAE
      [IsAffine X,
       X.HasQuasicoherentCohomologicalDim 0,
       ∀ (M : X.Modules), M.IsQuasicoherent → ∀ i > 0, Subsingleton (Cohomology M i),
       ∀ (M : X.Modules), M.IsCoherent → ∀ i > 0, Subsingleton (Cohomology M i),
       ∀ (I : X.IdealSheafData), I.sheaf.IsCoherent → ∀ i > 0, Subsingleton (Cohomology I.sheaf i),
       ∀ (I : X.IdealSheafData), Subsingleton (Cohomology I.sheaf 1)] := by
  tfae_have 1 → 2 := fun _ ↦ hasQuasicoherentCohomologicalDim_zero_of_isAffine X
  tfae_have 2 → 3 := fun h M _ i hi ↦
    Modules.hasCohomologicalAmplitude_iff.mp (hasQuasicoherentCohomologicalDim_iff.mp h M) i hi
  tfae_have 3 → 4 := fun h M hM i hi ↦ h M (@Modules.IsCoherent.toIsQuasicoherent X M hM) i hi
  tfae_have 4 → 5 := fun h I hI i hi ↦ h I.sheaf hI i hi
  tfae_have 5 → 6 := fun h I ↦
    h I ((Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType I.sheaf).mpr
      ⟨IdealSheafData.isQuasicoherent_sheaf I,
        IdealSheafData.isFiniteType_sheaf_of_isLocallyNoetherian I⟩) 1 Nat.one_pos
  tfae_have 6 → 1 := isAffine_of_forall_idealSheaf_cohomology_one
  tfae_finish

/-- A Noetherian scheme is affine iff it has quasi-coherent cohomological dimension at most `0`. -/
theorem isAffine_iff_hasQuasicoherentCohomologicalDim_zero_of_isNoetherian (X : Scheme.{u})
    [IsNoetherian X] : IsAffine X ↔ X.HasQuasicoherentCohomologicalDim 0 :=
  (isAffine_tfae_of_isNoetherian X).out 1 2

/-- A Noetherian scheme is affine iff every quasi-coherent `𝒪_X`-module is acyclic. -/
theorem isAffine_iff_forall_isQuasicoherent_cohomology_of_isNoetherian (X : Scheme.{u})
    [IsNoetherian X] :
    IsAffine X ↔ ∀ (M : X.Modules), M.IsQuasicoherent → ∀ i > 0, Subsingleton (Cohomology M i) :=
  (isAffine_tfae_of_isNoetherian X).out 1 3

/-- A Noetherian scheme is affine iff every coherent `𝒪_X`-module has vanishing `Hⁱ (i > 0)`. -/
theorem isAffine_iff_forall_isCoherent_cohomology_of_isNoetherian (X : Scheme.{u})
    [IsNoetherian X] :
    IsAffine X ↔ ∀ (M : X.Modules), M.IsCoherent → ∀ i > 0, Subsingleton (Cohomology M i) :=
  (isAffine_tfae_of_isNoetherian X).out 1 4

/-- A Noetherian scheme is affine iff every coherent ideal sheaf has vanishing `Hⁱ (i > 0)`. -/
theorem isAffine_iff_forall_idealSheaf_isCoherent_cohomology_of_isNoetherian (X : Scheme.{u})
    [IsNoetherian X] :
    IsAffine X ↔
      ∀ (I : X.IdealSheafData), I.sheaf.IsCoherent → ∀ i > 0, Subsingleton (Cohomology I.sheaf i) :=
  (isAffine_tfae_of_isNoetherian X).out 1 5

/-- A Noetherian scheme is affine iff `H¹(X, I.sheaf) = 0` for every `I : X.IdealSheafData`. -/
theorem isAffine_iff_forall_idealSheaf_cohomology_one_of_isNoetherian (X : Scheme.{u})
    [IsNoetherian X] : IsAffine X ↔ ∀ (I : X.IdealSheafData), Subsingleton (Cohomology I.sheaf 1) :=
  (isAffine_tfae_of_isNoetherian X).out 1 6

end NoetherianSerreProof

/-! ### 3. Nilpotent-Thickening and Irreducible-Component Affineness Criteria -/

section ThickeningAndComponents

private lemma exists_pow_radical_bot_eq_bot_of_isNoetherian (X : Scheme.{u}) [IsNoetherian X] :
    ∃ k : ℕ, ((⊥ : X.IdealSheafData).radical) ^ k = ⊥ := by
  have hcov : (Set.univ : Set X) ⊆ ⋃ U : X.affineOpens, (U.1 : Set X) := fun x _ ↦
    Set.mem_iUnion.mpr (Opens.mem_iSup.mp (by rw [iSup_affineOpens_eq_top X]; trivial))
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun U : X.affineOpens ↦ (U.1 : Set X)) (fun U ↦ U.1.isOpen) hcov
  have hn : ∀ U : X.affineOpens, ∃ k : ℕ,
      (((⊥ : X.IdealSheafData).radical).ideal U) ^ k ≤ (⊥ : X.IdealSheafData).ideal U := fun U ↦ by
    have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
    exact Ideal.exists_pow_le_of_le_radical_of_fg le_rfl (IsNoetherian.noetherian _)
  choose k hk using hn
  refine ⟨s.sup k, le_bot_iff.mp (IdealSheafData.le_of_iSup_eq_top (U := fun i : s ↦ i.1) ?_
    fun i ↦ ?_)⟩
  · exact top_unique fun x _ ↦
      let ⟨U, hUs, hxU⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
      Opens.mem_iSup.mpr ⟨⟨U, hUs⟩, hxU⟩
  · change (((⊥ : X.IdealSheafData).radical).ideal i.1) ^ (s.sup k) ≤
      (⊥ : X.IdealSheafData).ideal i.1
    exact (Ideal.pow_le_pow_right (Finset.le_sup i.2)).trans (hk i.1)

private lemma idealSheaf_prod_le {X : Scheme.{u}} {ι : Type*} [Fintype ι]
    (P : ι → X.IdealSheafData) (j : ι) : (∏ i, P i) ≤ P j := by
  classical
  refine IdealSheafData.le_def.mpr fun U ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ P (Finset.mem_univ j), IdealSheafData.ideal_mul,
    Pi.mul_apply]
  exact Ideal.mul_le_left (I := (P j).ideal U)

/-- **Nilpotent-thickening affineness criterion** (Hartshorne Exercise III.3.1): if `X` is a
Noetherian scheme and `J : X.IdealSheafData` satisfies `J ^ k = ⊥` and `IsAffine J.subscheme`, then
`X` is affine. -/
theorem isAffine_of_pow_eq_bot_of_isAffine_subscheme {X : Scheme.{u}} [IsNoetherian X]
    (J : X.IdealSheafData) {k : ℕ} (hk : J ^ k = ⊥) [IsAffine J.subscheme] : IsAffine X :=
  (isAffine_iff_hasQuasicoherentCohomologicalDim_zero_of_isNoetherian X).mpr
    (hasQuasicoherentCohomologicalDim_iff.mpr fun M _ ↦
      Modules.hasCohomologicalAmplitude_zero_iff.mpr
        (Modules.isCohomologicallyAcyclic_of_prod_eq_bot_of_isAffine_subscheme (fun _ : Fin k ↦ J)
          (fun _ ↦ inferInstance)
          (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hk]) M))

/-- A Noetherian scheme `X` is affine if and only if its canonical reduction
`((⊥ : X.IdealSheafData).radical).subscheme` is affine. -/
theorem isAffine_iff_isAffine_reduction (X : Scheme.{u}) [IsNoetherian X] :
    IsAffine X ↔ IsAffine ((⊥ : X.IdealSheafData).radical).subscheme :=
  ⟨fun _ ↦ isAffine_of_isAffineHom ((⊥ : X.IdealSheafData).radical).subschemeι, fun _ ↦
    let ⟨_, hk⟩ := exists_pow_radical_bot_eq_bot_of_isNoetherian X
    isAffine_of_pow_eq_bot_of_isAffine_subscheme ((⊥ : X.IdealSheafData).radical) hk⟩

/-- **Reduced irreducible-component affineness criterion** (Hartshorne Exercise III.3.2): a reduced
Noetherian scheme `X` is affine if and only if each `X.irreducibleComponent Z hZ` is affine. -/
theorem isAffine_iff_forall_isAffine_irreducibleComponent_of_isNoetherian_of_isReduced
    (X : Scheme.{u}) [IsNoetherian X] [IsReduced X] :
    IsAffine X ↔
      ∀ (Z : Set X) (hZ : Z ∈ irreducibleComponents X), IsAffine (X.irreducibleComponent Z hZ) := by
  refine ⟨fun _ Z hZ ↦ isAffine_of_isAffineHom (X.irreducibleComponentι Z hZ), fun hcomp ↦ ?_⟩
  let _ : Fintype (irreducibleComponents X) := NoetherianSpace.finite_irreducibleComponents.fintype
  let e := Fintype.equivFin (irreducibleComponents X)
  let P : Fin (Fintype.card (irreducibleComponents X)) → X.IdealSheafData := fun j ↦
    X.irreducibleComponentIdeal (e.symm j).1 (e.symm j).2
  have hprod : ∏ j, P j = ⊥ := by
    refine le_bot_iff.mp ((le_iInf fun j ↦ idealSheaf_prod_le P j).trans_eq ?_)
    have hinf : (⨅ j, P j) = ⨅ Z : irreducibleComponents X, X.irreducibleComponentIdeal Z.1 Z.2 :=
      Equiv.iInf_comp e.symm
        (g := fun Z : irreducibleComponents X ↦ X.irreducibleComponentIdeal Z.1 Z.2)
    change (⨅ j, P j) = ⊥; rw [hinf]; exact X.iInf_irreducibleComponentIdeal_of_isReduced
  exact (isAffine_iff_hasQuasicoherentCohomologicalDim_zero_of_isNoetherian X).mpr
    (hasQuasicoherentCohomologicalDim_iff.mpr fun M _ ↦
      Modules.hasCohomologicalAmplitude_zero_iff.mpr
        (Modules.isCohomologicallyAcyclic_of_prod_eq_bot_of_isAffine_subscheme P
          (fun j ↦ hcomp (e.symm j).1 (e.symm j).2) hprod M))

/-- **General irreducible-component affineness criterion** (Hartshorne Exercise III.3.2, without
assuming `X` is reduced): a Noetherian scheme `X` is affine if and only if each irreducible
component `Z ∈ irreducibleComponents X`, endowed with its reduced induced subscheme structure
`(IdealSheafData.vanishingIdeal ⟨Z, _⟩).subscheme`, is affine. -/
theorem isAffine_iff_forall_isAffine_subscheme_vanishingIdeal_of_isNoetherian
    (X : Scheme.{u}) [IsNoetherian X] :
    IsAffine X ↔
      ∀ (Z : Set X) (hZ : Z ∈ irreducibleComponents X),
        IsAffine (IdealSheafData.vanishingIdeal
          ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩).subscheme := by
  refine ⟨fun _ Z hZ ↦ isAffine_of_isAffineHom (IdealSheafData.vanishingIdeal
    ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩).subschemeι, fun hcomp ↦ ?_⟩
  let _ : Fintype (irreducibleComponents X) := NoetherianSpace.finite_irreducibleComponents.fintype
  let e := Fintype.equivFin (irreducibleComponents X)
  let V : Fin (Fintype.card (irreducibleComponents X)) → X.IdealSheafData := fun j ↦
    IdealSheafData.vanishingIdeal ⟨(e.symm j).1,
      isClosed_of_mem_irreducibleComponents (e.symm j).1 (e.symm j).2⟩
  have hiSup : (⨆ Z : irreducibleComponents X,
      (⟨Z.1, isClosed_of_mem_irreducibleComponents Z.1 Z.2⟩ : Closeds X)) = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ IsConcreteLE.le_iff.mp
      (le_iSup (fun Z : irreducibleComponents X ↦
        (⟨Z.1, isClosed_of_mem_irreducibleComponents Z.1 Z.2⟩ : Closeds X))
        ⟨_root_.irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩)
      mem_irreducibleComponent
  have hiInf : (⨅ j, V j) = (⊥ : X.IdealSheafData).radical := by
    have hinf : (⨅ j, V j) = ⨅ Z : irreducibleComponents X,
        IdealSheafData.vanishingIdeal ⟨Z.1, isClosed_of_mem_irreducibleComponents Z.1 Z.2⟩ :=
      Equiv.iInf_comp e.symm (g := fun Z : irreducibleComponents X ↦
        IdealSheafData.vanishingIdeal ⟨Z.1, isClosed_of_mem_irreducibleComponents Z.1 Z.2⟩)
    rw [hinf, ← IdealSheafData.vanishingIdeal_iSup, hiSup, IdealSheafData.vanishingIdeal_top,
      IdealSheafData.radical_bot]
  obtain ⟨k, hk⟩ := exists_pow_radical_bot_eq_bot_of_isNoetherian X
  have hpow_bot : (∏ j, V j) ^ k = ⊥ :=
    le_bot_iff.mp ((pow_le_pow_left₀ bot_le
      ((le_iInf fun j ↦ idealSheaf_prod_le V j).trans_eq hiInf) k).trans_eq hk)
  let P : Fin (Fintype.card (irreducibleComponents X)) × Fin k → X.IdealSheafData := fun p ↦ V p.1
  let eProd := (Fintype.equivFin (Fin (Fintype.card (irreducibleComponents X)) × Fin k)).symm
  have hprod_bot : ∏ i, P (eProd i) = ⊥ := by
    rw [Fintype.prod_equiv eProd (fun i ↦ P (eProd i)) P (fun _ ↦ rfl), Fintype.prod_prod_type]
    simp_rw [P, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.prod_pow]; exact hpow_bot
  exact (isAffine_iff_hasQuasicoherentCohomologicalDim_zero_of_isNoetherian X).mpr
    (hasQuasicoherentCohomologicalDim_iff.mpr fun M _ ↦
      Modules.hasCohomologicalAmplitude_zero_iff.mpr
        (Modules.isCohomologicallyAcyclic_of_prod_eq_bot_of_isAffine_subscheme
          (fun i ↦ P (eProd i)) (fun i ↦ hcomp (e.symm (eProd i).1).1 (e.symm (eProd i).1).2)
          hprod_bot M))

end ThickeningAndComponents

/-! ### 4. Concrete `[Nontrivial]` Positive and Negative Witnesses -/

section ConcreteWitnesses

private lemma isNoetherianRing_dualNumber (R : Type*) [CommRing R] [IsNoetherianRing R] :
    IsNoetherianRing (DualNumber R) := by
  let φ : Polynomial R →+* DualNumber R :=
    Polynomial.eval₂RingHom (TrivSqZeroExt.inlHom R R) DualNumber.eps
  refine isNoetherianRing_of_surjective (Polynomial R) (DualNumber R) φ fun x ↦
    ⟨Polynomial.C x.fst + Polynomial.C x.snd * Polynomial.X, ?_⟩
  simp only [φ, map_add, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
    Polynomial.eval₂_X, TrivSqZeroExt.inlHom_apply]
  ext <;> simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
    DualNumber.fst_eps, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_inl,
    DualNumber.snd_eps, smul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, mul_one]

private lemma not_isReduced_Spec_dualNumber (R : Type) [CommRing R] [Nontrivial R] :
    ¬ IsReduced (Spec (.of (DualNumber R))) := by
  rw [affine_isReduced_iff]; intro _
  have heps : (DualNumber.eps : DualNumber R) = 0 := IsNilpotent.eq_zero ⟨2, DualNumber.eps_pow_two⟩
  exact one_ne_zero (by simpa using congrArg (TrivSqZeroExt.snd (R := R) (M := R)) heps :
    (1 : R) = 0)

private lemma dualNumber_radical_bot_properties (R : Type) [CommRing R] [_root_.IsReduced R]
    [Nontrivial R] :
    let X : Scheme.{0} := Spec (.of (DualNumber R))
    let J : X.IdealSheafData := (⊥ : X.IdealSheafData).radical
    J ^ 2 = ⊥ ∧ J ≠ ⊥ := by
  intro X J
  let e := (Scheme.ΓSpecIso (.of (DualNumber R))).symm.commRingCatIsoToRingEquiv
  have hJtop : J.ideal ⟨⊤, isAffineOpen_top X⟩ = Ideal.span {e DualNumber.eps} := by
    ext s; obtain ⟨r, rfl⟩ := e.surjective s
    rw [IdealSheafData.radical_ideal, IdealSheafData.ideal_bot, Pi.bot_apply,
      Ideal.mem_radical_iff, Ideal.mem_span_singleton]; simp_rw [Ideal.mem_bot]
    have hnil_iff : (∃ n : ℕ, (e r) ^ n = 0) ↔ r.fst = 0 := by
      refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun hfst ↦ ⟨2, ?_⟩⟩
      · have hrn : r ^ n = 0 := e.injective (by rw [map_pow, hn, map_zero])
        exact IsNilpotent.eq_zero ⟨n, by simpa using congrArg (TrivSqZeroExt.fst (R := R)) hrn⟩
      · have hr2 : r ^ 2 = 0 := by ext <;> simp [pow_two, hfst]
        rw [← map_pow, hr2, map_zero]
    rw [hnil_iff]
    refine ⟨fun hfst ↦ ⟨e (TrivSqZeroExt.inl r.snd), ?_⟩, fun ⟨t, ht⟩ ↦ ?_⟩
    · rw [← map_mul]; congr 1; ext <;> simp [hfst]
    · obtain ⟨u, rfl⟩ := e.surjective t
      have hru : r = DualNumber.eps * u := e.injective (ht.trans (map_mul e _ _).symm)
      rw [hru, TrivSqZeroExt.fst_mul, DualNumber.fst_eps, zero_mul]
  have hJ2 : J ^ 2 = ⊥ := by
    apply IdealSheafData.ext_of_isAffine
    rw [IdealSheafData.ideal_pow, Pi.pow_apply, hJtop, Ideal.span_singleton_pow, ← map_pow,
      DualNumber.eps_pow_two, map_zero, Ideal.span_singleton_zero, IdealSheafData.ideal_bot,
      Pi.bot_apply]
  have hJne : J ≠ ⊥ := fun hbot ↦ by
    have hmem : e DualNumber.eps ∈ J.ideal ⟨⊤, isAffineOpen_top X⟩ := hJtop ▸ Ideal.subset_span rfl
    rw [hbot, IdealSheafData.ideal_bot, Pi.bot_apply, Ideal.mem_bot] at hmem
    have heps0 : (DualNumber.eps : DualNumber R) = 0 := e.injective (hmem.trans (map_zero _).symm)
    exact one_ne_zero (by simpa using congrArg (TrivSqZeroExt.snd (R := R) (M := R)) heps0 :
      (1 : R) = 0)
  exact ⟨hJ2, hJne⟩

/-- **Non-reduced thickening witness over `ℚ` (Ex. III.3.1)**: `DualNumber ℚ` is nontrivial and
Noetherian, `Spec (.of (DualNumber ℚ))` is non-reduced and Noetherian, and `J = (⊥).radical`
satisfies `J ^ 2 = ⊥`, `J ≠ ⊥`, and `IsAffine J.subscheme`. -/
theorem dualNumber_rat_witness :
    let X : Scheme.{0} := Spec (.of (DualNumber ℚ))
    let J : X.IdealSheafData := (⊥ : X.IdealSheafData).radical
    Nontrivial (DualNumber ℚ) ∧ IsNoetherian X ∧ ¬ IsReduced X ∧
      J ^ 2 = ⊥ ∧ J ≠ ⊥ ∧ IsAffine J.subscheme ∧ IsAffine X := by
  intro X J
  have : IsNoetherianRing (DualNumber ℚ) := isNoetherianRing_dualNumber ℚ
  have hnt : Nontrivial (DualNumber ℚ) := ⟨0, 1, fun h ↦ zero_ne_one (congrArg TrivSqZeroExt.fst h)⟩
  obtain ⟨hJ2, hJne⟩ := dualNumber_radical_bot_properties ℚ
  have : IsAffine J.subscheme := isAffine_of_isAffineHom J.subschemeι
  exact ⟨hnt, inferInstance, not_isReduced_Spec_dualNumber ℚ, hJ2, hJne, inferInstance,
    isAffine_of_pow_eq_bot_of_isAffine_subscheme J hJ2⟩

/-- **Nontrivial point-space thickening witness over `ℚ[X]` (Ex. III.3.1)**:
`X = Spec (.of (DualNumber ℚ[X]))` has `Nontrivial X`, is Noetherian and non-reduced, and
`J = (⊥).radical` satisfies `J ^ 2 = ⊥`, `J ≠ ⊥`, and `IsAffine J.subscheme`. -/
theorem dualNumber_polynomial_rat_witness :
    let X : Scheme.{0} := Spec (.of (DualNumber (Polynomial ℚ)))
    let J : X.IdealSheafData := (⊥ : X.IdealSheafData).radical
    Nontrivial X ∧ IsNoetherian X ∧ ¬ IsReduced X ∧
      J ^ 2 = ⊥ ∧ J ≠ ⊥ ∧ IsAffine J.subscheme ∧ IsAffine X := by
  intro X J
  have : IsNoetherianRing (DualNumber (Polynomial ℚ)) := isNoetherianRing_dualNumber (Polynomial ℚ)
  let fstHom := (TrivSqZeroExt.fstHom (Polynomial ℚ) (Polynomial ℚ) (Polynomial ℚ)).toRingHom
  have hnt : Nontrivial X := by
    let p0 := (Ideal.span {(Polynomial.X : Polynomial ℚ)}).comap fstHom
    let p1 := (Ideal.span {(Polynomial.X - 1 : Polynomial ℚ)}).comap fstHom
    have hp0 : p0.IsPrime := Ideal.IsPrime.comap fstHom
      (hK := (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X)
    have hp1 : p1.IsPrime := Ideal.IsPrime.comap fstHom
      (hK := (Ideal.span_singleton_prime (Polynomial.X_sub_C_ne_zero (1 : ℚ))).mpr
        (by simpa using Polynomial.prime_X_sub_C (1 : ℚ)))
    refine ⟨⟨p0, hp0⟩, ⟨p1, hp1⟩, fun heq ↦ ?_⟩
    have hmem : (Polynomial.X : Polynomial ℚ) ∈ Ideal.span {(Polynomial.X - 1 : Polynomial ℚ)} := by
      have h0 : TrivSqZeroExt.inl (Polynomial.X : Polynomial ℚ) ∈ p0 := Ideal.subset_span rfl
      rw [show p0 = p1 from congrArg PrimeSpectrum.asIdeal heq] at h0; exact h0
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    have h1 := congrArg (Polynomial.eval (1 : ℚ)) hq; simp at h1
  obtain ⟨hJ2, hJne⟩ := dualNumber_radical_bot_properties (Polynomial ℚ)
  have : IsAffine J.subscheme := isAffine_of_isAffineHom J.subschemeι
  exact ⟨hnt, inferInstance, not_isReduced_Spec_dualNumber (Polynomial ℚ), hJ2, hJne, inferInstance,
    isAffine_of_pow_eq_bot_of_isAffine_subscheme J hJ2⟩

/-- **Reduced reducible affine-curve witness (Ex. III.3.2)**:
`X = Spec (.of (ℚ[X₀, X₁] / (X₀ * X₁)))` is a nontrivial, non-irreducible, reduced Noetherian
affine scheme whose irreducible components are all affine. -/
theorem nodalPlaneCross_rat_witness :
    let R := MvPolynomial (Fin 2) ℚ ⧸
      Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) * MvPolynomial.X 1}
    let X : Scheme.{0} := Spec (.of R)
    Nontrivial X ∧ ¬ IrreducibleSpace X ∧ IsNoetherian X ∧ IsReduced X ∧
      (∀ (Z : Set X) (hZ : Z ∈ irreducibleComponents X),
        IsAffine (X.irreducibleComponent Z hZ)) ∧
      IsAffine X := by
  intro R X
  let Ixy : Ideal (MvPolynomial (Fin 2) ℚ) :=
    Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) * MvPolynomial.X 1}
  let I0 : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {MvPolynomial.X 0}
  let I1 : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {MvPolynomial.X 1}
  have hI0_prime : I0.IsPrime := by simpa only [I0, Set.image_singleton] using
    MvPolynomial.span_X_image_isPrime (R := ℚ) {0}
  have hI1_prime : I1.IsPrime := by simpa only [I1, Set.image_singleton] using
    MvPolynomial.span_X_image_isPrime (R := ℚ) {1}
  have hnot_mem (i j : Fin 2) (hij : i ≠ j) :
      (MvPolynomial.X i : MvPolynomial (Fin 2) ℚ) ∉ Ideal.span {MvPolynomial.X j} := by
    rw [← Set.image_singleton, MvPolynomial.span_X_image_eq_ker_aeval_ite_mem, RingHom.mem_ker]
    simp [hij]
  have hX0_not_I1 := hnot_mem 0 1 (by decide)
  have hle0 : Ixy ≤ I0 := Ideal.span_le.mpr fun _ h ↦
    h ▸ Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hle1 : Ixy ≤ I1 := Ideal.span_le.mpr fun _ h ↦
    h ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hIxy_rad : Ixy.IsRadical := by
    have hinf : Ixy = I0 ⊓ I1 := le_antisymm (le_inf hle0 hle1) fun p ⟨hp0, hp1⟩ ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp0
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp
        ((hI1_prime.mul_mem_iff_mem_or_mem.mp hp1).resolve_left hX0_not_I1)
      exact Ideal.mem_span_singleton.mpr ⟨r, by ring⟩
    exact hinf ▸ hI0_prime.isRadical.inf hI1_prime.isRadical
  have : _root_.IsReduced R := (Ideal.isRadical_iff_quotient_reduced Ixy).mp hIxy_rad
  let p0 : X := ⟨I0.map (Ideal.Quotient.mk Ixy), Ideal.isPrime_map_quotientMk_of_isPrime hle0⟩
  let p1 : X := ⟨I1.map (Ideal.Quotient.mk Ixy), Ideal.isPrime_map_quotientMk_of_isPrime hle1⟩
  have hcomap_mem (I' : Ideal (MvPolynomial (Fin 2) ℚ)) (hle : Ixy ≤ I')
      (x : MvPolynomial (Fin 2) ℚ) (hx : Ideal.Quotient.mk Ixy x ∈ I'.map (Ideal.Quotient.mk Ixy)) :
      x ∈ I' := by
    have hcom : x ∈ (I'.map (Ideal.Quotient.mk Ixy)).comap (Ideal.Quotient.mk Ixy) := hx
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at hcom
    change x ∈ I' ⊔ RingHom.ker (Ideal.Quotient.mk Ixy) at hcom
    rwa [Ideal.mk_ker, sup_of_le_left hle] at hcom
  have hp0_ne_p1 : p0 ≠ p1 := fun h ↦ hX0_not_I1 <| hcomap_mem I1 hle1 _ <| by
    have heq : p0.asIdeal = p1.asIdeal := congrArg PrimeSpectrum.asIdeal h
    change Ideal.Quotient.mk Ixy (MvPolynomial.X 0) ∈ p1.asIdeal
    rw [← heq]; exact Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)
  have hnot_irr : ¬ IrreducibleSpace X := fun hirr ↦ by
    let Z0 : Closeds X := ⟨PrimeSpectrum.zeroLocus {Ideal.Quotient.mk Ixy (MvPolynomial.X 0)},
      PrimeSpectrum.isClosed_zeroLocus _⟩
    let Z1 : Closeds X := ⟨PrimeSpectrum.zeroLocus {Ideal.Quotient.mk Ixy (MvPolynomial.X 1)},
      PrimeSpectrum.isClosed_zeroLocus _⟩
    have huniv : (Z0 : Set X) ∪ Z1 = Set.univ := by
      ext q; simp only [Set.mem_union, Set.mem_univ, iff_true]
      let q' : PrimeSpectrum R := q
      change q' ∈ PrimeSpectrum.zeroLocus _ ∨ q' ∈ PrimeSpectrum.zeroLocus _
      simp only [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
      exact q'.isPrime.mem_or_mem (by
        change (Ideal.Quotient.mk Ixy (MvPolynomial.X 0)) *
            (Ideal.Quotient.mk Ixy (MvPolynomial.X 1)) ∈ q'.asIdeal
        rw [← (Ideal.Quotient.mk Ixy).map_mul,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)]
        exact q'.asIdeal.zero_mem)
    let p0' : PrimeSpectrum R := p0; let p1' : PrimeSpectrum R := p1
    have hp0_not_Z1 : p0 ∈ (Z1 : Set X)ᶜ := fun hp0_mem ↦ by
      have hp0' : p0' ∈ PrimeSpectrum.zeroLocus {Ideal.Quotient.mk Ixy (MvPolynomial.X 1)} :=
        hp0_mem
      rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff] at hp0'
      exact hnot_mem 1 0 (by decide) (hcomap_mem I0 hle0 _ hp0')
    have hp1_not_Z0 : p1 ∈ (Z0 : Set X)ᶜ := fun hp1_mem ↦ by
      have hp1' : p1' ∈ PrimeSpectrum.zeroLocus {Ideal.Quotient.mk Ixy (MvPolynomial.X 0)} :=
        hp1_mem
      rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff] at hp1'
      exact hX0_not_I1 (hcomap_mem I1 hle1 _ hp1')
    obtain ⟨q, -, hq1, hq0⟩ := hirr.isIrreducible_univ.isPreirreducible (Z1 : Set X)ᶜ (Z0 : Set X)ᶜ
      Z1.isClosed.isOpen_compl Z0.isClosed.isOpen_compl
      ⟨p0, Set.mem_univ p0, hp0_not_Z1⟩ ⟨p1, Set.mem_univ p1, hp1_not_Z0⟩
    exact (huniv ▸ Set.mem_univ q).elim hq0 hq1
  exact ⟨⟨p0, p1, hp0_ne_p1⟩, hnot_irr, inferInstance, inferInstance,
    (isAffine_iff_forall_isAffine_irreducibleComponent_of_isNoetherian_of_isReduced X).mp
      inferInstance, inferInstance⟩

/-- **Non-reduced reducible affine witness (`CrossRing`, Ex. III.3.2)**:
`X = Spec (.of CrossRing)` is nontrivial, non-reduced, Noetherian, and affine, with affine reduced
irreducible components. -/
theorem crossRing_rat_witness :
    let X : Scheme.{0} := Spec (.of EmbeddedObstructions.CrossRing)
    Nontrivial X ∧ IsNoetherian X ∧ ¬ IsReduced X ∧
      (∀ (Z : Set X) (hZ : Z ∈ irreducibleComponents X),
        IsAffine (IdealSheafData.vanishingIdeal
          ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩).subscheme) ∧
      IsAffine X := by
  intro X
  have : IsNoetherianRing EmbeddedObstructions.CrossRing :=
    EmbeddedObstructions.isNoetherianRing_crossRing
  have hnotred : ¬ IsReduced X := by
    rw [affine_isReduced_iff]; intro (_ : _root_.IsReduced EmbeddedObstructions.CrossRing)
    have hxy0 : EmbeddedObstructions.crossX * EmbeddedObstructions.crossY = 0 := by
      have h0 : EmbeddedObstructions.crossX ^ 2 * EmbeddedObstructions.crossY = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
      exact IsNilpotent.eq_zero ⟨2, by
        calc (EmbeddedObstructions.crossX * EmbeddedObstructions.crossY) ^ 2
            = (EmbeddedObstructions.crossX ^ 2 * EmbeddedObstructions.crossY) *
                EmbeddedObstructions.crossY := by ring
          _ = 0 := by rw [h0, zero_mul]⟩
    exact EmbeddedObstructions.span_crossX_mul_crossY_ne_bot
      (by rw [hxy0, Ideal.span_singleton_zero])
  exact ⟨inferInstance, inferInstance, hnotred,
    (isAffine_iff_forall_isAffine_subscheme_vanishingIdeal_of_isNoetherian X).mp inferInstance,
    inferInstance⟩

/-- **Projective-line Serre separation witness (`ℙ¹_ℚ`)**: on `X = projectiveLine ℚ`, `X` is
nontrivial and Noetherian, `H¹(X, 𝒪_X) = 0`, yet some coherent ideal sheaf `I` has
`H¹(X, I.sheaf) ≠ 0`, witnessing `¬ IsAffine X`. -/
theorem projectiveLine_rat_idealSheaf_witness :
    let X : Scheme.{0} := projectiveLine ℚ
    Nontrivial X ∧ IsNoetherian X ∧
      Subsingleton (Cohomology (𝟙_ X.Modules) 1) ∧
      (∃ I : X.IdealSheafData, I.sheaf.IsCoherent ∧ ¬ Subsingleton (Cohomology I.sheaf 1)) ∧
      ¬ IsAffine X := by
  intro X
  let s₀ : Spec (.of ℚ) ⟶ X :=
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℚ))) ≫
      projectiveLine.polynomialChartι ℚ 0
  let s₁ : Spec (.of ℚ) ⟶ X := projectiveLine.infinitySection ℚ
  have hs₀_over : s₀ ≫ (X ↘ Spec (.of ℚ)) = 𝟙 _ := by
    rw [Category.assoc, projectiveLine.polynomialChartι_over, ← Spec.map_comp,
      ← Spec.map_id (.of ℚ)]; congr 1; ext c; simp
  have : IsClosedImmersion s₀ := isClosedImmersion_of_comp_eq_id (X ↘ Spec (.of ℚ)) s₀ hs₀_over
  have hs_ne : s₀ default ≠ s₁ default := fun h ↦
    projectiveLine.infinitySection_notMem_range_polynomialChartι ℚ default (h ▸ ⟨_, rfl⟩)
  have hO_sub : Subsingleton (Cohomology (𝟙_ X.Modules) 1) :=
    ((cohomologyFunctor X 1).mapIso
      (InvertibleSheaf.trivialObjIsoUnit X)).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp
      (projectiveLine.subsingleton_cohomology_one_trivial ℚ)
  let I : X.IdealSheafData := s₀.ker ⊓ s₁.ker
  have hI_coh : I.sheaf.IsCoherent :=
    (Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType I.sheaf).mpr
      ⟨IdealSheafData.isQuasicoherent_sheaf I,
        IdealSheafData.isFiniteType_sheaf_of_isLocallyNoetherian I⟩
  have hI_H1 : ¬ Subsingleton (Cohomology I.sheaf 1) := by
    intro hsub
    have hsupp_sing (s : Spec (.of ℚ) ⟶ X) [IsClosedImmersion s] :
        (s.ker.support : Set X) = {s default} := by
      rw [s.support_ker, s.isClosedEmbedding.isClosed_range.closure_eq]
      exact Set.range_eq_singleton fun z ↦ congrArg s (Subsingleton.elim z _)
    have hs₀_supp := hsupp_sing s₀; have hs₁_supp := hsupp_sing s₁
    have hdisj : Disjoint (s₀.ker.support : Set X) s₁.ker.support := by
      rw [hs₀_supp, hs₁_supp, Set.disjoint_singleton]; exact hs_ne
    let U₀ := I.subschemeι ⁻¹ᵁ s₁.ker.support.compl
    let U₁ := I.subschemeι ⁻¹ᵁ s₀.ker.support.compl
    have hU_sup : U₀ ⊔ U₁ = ⊤ := eq_top_iff.mpr fun z _ ↦
      (em (I.subschemeι z ∈ s₁.ker.support)).elim
        (fun hz ↦ Opens.mem_sup.mpr (Or.inr fun h0 ↦ hdisj.le_bot ⟨h0, hz⟩))
        (fun hz ↦ Opens.mem_sup.mpr (Or.inl hz))
    have hU_inf : U₀ ⊓ U₁ = ⊥ := eq_bot_iff.mpr fun z ⟨hz0, hz1⟩ ↦ by
      have hzI : I.subschemeι z ∈ (I.support : Set X) := I.range_subschemeι ▸ ⟨z, rfl⟩
      have hI_inf : I.support = s₀.ker.support ⊔ s₁.ker.support := by
        rw [← IdealSheafData.support_radical I, IdealSheafData.radical_inf,
          ← IdealSheafData.radical_mul, IdealSheafData.support_radical, IdealSheafData.support_mul]
      rw [congrArg SetLike.coe hI_inf] at hzI; exact hzI.elim hz1 hz0
    let cov : Fin 2 → I.subscheme.Opens := ![U₀, U₁]
    let sec : ∀ i : Fin 2, Γ(I.subscheme, cov i) := Fin.cases 1 (fun _ ↦ 0)
    have hcomp_cov : TopCat.Presheaf.IsCompatible I.subscheme.presheaf cov sec := by
      have hsub_bot (W : I.subscheme.Opens) (hW : W = ⊥) : Subsingleton Γ(I.subscheme, W) :=
        hW ▸ ⟨fun _ _ ↦ I.subscheme.IsSheaf.section_ext fun _ hz ↦ False.elim hz⟩
      intro i j; fin_cases i <;> fin_cases j
      · rfl
      · exact @Subsingleton.elim _ (hsub_bot _ hU_inf) _ _
      · exact @Subsingleton.elim _ (hsub_bot _ (inf_comm U₀ U₁ ▸ hU_inf)) _ _
      · rfl
    obtain ⟨g0, hg0_eq, -⟩ := I.subscheme.sheaf.existsUnique_gluing' cov ⊤ (fun i ↦ homOfLE le_top)
      (hU_sup ▸ sup_le (le_iSup cov 0) (le_iSup cov 1)) sec hcomp_cov
    let g : Γ(I.subscheme, ⊤) := g0
    have hg_eq : ∀ i, I.subscheme.presheaf.map (homOfLE le_top : cov i ⟶ ⊤).op g = sec i := hg0_eq
    obtain ⟨f0, hf0⟩ := (TauCeti.AlgebraicGeometry.Scheme.Modules.sections_surjective
      I.shortExact_toPushforwardSubscheme hsub) (g : Γ((Modules.pushforward I.subschemeι).obj
        (SheafOfModules.unit I.subscheme.ringCatSheaf), ⊤))
    let f : Γ(X, ⊤) := f0
    obtain ⟨c, hc⟩ := (projectiveLine.bijective_baseRingToGlobalSections ℚ).2 f
    let j₀ := IsClosedImmersion.lift I.subschemeι s₀ (by rw [I.ker_subschemeι]; exact inf_le_left)
    let j₁ := IsClosedImmersion.lift I.subschemeι s₁ (by rw [I.ker_subschemeι]; exact inf_le_right)
    have hj₀_fac : j₀ ≫ I.subschemeι = s₀ := IsClosedImmersion.lift_fac _ _ _
    have hj₁_fac : j₁ ≫ I.subschemeι = s₁ := IsClosedImmersion.lift_fac _ _ _
    have hpull_res (j : Spec (.of ℚ) ⟶ I.subscheme) (U : I.subscheme.Opens) (hj : ⊤ ≤ j ⁻¹ᵁ U)
        (v : Γ(I.subscheme, U))
        (hgU : I.subscheme.presheaf.map (homOfLE le_top : U ⟶ ⊤).op g = v) :
        j.appTop g = (Spec (.of ℚ)).presheaf.map (homOfLE hj).op (j.app U v) := by
      have hnat := ConcreteCategory.congr_hom (j.naturality (homOfLE le_top : U ⟶ ⊤).op).symm g
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hgU] at hnat
      have hle : (homOfLE hj ≫ (Opens.map j.base).map (homOfLE le_top : U ⟶ ⊤).op.unop).op =
          𝟙 (op (⊤ : (Spec (.of ℚ)).Opens)) := Subsingleton.elim _ _
      rw [← hnat, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hle]
      change j.appTop g = ((Spec (.of ℚ)).presheaf.map (𝟙 (op ⊤))) (j.appTop g)
      rw [CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
    have hf_eq : I.subschemeι.appTop f = g := hf0
    have hval₀ : j₀.appTop (I.subschemeι.appTop f) = 1 := by
      have hj₀_U₀ : ⊤ ≤ j₀ ⁻¹ᵁ U₀ := fun z _ ↦ by
        change I.subschemeι (j₀ z) ∉ (s₁.ker.support : Set X)
        rw [← Scheme.Hom.comp_apply, hj₀_fac, hs₁_supp, Set.mem_singleton_iff,
          Subsingleton.elim z default]; exact hs_ne
      rw [hf_eq, hpull_res j₀ U₀ hj₀_U₀ 1 (hg_eq 0), map_one, map_one]
    have hval₁ : j₁.appTop (I.subschemeι.appTop f) = 0 := by
      have hj₁_U₁ : ⊤ ≤ j₁ ⁻¹ᵁ U₁ := fun z _ ↦ by
        change I.subschemeι (j₁ z) ∉ (s₀.ker.support : Set X)
        rw [← Scheme.Hom.comp_apply, hj₁_fac, hs₀_supp, Set.mem_singleton_iff,
          Subsingleton.elim z default]; exact hs_ne.symm
      rw [hf_eq, hpull_res j₁ U₁ hj₁_U₁ 0 (hg_eq 1), map_zero, map_zero]
    have hpull₀ : j₀.appTop (I.subschemeι.appTop f) = (Scheme.ΓSpecIso (.of ℚ)).inv c := by
      rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, hj₀_fac, ← hc,
        Modules.baseRingToGlobalSections_apply, ← ConcreteCategory.comp_apply,
        ← Scheme.Hom.comp_appTop, hs₀_over, Scheme.Hom.id_appTop, ConcreteCategory.id_apply]
    have hpull₁ : j₁.appTop (I.subschemeι.appTop f) = (Scheme.ΓSpecIso (.of ℚ)).inv c := by
      rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, hj₁_fac, ← hc,
        Modules.baseRingToGlobalSections_apply, ← ConcreteCategory.comp_apply,
        ← Scheme.Hom.comp_appTop, projectiveLine.infinitySection_over, Scheme.Hom.id_appTop,
        ConcreteCategory.id_apply]
    exact one_ne_zero ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℚ)).inv).1
      (by rw [map_one, map_zero, hval₀.symm.trans (hpull₀.trans (hpull₁.symm.trans hval₁))]))
  exact ⟨⟨s₀ default, s₁ default, hs_ne⟩, inferInstance, hO_sub, ⟨I, hI_coh, hI_H1⟩,
    fun haff ↦ hI_H1 ((isAffine_iff_forall_idealSheaf_cohomology_one_of_isNoetherian X).mp haff I)⟩
end ConcreteWitnesses
end AlgebraicGeometry.Scheme
end
