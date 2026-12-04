/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.DvrBundleDegree
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Regular.Free
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Extension.Basic
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.NonZeroDivisors
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint
import TauCeti.AlgebraicGeometry.SpecialFiber.Components
import TauCeti.AlgebraicGeometry.SpecialFiber.EffectiveCartier
import TauCeti.AlgebraicGeometry.SpecialFiber.Subscheme
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Degree
import TauCeti.AlgebraicGeometry.VectorBundle.Rank

/-!
# Langton's DVR subbundle extension for prestable curve families

Let `R` be a discrete valuation ring with fraction field `K` and residue field `k`, and let
`π : 𝒳 ⟶ Spec R` be a prestable curve family whose generic fiber `𝒳_η` and special fiber
`𝒳_0` are regular proper curves. Given a constant-rank vector bundle `ℰ` of rank `r` on `𝒳`
and a subbundle (monomorphism of fixed-rank vector bundles) `iη : Fη ↪ ℰ_η` of rank `s` on
`𝒳_η`, this module constructs the Langton saturation

  `ℱ := ker (ℰ ⟶ j_* (ℰ_η / Fη))`

along the open immersion `j : 𝒳_η ⟶ 𝒳` and proves:

1. `ℱ` is quasi-coherent of finite type on the Noetherian integral regular scheme `𝒳`, with
   `j^* ℱ ≅ Fη` carrying `j^* (ℱ ↪ ℰ)` to `iη`.
2. Every stalk `ℱ_x` is flat (in fact free) over `𝒪_{𝒳, x}`: away from the special fiber
   `ℱ` matches the vector bundle `Fη`, while at every special-fiber point `x = i(y)` the
   uniformizer `ϖ` is regular on `(j_* (ℰ_η / Fη))_x`, so `ℱ_x / ϖ ℱ_x` injects into the
   free module `ℰ_x / ϖ ℰ_x` over the PID `𝒪_{𝒳, x} / (ϖ) ≃ 𝒪_{𝒳_0, y}`, whence
   `ℱ_x` is free by `Module.free_quotSMulTop_iff_free`.
3. Thus `ℱ` is a rank-`s` vector bundle on `𝒳`, its restriction `i^* ℱ ⟶ i^* ℰ` to the
   special fiber remains a monomorphism (checked on affine charts via
   `pullbackSectionsEquiv`), and flat invariance of degree
   (`vectorBundleDegree_genericFiber_eq_specialFiber`) yields `deg(Fη) = deg(i^* ℱ) - 0`.

## Main declarations

* `TauCeti.AlgebraicGeometry.langton_saturation`: Langton's DVR subbundle saturation theorem
  constructing a constant-rank-`s` locally free subsheaf `iℱ : ℱ ↪ ℰ` on `𝒳` whose generic-fiber
  pullback matches `iη : Fη ↪ ℰ_η`, whose special-fiber pullback `i^* ℱ ⟶ i^* ℰ` remains a
  monomorphism, and whose degrees satisfy `deg_K(Fη) = deg_κ(i^* ℱ)` (zero saturation defect).
* `TauCeti.AlgebraicGeometry.langton_dvr_subbundle_extension_aux`: Langton's DVR subbundle
  extension (explicit `Over` version) giving flat degree invariance for `ℰ` and special-fiber
  subbundle extension for every rank-`s` subbundle `Fη ↪ ℰ_η` (`0 < s < r`), derived as a
  corollary of `langton_saturation` with `c = 0`.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
open scoped Pointwise TensorProduct

noncomputable section

universe u

namespace TauCeti.AlgebraicGeometry

/-! ### Section 1: Elementary local algebra for DVR saturation -/

/-- If `0 → F →[f] E →[g] Q` is exact with `f` injective and `p` regular on `Q`, then any
element of `F` whose image lies in `p • E` already lies in `p • F`. -/
private lemma mem_smul_top_of_map_mem
    {A : Type u} [CommRing A] (p : A)
    {F E Q : Type u} [AddCommGroup F] [Module A F]
    [AddCommGroup E] [Module A E] [AddCommGroup Q] [Module A Q]
    (f : F →ₗ[A] E) (g : E →ₗ[A] Q)
    (hf : Function.Injective f) (hex : Function.Exact f g)
    (hQ : IsSMulRegular Q p) {x : F}
    (hx : f x ∈ p • (⊤ : Submodule A E)) :
    x ∈ p • (⊤ : Submodule A F) := by
  rcases (Submodule.mem_smul_pointwise_iff_exists (f x) p ⊤).mp hx with ⟨e, -, he⟩
  have hge : g e = 0 := by
    apply hQ
    change p • g e = p • (0 : Q)
    rw [smul_zero, ← _root_.map_smul, he]
    exact (hex (f x)).mpr ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := (hex e).mp hge
  have hxy : x = p • y := hf (by rw [_root_.map_smul, hy, he])
  exact (Submodule.mem_smul_pointwise_iff_exists x p ⊤).mpr ⟨y, trivial, hxy.symm⟩

/-- Under the same hypotheses, reducing `f : F →ₗ[A] E` modulo `p` yields an injective map
`QuotSMulTop p F → QuotSMulTop p E`. -/
private lemma quotSMulTop_map_injective
    {A : Type u} [CommRing A] (p : A)
    {F E Q : Type u} [AddCommGroup F] [Module A F]
    [AddCommGroup E] [Module A E] [AddCommGroup Q] [Module A Q]
    (f : F →ₗ[A] E) (g : E →ₗ[A] Q)
    (hf : Function.Injective f) (hex : Function.Exact f g)
    (hQ : IsSMulRegular Q p) :
    Function.Injective (QuotSMulTop.map p f) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [QuotSMulTop.map_apply_mk, Submodule.Quotient.mk_eq_zero] at hq
  rw [Submodule.Quotient.mk_eq_zero]
  exact mem_smul_top_of_map_mem p f g hf hex hQ hq

/-- If `φ : A →+* B` is surjective with kernel `(p)`, and `0 → F →[f] E →[g] Q` is exact
with `f` injective and `p` regular on `Q`, then `B ⊗[A] F → B ⊗[A] E` is injective. -/
private lemma baseChange_injective_of_surjective_ker_span
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (p : A) (hsurj : Function.Surjective (algebraMap A B))
    (hker : RingHom.ker (algebraMap A B) = Ideal.span {p})
    {F E Q : Type u} [AddCommGroup F] [Module A F]
    [AddCommGroup E] [Module A E] [AddCommGroup Q] [Module A Q]
    (f : F →ₗ[A] E) (g : E →ₗ[A] Q)
    (hf : Function.Injective f) (hex : Function.Exact f g)
    (hQ : IsSMulRegular Q p) :
    Function.Injective (f.baseChange B) := by
  let eRing : (A ⧸ Ideal.span {p}) ≃+* B :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  let eAlg : (A ⧸ Ideal.span {p}) ≃ₐ[A] B :=
    AlgEquiv.ofRingEquiv (f := eRing) fun a ↦ by
      change eRing (Ideal.Quotient.mk (Ideal.span {p}) a) = algebraMap A B a
      rfl
  let eF : QuotSMulTop p F ≃ₗ[A] B ⊗[A] F :=
    (QuotSMulTop.equivQuotTensor p F).trans
      (TensorProduct.congr eAlg.toLinearEquiv (LinearEquiv.refl A F))
  let eE : QuotSMulTop p E ≃ₗ[A] B ⊗[A] E :=
    (QuotSMulTop.equivQuotTensor p E).trans
      (TensorProduct.congr eAlg.toLinearEquiv (LinearEquiv.refl A E))
  have hcomm : ∀ q : QuotSMulTop p F, f.baseChange B (eF q) = eE (QuotSMulTop.map p f q) := by
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hF1 : eF (Submodule.Quotient.mk x) = (1 : B) ⊗ₜ[A] x := by
      change TensorProduct.congr eAlg.toLinearEquiv (LinearEquiv.refl A F)
          ((QuotSMulTop.equivQuotTensor p F) (Submodule.Quotient.mk x)) = (1 : B) ⊗ₜ[A] x
      have hqt : QuotSMulTop.equivQuotTensor p F (Submodule.Quotient.mk x) =
          (1 : A ⧸ Ideal.span {p}) ⊗ₜ[A] x := rfl
      rw [hqt, TensorProduct.congr_tmul, AlgEquiv.toLinearEquiv_apply, map_one,
        LinearEquiv.refl_apply]
    have hE1 : eE (Submodule.Quotient.mk (f x)) = (1 : B) ⊗ₜ[A] f x := by
      change TensorProduct.congr eAlg.toLinearEquiv (LinearEquiv.refl A E)
          ((QuotSMulTop.equivQuotTensor p E) (Submodule.Quotient.mk (f x))) = (1 : B) ⊗ₜ[A] f x
      have hqt : QuotSMulTop.equivQuotTensor p E (Submodule.Quotient.mk (f x)) =
          (1 : A ⧸ Ideal.span {p}) ⊗ₜ[A] f x := rfl
      rw [hqt, TensorProduct.congr_tmul, AlgEquiv.toLinearEquiv_apply, map_one,
        LinearEquiv.refl_apply]
    rw [QuotSMulTop.map_apply_mk, hF1, hE1, LinearMap.baseChange_tmul]
  intro z₁ z₂ hz
  apply eF.symm.injective
  apply quotSMulTop_map_injective p f g hf hex hQ
  apply eE.injective
  rw [← hcomm, ← hcomm, eF.apply_symm_apply, eF.apply_symm_apply, hz]

/-- **Local freeness criterion for DVR saturation**: over a Noetherian local ring `(A, 𝔪)` with
a regular element `p ∈ 𝔪` such that `A / (p)` is a PID, if `0 → F →[f] E →[g] Q` is exact
with `F` finite, `E` free, `f` injective, and `p` regular on `Q`, then `F` is free over `A`. -/
private lemma free_of_exact_isSMulRegular_local
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (p : A) (hp_mem : p ∈ IsLocalRing.maximalIdeal A) (hp_reg : IsSMulRegular A p)
    [IsDomain (A ⧸ Ideal.span {p})] [IsPrincipalIdealRing (A ⧸ Ideal.span {p})]
    {F E Q : Type u} [AddCommGroup F] [Module A F] [Module.Finite A F]
    [AddCommGroup E] [Module A E] [Module.Free A E]
    [AddCommGroup Q] [Module A Q]
    (f : F →ₗ[A] E) (g : E →ₗ[A] Q)
    (hf : Function.Injective f) (hex : Function.Exact f g)
    (hQ : IsSMulRegular Q p) :
    Module.Free A F := by
  have : Module.FinitePresentation A F := Module.finitePresentation_of_finite A F
  have hp_jac : p ∈ Ring.jacobson A := by
    rwa [IsLocalRing.ringJacobson_eq_maximalIdeal]
  have hE_reg : IsSMulRegular E p := by
    let b := Module.Free.chooseBasis A E
    intro e₁ e₂ he
    apply b.repr.injective
    ext k
    have hk := congrArg (fun v ↦ b.repr v k) he
    simp only [_root_.map_smul, Finsupp.coe_smul, Pi.smul_apply] at hk
    exact hp_reg hk
  have hF_reg : IsSMulRegular F p := by
    intro x₁ x₂ hx
    apply hf
    apply hE_reg
    change p • f x₁ = p • f x₂
    rw [← _root_.map_smul, ← _root_.map_smul]
    exact congrArg f hx
  let fBar : QuotSMulTop p F →ₗ[A ⧸ Ideal.span {p}] QuotSMulTop p E :=
    (QuotSMulTop.map p f).extendScalarsOfSurjective Ideal.Quotient.mk_surjective
  have hfBar_inj : Function.Injective fBar := quotSMulTop_map_injective p f g hf hex hQ
  have : Module.Free (A ⧸ Ideal.span {p}) (QuotSMulTop p E) := inferInstance
  have : Module.IsTorsionFree (A ⧸ Ideal.span {p}) (QuotSMulTop p E) := inferInstance
  have : Module.IsTorsionFree (A ⧸ Ideal.span {p}) (QuotSMulTop p F) :=
    hfBar_inj.moduleIsTorsionFree fBar (fun r x ↦ _root_.map_smul fBar r x)
  have : Module.Finite A (QuotSMulTop p F) :=
    Module.Finite.of_surjective (Submodule.mkQ (p • (⊤ : Submodule A F)))
      (Submodule.mkQ_surjective _)
  have : Module.Finite (A ⧸ Ideal.span {p}) (QuotSMulTop p F) :=
    Module.Finite.of_restrictScalars_finite A (A ⧸ Ideal.span {p}) (QuotSMulTop p F)
  have hFreeQ : Module.Free (A ⧸ Ideal.span {p}) (QuotSMulTop p F) :=
    Module.free_of_finite_type_torsion_free'
  exact (Module.free_quotSMulTop_iff_free A F hp_jac hF_reg).mp hFreeQ

/-! ### Section 2: Stalk and section exactness for kernels of module sheaves -/

/-- Evaluating a kernel morphism `kernel.ι φ` on sections over an open `U` gives an exact sequence
`0 → Γ(kernel φ, U) → Γ(M, U) → Γ(N, U)`. -/
private lemma sections_exact_kernel_ι {X : Scheme.{u}} {M N : X.Modules}
    (φ : M ⟶ N) (U : X.Opens) :
    Function.Exact (((sectionsFunctor U).map (kernel.ι φ)).hom)
      (((sectionsFunctor U).map φ).hom) := by
  let M' : SheafOfModules X.ringCatSheaf := M
  let N' : SheafOfModules X.ringCatSheaf := N
  let φ' : M' ⟶ N' := φ
  let e : (sectionsFunctor U).obj (kernel φ) ≅ kernel ((sectionsFunctor U).map φ) :=
    PreservesKernel.iso (SheafOfModules.evaluation X.ringCatSheaf (op U)) φ'
  have hcomm : e.inv ≫ (sectionsFunctor U).map (kernel.ι φ) =
      kernel.ι ((sectionsFunctor U).map φ) := by
    rw [Iso.inv_comp_eq]
    have h1 : (PreservesKernel.iso (SheafOfModules.evaluation X.ringCatSheaf (op U)) φ').hom ≫
        kernel.ι ((SheafOfModules.evaluation X.ringCatSheaf (op U)).map φ') =
        (SheafOfModules.evaluation X.ringCatSheaf (op U)).map (kernel.ι φ') := by
      rw [PreservesKernel.iso_hom, kernelComparison_comp_ι]
    exact h1.symm
  have hSC : (ShortComplex.mk (kernel.ι ((sectionsFunctor U).map φ))
      ((sectionsFunctor U).map φ) (kernel.condition _)).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
  have hexK : Function.Exact (kernel.ι ((sectionsFunctor U).map φ)).hom
      ((sectionsFunctor U).map φ).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hSC
  intro y
  rw [hexK y]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨e.inv.hom a, ?_⟩
    exact ConcreteCategory.congr_hom hcomm a
  · rintro ⟨b, rfl⟩
    refine ⟨e.hom.hom b, ?_⟩
    have hpt := ConcreteCategory.congr_hom hcomm (e.hom.hom b)
    have hid := ConcreteCategory.congr_hom e.hom_inv_id b
    change ((sectionsFunctor U).map (kernel.ι φ)).hom (e.inv.hom (e.hom.hom b)) = _ at hpt
    change e.inv.hom (e.hom.hom b) = b at hid
    rw [hid] at hpt
    exact hpt.symm

/-- Localization preserves `IsSMulRegular` for a quasicoherent module sheaf. -/
private lemma isSMulRegular_stalk_of_sections {X : Scheme.{u}} (M : X.Modules)
    [M.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hxU : x ∈ U)
    {r : Γ(X, U)} (hr : IsSMulRegular Γ(M, U) r) :
    IsSMulRegular (M.presheaf.stalk x) (X.presheaf.germ U x hxU r) := by
  let S := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxU⟩
  let := M.moduleSectionStalk ⟨x, hxU⟩
  let := M.isScalarTower_sectionStalk ⟨x, hxU⟩
  have : IsLocalization S (X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hxU⟩
  have hloc : IsLocalizedModule S (M.germₗ ⟨x, hxU⟩) :=
    M.isLocalizedModule_germₗ ⟨x, hxU⟩ hU
  intro z₁ z₂ hz
  change X.presheaf.germ U x hxU r • z₁ = X.presheaf.germ U x hxU r • z₂ at hz
  have hsub : X.presheaf.germ U x hxU r • (z₁ - z₂) = 0 := by
    rw [smul_sub, hz, sub_self]
  obtain ⟨⟨m, s⟩, hms⟩ := IsLocalizedModule.surj S (M.germₗ ⟨x, hxU⟩) (z₁ - z₂)
  dsimp only at hms
  have hzero : M.germₗ ⟨x, hxU⟩ (r • m) = 0 := by
    rw [_root_.map_smul, ← hms, smul_comm]
    change s • (X.presheaf.germ U x hxU r • (z₁ - z₂)) = 0
    rw [hsub, smul_zero]
  have hzero' : M.germₗ ⟨x, hxU⟩ (r • m) = M.germₗ ⟨x, hxU⟩ 0 := by
    rw [hzero, map_zero]
  obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_iff_exists S (M.germₗ ⟨x, hxU⟩)).mp hzero'
  rw [smul_zero] at ht
  have htm : t • m = 0 := by
    apply hr
    change r • (t • m) = r • (0 : Γ(M, U))
    rw [smul_zero, Submonoid.smul_def, smul_comm, ← Submonoid.smul_def]
    exact ht
  have hts : ((t * s : S) : Γ(X, U)) • (z₁ - z₂) = 0 := by
    rw [Submonoid.coe_mul, mul_smul, ← Submonoid.smul_def s, hms, ← _root_.map_smul,
      ← Submonoid.smul_def t, htm, map_zero]
  have hunit : IsUnit (algebraMap Γ(X, U) (X.presheaf.stalk x) (t * s : S)) :=
    IsLocalization.map_units (X.presheaf.stalk x) (t * s)
  obtain ⟨u, hu⟩ := hunit
  have huz : u • (z₁ - z₂) = 0 := by
    rw [Units.smul_def, hu]
    exact hts
  have hdiff : z₁ - z₂ = 0 := by
    simpa only [inv_smul_smul, smul_zero] using congrArg (u⁻¹ • ·) huz
  exact sub_eq_zero.mp hdiff

/-- Localization preserves `IsSMulRegular` for the structure sheaf of a scheme. -/
private lemma isSMulRegular_stalk_ring_of_sections {X : Scheme.{u}}
    {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hxU : x ∈ U)
    {r : Γ(X, U)} (hr : IsSMulRegular Γ(X, U) r) :
    IsSMulRegular (X.presheaf.stalk x) (X.presheaf.germ U x hxU r) := by
  let S := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxU⟩
  have : IsLocalization S (X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hxU⟩
  intro z₁ z₂ hz
  change X.presheaf.germ U x hxU r • z₁ = X.presheaf.germ U x hxU r • z₂ at hz
  have hsub : algebraMap Γ(X, U) (X.presheaf.stalk x) r * (z₁ - z₂) = 0 := by
    change X.presheaf.germ U x hxU r * (z₁ - z₂) = 0
    rw [mul_sub, ← smul_eq_mul, ← smul_eq_mul, hz, sub_self]
  obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj S (z₁ - z₂)
  dsimp only at has
  have hzero : algebraMap Γ(X, U) (X.presheaf.stalk x) (r * a) =
      algebraMap Γ(X, U) (X.presheaf.stalk x) 0 := by
    rw [map_mul, map_zero, ← has]
    calc
      algebraMap Γ(X, U) (X.presheaf.stalk x) r *
          ((z₁ - z₂) * algebraMap Γ(X, U) (X.presheaf.stalk x) ↑s)
        = (algebraMap Γ(X, U) (X.presheaf.stalk x) r * (z₁ - z₂)) *
            algebraMap Γ(X, U) (X.presheaf.stalk x) ↑s := by ring
      _ = 0 := by rw [hsub, zero_mul]
  obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists S (X.presheaf.stalk x)).mp hzero
  rw [mul_zero] at ht
  have hta : (t : Γ(X, U)) * a = 0 := by
    apply hr
    change r • ((t : Γ(X, U)) * a) = r • (0 : Γ(X, U))
    rw [smul_zero, smul_eq_mul, ← mul_assoc, mul_comm r (t : Γ(X, U)), mul_assoc]
    exact ht
  have hts : (z₁ - z₂) * algebraMap Γ(X, U) (X.presheaf.stalk x) (t * s : S) = 0 := by
    rw [Submonoid.coe_mul, map_mul]
    calc
      (z₁ - z₂) * (algebraMap Γ(X, U) (X.presheaf.stalk x) ↑t *
          algebraMap Γ(X, U) (X.presheaf.stalk x) ↑s)
        = algebraMap Γ(X, U) (X.presheaf.stalk x) ↑t *
            ((z₁ - z₂) * algebraMap Γ(X, U) (X.presheaf.stalk x) ↑s) := by ring
      _ = algebraMap Γ(X, U) (X.presheaf.stalk x) (↑t * a) := by rw [has, map_mul]
      _ = 0 := by rw [hta, map_zero]
  obtain ⟨u, hu⟩ := IsLocalization.map_units (X.presheaf.stalk x) (t * s)
  rw [← hu] at hts
  have hdiff : z₁ - z₂ = 0 := by
    simpa only [mul_assoc, Units.mul_inv, mul_one, zero_mul] using
      congrArg (· * (↑u⁻¹ : X.presheaf.stalk x)) hts
  exact sub_eq_zero.mp hdiff

/-- On an affine open `U ∋ x`, localization sends the exact sequence
`0 → Γ(kernel φ, U) → Γ(M, U) → Γ(N, U)` of quasicoherent sheaves to an exact sequence
`0 → (kernel φ)_x → M_x → N_x` on stalks with injective first map. -/
private lemma stalkMap_injective_and_exact_kernel {X : Scheme.{u}} {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N)
    {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hxU : x ∈ U) :
    Function.Injective (modStalkMap (kernel.ι φ) x) ∧
      Function.Exact (modStalkMap (kernel.ι φ) x) (modStalkMap φ x) := by
  have : (kernel φ).IsQuasicoherent := inferInstance
  let S := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxU⟩
  let := (kernel φ).moduleSectionStalk ⟨x, hxU⟩
  let := M.moduleSectionStalk ⟨x, hxU⟩
  let := N.moduleSectionStalk ⟨x, hxU⟩
  let := (kernel φ).isScalarTower_sectionStalk ⟨x, hxU⟩
  let := M.isScalarTower_sectionStalk ⟨x, hxU⟩
  let := N.isScalarTower_sectionStalk ⟨x, hxU⟩
  have : IsLocalization S (X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hxU⟩
  have hlocK : IsLocalizedModule S ((kernel φ).germₗ ⟨x, hxU⟩) :=
    (kernel φ).isLocalizedModule_germₗ ⟨x, hxU⟩ hU
  have hlocM : IsLocalizedModule S (M.germₗ ⟨x, hxU⟩) :=
    M.isLocalizedModule_germₗ ⟨x, hxU⟩ hU
  have hlocN : IsLocalizedModule S (N.germₗ ⟨x, hxU⟩) :=
    N.isLocalizedModule_germₗ ⟨x, hxU⟩ hU
  have hinjU : Function.Injective (((sectionsFunctor U).map (kernel.ι φ)).hom) :=
    sectionsFunctor_map_injective_of_mono (kernel.ι φ) U
  have hexU : Function.Exact (((sectionsFunctor U).map (kernel.ι φ)).hom)
      (((sectionsFunctor U).map φ).hom) :=
    sections_exact_kernel_ι φ U
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨m, s⟩, hms⟩ := IsLocalizedModule.surj S ((kernel φ).germₗ ⟨x, hxU⟩) z
    dsimp only at hms
    have hgm : M.germₗ ⟨x, hxU⟩ ((kernel.ι φ).app U m) = M.germₗ ⟨x, hxU⟩ 0 := by
      rw [map_zero, Scheme.Modules.germₗ_apply, ← modStalkMap_germ (kernel.ι φ) U x hxU m]
      rw [← (kernel φ).germₗ_apply ⟨x, hxU⟩ m, ← hms, Submonoid.smul_def,
        ← algebraMap_smul (X.presheaf.stalk x) (s : Γ(X, U)) z, _root_.map_smul, hz, smul_zero]
    obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_iff_exists S (M.germₗ ⟨x, hxU⟩)).mp hgm
    rw [smul_zero, Submonoid.smul_def] at ht
    have htm : t • m = 0 := by
      apply hinjU
      exact ((((sectionsFunctor U).map (kernel.ι φ)).hom.map_smul (t : Γ(X, U)) m).trans
        ht).trans (_root_.map_zero _).symm
    have hts : ((t * s : S) : Γ(X, U)) • z = 0 := by
      rw [Submonoid.coe_mul, mul_smul, ← Submonoid.smul_def s, hms, ← _root_.map_smul,
        ← Submonoid.smul_def t, htm, map_zero]
    obtain ⟨u, hu⟩ := IsLocalization.map_units (X.presheaf.stalk x) (t * s)
    have huz : u • z = 0 := by
      rw [Units.smul_def, hu]
      exact hts
    simpa only [inv_smul_smul, smul_zero] using congrArg (u⁻¹ • ·) huz
  · intro e
    constructor
    · intro he
      obtain ⟨⟨m, s⟩, hms⟩ := IsLocalizedModule.surj S (M.germₗ ⟨x, hxU⟩) e
      dsimp only at hms
      have hgn : N.germₗ ⟨x, hxU⟩ (φ.app U m) = N.germₗ ⟨x, hxU⟩ 0 := by
        rw [map_zero, Scheme.Modules.germₗ_apply, ← modStalkMap_germ φ U x hxU m]
        rw [← M.germₗ_apply ⟨x, hxU⟩ m, ← hms, Submonoid.smul_def,
          ← algebraMap_smul (X.presheaf.stalk x) (s : Γ(X, U)) e, _root_.map_smul, he, smul_zero]
      obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_iff_exists S (N.germₗ ⟨x, hxU⟩)).mp hgn
      rw [smul_zero, Submonoid.smul_def] at ht
      have hφtm : ((sectionsFunctor U).map φ).hom ((t : Γ(X, U)) • m) = 0 :=
        (((sectionsFunctor U).map φ).hom.map_smul (t : Γ(X, U)) m).trans ht
      obtain ⟨a, ha⟩ := (hexU ((t : Γ(X, U)) • m)).mp hφtm
      let a' : Γ(kernel φ, U) := a
      change (kernel.ι φ).app U a' = (t : Γ(X, U)) • m at ha
      obtain ⟨u, hu⟩ := IsLocalization.map_units (X.presheaf.stalk x) (t * s)
      refine ⟨u⁻¹ • (kernel φ).germₗ ⟨x, hxU⟩ a', ?_⟩
      have hEq : u • modStalkMap (kernel.ι φ) x
          (u⁻¹ • (kernel φ).germₗ ⟨x, hxU⟩ a') = u • e := by
        rw [Units.smul_def, Units.smul_def, _root_.map_smul, ← mul_smul, Units.mul_inv, one_smul]
        rw [(kernel φ).germₗ_apply ⟨x, hxU⟩ a', modStalkMap_germ (kernel.ι φ) U x hxU a']
        rw [← M.germₗ_apply ⟨x, hxU⟩ ((kernel.ι φ).app U a'), ha, Units.smul_def, hu]
        change M.germₗ ⟨x, hxU⟩ ((t : Γ(X, U)) • m) = ((t * s : S) : Γ(X, U)) • e
        rw [_root_.map_smul, Submonoid.coe_mul, mul_smul, ← Submonoid.smul_def s, hms]
      simpa only [inv_smul_smul] using congrArg (u⁻¹ • ·) hEq
    · rintro ⟨z, rfl⟩
      rw [← modStalkMap_comp (kernel.ι φ) φ x, kernel.condition]
      obtain ⟨⟨m, s⟩, hms⟩ := IsLocalizedModule.surj S ((kernel φ).germₗ ⟨x, hxU⟩) z
      dsimp only at hms
      obtain ⟨u, hu⟩ := IsLocalization.map_units (X.presheaf.stalk x) s
      have h0 : u • modStalkMap (0 : kernel φ ⟶ N) x z = 0 := by
        rw [Units.smul_def, hu, ← _root_.map_smul]
        change modStalkMap (0 : kernel φ ⟶ N) x (s • z) = 0
        rw [hms, Scheme.Modules.germₗ_apply, modStalkMap_germ (0 : kernel φ ⟶ N) U x hxU m]
        change N.presheaf.germ U x hxU 0 = 0
        exact map_zero _
      simpa only [inv_smul_smul, smul_zero] using congrArg (u⁻¹ • ·) h0

/-! ### Section 3: Special-fiber stalk quotient and affine monomorphism criterion -/

/-- For a uniformizer `ϖ` of the DVR `R`, the stalk `𝒪_{𝒳, i(y)} / (ϖ)` is isomorphic to
`𝒪_{𝒳_0, y}`, and `ϖ` lies in the maximal ideal of `𝒪_{𝒳, i(y)}`. -/
private lemma specialFiber_stalkQuotientEquiv
    (R : CommRingCat.{u}) [IsDomain R] [IsDiscreteValuationRing R]
    {𝒳 : Scheme.{u}} (π : 𝒳 ⟶ Spec R)
    {ϖ : R} (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ})
    (y : (specialFiber R π).left) :
    let ϖX : Γ(𝒳, ⊤) := π.appTop ((Scheme.ΓSpecIso R).inv ϖ)
    let p : 𝒳.presheaf.stalk ((specialFiberι R π).base y) :=
      𝒳.presheaf.germ ⊤ ((specialFiberι R π).base y) trivial ϖX
    p ∈ IsLocalRing.maximalIdeal (𝒳.presheaf.stalk ((specialFiberι R π).base y)) ∧
      Nonempty ((𝒳.presheaf.stalk ((specialFiberι R π).base y) ⧸ Ideal.span {p}) ≃+*
        (specialFiber R π).left.presheaf.stalk y) := by
  intro ϖX p
  let i := specialFiberι R π
  let X₀ := (specialFiber R π).left
  have : IsClosedImmersion i := TauCeti.isClosedImmersion_specialFiberι R π
  obtain ⟨_, ⟨U, hU_aff, rfl⟩, hxU, -⟩ := 𝒳.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (i.base y)) isOpen_univ
  have hV : IsAffineOpen (i ⁻¹ᵁ U) := hU_aff.preimage i
  have hyV : y ∈ i ⁻¹ᵁ U := hxU
  let ϖU : Γ(𝒳, U) := 𝒳.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ϖX
  have hp_eq : 𝒳.presheaf.germ U (i.base y) hxU ϖU = p := by
    exact TopCat.Presheaf.germ_res_apply 𝒳.presheaf (homOfLE (le_top : U ≤ ⊤))
      (i.base y) hxU ϖX
  let f : Γ(𝒳, U) →+* Γ(X₀, i ⁻¹ᵁ U) := (i.app U).hom
  have hf_surj : Function.Surjective f := i.app_surjective U hU_aff
  have hf_ker : RingHom.ker f = Ideal.span {ϖU} := by
    rw [← i.ker_apply ⟨U, hU_aff⟩, TauCeti.ker_specialFiberι_eq_ofIdealTop_span π hϖ,
      Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton]
  let φ : 𝒳.presheaf.stalk (i.base y) →+* X₀.presheaf.stalk y := (i.stalkMap y).hom
  have hφ_germ (a : Γ(𝒳, U)) :
      φ (𝒳.presheaf.germ U (i.base y) hxU a) =
        X₀.presheaf.germ (i ⁻¹ᵁ U) y hyV (f a) :=
    i.germ_stalkMap_apply U y hxU a
  let P := (hU_aff.primeIdealOf ⟨i.base y, hxU⟩).asIdeal
  let Q := (hV.primeIdealOf ⟨y, hyV⟩).asIdeal
  let := TopCat.Presheaf.algebra_section_stalk 𝒳.presheaf ⟨i.base y, hxU⟩
  let := TopCat.Presheaf.algebra_section_stalk X₀.presheaf ⟨y, hyV⟩
  have : IsLocalization P.primeCompl (𝒳.presheaf.stalk (i.base y)) :=
    hU_aff.isLocalization_stalk ⟨i.base y, hxU⟩
  have : IsLocalization Q.primeCompl (X₀.presheaf.stalk y) :=
    hV.isLocalization_stalk ⟨y, hyV⟩
  have hφ_surj : Function.Surjective φ := by
    intro z
    obtain ⟨⟨b, s⟩, hzs⟩ := IsLocalization.surj Q.primeCompl z
    dsimp only at hzs
    obtain ⟨a, rfl⟩ := hf_surj b
    obtain ⟨t, ht⟩ := hf_surj (s : Γ(X₀, i ⁻¹ᵁ U))
    have hs_unit : IsUnit (X₀.presheaf.germ (i ⁻¹ᵁ U) y hyV (s : Γ(X₀, i ⁻¹ᵁ U))) :=
      IsLocalization.map_units (X₀.presheaf.stalk y) s
    have ht_unit : IsUnit (𝒳.presheaf.germ U (i.base y) hxU t) :=
      IsLocalHom.map_nonunit (f := φ) _ (by rwa [hφ_germ, ht])
    obtain ⟨u, hu⟩ := ht_unit
    refine ⟨𝒳.presheaf.germ U (i.base y) hxU a * (↑u⁻¹ : 𝒳.presheaf.stalk (i.base y)), ?_⟩
    obtain ⟨v, hv⟩ := hs_unit
    have hv_eq : φ (u : 𝒳.presheaf.stalk (i.base y)) = (v : X₀.presheaf.stalk y) := by
      rw [hu, hφ_germ, ht, hv]
    have hmul : φ (𝒳.presheaf.germ U (i.base y) hxU a * (↑u⁻¹ : 𝒳.presheaf.stalk (i.base y))) *
        (v : _) = z * (v : _) := by
      rw [map_mul, mul_assoc, ← hv_eq, ← map_mul, Units.inv_mul, map_one, mul_one,
        hφ_germ, hv_eq, hv]
      exact hzs.symm
    simpa only [mul_assoc, Units.mul_inv, mul_one] using
      congrArg (· * (↑v⁻¹ : X₀.presheaf.stalk y)) hmul
  have hφ_ker : RingHom.ker φ = Ideal.span {p} := by
    apply le_antisymm
    · intro z hz
      rw [RingHom.mem_ker] at hz
      obtain ⟨⟨a, t⟩, hzt⟩ := IsLocalization.surj P.primeCompl z
      dsimp only at hzt
      have hfa : algebraMap Γ(X₀, i ⁻¹ᵁ U) (X₀.presheaf.stalk y) (f a) =
          algebraMap Γ(X₀, i ⁻¹ᵁ U) (X₀.presheaf.stalk y) 0 := by
        rw [map_zero]
        change X₀.presheaf.germ (i ⁻¹ᵁ U) y hyV (f a) = 0
        rw [← hφ_germ]
        change φ (algebraMap Γ(𝒳, U) (𝒳.presheaf.stalk (i.base y)) a) = 0
        rw [← hzt, map_mul, hz, zero_mul]
      obtain ⟨s, hs⟩ :=
        (IsLocalization.eq_iff_exists Q.primeCompl (X₀.presheaf.stalk y)).mp hfa
      rw [mul_zero] at hs
      obtain ⟨w, hw⟩ := hf_surj (s : Γ(X₀, i ⁻¹ᵁ U))
      have hw_unit : IsUnit (𝒳.presheaf.germ U (i.base y) hxU w) :=
        IsLocalHom.map_nonunit (f := φ) _ (by
          rw [hφ_germ, hw]
          exact IsLocalization.map_units (X₀.presheaf.stalk y) s)
      have hwa : w * a ∈ RingHom.ker f := by
        rw [RingHom.mem_ker, map_mul, hw, hs]
      rw [hf_ker, Ideal.mem_span_singleton] at hwa
      obtain ⟨r, hr⟩ := hwa
      obtain ⟨u₁, hu₁⟩ := hw_unit
      obtain ⟨u₂, hu₂⟩ := IsLocalization.map_units (𝒳.presheaf.stalk (i.base y)) t
      rw [Ideal.mem_span_singleton, ← hp_eq]
      refine ⟨𝒳.presheaf.germ U (i.base y) hxU r *
          (↑u₁⁻¹ : 𝒳.presheaf.stalk (i.base y)) * (↑u₂⁻¹ : 𝒳.presheaf.stalk (i.base y)), ?_⟩
      have hprod : (u₁ : 𝒳.presheaf.stalk (i.base y)) *
          (z * (u₂ : 𝒳.presheaf.stalk (i.base y))) =
          𝒳.presheaf.germ U (i.base y) hxU ϖU * 𝒳.presheaf.germ U (i.base y) hxU r := by
        rw [hu₁, hu₂]
        change 𝒳.presheaf.germ U (i.base y) hxU w *
            (z * algebraMap Γ(𝒳, U) (𝒳.presheaf.stalk (i.base y)) t) = _
        rw [hzt]
        change 𝒳.presheaf.germ U (i.base y) hxU w * 𝒳.presheaf.germ U (i.base y) hxU a = _
        rw [← map_mul, hr, map_mul]
      have h1 := congrArg (fun q ↦ (↑u₁⁻¹ : 𝒳.presheaf.stalk (i.base y)) * q *
          (↑u₂⁻¹ : 𝒳.presheaf.stalk (i.base y))) hprod
      have hL : (↑u₁⁻¹ : 𝒳.presheaf.stalk (i.base y)) *
          ((u₁ : 𝒳.presheaf.stalk (i.base y)) * (z * (u₂ : 𝒳.presheaf.stalk (i.base y)))) *
          (↑u₂⁻¹ : 𝒳.presheaf.stalk (i.base y)) = z := by
        rw [← mul_assoc, Units.inv_mul, one_mul, mul_assoc, Units.mul_inv, mul_one]
      rw [hL] at h1
      rw [h1]
      ring
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, ← hp_eq, hφ_germ]
      have hϖ_ker : f ϖU = 0 := by
        rw [← RingHom.mem_ker, hf_ker]
        exact Ideal.mem_span_singleton_self ϖU
      rw [hϖ_ker, map_zero]
  have hp_mem : p ∈ IsLocalRing.maximalIdeal (𝒳.presheaf.stalk (i.base y)) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hunit
    have h0 : IsUnit (0 : X₀.presheaf.stalk y) := by
      have hp0 : φ p = 0 := by
        rw [← RingHom.mem_ker, hφ_ker]
        exact Ideal.mem_span_singleton_self p
      rw [← hp0]
      exact hunit.map φ
    exact not_isUnit_zero h0
  exact ⟨hp_mem, ⟨(Ideal.quotEquivOfEq hφ_ker.symm).trans
    (RingHom.quotientKerEquivOfSurjective hφ_surj)⟩⟩

/-- Every stalk of a regular proper curve over a field is a PID (`IsDomain` and
`IsPrincipalIdealRing`). -/
private lemma isDomain_and_isPID_stalk_of_isCurveOver {C : Scheme.{u}} (k : Type u) [Field k]
    [C.Over (Spec (.of k))] [C.IsCurveOver k]
    [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk y.1)] (x : C) :
    IsDomain (C.presheaf.stalk x) ∧ IsPrincipalIdealRing (C.presheaf.stalk x) := by
  by_cases hgen : x = genericPoint C
  · subst hgen
    let : Field (C.presheaf.stalk (genericPoint C)) := inferInstanceAs (Field C.functionField)
    exact ⟨inferInstance, inferInstance⟩
  · have hco : Order.coheight x = 1 :=
      (TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint
        (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le).mpr hgen
    have : IsDiscreteValuationRing (C.presheaf.stalk x) :=
      ‹∀ y : CodimensionOnePoint C,
        IsDiscreteValuationRing (C.presheaf.stalk y.1)› ⟨x, hco⟩
    exact ⟨inferInstance, inferInstance⟩

/-- A morphism `φ : M ⟶ N` between quasicoherent sheaves on `Y` is a monomorphism if `φ.app V`
is injective on an affine open cover `{V}` of `Y`. -/
private lemma mono_of_injective_on_affine_cover {Y : Scheme.{u}} {M N : Y.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N)
    {ι : Type*} {V : ι → Y.Opens} (hcov : TopologicalSpace.IsOpenCover V)
    (haff : ∀ k, IsAffineOpen (V k))
    (hinj : ∀ k, Function.Injective (φ.app (V k))) :
    Mono φ := by
  rw [mono_iff_of_isOpenCover hcov]
  intro k
  have hVk : IsAffineOpen (V k) := haff k
  have : IsOpenImmersion hVk.fromSpec := hVk.isOpenImmersion_fromSpec
  let M' : (Spec Γ(Y, V k)).Modules := (restrictFunctor hVk.fromSpec).obj M
  let N' : (Spec Γ(Y, V k)).Modules := (restrictFunctor hVk.fromSpec).obj N
  let φ' : M' ⟶ N' := (restrictFunctor hVk.fromSpec).map φ
  have : M'.IsQuasicoherent := isQuasicoherent_restrictFunctor hVk.fromSpec M
  have : N'.IsQuasicoherent := isQuasicoherent_restrictFunctor hVk.fromSpec N
  let φΓ : moduleSpecΓFunctor.obj M' ⟶ moduleSpecΓFunctor.obj N' :=
    moduleSpecΓFunctor.map φ'
  have hφΓ_inj : Function.Injective φΓ.hom := by
    let eM := M.fromSpecSectionsEquiv hVk
    let eN := N.fromSpecSectionsEquiv hVk
    intro a b hab
    let a' : Γ(M.restrict hVk.fromSpec, ⊤) := a
    let b' : Γ(M.restrict hVk.fromSpec, ⊤) := b
    change a' = b'
    apply eM.symm.injective
    apply hinj k
    apply eN.injective
    rw [← Hom.fromSpecSectionsEquiv_naturality M φ hVk,
      ← Hom.fromSpecSectionsEquiv_naturality M φ hVk]
    change φ'.app ⊤ (eM (eM.symm a')) = φ'.app ⊤ (eM (eM.symm b'))
    rw [eM.apply_symm_apply, eM.apply_symm_apply]
    exact hab
  have htilde_mono : Mono ((tilde.functor Γ(Y, V k)).map φΓ) := by
    have : Mono φΓ := (ModuleCat.mono_iff_injective φΓ).mpr hφΓ_inj
    exact (SheafOfModules.forget _).mono_of_mono_map <|
      PresheafOfModules.mono_of_injective fun W ↦
        TauCeti.AlgebraicGeometry.tilde_map_app_injective φΓ hφΓ_inj W
  have hnat : ((tilde.adjunction (R := Γ(Y, V k))).counit.app M') ≫ φ' =
      ((tilde.functor Γ(Y, V k)).map φΓ) ≫
        ((tilde.adjunction (R := Γ(Y, V k))).counit.app N') :=
    ((tilde.adjunction (R := Γ(Y, V k))).counit.naturality φ').symm
  have : IsIso ((tilde.adjunction (R := Γ(Y, V k))).counit.app M') :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M'
  have : IsIso ((tilde.adjunction (R := Γ(Y, V k))).counit.app N') :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N'
  have hφ'_mono : Mono φ' := by
    have hm : Mono (((tilde.adjunction (R := Γ(Y, V k))).counit.app M') ≫ φ') := by
      rw [hnat]
      exact mono_comp _ _
    have hm2 : Mono (inv ((tilde.adjunction (R := Γ(Y, V k))).counit.app M') ≫
        (((tilde.adjunction (R := Γ(Y, V k))).counit.app M') ≫ φ')) := mono_comp _ _
    rw [IsIso.inv_hom_id_assoc] at hm2
    exact hm2
  let eSpec : Spec Γ(Y, V k) ≅ (V k).toScheme := hVk.isoSpec.symm
  have heSpec : eSpec.hom ≫ (V k).ι = hVk.fromSpec := hVk.isoSpec_inv_ι
  let eF : restrictFunctor (V k).ι ⋙ restrictFunctor eSpec.hom ≅
      restrictFunctor hVk.fromSpec :=
    (restrictFunctorComp eSpec.hom (V k).ι).symm ≪≫ restrictFunctorCongr heSpec
  have hres_mono : Mono ((restrictFunctor (V k).ι).map φ) := by
    have hcomp_mono :
        Mono ((restrictFunctor (V k).ι ⋙ restrictFunctor eSpec.hom).map φ) := by
      have hn : eF.hom.app M ≫ φ' =
          (restrictFunctor (V k).ι ⋙ restrictFunctor eSpec.hom).map φ ≫ eF.hom.app N :=
        (eF.hom.naturality φ).symm
      have hm : Mono ((restrictFunctor (V k).ι ⋙ restrictFunctor eSpec.hom).map φ ≫
          eF.hom.app N) := by
        rw [← hn]
        exact mono_comp _ _
      exact @mono_of_mono _ _ _ _ _ _ _ hm
    let eInv : restrictFunctor (V k).ι ≅
        (restrictFunctor (V k).ι ⋙ restrictFunctor eSpec.hom) ⋙ restrictFunctor eSpec.inv :=
      (Functor.rightUnitor _).symm ≪≫
        Functor.isoWhiskerLeft _ (restrictFunctorInvCompHomIso eSpec.symm).symm ≪≫
        (Functor.associator _ _ _).symm
    have : Mono (((restrictFunctor (V k).ι ⋙ restrictFunctor eSpec.hom) ⋙
        restrictFunctor eSpec.inv).map φ) :=
      (restrictFunctor eSpec.inv).map_mono _
    have hn := eInv.hom.naturality φ
    have hm : Mono (((restrictFunctor (V k).ι).map φ) ≫ eInv.hom.app N) := by
      rw [hn]
      exact mono_comp _ _
    exact @mono_of_mono _ _ _ _ _ _ _ hm
  have hn := (restrictFunctorIsoPullback (V k).ι).inv.naturality φ
  have hm : Mono (((Scheme.Modules.pullback (V k).ι).map φ) ≫
      (restrictFunctorIsoPullback (V k).ι).inv.app N) := by
    rw [hn]
    exact mono_comp _ _
  exact @mono_of_mono _ _ _ _ _ _ _ hm

/-- If a quasi-coherent module `ℱ` on `𝒳` pulls back along an open immersion `j : U₀ ⟶ 𝒳` to a
finite locally free sheaf `Fη`, then every stalk `ℱ_{j(y)}` is flat over `𝒪_{𝒳, j(y)}`. -/
private lemma flat_stalk_of_iso_pullback_open
    {𝒳 U₀ : Scheme.{u}} (j : U₀ ⟶ 𝒳) [IsOpenImmersion j]
    (ℱ : 𝒳.Modules) [ℱ.IsQuasicoherent] (Fη : FiniteLocallyFreeSheaf U₀)
    (e_pb : (Scheme.Modules.pullback j).obj ℱ ≅ Fη.obj) (y : U₀) :
    Module.Flat (𝒳.presheaf.stalk (j y)) (ℱ.presheaf.stalk (j y)) := by
  obtain ⟨_, ⟨U, hU_aff, rfl⟩, hxU, hU_le⟩ := 𝒳.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_range_self y) j.opensRange.isOpen
  have : IsOpenImmersion hU_aff.fromSpec := hU_aff.isOpenImmersion_fromSpec
  let g : Spec Γ(𝒳, U) ⟶ U₀ :=
    IsOpenImmersion.lift j hU_aff.fromSpec (by
      change (hU_aff.fromSpec.opensRange : Set 𝒳) ⊆ (j.opensRange : Set 𝒳)
      rw [hU_aff.opensRange_fromSpec]
      exact hU_le)
  have hg : g ≫ j = hU_aff.fromSpec := IsOpenImmersion.lift_fac j hU_aff.fromSpec _
  let N : (Spec Γ(𝒳, U)).Modules := (restrictFunctor hU_aff.fromSpec).obj ℱ
  have : N.IsQuasicoherent := isQuasicoherent_restrictFunctor hU_aff.fromSpec ℱ
  let eU : tilde (moduleSpecΓFunctor.obj N) ≅ (Scheme.Modules.pullback g).obj Fη.obj :=
    (@asIso _ _ _ _ (Scheme.Modules.fromTildeΓ N)
      (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N)) ≪≫
      (restrictFunctorIsoPullback hU_aff.fromSpec).app ℱ ≪≫
      (pullbackCongr hg.symm).app ℱ ≪≫
      ((Scheme.Modules.pullbackComp g j).app ℱ).symm ≪≫
      (Scheme.Modules.pullback g).mapIso e_pb
  have hflf_g : Scheme.Modules.isFiniteLocallyFree (Spec Γ(𝒳, U))
      ((Scheme.Modules.pullback g).obj Fη.obj) := by
    rw [← FiniteLocallyFreeSheaf.pullback_obj_obj g Fη]
    exact ((FiniteLocallyFreeSheaf.pullback g).obj Fη).property
  have hflf_tilde : Scheme.Modules.isFiniteLocallyFree (Spec Γ(𝒳, U))
      (tilde (moduleSpecΓFunctor.obj N)) :=
    (Scheme.Modules.isFiniteLocallyFree (Spec Γ(𝒳, U))).prop_of_iso eU.symm hflf_g
  have : Module.Projective Γ(𝒳, U) Γ(ℱ.restrict hU_aff.fromSpec, ⊤) :=
    ((TauCeti.AlgebraicGeometry.isFiniteLocallyFree_tilde_iff _).mp hflf_tilde).2
  have : Module.Projective Γ(𝒳, U) Γ(ℱ, U) :=
    Module.Projective.of_equiv (ℱ.fromSpecSectionsEquiv hU_aff).symm
  have : Module.Flat Γ(𝒳, U) Γ(ℱ, U) := inferInstance
  let := TopCat.Presheaf.algebra_section_stalk 𝒳.presheaf ⟨j y, hxU⟩
  let := ℱ.moduleSectionStalk ⟨j y, hxU⟩
  let := ℱ.isScalarTower_sectionStalk ⟨j y, hxU⟩
  exact Module.Flat.of_linearEquiv (ℱ.isBaseChange_germₗ ⟨j y, hxU⟩ hU_aff).equiv.symm

/-- If the base change of `Γ(U, ι)` along `g.app U` is injective for affine `U` and `g⁻¹ U`, then
the pulled-back sections map `Γ(g⁻¹ U, g^* ι)` is injective. -/
private lemma pullback_sections_injective_of_baseChange_injective
    {X Y : Scheme.{u}} (g : Y ⟶ X) {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent]
    (ι : M ⟶ N) {U : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen (g ⁻¹ᵁ U))
    (hbc : let := (g.app U).hom.toAlgebra
      Function.Injective ((((sectionsFunctor U).map ι).hom).baseChange Γ(Y, g ⁻¹ᵁ U))) :
    Function.Injective (((Scheme.Modules.pullback g).map ι).app (g ⁻¹ᵁ U)) := by
  let := (g.app U).hom.toAlgebra
  let fU : Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) := ((sectionsFunctor U).map ι).hom
  let fV : Γ((Scheme.Modules.pullback g).obj M, g ⁻¹ᵁ U) →ₗ[Γ(Y, g ⁻¹ᵁ U)]
      Γ((Scheme.Modules.pullback g).obj N, g ⁻¹ᵁ U) :=
    ((sectionsFunctor (g ⁻¹ᵁ U)).map ((Scheme.Modules.pullback g).map ι)).hom
  let eM : (Γ(Y, g ⁻¹ᵁ U) ⊗[Γ(X, U)] Γ(M, U)) ≃ₗ[Γ(Y, g ⁻¹ᵁ U)]
      Γ((Scheme.Modules.pullback g).obj M, g ⁻¹ᵁ U) :=
    g.pullbackSectionsEquiv M hU hV
  let eN : (Γ(Y, g ⁻¹ᵁ U) ⊗[Γ(X, U)] Γ(N, U)) ≃ₗ[Γ(Y, g ⁻¹ᵁ U)]
      Γ((Scheme.Modules.pullback g).obj N, g ⁻¹ᵁ U) :=
    g.pullbackSectionsEquiv N hU hV
  have heM (m : Γ(M, U)) : eM ((1 : Γ(Y, g ⁻¹ᵁ U)) ⊗ₜ[Γ(X, U)] m) =
      g.pullbackSections M U m :=
    g.pullbackSectionsEquiv_one_tmul M hU hV m
  have heN (n : Γ(N, U)) : eN ((1 : Γ(Y, g ⁻¹ᵁ U)) ⊗ₜ[Γ(X, U)] n) =
      g.pullbackSections N U n :=
    g.pullbackSectionsEquiv_one_tmul N hU hV n
  have hcomm (z : Γ(Y, g ⁻¹ᵁ U) ⊗[Γ(X, U)] Γ(M, U)) :
      fV (eM z) = eN (fU.baseChange Γ(Y, g ⁻¹ᵁ U) z) := by
    induction z using TensorProduct.inductionOn with
    | tmul b m =>
      have hbm : b ⊗ₜ[Γ(X, U)] m = b • ((1 : Γ(Y, g ⁻¹ᵁ U)) ⊗ₜ[Γ(X, U)] m) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hbm, _root_.map_smul, _root_.map_smul, _root_.map_smul, _root_.map_smul,
        LinearMap.baseChange_tmul, heM, heN]
      congr 1
      exact g.pullbackSections_naturality M U ι m
    | add a b ha hb =>
      rw [_root_.map_add, _root_.map_add, _root_.map_add, _root_.map_add, ha, hb]
  have hbc' : Function.Injective (fU.baseChange Γ(Y, g ⁻¹ᵁ U)) := hbc
  change Function.Injective fV
  intro x₁ x₂ hx
  apply eM.symm.injective
  apply hbc'
  apply eN.injective
  rw [← hcomm, ← hcomm, eM.apply_symm_apply, eM.apply_symm_apply, hx]

/-! ### Section 4: Saturation helpers and main theorems -/

/-- For a nonzero element `ϖ` of a DVR `R` and any module sheaf `M` on the generic fiber `𝒳_η`,
multiplication by the restriction of `ϖ` is regular on sections of `j_* M` over every open `U`. -/
private lemma isSMulRegular_pushforward_uniformizer
    (R : CommRingCat.{u}) [IsDomain R] [IsDiscreteValuationRing R]
    {𝒳 : Scheme.{u}} (π : 𝒳 ⟶ Spec R)
    {ϖ : R} (hϖ_ne : ϖ ≠ 0)
    (M : (genericFiber R (FractionRing R) π).left.Modules) (U : 𝒳.Opens) :
    IsSMulRegular Γ((Scheme.Modules.pushforward (genericFiberι R (FractionRing R) π)).obj M, U)
      (𝒳.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
        (π.appTop ((Scheme.ΓSpecIso R).inv ϖ))) := by
  let j := genericFiberι R (FractionRing R) π
  let X_K := (genericFiber R (FractionRing R) π).left
  let ϖX : Γ(𝒳, ⊤) := π.appTop ((Scheme.ΓSpecIso R).inv ϖ)
  have hϖ_unit_K : IsUnit (j.appTop ϖX) := by
    have hsq : j ≫ π = (genericFiber R (FractionRing R) π).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R))) :=
      (TauCeti.isPullback_genericFiber R (FractionRing R) π).w
    have happ : j.appTop ϖX =
        ((genericFiber R (FractionRing R) π).hom).appTop
          ((Scheme.ΓSpecIso (.of (FractionRing R))).inv (algebraMap R (FractionRing R) ϖ)) := by
      change j.appTop (π.appTop ((Scheme.ΓSpecIso R).inv ϖ)) = _
      rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, hsq, Scheme.Hom.comp_appTop,
        ConcreteCategory.comp_apply]
      congr 1
      have hnat := ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R (FractionRing R)))) ϖ
      exact hnat.symm
    rw [happ]
    have hne : algebraMap R (FractionRing R) ϖ ≠ 0 :=
      (map_ne_zero_iff (algebraMap R (FractionRing R))
        (IsFractionRing.injective R (FractionRing R))).mpr hϖ_ne
    exact ((IsUnit.mk0 _ hne).map (Scheme.ΓSpecIso (.of (FractionRing R))).inv.hom).map
      ((genericFiber R (FractionRing R) π).hom).appTop.hom
  have hunitU : IsUnit (j.app U (𝒳.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ϖX)) := by
    have hnat := ConcreteCategory.congr_hom (j.naturality (homOfLE (le_top : U ≤ ⊤)).op) ϖX
    change j.app U (𝒳.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ϖX) =
      X_K.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ U ≤ ⊤)).op (j.appTop ϖX) at hnat
    rw [hnat]
    exact hϖ_unit_K.map (X_K.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ U ≤ ⊤)).op).hom
  obtain ⟨u, hu⟩ := hunitU
  intro m₁ m₂ hm
  let x₁ : Γ(M, j ⁻¹ᵁ U) := m₁
  let x₂ : Γ(M, j ⁻¹ᵁ U) := m₂
  have hm' : u • x₁ = u • x₂ := by
    rw [Units.smul_def, Units.smul_def, hu]
    exact hm
  have hx : x₁ = x₂ := by
    rw [← inv_smul_smul u x₁, hm', inv_smul_smul]
  exact hx

/-- At every special-fiber point `i(y)` of a prestable curve family over a DVR with regular proper
special fiber, the stalk of `kernel φ` (for `φ : ℰ ⟶ Q` with `kernel φ` of finite type and the
uniformizer `ϖ` regular on `Q`) is free over `𝒪_{𝒳, i(y)}`. -/
private lemma free_stalk_kernel_specialFiber
    (R : CommRingCat.{u}) [IsDomain R] [IsDiscreteValuationRing R]
    {𝒳 : Scheme.{u}} (π : 𝒳 ⟶ Spec R) [PrestableFamily π]
    [(specialFiber R π).left.Over (Spec (.of (IsLocalRing.ResidueField R)))]
    [(specialFiber R π).left.IsCurveOver (IsLocalRing.ResidueField R)]
    [∀ y : CodimensionOnePoint (specialFiber R π).left,
      IsDiscreteValuationRing ((specialFiber R π).left.presheaf.stalk y.1)]
    {ϖ : R} (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ}) (hϖ_reg_R : IsSMulRegular R ϖ)
    {r : ℕ} (ℰ : FixedRank 𝒳 r) {Q : 𝒳.Modules} [Q.IsQuasicoherent]
    (φ : ℰ.obj.obj ⟶ Q) (hℱ_ft : (kernel φ).IsFiniteType)
    (hϖ_reg_Q : ∀ U : 𝒳.Opens,
      IsSMulRegular Γ(Q, U)
        (𝒳.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (π.appTop ((Scheme.ΓSpecIso R).inv ϖ))))
    (y : (specialFiber R π).left) :
    Module.Free (𝒳.presheaf.stalk ((specialFiberι R π).base y))
      ((kernel φ).presheaf.stalk ((specialFiberι R π).base y)) := by
  have : IsNoetherian 𝒳 := isNoetherian_of_prestableFamily_dvr R π
  have : (ℰ.obj.obj).IsQuasicoherent := inferInstance
  have : (kernel φ).IsQuasicoherent := inferInstance
  let i := specialFiberι R π
  let ϖX : Γ(𝒳, ⊤) := π.appTop ((Scheme.ΓSpecIso R).inv ϖ)
  let ℱ : 𝒳.Modules := kernel φ
  obtain ⟨hp_mem, ⟨eQuot⟩⟩ := specialFiber_stalkQuotientEquiv R π hϖ y
  obtain ⟨hDom0, hPID0⟩ := isDomain_and_isPID_stalk_of_isCurveOver
    (IsLocalRing.ResidueField R) y
  let p : 𝒳.presheaf.stalk (i.base y) := 𝒳.presheaf.germ ⊤ (i.base y) trivial ϖX
  have : IsDomain (𝒳.presheaf.stalk (i.base y) ⧸ Ideal.span {p}) :=
    Function.Injective.isDomain eQuot.toRingHom eQuot.injective
  have : IsPrincipalIdealRing (𝒳.presheaf.stalk (i.base y) ⧸ Ideal.span {p}) :=
    IsPrincipalIdealRing.of_surjective eQuot.symm.toRingHom eQuot.symm.surjective
  obtain ⟨_, ⟨U, hU_aff, rfl⟩, hxU, -⟩ := 𝒳.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (i.base y)) isOpen_univ
  let ϖU : Γ(𝒳, U) := 𝒳.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ϖX
  have hp_eq : 𝒳.presheaf.germ U (i.base y) hxU ϖU = p :=
    TopCat.Presheaf.germ_res_apply 𝒳.presheaf (homOfLE (le_top : U ≤ ⊤)) (i.base y) hxU ϖX
  have : IsNoetherianRing Γ(𝒳, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU_aff⟩
  let := TopCat.Presheaf.algebra_section_stalk 𝒳.presheaf ⟨i.base y, hxU⟩
  have : IsLocalization (hU_aff.primeIdealOf ⟨i.base y, hxU⟩).asIdeal.primeCompl
      (𝒳.presheaf.stalk (i.base y)) := hU_aff.isLocalization_stalk ⟨i.base y, hxU⟩
  have : IsNoetherianRing (𝒳.presheaf.stalk (i.base y)) :=
    IsLocalization.isNoetherianRing (hU_aff.primeIdealOf ⟨i.base y, hxU⟩).asIdeal.primeCompl
      (𝒳.presheaf.stalk (i.base y)) inferInstance
  have hp_reg : IsSMulRegular (𝒳.presheaf.stalk (i.base y)) p := by
    rw [← hp_eq]
    exact isSMulRegular_stalk_ring_of_sections hU_aff hxU
      (π.isSMulRegular_map_appTop (Scheme.isSMulRegular_ΓSpecIso_inv hϖ_reg_R) ⟨U, hU_aff⟩)
  have hQ_reg : IsSMulRegular (Q.presheaf.stalk (i.base y)) p := by
    rw [← hp_eq]
    exact isSMulRegular_stalk_of_sections Q hU_aff hxU (hϖ_reg_Q U)
  let := ℱ.moduleSectionStalk ⟨i.base y, hxU⟩
  let := ℰ.obj.obj.moduleSectionStalk ⟨i.base y, hxU⟩
  let := ℱ.isScalarTower_sectionStalk ⟨i.base y, hxU⟩
  let := ℰ.obj.obj.isScalarTower_sectionStalk ⟨i.base y, hxU⟩
  have : Module.Finite Γ(𝒳, U) Γ(ℱ, U) :=
    (Scheme.Modules.isFiniteType_iff_finite_sections ℱ).mp hℱ_ft U hU_aff
  have : Module.Finite (𝒳.presheaf.stalk (i.base y)) (ℱ.presheaf.stalk (i.base y)) :=
    Module.Finite.equiv (ℱ.isBaseChange_germₗ ⟨i.base y, hxU⟩ hU_aff).equiv
  have ⟨_, _, _⟩ := affineOpen_fixedRank_data U hU_aff ℰ
  have : Module.Flat (𝒳.presheaf.stalk (i.base y)) (ℰ.obj.obj.presheaf.stalk (i.base y)) :=
    Module.Flat.of_linearEquiv
      (ℰ.obj.obj.isBaseChange_germₗ ⟨i.base y, hxU⟩ hU_aff).equiv.symm
  have : Module.Finite (𝒳.presheaf.stalk (i.base y)) (ℰ.obj.obj.presheaf.stalk (i.base y)) :=
    Module.Finite.equiv (ℰ.obj.obj.isBaseChange_germₗ ⟨i.base y, hxU⟩ hU_aff).equiv
  have : Module.Free (𝒳.presheaf.stalk (i.base y)) (ℰ.obj.obj.presheaf.stalk (i.base y)) :=
    Module.free_of_flat_of_isLocalRing
  obtain ⟨hinj_st, hex_st⟩ := stalkMap_injective_and_exact_kernel φ hU_aff hxU
  exact free_of_exact_isSMulRegular_local p hp_mem hp_reg
    (modStalkMap (kernel.ι φ) (i.base y)) (modStalkMap φ (i.base y)) hinj_st hex_st hQ_reg

/-- For a morphism `φ : M ⟶ Q` of quasicoherent sheaves on `𝒳 ⟶ Spec R` such that the DVR
uniformizer `ϖ` acts regularly on `Γ(Q, U)` for every open `U`, the special-fiber pullback
`i^* (kernel.ι φ)` remains a monomorphism. -/
private lemma mono_specialFiber_pullback_kernel_ι
    (R : CommRingCat.{u}) [IsDomain R] [IsDiscreteValuationRing R]
    {𝒳 : Scheme.{u}} (π : 𝒳 ⟶ Spec R)
    {ϖ : R} (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ})
    {M Q : 𝒳.Modules} [M.IsQuasicoherent] [Q.IsQuasicoherent] (φ : M ⟶ Q)
    (hϖ_reg_Q : ∀ U : 𝒳.Opens,
      IsSMulRegular Γ(Q, U)
        (𝒳.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (π.appTop ((Scheme.ΓSpecIso R).inv ϖ)))) :
    Mono ((Scheme.Modules.pullback (specialFiberι R π)).map (kernel.ι φ)) := by
  let i := specialFiberι R π
  let X_0 := (specialFiber R π).left
  let ϖX : Γ(𝒳, ⊤) := π.appTop ((Scheme.ΓSpecIso R).inv ϖ)
  have : IsClosedImmersion i := TauCeti.isClosedImmersion_specialFiberι R π
  have : (kernel φ).IsQuasicoherent := inferInstance
  have : ((Scheme.Modules.pullback i).obj (kernel φ)).IsQuasicoherent := inferInstance
  have : ((Scheme.Modules.pullback i).obj M).IsQuasicoherent := inferInstance
  refine mono_of_injective_on_affine_cover ((Scheme.Modules.pullback i).map (kernel.ι φ))
    (TopologicalSpace.IsOpenCover.comap (iSup_affineOpens_eq_top 𝒳) i.base.hom)
    (fun U ↦ U.2.preimage i) (fun U ↦ ?_)
  have hU : IsAffineOpen U.1 := U.2
  have hV : IsAffineOpen (i ⁻¹ᵁ U.1) := hU.preimage i
  let ϖU : Γ(𝒳, U.1) := 𝒳.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op ϖX
  let := (i.app U.1).hom.toAlgebra
  have hsurj : Function.Surjective (algebraMap Γ(𝒳, U.1) Γ(X_0, i ⁻¹ᵁ U.1)) :=
    i.app_surjective U.1 hU
  have hker : RingHom.ker (algebraMap Γ(𝒳, U.1) Γ(X_0, i ⁻¹ᵁ U.1)) = Ideal.span {ϖU} := by
    change RingHom.ker (i.app U.1).hom = Ideal.span {ϖU}
    rw [← i.ker_apply U, TauCeti.ker_specialFiberι_eq_ofIdealTop_span π hϖ,
      Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton]
  have hbc_inj : Function.Injective
      ((((sectionsFunctor U.1).map (kernel.ι φ)).hom).baseChange Γ(X_0, i ⁻¹ᵁ U.1)) :=
    baseChange_injective_of_surjective_ker_span ϖU hsurj hker
      (((sectionsFunctor U.1).map (kernel.ι φ)).hom)
      (((sectionsFunctor U.1).map φ).hom)
      (sectionsFunctor_map_injective_of_mono (kernel.ι φ) U.1)
      (sections_exact_kernel_ι φ U.1)
      (hϖ_reg_Q U.1)
  exact pullback_sections_injective_of_baseChange_injective i (kernel.ι φ) hU hV hbc_inj

/-- **Langton's DVR subbundle saturation**: for a prestable curve family `π : 𝒳 ⟶ Spec R` over a
DVR `R` with regular proper generic and special fibers, a rank-`r` vector bundle `ℰ` on `𝒳`, and a
rank-`s` subbundle `iη : Fη ↪ ℰ_η` on the generic fiber `𝒳_η`, the Langton saturation
`ℱ = ker(ℰ ⟶ j_* (ℰ_η / Fη))` yields a rank-`s` vector bundle `ℱ` on `𝒳` and a monomorphism
`iℱ : ℱ ↪ ℰ` such that:
1. `iℱ` is a monomorphism of `𝒪_𝒳`-modules;
2. `j^* ℱ ≅ Fη` on `𝒳_η`, carrying `j^* iℱ` to `iη`;
3. `i^* iℱ : i^* ℱ ⟶ i^* ℰ` remains a monomorphism on the special fiber `𝒳_0`; and
4. `deg_K(Fη) = deg_κ(i^* ℱ)` (zero saturation defect). -/
theorem langton_saturation
    (R : CommRingCat.{u}) [IsDomain R] [IsDiscreteValuationRing R]
    {𝒳 : Scheme.{u}} (π : 𝒳 ⟶ Spec R) [PrestableFamily π]
    [(genericFiber R (FractionRing R) π).left.Over (Spec (.of (FractionRing R)))]
    (hη_hom : (genericFiber R (FractionRing R) π).left ↘ Spec (.of (FractionRing R)) =
      (genericFiber R (FractionRing R) π).hom)
    [(genericFiber R (FractionRing R) π).left.IsCurveOver (FractionRing R)]
    [∀ y : CodimensionOnePoint (genericFiber R (FractionRing R) π).left,
      IsDiscreteValuationRing ((genericFiber R (FractionRing R) π).left.presheaf.stalk y.1)]
    [(specialFiber R π).left.Over (Spec (.of (IsLocalRing.ResidueField R)))]
    (h0_hom : (specialFiber R π).left ↘ Spec (.of (IsLocalRing.ResidueField R)) =
      (specialFiber R π).hom)
    [(specialFiber R π).left.IsCurveOver (IsLocalRing.ResidueField R)]
    [∀ y : CodimensionOnePoint (specialFiber R π).left,
      IsDiscreteValuationRing ((specialFiber R π).left.presheaf.stalk y.1)]
    {r s : ℕ} (ℰ : FixedRank 𝒳 r)
    (Fη : FixedRank (genericFiber R (FractionRing R) π).left s)
    (iη : Fη.obj.obj ⟶
      ((FixedRank.pullback (genericFiberι R (FractionRing R) π)).obj ℰ).obj.obj)
    [Mono iη] :
    ∃ (ℱ : FixedRank 𝒳 s) (iℱ : ℱ.obj.obj ⟶ ℰ.obj.obj)
      (eη : (Scheme.Modules.pullback (genericFiberι R (FractionRing R) π)).obj ℱ.obj.obj ≅
        Fη.obj.obj),
      Mono iℱ ∧
      (Scheme.Modules.pullback (genericFiberι R (FractionRing R) π)).map iℱ ≫
        eqToHom (by rw [FixedRank.pullback_obj_obj, FiniteLocallyFreeSheaf.pullback_obj_obj]) =
        eη.hom ≫ iη ∧
      Mono ((Scheme.Modules.pullback (specialFiberι R π)).map iℱ) ∧
      Fη.vectorBundleDegree (FractionRing R) =
        ((FixedRank.pullback (specialFiberι R π)).obj ℱ).vectorBundleDegree
          (IsLocalRing.ResidueField R) := by
  have : IsNoetherian 𝒳 := isNoetherian_of_prestableFamily_dvr R π
  have : TauCeti.AlgebraicGeometry.IsRegular 𝒳 := isRegular_of_prestableFamily_dvr R π
  have : IsIntegral 𝒳 := isIntegral_of_prestableFamily_dvr R π
  let j := genericFiberι R (FractionRing R) π
  let i := specialFiberι R π
  let X_K := (genericFiber R (FractionRing R) π).left
  have : IsOpenImmersion j := TauCeti.isOpenImmersion_genericFiberι R (FractionRing R) π
  have : QuasiCompact j := by
    have : IsNoetherian X_K := Scheme.IsCurveOver.isNoetherian (FractionRing R) _
    exact ⟨fun U _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact (j ⁻¹' U)⟩
  -- Transport `iη` to a monomorphism `i' : Fη ↪ ℰ|_j` and form `ℱ = ker(ℰ ⟶ j_* (cokernel i'))`.
  have hEη : (Scheme.Modules.pullback j).obj ℰ.obj.obj =
      ((FixedRank.pullback j).obj ℰ).obj.obj := by
    rw [FixedRank.pullback_obj_obj, FiniteLocallyFreeSheaf.pullback_obj_obj]
  let eEη : ((FixedRank.pullback j).obj ℰ).obj.obj ≅ ℰ.obj.obj.restrict j :=
    eqToIso hEη.symm ≪≫ ((restrictFunctorIsoPullback j).app ℰ.obj.obj).symm
  let i' : Fη.obj.obj ⟶ ℰ.obj.obj.restrict j := iη ≫ eEη.hom
  have : Mono i' := mono_comp iη eEη.hom
  have : (ℰ.obj.obj).IsQuasicoherent := inferInstance
  have : (Fη.obj.obj).IsQuasicoherent := inferInstance
  have : (ℰ.obj.obj.restrict j).IsQuasicoherent := isQuasicoherent_restrictFunctor j ℰ.obj.obj
  have : (cokernel i').IsQuasicoherent := inferInstance
  let adj := Scheme.Modules.restrictAdjunction j
  let Q : 𝒳.Modules := (Scheme.Modules.pushforward j).obj (cokernel i')
  have : Q.IsQuasicoherent := inferInstance
  let φ : ℰ.obj.obj ⟶ Q := adj.homEquiv ℰ.obj.obj (cokernel i') (cokernel.π i')
  let ℱ : 𝒳.Modules := kernel φ
  let ι_ℱ : ℱ ⟶ ℰ.obj.obj := kernel.ι φ
  have : ℱ.IsQuasicoherent := inferInstance
  -- Step 1: Generic-fiber isomorphism `e_pb : j^* ℱ ≅ Fη` compatible with `iη`.
  have hφ_res : (restrictFunctor j).map φ =
      cokernel.π i' ≫ inv (adj.counit.app (cokernel i')) := by
    rw [IsIso.eq_comp_inv, ← Adjunction.homEquiv_counit, Equiv.symm_apply_apply]
  have hi_lim : IsLimit (KernelFork.ofι i' (by rw [hφ_res, cokernel.condition_assoc, zero_comp]) :
      KernelFork ((restrictFunctor j).map φ)) :=
    isKernelCompMono (Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel i')) _ hφ_res
  let e_rest : ℱ.restrict j ≅ Fη.obj.obj :=
    PreservesKernel.iso (restrictFunctor j) φ ≪≫
      (kernelIsKernel ((restrictFunctor j).map φ)).conePointUniqueUpToIso hi_lim
  let e_pb : (Scheme.Modules.pullback j).obj ℱ ≅ Fη.obj.obj :=
    ((restrictFunctorIsoPullback j).app ℱ).symm ≪≫ e_rest
  have he_pb_comp : (Scheme.Modules.pullback j).map ι_ℱ ≫ eqToHom hEη = e_pb.hom ≫ iη := by
    have he_rest : e_rest.hom ≫ i' = (restrictFunctor j).map ι_ℱ := by
      dsimp only [e_rest, Iso.trans_hom]
      rw [Category.assoc]
      have h1 : ((kernelIsKernel ((restrictFunctor j).map φ)).conePointUniqueUpToIso hi_lim).hom ≫
          i' = kernel.ι ((restrictFunctor j).map φ) :=
        IsLimit.conePointUniqueUpToIso_hom_comp (kernelIsKernel ((restrictFunctor j).map φ))
          hi_lim WalkingParallelPair.zero
      rw [h1, PreservesKernel.iso_hom, kernelComparison_comp_ι]
    have h1 : e_pb.hom ≫ iη ≫ eqToHom hEη.symm ≫
        ((restrictFunctorIsoPullback j).app ℰ.obj.obj).inv =
        (Scheme.Modules.pullback j).map ι_ℱ ≫
          ((restrictFunctorIsoPullback j).app ℰ.obj.obj).inv := by
      calc e_pb.hom ≫ iη ≫ eqToHom hEη.symm ≫
              ((restrictFunctorIsoPullback j).app ℰ.obj.obj).inv
          = ((restrictFunctorIsoPullback j).app ℱ).inv ≫ (e_rest.hom ≫ i') := by
              simp [e_pb, i', eEη, Category.assoc]
        _ = ((restrictFunctorIsoPullback j).app ℱ).inv ≫ (restrictFunctor j).map ι_ℱ := by
              rw [he_rest]
        _ = (Scheme.Modules.pullback j).map ι_ℱ ≫
              ((restrictFunctorIsoPullback j).app ℰ.obj.obj).inv :=
              ((restrictFunctorIsoPullback j).inv.naturality ι_ℱ).symm
    have h2 : e_pb.hom ≫ iη ≫ eqToHom hEη.symm = (Scheme.Modules.pullback j).map ι_ℱ := by
      have h1' := congrArg (· ≫ ((restrictFunctorIsoPullback j).app ℰ.obj.obj).hom) h1
      simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h1'
    have h3 := congrArg (· ≫ eqToHom hEη) h2
    simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using h3.symm
  -- Step 2: `ℱ` is of finite type, and every stalk `ℱ_x` is flat over `𝒪_{𝒳, x}`.
  have hℱ_ft : ℱ.IsFiniteType := by
    refine Scheme.Modules.isFiniteType_of_finite_sections ℱ fun U hU ↦ ?_
    have : IsNoetherianRing Γ(𝒳, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    have : Module.Finite Γ(𝒳, U) Γ(ℰ.obj.obj, U) := (affineOpen_fixedRank_data U hU ℰ).1
    let fU : Γ(ℱ, U) →ₗ[Γ(𝒳, U)] Γ(ℰ.obj.obj, U) := ((sectionsFunctor U).map ι_ℱ).hom
    exact Module.Finite.of_injective fU (sectionsFunctor_map_injective_of_mono ι_ℱ U)
  obtain ⟨ϖ, hϖ_irr⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ_irr
  have hϖ_reg_R : IsSMulRegular R ϖ := IsSMulRegular.of_ne_zero hϖ_irr.ne_zero
  have hϖ_reg_Q := isSMulRegular_pushforward_uniformizer R π hϖ_irr.ne_zero (cokernel i')
  have hℱ_flat : ∀ x : 𝒳, Module.Flat (𝒳.presheaf.stalk x) (ℱ.presheaf.stalk x) := by
    intro x
    by_cases hx : π x = IsLocalRing.closedPoint (R := R)
    · have hx_mem : x ∈ Set.range i := by
        rw [TauCeti.range_specialFiberι]
        exact hx
      obtain ⟨y, rfl⟩ := hx_mem
      have := free_stalk_kernel_specialFiber R π hϖ hϖ_reg_R ℰ φ hℱ_ft hϖ_reg_Q y
      infer_instance
    · have hgen : π x = genericPoint (Spec R) := by
        rw [genericPoint_eq_bot_of_affine R]
        refine PrimeSpectrum.ext ?_
        by_contra hne
        exact hx (PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal ((π x).isPrime.isMaximal hne)))
      have hfib : x ∈ Set.range (π.fiberι (genericPoint (Spec R))) := by
        rw [Scheme.Hom.range_fiberι]
        exact hgen
      obtain ⟨z, hz⟩ := hfib
      have hcomp := TauCeti.genericFiberIsoFiberGenericPoint_inv_genericFiberι
        (K := FractionRing R) π
      have hpt : j ((TauCeti.genericFiberIsoFiberGenericPoint (K := FractionRing R) π).inv z) =
          x := (congrArg (fun f : _ ⟶ 𝒳 ↦ f z) hcomp).trans hz
      rw [← hpt]
      exact flat_stalk_of_iso_pullback_open j ℱ Fη.obj e_pb _
  -- Step 3: Promote `ℱ` to a constant-rank-`s` bundle `ℱ_vb` and verify (i)–(iv).
  let ℱ_flf : FiniteLocallyFreeSheaf 𝒳 := ⟨ℱ, isFiniteLocallyFree_of_flat_stalks ℱ hℱ_flat⟩
  have hℱ_rank : ℱ_flf.rank (j (genericPoint X_K)) = s := by
    rw [← FiniteLocallyFreeSheaf.rank_pullback_apply j ℱ_flf (genericPoint X_K)]
    have h := FiniteLocallyFreeSheaf.rank_eq_of_iso
      (E := (FiniteLocallyFreeSheaf.pullback j).obj ℱ_flf) (F := Fη.obj)
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj j ℱ_flf) ≪≫ e_pb)
    exact (congrFun (congrArg DFunLike.coe h) (genericPoint X_K)).trans (Fη.rank_apply _)
  let ℱ_vb : FixedRank 𝒳 s := fixedRankOfRankAt ℱ_flf (j (genericPoint X_K)) hℱ_rank
  have hℱ_obj : ℱ_vb.obj.obj = ℱ := by rw [fixedRankOfRankAt_obj]
  let iℱ : ℱ_vb.obj.obj ⟶ ℰ.obj.obj := eqToHom hℱ_obj ≫ ι_ℱ
  let eη : (Scheme.Modules.pullback j).obj ℱ_vb.obj.obj ≅ Fη.obj.obj :=
    (Scheme.Modules.pullback j).mapIso (eqToIso hℱ_obj) ≪≫ e_pb
  have hmono_iℱ : Mono iℱ := mono_comp _ _
  have hcompat_η : (Scheme.Modules.pullback j).map iℱ ≫ eqToHom hEη = eη.hom ≫ iη := by
    simp only [iℱ, eη, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Functor.map_comp,
      Category.assoc, he_pb_comp]
  have hmono_i0 : Mono ((Scheme.Modules.pullback i).map iℱ) := by
    have : Mono ((Scheme.Modules.pullback i).map ι_ℱ) :=
      mono_specialFiber_pullback_kernel_ι R π hϖ φ hϖ_reg_Q
    rw [show iℱ = eqToHom hℱ_obj ≫ ι_ℱ from rfl, Functor.map_comp]
    exact mono_comp _ _
  have heFj : ((FixedRank.pullback j).obj ℱ_vb).obj.obj =
      (Scheme.Modules.pullback j).obj ℱ_vb.obj.obj := by
    rw [FixedRank.pullback_obj_obj, FiniteLocallyFreeSheaf.pullback_obj_obj]
  have hdeg : Fη.vectorBundleDegree (FractionRing R) =
      ((FixedRank.pullback i).obj ℱ_vb).vectorBundleDegree (IsLocalRing.ResidueField R) := by
    have hdeg_η : Fη.vectorBundleDegree (FractionRing R) =
        ((FixedRank.pullback j).obj ℱ_vb).vectorBundleDegree (FractionRing R) :=
      FixedRank.vectorBundleDegree_congr (FractionRing R) (eη.symm ≪≫ eqToIso heFj.symm)
    exact hdeg_η.trans (vectorBundleDegree_genericFiber_eq_specialFiber R π hη_hom h0_hom ℱ_vb)
  exact ⟨ℱ_vb, iℱ, eη, hmono_iℱ, hcompat_η, hmono_i0, hdeg⟩

/-- **Langton's DVR subbundle extension** (explicit `Over` version): for a prestable curve family
`π : 𝒳 ⟶ Spec R` over a DVR `R` with regular proper generic and special fibers, every vector
bundle `ℰ` has `deg(ℰ_η) = deg(ℰ_0)`, and every subbundle `Fη ↪ ℰ_η` extends to
`F0 ↪ ℰ_0` with `deg(Fη) = deg(F0) - c` for some `c : ℕ` (derived from `langton_saturation` with
`c = 0`). -/
theorem langton_dvr_subbundle_extension_aux
    (R : CommRingCat.{u}) [IsDomain R] [IsDiscreteValuationRing R]
    {𝒳 : Scheme.{u}} (π : 𝒳 ⟶ Spec R) [PrestableFamily π]
    [(genericFiber R (FractionRing R) π).left.Over (Spec (.of (FractionRing R)))]
    (hη_hom : (genericFiber R (FractionRing R) π).left ↘ Spec (.of (FractionRing R)) =
      (genericFiber R (FractionRing R) π).hom)
    [(genericFiber R (FractionRing R) π).left.IsCurveOver (FractionRing R)]
    [∀ y : CodimensionOnePoint (genericFiber R (FractionRing R) π).left,
      IsDiscreteValuationRing ((genericFiber R (FractionRing R) π).left.presheaf.stalk y.1)]
    [(specialFiber R π).left.Over (Spec (.of (IsLocalRing.ResidueField R)))]
    (h0_hom : (specialFiber R π).left ↘ Spec (.of (IsLocalRing.ResidueField R)) =
      (specialFiber R π).hom)
    [(specialFiber R π).left.IsCurveOver (IsLocalRing.ResidueField R)]
    [∀ y : CodimensionOnePoint (specialFiber R π).left,
      IsDiscreteValuationRing ((specialFiber R π).left.presheaf.stalk y.1)]
    {r : ℕ} (ℰ : FixedRank 𝒳 r) :
    ((FixedRank.pullback (genericFiberι R (FractionRing R) π)).obj ℰ).vectorBundleDegree
        (FractionRing R) =
      ((FixedRank.pullback (specialFiberι R π)).obj ℰ).vectorBundleDegree
        (IsLocalRing.ResidueField R) ∧
    ∀ (s : ℕ), 0 < s → s < r →
      ∀ (Fη : FixedRank (genericFiber R (FractionRing R) π).left s)
        (iη : Fη.obj.obj ⟶
          ((FixedRank.pullback (genericFiberι R (FractionRing R) π)).obj ℰ).obj.obj)
        [Mono iη],
      ∃ (F0 : FixedRank (specialFiber R π).left s)
        (i0 : F0.obj.obj ⟶ ((FixedRank.pullback (specialFiberι R π)).obj ℰ).obj.obj)
        (c : ℕ),
        Mono i0 ∧
        Fη.vectorBundleDegree (FractionRing R) =
          F0.vectorBundleDegree (IsLocalRing.ResidueField R) - (c : ℤ) := by
  refine ⟨vectorBundleDegree_genericFiber_eq_specialFiber R π hη_hom h0_hom ℰ, ?_⟩
  intro s _ _ Fη iη _
  obtain ⟨ℱ, iℱ, -, -, -, hmono_i, hdeg⟩ := langton_saturation R π hη_hom h0_hom ℰ Fη iη
  let i := specialFiberι R π
  let F0 : FixedRank (specialFiber R π).left s := (FixedRank.pullback i).obj ℱ
  have heF : F0.obj.obj = (Scheme.Modules.pullback i).obj ℱ.obj.obj := by
    rw [FixedRank.pullback_obj_obj, FiniteLocallyFreeSheaf.pullback_obj_obj]
  have heE : ((FixedRank.pullback i).obj ℰ).obj.obj =
      (Scheme.Modules.pullback i).obj ℰ.obj.obj := by
    rw [FixedRank.pullback_obj_obj, FiniteLocallyFreeSheaf.pullback_obj_obj]
  let i0 : F0.obj.obj ⟶ ((FixedRank.pullback i).obj ℰ).obj.obj :=
    (eqToIso heF).hom ≫ (Scheme.Modules.pullback i).map iℱ ≫ (eqToIso heE).inv
  have : Mono ((Scheme.Modules.pullback i).map iℱ ≫ (eqToIso heE).inv) := mono_comp _ _
  have hmono_i0 : Mono i0 := mono_comp _ _
  refine ⟨F0, i0, 0, hmono_i0, ?_⟩
  simpa [F0, i] using hdeg

end TauCeti.AlgebraicGeometry

end
