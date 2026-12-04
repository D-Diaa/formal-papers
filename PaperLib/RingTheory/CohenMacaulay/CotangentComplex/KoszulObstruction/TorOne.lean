/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.CohenMacaulay.CotangentComplex.KoszulObstruction.Pairing
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Tor

import Mathlib.RingTheory.Flat.CategoryTheory
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor

/-!
# Flat `Tor₁` Identification and Cokernel Formula for `H₂`

For a surjective `R`-algebra presentation `P : Algebra.Extension R B` (`0 → I → P → B → 0`,
`I = P.ker`) and a surjective relation presentation `j : F →ₗ[P.Ring] P.ker` with
`[Module.Flat P.Ring F]`, this module follows Lichtenbaum and Schlessinger (1967) in identifying
`Tor₁^P(B, M)` with `ker(I ⊗[P] M → P ⊗[P] M)`, upgrading `Tor₁^P(B, I)` to a `B`-linear
isomorphism `Tor₁^P(B, I) ≃ₗ[B] (U(j) ⊓ I F) / (I • U(j))`, transporting the antisymmetric Koszul
pairing to `⋀[B]^2 (I / I²) →ₗ[B] Tor₁^P(B, I)`, and proving the cokernel identification
`H₂(T_•(P, F, j)) ≃ₗ[B] coker(⋀[B]^2 (I / I²) → Tor₁^P(B, I))`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Algebra.Extension.torOneEquivKerRTensor`: canonical `P.Ring`-linear isomorphism
  `Tor₁^P(B, M) ≃ₗ[P.Ring] ker(I ⊗[P] M → P ⊗[P] M)`.
* `PaperLib.Algebra.Extension.torOneKerModuleB`: canonical `B`-module structure on `Tor₁^P(B, I)`
  induced by `P.Ring → B`.
* `PaperLib.Algebra.Extension.torOneKerEquivTorSyzygy`,
  `PaperLib.Algebra.Extension.torOneKerLinearEquivB`: flat `P.Ring`-linear and `B`-linear
  identifications `Tor₁^P(B, I) ≃ₗ[B] (U(j) ⊓ I F) / (I • U(j))`.
* `PaperLib.Algebra.Extension.koszulCotangentToTorOne`: transported antisymmetric Koszul pairing
  `⋀[B]^2 (I / I²) →ₗ[B] Tor₁^P(B, I)`.
* `PaperLib.Algebra.Extension.lichtenbaumSchlessingerHomologyTwoEquivTorOneCoker`: canonical
  `B`-linear cokernel identification
  `H₂(T_•(P, F, j)) ≃ₗ[B] coker(⋀[B]^2 (I / I²) → Tor₁^P(B, I))`.

## Main results

* `PaperLib.Algebra.Extension.smul_torOne_eq_zero_of_mem_ker`: every element of `P.ker`
  annihilates `Tor₁^P(B, M)`.
* `PaperLib.Algebra.Extension.torOneKerModuleB_smul`,
  `PaperLib.Algebra.Extension.torOneKerModuleB_algebraMap_smul`,
  `PaperLib.Algebra.Extension.torOneKerIsScalarTower`: scalar action and scalar tower
  compatibility laws for the induced `B`-module structure on `Tor₁^P(B, I)`.
* `PaperLib.Algebra.Extension.torOneKerLinearEquivB_apply`,
  `PaperLib.Algebra.Extension.torOneKerLinearEquivB_symm_apply`: evaluation formulas relating
  `torOneKerLinearEquivB` and `torOneKerEquivTorSyzygy`.
* `PaperLib.Algebra.Extension.koszulCotangentToTorOne_apply`,
  `PaperLib.Algebra.Extension.torOneKerLinearEquivB_koszulCotangentToTorOne`: evaluation and
  intertwining laws for `koszulCotangentToTorOne`.
* `PaperLib.Algebra.Extension.lichtenbaumSchlessingerHomologyTwoEquivTorOneCoker_symm_mk` and
  `lichtenbaumSchlessingerHomologyTwoEquivTorOneCoker_apply_torSyzygyToHomologyTwo` (in
  `PaperLib.Algebra.Extension`): canonical quotient evaluation and section formulas for
  `lichtenbaumSchlessingerHomologyTwoEquivTorOneCoker`.

## References

* [D. G. Quillen, *Homotopical algebra*][Quillen1967] (1967), Lecture Notes in Mathematics No. 43,
  Ch. II, §6, MR223432.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press, §7
  and Appendix B, doi:10.1017/cbo9781139171762, ISBN 9781139171762.
* [D. Eisenbud, *Commutative algebra*][Eisenbud1995] (1995), Springer, Ch. 6, Ch. 17, and Appendix 3
  (§A3.18), doi:10.1007/978-1-4612-5350-1, ISBN 978-0-387-94268-1.

## Tags

cotangent complex, lichtenbaum-schlessinger complex, tor, flat module, koszul obstruction
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory TensorProduct
open _root_.Algebra.Extension
open scoped Pointwise

namespace PaperLib.Algebra.Extension

/-! ### 1. Flat tensor helpers for `ker(I ⊗ I → P ⊗ I)` -/

section TorOneFlatHelpers

universe v w'
variable {A : Type v} {F₀ : Type w'} [CommRing A] [AddCommGroup F₀] [Module A F₀]
  [Module.Flat A F₀]

private def idealSmulTopEquivTensor (I : _root_.Ideal A) :
    (I ⊗[A] F₀) ≃ₗ[A] (I • ⊤ : _root_.Submodule A F₀) := by
  let θ : I ⊗[A] F₀ →ₗ[A] F₀ :=
    (_root_.TensorProduct.lid A F₀).toLinearMap ∘ₗ I.subtype.rTensor F₀
  have hθ_inj : Function.Injective θ :=
    (_root_.TensorProduct.lid A F₀).injective.comp
      (Module.Flat.rTensor_preserves_injective_linearMap I.subtype Subtype.val_injective)
  refine (LinearEquiv.ofInjective θ hθ_inj).trans (LinearEquiv.ofEq _ _ ?_)
  ext x
  refine ⟨?_, fun hx ↦ _root_.Submodule.smul_induction_on
    (p := fun y ↦ y ∈ LinearMap.range θ) hx
    (fun a ha y _ ↦ ⟨⟨a, ha⟩ ⊗ₜ y, by simp [θ]⟩) (fun _ _ h₁ h₂ ↦ add_mem h₁ h₂)⟩
  rintro ⟨w, rfl⟩
  induction w using TensorProduct.inductionOn with
  | tmul a y => simpa [θ] using _root_.Submodule.smul_mem_smul a.2 _root_.Submodule.mem_top
  | add _ _ h₁ h₂ =>
    rw [map_add]
    exact add_mem h₁ h₂

private theorem coe_idealSmulTopEquivTensor_tmul (I : _root_.Ideal A) (a : I) (x : F₀) :
    ((idealSmulTopEquivTensor I (a ⊗ₜ[A] x) : (I • ⊤ : _root_.Submodule A F₀)) : F₀) =
      (a : A) • x := by
  simp [idealSmulTopEquivTensor]

private theorem idealSmulTopEquivTensor_j (I : _root_.Ideal A) (j₀ : F₀ →ₗ[A] I)
    (t : I ⊗[A] F₀) :
    (_root_.TensorProduct.lid A I) (I.subtype.rTensor I (j₀.lTensor I t)) =
      j₀ (idealSmulTopEquivTensor I t : F₀) := by
  induction t using TensorProduct.inductionOn with
  | tmul a x => simp [coe_idealSmulTopEquivTensor_tmul]
  | add _ _ h₁ h₂ =>
    rw [map_add, map_add, map_add, map_add, _root_.Submodule.coe_add, map_add, h₁, h₂]

private theorem mem_smul_iff_exists_lTensor (I : _root_.Ideal A) (K : _root_.Submodule A F₀)
    (x : F₀) :
    x ∈ I • K ↔
      ∃ w : I ⊗[A] K, (idealSmulTopEquivTensor I (K.subtype.lTensor I w) : F₀) = x := by
  refine ⟨fun hx ↦ _root_.Submodule.smul_induction_on
    (p := fun y ↦ ∃ w : I ⊗[A] K,
      (idealSmulTopEquivTensor I (K.subtype.lTensor I w) : F₀) = y)
    hx (fun a ha v hv ↦ ⟨⟨a, ha⟩ ⊗ₜ ⟨v, hv⟩, by simp [coe_idealSmulTopEquivTensor_tmul]⟩)
    (fun _ _ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦
      ⟨w₁ + w₂, by rw [map_add, map_add, _root_.Submodule.coe_add, hw₁, hw₂]⟩), ?_⟩
  rintro ⟨w, rfl⟩
  induction w using TensorProduct.inductionOn with
  | tmul a v =>
    simpa [coe_idealSmulTopEquivTensor_tmul] using _root_.Submodule.smul_mem_smul a.2 v.2
  | add _ _ h₁ h₂ =>
    rw [map_add, map_add, _root_.Submodule.coe_add]
    exact add_mem h₁ h₂

private def kerRTensorEquivGeneric (I : _root_.Ideal A) (j₀ : F₀ →ₗ[A] I)
    (hj₀ : Function.Surjective j₀) (U : _root_.Submodule A F₀) (hU : U = LinearMap.ker j₀) :
    LinearMap.ker (I.subtype.rTensor I) ≃ₗ[A]
      (U ⊓ (I • ⊤ : _root_.Submodule A F₀) : _root_.Submodule A F₀) ⧸
        (I • U).comap (U ⊓ (I • ⊤ : _root_.Submodule A F₀) : _root_.Submodule A F₀).subtype := by
  subst hU
  let N : _root_.Submodule A F₀ := LinearMap.ker j₀ ⊓ (I • ⊤ : _root_.Submodule A F₀)
  let R₀ : _root_.Submodule A N := (I • LinearMap.ker j₀).comap N.subtype
  let ψ : N →ₗ[A] LinearMap.ker (I.subtype.rTensor I) :=
    (j₀.lTensor I ∘ₗ (idealSmulTopEquivTensor I).symm.toLinearMap ∘ₗ
      _root_.Submodule.inclusion inf_le_right).codRestrict
      (LinearMap.ker (I.subtype.rTensor I)) fun u ↦ by
        rw [LinearMap.mem_ker]
        apply (_root_.TensorProduct.lid A I).injective
        rw [map_zero, LinearMap.comp_apply, LinearMap.comp_apply, idealSmulTopEquivTensor_j,
          LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
        exact u.2.1
  have hψ : R₀ ≤ LinearMap.ker ψ := fun u hu ↦ by
    rw [LinearMap.mem_ker, Subtype.ext_iff, _root_.Submodule.coe_zero]
    obtain ⟨w, hw⟩ := (mem_smul_iff_exists_lTensor I (LinearMap.ker j₀) u.1).mp hu
    change j₀.lTensor I ((idealSmulTopEquivTensor I).symm ⟨u.1, u.2.2⟩) = 0
    rw [lTensor_exact I (LinearMap.exact_subtype_ker_map j₀) hj₀]
    refine ⟨w, (idealSmulTopEquivTensor I).injective (Subtype.ext ?_)⟩
    rw [hw, LinearEquiv.apply_symm_apply]
  let liftΨ : (N ⧸ R₀) →ₗ[A] LinearMap.ker (I.subtype.rTensor I) :=
    _root_.Submodule.liftQ (R₂ := A) (M₂ := LinearMap.ker (I.subtype.rTensor I))
      (τ₁₂ := RingHom.id A) R₀ ψ hψ
  refine (LinearEquiv.ofBijective liftΨ ⟨(injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_,
    fun ⟨z, hz⟩ ↦ ?_⟩).symm
  · obtain ⟨u, rfl⟩ := _root_.Submodule.Quotient.mk_surjective R₀ z
    rw [_root_.Submodule.Quotient.mk_eq_zero, _root_.Submodule.mem_comap,
      _root_.Submodule.coe_subtype, mem_smul_iff_exists_lTensor]
    have hz' : j₀.lTensor I ((idealSmulTopEquivTensor I).symm ⟨u.1, u.2.2⟩) = 0 :=
      congrArg Subtype.val hz
    obtain ⟨w, hw⟩ := (lTensor_exact I (LinearMap.exact_subtype_ker_map j₀) hj₀ _).mp hz'
    exact ⟨w, by rw [hw, LinearEquiv.apply_symm_apply]⟩
  · obtain ⟨t, rfl⟩ := LinearMap.lTensor_surjective I hj₀ z
    have hjt : j₀ (idealSmulTopEquivTensor I t : F₀) = 0 := by
      rw [← idealSmulTopEquivTensor_j,
        show I.subtype.rTensor I (j₀.lTensor I t) = 0 from hz, map_zero]
    refine ⟨_root_.Submodule.Quotient.mk ⟨(idealSmulTopEquivTensor I t : F₀), hjt,
      (idealSmulTopEquivTensor I t).2⟩, Subtype.ext ?_⟩
    change j₀.lTensor I ((idealSmulTopEquivTensor I).symm (idealSmulTopEquivTensor I t)) = _
    rw [LinearEquiv.symm_apply_apply]

end TorOneFlatHelpers

/-! ### 2. `Tor₁^P(B, M)` kernel identification and `B`-module structure on `Tor₁^P(B, I)` -/

section TorOneKernel

universe u v
variable {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B]
variable (P : _root_.Algebra.Extension.{v} R B)

private theorem smul_eq_of_annihilated {M₀ : Type*} [AddCommGroup M₀] [Module P.Ring M₀]
    (hann : ∀ {a : P.Ring}, a ∈ P.ker → ∀ z : M₀, a • z = 0) {r₁ r₂ : P.Ring}
    (h : algebraMap P.Ring B r₁ = algebraMap P.Ring B r₂) (z : M₀) : r₁ • z = r₂ • z := by
  rw [← sub_eq_zero, ← sub_smul]
  exact hann (by simp [RingHom.mem_ker, h]) z

private def torOneEquivKerRTensorOfShortExact {A : Type v} [CommRing A]
    {S : ShortComplex (ModuleCat.{v} A)} (hS : S.ShortExact) [Module.Flat A S.X₂]
    (M : ModuleCat.{v} A) :
    (((Tor (ModuleCat.{v} A) 1).obj S.X₃).obj M) ≃ₗ[A] LinearMap.ker (S.f.hom.rTensor M) := by
  -- Step 1: Tensor a projective resolution of `M` on the left with the short exact sequence `S`.
  let Q := CategoryTheory.projectiveResolution M
  let T : ShortComplex (ChainComplex (ModuleCat.{v} A) ℕ) :=
    ShortComplex.mk
      ((NatTrans.mapHomologicalComplex ((tensoringLeft _).map S.f) _).app Q.complex)
      ((NatTrans.mapHomologicalComplex ((tensoringLeft _).map S.g) _).app Q.complex)
      (by ext n : 2; simp [← comp_whiskerRight])
  have hT : T.ShortExact := by
    refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
    have : Module.Flat A (Q.complex.X n) := Module.Flat.of_projective
    refine .mk' (Module.Flat.rTensor_shortComplex_exact _ S hS.exact) ?_ ?_
    · rw [ModuleCat.mono_iff_injective]
      exact Module.Flat.rTensor_preserves_injective_linearMap _
        ((ModuleCat.mono_iff_injective _).1 hS.mono_f)
    · rw [ModuleCat.epi_iff_surjective]
      exact LinearMap.rTensor_surjective _ ((ModuleCat.epi_iff_surjective _).1 hS.epi_g)
  -- Step 2: Vanishing of `H₁(T.X₂)` makes the connecting map `δ : Tor₁(S.X₃, M) → S.X₁ ⊗ M` mono.
  have hzero₂ : IsZero (T.X₂.homology 1) :=
    (ModuleCat.isZero_Tor_succ_of_flat S.X₂ M 0).of_iso (Q.isoLeftDerivedObj _ 1).symm
  have : Mono (hT.δ 1 0 rfl) := (hT.homology_exact₃ 1 0 rfl).mono_g (hzero₂.eq_of_src _ _)
  let e₀ (X : ModuleCat.{v} A) :
      ((((tensoringLeft _).obj X).mapHomologicalComplex _).obj Q.complex).homology 0 ≅ X ⊗ M :=
    asIso ((((((tensoringLeft _).obj X).mapHomologicalComplex _).obj Q.complex).homologyι 0) ≫
      Q.fromLeftDerivedZero' ((tensoringLeft _).obj X))
  have key : HomologicalComplex.homologyMap T.f 0 ≫ (e₀ S.X₂).hom = (e₀ S.X₁).hom ≫ S.f ▷ M := by
    dsimp only [T, e₀, asIso_hom]
    rw [HomologicalComplex.homologyι_naturality_assoc, Category.assoc]
    congr 1
    rw [← cancel_epi (HomologicalComplex.pOpcycles _ 0)]
    simp only [HomologicalComplex.p_opcyclesMap_assoc,
      ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero',
      ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero'_assoc]
    exact (whisker_exchange S.f (Q.π.f 0)).symm
  -- Step 3: Identify `Tor₁(S.X₃, M)` with the image of `φ = isoL.hom ≫ δ ≫ (e₀ S.X₁).hom`.
  let isoL : (((Tor (ModuleCat.{v} A) 1).obj S.X₃).obj M) ≅ T.X₃.homology 1 :=
    Q.isoLeftDerivedObj ((tensoringLeft _).obj S.X₃) 1
  have hrel : (ComplexShape.down ℕ).Rel 1 0 := rfl
  let ψ : T.X₃.homology 1 ⟶ (S.X₁ ⊗ M) := hT.δ 1 0 hrel ≫ (e₀ S.X₁).hom
  let φ : (((Tor (ModuleCat.{v} A) 1).obj S.X₃).obj M) ⟶ (S.X₁ ⊗ M) := isoL.hom ≫ ψ
  have : Mono ψ := mono_comp _ _
  have hmono : Mono φ := mono_comp isoL.hom ψ
  refine (LinearEquiv.ofInjective φ.hom ((ModuleCat.mono_iff_injective φ).1 hmono)).trans
    (LinearEquiv.ofEq _ _ ?_)
  -- Step 4: Show `range(φ) = ker(S.f ⊗ id_M)` by exactness of the homology sequence at `H₀(T.X₁)`.
  ext z
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨w, rfl⟩
    rw [LinearMap.mem_ker]
    have hψ0 : ψ ≫ (S.f ▷ M) = 0 := by
      change (hT.δ 1 0 hrel ≫ (e₀ S.X₁).hom) ≫ (S.f ▷ M) = 0
      rw [Category.assoc, ← key, ← Category.assoc, hT.δ_comp 1 0 hrel, zero_comp]
    have hcomp0 : φ ≫ (S.f ▷ M) = 0 := by
      change (isoL.hom ≫ ψ) ≫ (S.f ▷ M) = 0
      rw [Category.assoc, hψ0, comp_zero]
    have h0 : (φ ≫ (S.f ▷ M)).hom w = 0 := by
      rw [hcomp0]
      rfl
    simpa [ModuleCat.hom_whiskerRight] using h0
  · rw [LinearMap.mem_ker] at hz
    have hz' : (HomologicalComplex.homologyMap T.f 0).hom ((e₀ S.X₁).inv.hom z) = 0 := by
      apply (ModuleCat.mono_iff_injective (e₀ S.X₂).hom).1 inferInstance
      have h1 : (e₀ S.X₂).hom.hom
          ((HomologicalComplex.homologyMap T.f 0).hom ((e₀ S.X₁).inv.hom z)) =
          ((e₀ S.X₁).inv ≫ HomologicalComplex.homologyMap T.f 0 ≫ (e₀ S.X₂).hom).hom z := rfl
      rw [h1, key, Iso.inv_hom_id_assoc, map_zero]
      simpa [ModuleCat.hom_whiskerRight] using hz
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 (hT.homology_exact₁ 1 0 hrel)
      ((e₀ S.X₁).inv.hom z) hz'
    have hy' : (hT.δ 1 0 hrel).hom y = (e₀ S.X₁).inv.hom z := hy
    refine ⟨isoL.inv.hom y, ?_⟩
    have hstep : isoL.inv ≫ φ = ψ := Iso.inv_hom_id_assoc isoL ψ
    have hφy : φ.hom (isoL.inv.hom y) = ψ.hom y := congrArg (fun f ↦ f.hom y) hstep
    rw [hφy]
    change (e₀ S.X₁).hom.hom ((hT.δ 1 0 hrel).hom y) = z
    rw [hy']
    exact congrArg (fun f : S.X₁ ⊗ M ⟶ S.X₁ ⊗ M ↦ f.hom z) (e₀ S.X₁).inv_hom_id

/-- For any `P.Ring`-module `M`, `Tor₁^P(B, M)` is canonically `P.Ring`-linearly isomorphic to
`ker(I ⊗[P] M → P ⊗[P] M)`. -/
def torOneEquivKerRTensor (M : ModuleCat.{v} P.Ring) :
    (((Tor (ModuleCat.{v} P.Ring) 1).obj (ModuleCat.of P.Ring B)).obj M) ≃ₗ[P.Ring]
      LinearMap.ker (P.ker.subtype.rTensor M) :=
  torOneEquivKerRTensorOfShortExact
    (ModuleCat.shortComplex_shortExact
      (ModuleCat.shortComplexOfCompEqZero P.ker.subtype (Algebra.linearMap P.Ring B)
        (LinearMap.ext fun x ↦ x.2))
      (fun x ↦ ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩)
      Subtype.val_injective P.algebraMap_surjective) M

/-- Every element of `P.ker` annihilates `Tor₁^P(B, M)`. -/
theorem smul_torOne_eq_zero_of_mem_ker (M : ModuleCat.{v} P.Ring) {a : P.Ring} (ha : a ∈ P.ker)
    (z : (((Tor (ModuleCat.{v} P.Ring) 1).obj (ModuleCat.of P.Ring B)).obj M)) : a • z = 0 := by
  apply (torOneEquivKerRTensor P M).injective
  rw [map_smul, map_zero]
  set w := torOneEquivKerRTensor P M z
  apply Subtype.ext
  have key (t : P.ker ⊗[P.Ring] M) : a • t = (⟨a, ha⟩ : P.ker) ⊗ₜ[P.Ring]
      (_root_.TensorProduct.lid P.Ring M) (P.ker.subtype.rTensor M t) := by
    induction t using TensorProduct.inductionOn with
    | tmul x m =>
      rw [TensorProduct.smul_tmul',
        show a • x = (x : P.Ring) • (⟨a, ha⟩ : P.ker) from Subtype.ext (mul_comm a x.1),
        TensorProduct.smul_tmul]
      simp
    | add _ _ h₁ h₂ => rw [smul_add, map_add, map_add, TensorProduct.tmul_add, h₁, h₂]
  change a • w.1 = 0
  rw [key w.1, w.2, map_zero, TensorProduct.tmul_zero]

/-- Canonical `B`-module structure on `Tor₁^P(B, I)` induced by `P.Ring → B`. -/
@[instance_reducible]
def torOneKerModuleB :
    Module B (((Tor (ModuleCat.{v} P.Ring) 1).obj (ModuleCat.of P.Ring B)).obj
      (ModuleCat.of P.Ring P.ker)) where
  smul b z := (P.σ b : P.Ring) • z
  one_smul z :=
    (smul_eq_of_annihilated P (smul_torOne_eq_zero_of_mem_ker P _) (by simp) z).trans
      (one_smul _ z)
  mul_smul b₁ b₂ z :=
    (smul_eq_of_annihilated P (smul_torOne_eq_zero_of_mem_ker P _) (by simp) z).trans
      (mul_smul _ _ z)
  smul_zero _ := smul_zero _
  smul_add _ x y := smul_add _ x y
  add_smul b₁ b₂ z :=
    (smul_eq_of_annihilated P (smul_torOne_eq_zero_of_mem_ker P _) (by simp) z).trans
      (add_smul _ _ z)
  zero_smul z := smul_torOne_eq_zero_of_mem_ker P _ (by simp [RingHom.mem_ker]) z

/-- Definitional scalar action of `B` on `Tor₁^P(B, I)` via `P.σ : B → P.Ring`. -/
theorem torOneKerModuleB_smul (b : B)
    (z : (((Tor (ModuleCat.{v} P.Ring) 1).obj (ModuleCat.of P.Ring B)).obj
      (ModuleCat.of P.Ring P.ker))) :
    let _ := torOneKerModuleB P
    b • z = (P.σ b : P.Ring) • z := by rfl

/-- Compatibility of the induced `B`-module structure on `Tor₁^P(B, I)` with `algebraMap P.Ring B`.
-/
theorem torOneKerModuleB_algebraMap_smul (r : P.Ring)
    (z : (((Tor (ModuleCat.{v} P.Ring) 1).obj (ModuleCat.of P.Ring B)).obj
      (ModuleCat.of P.Ring P.ker))) :
    let _ := torOneKerModuleB P
    algebraMap P.Ring B r • z = r • z := by
  change (P.σ (algebraMap P.Ring B r) : P.Ring) • z = r • z
  exact smul_eq_of_annihilated P (smul_torOne_eq_zero_of_mem_ker P _) (by simp) z

/-- Scalar tower compatibility between `P.Ring` and `B` on `Tor₁^P(B, I)`. -/
theorem torOneKerIsScalarTower :
    let _ := torOneKerModuleB P
    IsScalarTower P.Ring B
      (((Tor (ModuleCat.{v} P.Ring) 1).obj (ModuleCat.of P.Ring B)).obj
        (ModuleCat.of P.Ring P.ker)) :=
  let _ := torOneKerModuleB P
  { smul_assoc := fun r b z ↦ by
      change (P.σ (r • b) : P.Ring) • z = r • (P.σ b : P.Ring) • z
      exact (smul_eq_of_annihilated P (smul_torOne_eq_zero_of_mem_ker P _)
        (by simp [Algebra.smul_def]) z).trans (mul_smul r (P.σ b) z) }

end TorOneKernel

/-! ### 3. Flat `Tor₁^P(B, I)` syzygy identification and transported Koszul pairing -/

section TorOneSyzygy

universe u v w'
variable {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B]
variable (P : _root_.Algebra.Extension.{v} R B)
variable {F : Type w'} [AddCommGroup F] [Module P.Ring F] (j : F →ₗ[P.Ring] P.ker)

/-- When `F` is flat over `P.Ring` and `j : F →ₗ[P.Ring] P.ker` is surjective, `Tor₁^P(B, I)` is
canonically `P.Ring`-linearly isomorphic to `(U(j) ⊓ I F) / (I • U(j))`. -/
def torOneKerEquivTorSyzygy [Module.Flat P.Ring F] (hj : Function.Surjective j) :
    (((Tor (ModuleCat.{v} P.Ring) 1).obj (ModuleCat.of P.Ring B)).obj
      (ModuleCat.of P.Ring P.ker)) ≃ₗ[P.Ring] TorSyzygy P j :=
  ((torOneEquivKerRTensor P (ModuleCat.of P.Ring P.ker)).trans
    (kerRTensorEquivGeneric P.ker j hj (syzygySubmodule P j) (syzygySubmodule_def P j))).trans
    (torSyzygyEquivQuotient P j).symm

/-- When `F` is flat over `P.Ring` and `j : F →ₗ[P.Ring] P.ker` is surjective,
`torOneKerEquivTorSyzygy` upgrades to `Tor₁^P(B, I) ≃ₗ[B] (U(j) ⊓ I F) / (I • U(j))`. -/
def torOneKerLinearEquivB [Module.Flat P.Ring F] (hj : Function.Surjective j) :
    (let _ : Module B (((Tor (ModuleCat.{v} P.Ring) 1).obj (ModuleCat.of P.Ring B)).obj
        (ModuleCat.of P.Ring P.ker)) := torOneKerModuleB P
     (((Tor (ModuleCat.{v} P.Ring) 1).obj (ModuleCat.of P.Ring B)).obj
        (ModuleCat.of P.Ring P.ker)) ≃ₗ[B] TorSyzygy P j) :=
  let _ := torOneKerModuleB P
  let _ := torOneKerIsScalarTower P
  (torOneKerEquivTorSyzygy P j hj).extendScalarsOfSurjective P.algebraMap_surjective

/-- Underlying `TorSyzygy P j` value of `torOneKerLinearEquivB P j hj`. -/
@[grind =]
theorem torOneKerLinearEquivB_apply [Module.Flat P.Ring F] (hj : Function.Surjective j)
    (z : (((Tor (ModuleCat.{v} P.Ring) 1).obj (ModuleCat.of P.Ring B)).obj
      (ModuleCat.of P.Ring P.ker))) :
    torOneKerLinearEquivB P j hj z = torOneKerEquivTorSyzygy P j hj z := by rfl

/-- Inverse evaluation formula relating `(torOneKerLinearEquivB P j hj).symm` and
`(torOneKerEquivTorSyzygy P j hj).symm`. -/
@[grind =]
theorem torOneKerLinearEquivB_symm_apply [Module.Flat P.Ring F] (hj : Function.Surjective j)
    (y : TorSyzygy P j) :
    (torOneKerLinearEquivB P j hj).symm y = (torOneKerEquivTorSyzygy P j hj).symm y := by rfl

/-- Antisymmetric Koszul pairing `⋀[B]^2 (I / I²) →ₗ[B] Tor₁^P(B, I)` for flat `F`. -/
def koszulCotangentToTorOne [Module.Flat P.Ring F] (hj : Function.Surjective j) :
    (let _ : Module B (((Tor (ModuleCat.{v} P.Ring) 1).obj (ModuleCat.of P.Ring B)).obj
        (ModuleCat.of P.Ring P.ker)) := torOneKerModuleB P
     ⋀[B]^2 P.Cotangent →ₗ[B]
      (((Tor (ModuleCat.{v} P.Ring) 1).obj (ModuleCat.of P.Ring B)).obj
        (ModuleCat.of P.Ring P.ker))) :=
  let _ := torOneKerModuleB P
  (torOneKerLinearEquivB P j hj).symm.toLinearMap ∘ₗ koszulCotangentPairing P j hj

/-- Evaluation formula for `koszulCotangentToTorOne P j hj`. -/
@[grind =]
theorem koszulCotangentToTorOne_apply [Module.Flat P.Ring F] (hj : Function.Surjective j)
    (w : ⋀[B]^2 P.Cotangent) :
    koszulCotangentToTorOne P j hj w =
      (torOneKerLinearEquivB P j hj).symm (koszulCotangentPairing P j hj w) := by rfl

/-- `torOneKerLinearEquivB` intertwines `koszulCotangentToTorOne` with `koszulCotangentPairing`. -/
@[simp]
theorem torOneKerLinearEquivB_koszulCotangentToTorOne [Module.Flat P.Ring F]
    (hj : Function.Surjective j) (w : ⋀[B]^2 P.Cotangent) :
    torOneKerLinearEquivB P j hj (koszulCotangentToTorOne P j hj w) =
      koszulCotangentPairing P j hj w :=
  (torOneKerLinearEquivB P j hj).apply_symm_apply _

end TorOneSyzygy

/-! ### 4. Cokernel formula for `H₂(T_•(P, F, j))` -/

section HomologyTwoCoker

universe u v
variable {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B]
variable (P : _root_.Algebra.Extension.{v} R B)
variable {F : Type v} [AddCommGroup F] [Module P.Ring F] (j : F →ₗ[P.Ring] P.ker)

/-- When `F` is flat over `P.Ring` and `j : F →ₗ[P.Ring] P.ker` is surjective, `H₂(T_•(P, F, j))` is
canonically `B`-linearly isomorphic to `coker(⋀[B]^2 (I / I²) → Tor₁^P(B, I))`. -/
def lichtenbaumSchlessingerHomologyTwoEquivTorOneCoker
    [Module.Flat P.Ring F] (hj : Function.Surjective j) :
    (lichtenbaumSchlessingerComplex P j).homology 2 ≃ₗ[B]
      (let _ : Module B (((Tor (ModuleCat.{v} P.Ring) 1).obj (ModuleCat.of P.Ring B)).obj
          (ModuleCat.of P.Ring P.ker)) := torOneKerModuleB P
       (((Tor (ModuleCat.{v} P.Ring) 1).obj (ModuleCat.of P.Ring B)).obj
          (ModuleCat.of P.Ring P.ker)) ⧸
        LinearMap.range (koszulCotangentToTorOne P j hj)) := by
  let _ := torOneKerModuleB P
  let π : (((Tor (ModuleCat.{v} P.Ring) 1).obj (ModuleCat.of P.Ring B)).obj
      (ModuleCat.of P.Ring P.ker)) →ₗ[B] (lichtenbaumSchlessingerComplex P j).homology 2 :=
    torSyzygyToHomologyTwo P j ∘ₗ (torOneKerLinearEquivB P j hj).toLinearMap
  refine (π.quotKerEquivOfSurjective ((torSyzygyToHomologyTwo_surjective P j).comp
    (torOneKerLinearEquivB P j hj).surjective)).symm.trans (_root_.Submodule.quotEquivOfEq _ _ ?_)
  ext x
  rw [LinearMap.mem_ker]
  change torSyzygyToHomologyTwo P j (torOneKerLinearEquivB P j hj x) = 0 ↔ _
  rw [exact_koszulCotangentPairing_torSyzygyToHomologyTwo P j hj _]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨w, ?_⟩, fun ⟨w, hwx⟩ ↦ ⟨w, ?_⟩⟩
  · change (torOneKerLinearEquivB P j hj).symm (koszulCotangentPairing P j hj w) = x
    rw [hw, LinearEquiv.symm_apply_apply]
  · rw [← hwx]
    exact ((torOneKerLinearEquivB P j hj).apply_symm_apply _).symm

/-- Inverse evaluation of `lichtenbaumSchlessingerHomologyTwoEquivTorOneCoker P j hj` on quotient
classes in `Tor₁^P(B, I) ⧸ range(koszulCotangentToTorOne P j hj)`. -/
theorem lichtenbaumSchlessingerHomologyTwoEquivTorOneCoker_symm_mk
    [Module.Flat P.Ring F] (hj : Function.Surjective j)
    (z : (((Tor (ModuleCat.{v} P.Ring) 1).obj (ModuleCat.of P.Ring B)).obj
      (ModuleCat.of P.Ring P.ker))) :
    let _ := torOneKerModuleB P
    (lichtenbaumSchlessingerHomologyTwoEquivTorOneCoker P j hj).symm
        (_root_.Submodule.Quotient.mk z) =
      torSyzygyToHomologyTwo P j (torOneKerLinearEquivB P j hj z) := by rfl

/-- Evaluation of `lichtenbaumSchlessingerHomologyTwoEquivTorOneCoker P j hj` on the image of
`z ∈ Tor₁^P(B, I)` in `H₂(T_•(P, F, j))`. -/
theorem lichtenbaumSchlessingerHomologyTwoEquivTorOneCoker_apply_torSyzygyToHomologyTwo
    [Module.Flat P.Ring F] (hj : Function.Surjective j)
    (z : (((Tor (ModuleCat.{v} P.Ring) 1).obj (ModuleCat.of P.Ring B)).obj
      (ModuleCat.of P.Ring P.ker))) :
    let _ := torOneKerModuleB P
    lichtenbaumSchlessingerHomologyTwoEquivTorOneCoker P j hj
        (torSyzygyToHomologyTwo P j (torOneKerLinearEquivB P j hj z)) =
      _root_.Submodule.Quotient.mk z := by
  let _ := torOneKerModuleB P
  rw [← lichtenbaumSchlessingerHomologyTwoEquivTorOneCoker_symm_mk P j hj z,
    LinearEquiv.apply_symm_apply]

end HomologyTwoCoker

end PaperLib.Algebra.Extension
