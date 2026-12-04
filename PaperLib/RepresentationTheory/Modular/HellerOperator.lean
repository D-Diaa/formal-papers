module

public import PaperLib.RepresentationTheory.Modular.GreenSource
public import PaperLib.RingTheory.Artinian.ProjectiveFree
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Injective
public import TauCeti.CategoryTheory.Injective.Envelope
public import TauCeti.CategoryTheory.Projective.Cover
public import TauCeti.RepresentationTheory.Rep.Dual

import PaperLib.RepresentationTheory.FDRep.Frobenius
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.Algebra.Module.Injective.Frobenius
import TauCeti.Algebra.Module.ProjectiveCover.Existence
import TauCeti.RepresentationTheory.Rep.TensorShortExact

/-!
# Heller Syzygy and Cosyzygy Operators on Modular Representations

Over a field `k` for a finite group `G`, `k[G]` is a finite-dimensional Frobenius algebra, so
projective and injective objects coincide in `Rep.{u} k G` and every finite-dimensional object
admits minimal projective covers and injective hulls. This module develops:

- Frobenius projective-injective equivalence, duality, and tensor closure
  (`Rep.module_finite_biprod`, `Rep.module_finite_dual`, `Rep.module_finite_tensor`,
  `Rep.projective_iff_injective_of_finite`, `Rep.shortExact_dualMap`, `Rep.projective_dual_iff`,
  `Rep.projective_tensor_left`, `Rep.projective_tensor_right`).
- Minimal projective covers, injective hulls, and the indecomposable projective cover criterion
  (`Rep.exists_projectiveCover`, `Rep.exists_injectiveHull`,
  `Rep.isEssentialEpi_of_indecomposable_projective`,
  `Rep.indecomposable_of_epi_indecomposable_projective`).
- Projective-free cores and integral Heller shifts `Ω^i` (`Rep.IsProjectiveFree`, `Rep.hellerPos`,
  `Rep.hellerNeg`, `Rep.hellerZero`, `Rep.hellerShift`).
- Schanuel's lemma, omnibus Heller identities (additivity, duality, invertibility, exponent
  additivity, tensor stability), and a concrete characteristic-2 witness.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped MonoidAlgebra

namespace Rep

universe u v w

attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-! ### 1. Frobenius Projective-Injective Equivalence, Duality, and Tensor Closure -/

section FrobeniusAndTensor

variable {k : Type u} {G : Type v} [Field k] [Group G]

omit [Group G] in
private lemma small_monoidAlgebra [Finite G] : Small.{u} k[G] := by
  classical obtain ⟨_, ⟨eG⟩⟩ := Finite.exists_equiv_fin G
  exact Small.mk' ((MonoidAlgebra.basis G k).reindex eG).equivFun.toEquiv
omit [Group G] in
private lemma finite_monoidAlgebra [Finite G] : Module.Finite k k[G] :=
  Module.Finite.of_basis (MonoidAlgebra.basis G k)
private lemma finite_asModule (M : Rep.{w} k G) [Module.Finite k M] :
    Module.Finite k M.ρ.asModule := Module.Finite.equiv M.ρ.asModuleEquiv.symm
private lemma isArtinian_asModule (M : Rep.{w} k G) [Module.Finite k M] :
    IsArtinian k[G] M.ρ.asModule :=
  have := finite_asModule M; isArtinian_of_tower k (S := k[G]) (M := M.ρ.asModule) inferInstance
private lemma isNoetherian_asModule (M : Rep.{w} k G) [Module.Finite k M] :
    IsNoetherian k[G] M.ρ.asModule :=
  have := finite_asModule M; isNoetherian_of_tower k (S := k[G]) (M := M.ρ.asModule) inferInstance
private lemma module_finite_of_mono {A B : Rep.{w} k G} [Module.Finite k B] (f : A ⟶ B) [Mono f] :
    Module.Finite k A :=
  Module.Finite.of_injective f.hom.toLinearMap ((Rep.mono_iff_injective f).mp ‹_›)
private lemma module_finite_of_epi {A B : Rep.{w} k G} [Module.Finite k A] (f : A ⟶ B) [Epi f] :
    Module.Finite k B :=
  Module.Finite.of_surjective f.hom.toLinearMap ((Rep.epi_iff_surjective f).mp ‹_›)
private lemma module_finite_of_retract' {A B : Rep.{w} k G} [Module.Finite k B] (r : Retract A B) :
    Module.Finite k A := have : Epi r.r := epi_of_epi_fac r.retract; module_finite_of_epi r.r

/-- The biproduct of two finite-dimensional representations is finite-dimensional. -/
theorem module_finite_biprod (A B : Rep.{w} k G) [Module.Finite k A] [Module.Finite k B] :
    Module.Finite k (A ⊞ B : Rep.{w} k G) :=
  have : Module.Finite k (Rep.of (A.ρ.prod B.ρ)) := inferInstanceAs (Module.Finite k (A × B))
  module_finite_of_epi (Rep.prodIsoProduct A B ≪≫ (biprod.isoProd A B).symm).hom

/-- The contragredient dual of a finite-dimensional representation is finite-dimensional. -/
theorem module_finite_dual (M : Rep.{u} k G) [Module.Finite k M] : Module.Finite k M.dual :=
  inferInstanceAs (Module.Finite k (Module.Dual k M))

/-- The tensor product of two finite-dimensional representations is finite-dimensional. -/
theorem module_finite_tensor (A B : Rep.{u} k G) [Module.Finite k A] [Module.Finite k B] :
    Module.Finite k (A ⊗ B : Rep.{u} k G) := Module.Finite.tensorProduct k A B

private lemma projective_of_retract {A B : Rep.{u} k G} (r : Retract A B) [Projective B] :
    Projective A := ⟨fun f e _ ↦ ⟨r.i ≫ Projective.factorThru (r.r ≫ f) e, by simp⟩⟩
private lemma injective_of_retract {A B : Rep.{u} k G} (r : Retract A B) [Injective B] :
    Injective A := ⟨fun f i _ ↦ ⟨Injective.factorThru (f ≫ r.i) i ≫ r.r, by simp⟩⟩
private lemma exists_dual_ne_zero {V : Type u} [AddCommGroup V] [Module k V] {v : V} (hv : v ≠ 0) :
    ∃ φ : Module.Dual k V, φ v ≠ 0 := by
  classical let b := Module.Basis.ofVectorSpace k V; by_contra h; push Not at h
  exact hv (b.ext_elem fun i ↦ by simpa [map_zero] using h (b.coord i))
private lemma dualMap_zero {A B : Rep.{u} k G} : dualMap (0 : A ⟶ B) = 0 := by
  ext φ a; change (dualMap (0 : A ⟶ B)).hom φ a = 0; rw [dualMap_hom_apply]; simp
private def dualIso {A B : Rep.{u} k G} (e : A ≅ B) :
    (A.dual : Rep.{u} k G) ≅ (B.dual : Rep.{u} k G) where
  hom := dualMap e.inv; inv := dualMap e.hom
  hom_inv_id := by rw [← dualMap_comp, Iso.hom_inv_id, dualMap_id]
  inv_hom_id := by rw [← dualMap_comp, Iso.inv_hom_id, dualMap_id]
private noncomputable def dualBiprodIso (X Y : Rep.{u} k G) :
    ((X ⊞ Y : Rep.{u} k G).dual : Rep.{u} k G) ≅
      (X.dual : Rep.{u} k G) ⊞ (Y.dual : Rep.{u} k G) where
  hom := biprod.lift (dualMap biprod.inl) (dualMap biprod.inr)
  inv := biprod.desc (dualMap biprod.fst) (dualMap biprod.snd)
  hom_inv_id := by
    rw [biprod.lift_desc, ← dualMap_comp, ← dualMap_comp]; ext φ v
    change (dualMap (biprod.fst ≫ biprod.inl)).hom φ v +
        (dualMap (biprod.snd ≫ biprod.inr)).hom φ v = φ v
    rw [dualMap_hom_apply, dualMap_hom_apply, ← map_add]
    exact congrArg φ (congrArg (fun f : (X ⊞ Y : Rep.{u} k G) ⟶ X ⊞ Y ↦ f.hom v) biprod.total)
  inv_hom_id := by
    refine biprod.hom_ext' _ _ (biprod.hom_ext _ _ ?_ ?_) (biprod.hom_ext _ _ ?_ ?_) <;>
      simp [← dualMap_comp, dualMap_zero]
private noncomputable def biprodIsoLeftOfIsZero (A : Rep.{u} k G) {Z : Rep.{u} k G}
    (hZ : IsZero Z) : (A ⊞ Z : Rep.{u} k G) ≅ A where
  hom := biprod.fst; inv := biprod.inl
  hom_inv_id := biprod.hom_ext' _ _ (by simp) (hZ.eq_of_src _ _); inv_hom_id := by simp
private lemma isZero_kernel_of_mono {A B : Rep.{u} k G} (f : A ⟶ B) [Mono f] :
    IsZero (kernel f) := by
  rw [IsZero.iff_id_eq_zero]; exact (cancel_mono (kernel.ι f)).mp (by simp [kernel.ι_of_mono])
private lemma isZero_cokernel_of_epi {A B : Rep.{u} k G} (f : A ⟶ B) [Epi f] :
    IsZero (cokernel f) := by
  rw [IsZero.iff_id_eq_zero]; exact (cancel_epi (cokernel.π f)).mp (by simp [cokernel.π_of_epi])
private lemma isZero_of_epi_from_isZero {A B : Rep.{u} k G} (hA : IsZero A) (π : A ⟶ B) [Epi π] :
    IsZero B := by
  rw [IsZero.iff_id_eq_zero]
  exact (cancel_epi π).mp (by rw [hA.eq_of_src π 0, zero_comp, comp_zero])
private lemma exists_stable_of_iso_biprod_right {A B Q : Rep.{u} k G}
    [Module.Finite k Q] [Projective Q] (e : A ≅ B ⊞ Q) :
    ∃ (P Q' : Rep.{u} k G), Module.Finite k P ∧ Module.Finite k Q' ∧
      Projective P ∧ Projective Q' ∧ Nonempty ((A ⊞ P : Rep.{u} k G) ≅ B ⊞ Q') := by
  let Z : Rep.{u} k G := Rep.trivial k G PUnit
  have hZ0 : IsZero Z := (Rep.isZero_iff Z).mpr inferInstance
  exact ⟨Z, Q, inferInstanceAs (Module.Finite k PUnit), ‹_›,
    ⟨fun _ _ _ ↦ ⟨0, hZ0.eq_of_src _ _⟩⟩, ‹_›, ⟨biprodIsoLeftOfIsZero A hZ0 ≪≫ e⟩⟩

/-- Over a field `k` and finite group `G`, `M` is projective iff `M.ρ.asModule` is projective. -/
theorem projective_iff_moduleProjective_asModule [Finite G] (M : Rep.{u} k G) :
    Projective M ↔ Module.Projective k[G] M.ρ.asModule := by
  have : Small.{u} k[G] := small_monoidAlgebra
  let E := Rep.equivalenceModuleMonoidAlgebra.{u} (k := k) (G := G)
  have hcat : Projective M ↔ Projective (E.functor.obj M) :=
    ⟨fun _ ↦ E.toAdjunction.map_projective M ‹_›, fun _ ↦ Projective.of_iso
      (E.unitIso.app M).symm (E.symm.toAdjunction.map_projective (E.functor.obj M) ‹_›)⟩
  rw [hcat]; exact (IsProjective.iff_projective (R := k[G]) M.ρ.asModule).symm

/-- Over a field `k`, `M : Rep.{u} k G` is injective iff `M.ρ.asModule` is injective. -/
theorem injective_iff_moduleInjective_asModule (M : Rep.{u} k G) :
    Injective M ↔ Module.Injective k[G] M.ρ.asModule := by
  let E := Rep.equivalenceModuleMonoidAlgebra.{u} (k := k) (G := G)
  have hcat : Injective M ↔ Injective (E.functor.obj M) :=
    ⟨fun _ ↦ E.symm.toAdjunction.map_injective M ‹_›, fun _ ↦ Injective.of_iso
      (E.unitIso.app M).symm (E.toAdjunction.map_injective (E.functor.obj M) ‹_›)⟩
  rw [hcat]; exact (Module.injective_iff_injective_object k[G] M.ρ.asModule).symm

/-- **Frobenius coincidence**: for finite `G` over a field `k`, `Projective M ↔ Injective M`. -/
theorem projective_iff_injective_of_finite [Finite G] (M : Rep.{u} k G) :
    Projective M ↔ Injective M := by
  have : Small.{u} k[G] := small_monoidAlgebra
  have : FiniteDimensional k k[G] := finite_monoidAlgebra
  rw [projective_iff_moduleProjective_asModule, injective_iff_moduleInjective_asModule]
  exact (PaperLib.MonoidAlgebra.isFrobeniusFunctional_identityTrace (R := k) (G := G))
    |>.moduleProjective_iff_moduleInjective M.ρ.asModule

private def transposeDual {A B : Rep.{u} k G} (f : A ⟶ B.dual) : B ⟶ A.dual :=
  Rep.ofHom
    { toLinearMap := f.hom.toLinearMap.flip
      isIntertwining' := fun g ↦ LinearMap.ext fun b ↦ LinearMap.ext fun a ↦ by
        change f.hom a (B.ρ g b) = f.hom (A.ρ g⁻¹ a) b
        have h1 : B.ρ g⁻¹ (B.ρ g b) = b := by simp [← mul_apply_eq_comp, ← map_mul]
        have h2 : A.ρ g (A.ρ g⁻¹ a) = a := by simp [← mul_apply_eq_comp, ← map_mul]
        have h3 := congrArg (fun φ : Module.Dual k B ↦ φ (B.ρ g b))
          (Rep.hom_comm_apply f g (A.ρ g⁻¹ a))
        simpa only [h2, Representation.dual_apply, Module.Dual.transpose_apply,
          LinearMap.comp_apply, h1] using h3 }
private lemma epi_dualMap_of_mono {A B : Rep.{u} k G} (f : A ⟶ B) [Mono f] : Epi (dualMap f) := by
  rw [Rep.epi_iff_surjective]
  obtain ⟨r, hr⟩ := f.hom.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ((Rep.mono_iff_injective f).mp ‹_›))
  intro φ; refine ⟨φ.comp r, LinearMap.ext fun a ↦ ?_⟩
  change (dualMap f).hom (φ.comp r) a = φ a; rw [dualMap_hom_apply]
  exact congrArg φ (LinearMap.congr_fun hr a)
private lemma mono_dualMap_of_epi {A B : Rep.{u} k G} (f : A ⟶ B) [Epi f] : Mono (dualMap f) := by
  rw [Rep.mono_iff_injective]; have hf := (Rep.epi_iff_surjective f).mp ‹_›
  intro φ ψ h; refine LinearMap.ext fun b ↦ ?_; obtain ⟨a, rfl⟩ := hf b
  have ha : (dualMap f).hom φ a = (dualMap f).hom ψ a := LinearMap.congr_fun h a
  rw [dualMap_hom_apply, dualMap_hom_apply] at ha; exact ha
private lemma mono_of_epi_dualMap {A B : Rep.{u} k G} (f : A ⟶ B) [Epi (dualMap f)] : Mono f := by
  rw [Rep.mono_iff_injective]; have hsurj := (Rep.epi_iff_surjective (dualMap f)).mp ‹_›
  refine (injective_iff_map_eq_zero f.hom).mpr fun a ha ↦ ?_
  by_contra hne; obtain ⟨φ, hφ⟩ := exists_dual_ne_zero (k := k) hne
  obtain ⟨ψ, hψ⟩ := hsurj φ; apply hφ; rw [← hψ, dualMap_hom_apply, ha, map_zero]

/-- `Rep.dualMap` sends every short exact sequence in `Rep.{u} k G` to a short exact sequence. -/
theorem shortExact_dualMap {S : ShortComplex (Rep.{u} k G)} (hS : S.ShortExact) :
    (ShortComplex.mk (dualMap S.g) (dualMap S.f)
      (by rw [← dualMap_comp, S.zero, dualMap_zero])).ShortExact := by
  have := hS.mono_f; have := hS.epi_g
  refine ShortComplex.ShortExact.mk' ?_ (mono_dualMap_of_epi S.g) (epi_dualMap_of_mono S.f)
  rw [Rep.exact_iff_function_exact]; intro φ; constructor
  · intro hφ
    have hker : LinearMap.ker S.g.hom.toLinearMap ≤ LinearMap.ker φ := by
      rw [LinearMap.exact_iff.mp ((Rep.exact_iff_function_exact S).mp hS.exact)]
      rintro _ ⟨a, rfl⟩
      have ha : (dualMap S.f).hom φ a = 0 := LinearMap.congr_fun hφ a
      rwa [dualMap_hom_apply] at ha
    obtain ⟨s, hs⟩ := S.g.hom.toLinearMap.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr ((Rep.epi_iff_surjective S.g).mp ‹_›))
    refine ⟨φ.comp s, LinearMap.ext fun x ↦ ?_⟩
    change (dualMap S.g).hom (φ.comp s) x = φ x; rw [dualMap_hom_apply]
    have hdiff : x - s (S.g.hom x) ∈ LinearMap.ker S.g.hom.toLinearMap := by
      rw [LinearMap.mem_ker, map_sub]
      have hsx : S.g.hom.toLinearMap (s (S.g.hom x)) = S.g.hom x :=
        LinearMap.congr_fun hs (S.g.hom x)
      change S.g.hom x - S.g.hom.toLinearMap (s (S.g.hom x)) = 0; rw [hsx, sub_self]
    have h0 := LinearMap.mem_ker.mp (hker hdiff)
    rw [map_sub, sub_eq_zero] at h0; exact h0.symm
  · rintro ⟨ψ, rfl⟩; ext a; change (dualMap S.f).hom ((dualMap S.g).hom ψ) a = 0
    rw [dualMap_hom_apply, dualMap_hom_apply,
      show S.g.hom (S.f.hom a) = 0 from by change (S.f ≫ S.g).hom a = 0; rw [S.zero]; rfl, map_zero]

/-- Over a field `k`, the dual `M.dual` of any projective `M : Rep.{u} k G` is injective. -/
theorem injective_dual_of_projective (M : Rep.{u} k G) [Projective M] : Injective M.dual where
  factors {E X} g i _ := by
    have : Epi (dualMap i) := epi_dualMap_of_mono i
    let h := Projective.factorThru (transposeDual g) (dualMap i)
    refine ⟨transposeDual h, Rep.hom_ext <| Representation.IntertwiningMap.ext <|
      LinearMap.ext fun e ↦ LinearMap.ext fun m ↦ ?_⟩
    have hc := LinearMap.congr_fun (congrArg (fun φ : M ⟶ E.dual ↦ φ.hom m)
      (Projective.factorThru_comp (transposeDual g) (dualMap i))) e
    change ((dualMap i).hom (h.hom m)) e = (transposeDual g).hom m e at hc
    rw [dualMap_hom_apply] at hc; exact hc

/-- For finite `G` and finite-dimensional `M : Rep.{u} k G`, `Projective M.dual ↔ Projective M`. -/
theorem projective_dual_iff [Finite G] (M : Rep.{u} k G) [Module.Finite k M] :
    Projective M.dual ↔ Projective M :=
  ⟨fun _ ↦ Projective.of_iso (doubleDualIso.{u, v, u} M).symm
      ((projective_iff_injective_of_finite M.dual.dual).mpr (injective_dual_of_projective M.dual)),
    fun _ ↦ (projective_iff_injective_of_finite M.dual).mpr (injective_dual_of_projective M)⟩

/-- For finite `G` and finite-dimensional `M : Rep.{u} k G`, `Injective M.dual ↔ Projective M`. -/
theorem injective_dual_iff [Finite G] (M : Rep.{u} k G) [Module.Finite k M] :
    Injective M.dual ↔ Projective M := by
  rw [← projective_iff_injective_of_finite, projective_dual_iff]

/-- Over a field `k`, `M ⊗ P` is projective whenever `P : Rep.{u} k G` is projective. -/
theorem projective_tensor_right (M P : Rep.{u} k G) [Projective P] :
    Projective (M ⊗ P : Rep.{u} k G) := by
  have : (ihom M).PreservesEpimorphisms :=
    ⟨fun {A B} f _ ↦ (Rep.epi_iff_surjective _).mpr fun φ ↦
      Module.projective_lifting_property f.hom.toLinearMap φ ((Rep.epi_iff_surjective f).mp ‹_›)⟩
  exact (ihom.adjunction M).map_projective P ‹_›

/-- Over a field `k`, `P ⊗ M` is projective whenever `P : Rep.{u} k G` is projective. -/
theorem projective_tensor_left (P M : Rep.{u} k G) [Projective P] :
    Projective (P ⊗ M : Rep.{u} k G) :=
  Projective.of_iso (β_ M P) (projective_tensor_right M P)

end FrobeniusAndTensor

/-! ### 2. Projective Covers, Injective Hulls, and Indecomposable Covers -/

section CoversAndHulls

variable {k : Type u} {G : Type v} [Field k] [Group G]

private lemma isEssentialMono_dualMap_of_isEssentialEpi {P M : Rep.{u} k G}
    [Module.Finite k P] {π : P ⟶ M} (hπ : TauCeti.IsEssentialEpi π) :
    TauCeti.IsEssentialMono (dualMap π) := by
  have := hπ.epi; have : Module.Finite k M := module_finite_of_epi π
  refine ⟨mono_dualMap_of_epi π, fun {X} g hg ↦ ?_⟩
  have hcomp_epi : Epi (dualMap g ≫ dualMap (dualMap π)) := by
    rw [← dualMap_comp]; exact epi_dualMap_of_mono (dualMap π ≫ g)
  have hfac : (dualMap g ≫ (doubleDualIso.{u, v, u} P).inv) ≫ π =
      (dualMap g ≫ dualMap (dualMap π)) ≫ (doubleDualIso.{u, v, u} M).inv := by
    rw [Category.assoc, Category.assoc]; congr 1
    rw [Iso.inv_comp_eq, ← Category.assoc, ← doubleDualIso_naturality π, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  have h1 : Epi ((dualMap g ≫ (doubleDualIso.{u, v, u} P).inv) ≫ π) := by
    rw [hfac]; infer_instance
  have h2 : Epi (dualMap g ≫ (doubleDualIso.{u, v, u} P).inv) := hπ.epi_of_epi_comp _ h1
  have : Epi (dualMap g) := by
    rw [show dualMap g = (dualMap g ≫ (doubleDualIso.{u, v, u} P).inv) ≫
        (doubleDualIso.{u, v, u} P).hom by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]]
    infer_instance
  exact mono_of_epi_dualMap g

private lemma isEssentialEpi_iff_isSuperfluous_ker {P M : Rep.{u} k G} (π : P ⟶ M) :
    TauCeti.IsEssentialEpi π ↔
      Function.Surjective π.hom ∧
        TauCeti.IsSuperfluous (LinearMap.ker (Rep.toModuleMonoidAlgebraMap π).hom) := by
  constructor
  · intro hπ
    have hsurj : Function.Surjective (Rep.toModuleMonoidAlgebraMap π).hom :=
      (Rep.epi_iff_surjective π).mp hπ.epi
    refine ⟨hsurj, TauCeti.isSuperfluous_iff.mpr fun N hsup ↦ ?_⟩
    let X : Rep.{u} k G := Rep.ofModuleMonoidAlgebra.obj (ModuleCat.of k[G] N)
    let g : X ⟶ P :=
      Rep.ofModuleMonoidAlgebra.map (ModuleCat.ofHom N.subtype) ≫ (Rep.unitIso P).inv
    have hgp : Function.Surjective (g ≫ π).hom := fun m ↦ by
      obtain ⟨p, hp⟩ := hsurj m
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hsup.symm ▸ Submodule.mem_top (x := p))
      refine ⟨(RestrictScalars.addEquiv k k[G] N).symm ⟨v, hv⟩, ?_⟩
      change (Rep.toModuleMonoidAlgebraMap π).hom v = m
      rw [← hp, ← huv, map_add, LinearMap.mem_ker.mp hu, zero_add]
    have hg : Epi g := hπ.epi_of_epi_comp g ((Rep.epi_iff_surjective (g ≫ π)).mpr hgp)
    rw [eq_top_iff]; intro p _
    obtain ⟨x, hx⟩ := (Rep.epi_iff_surjective g).mp hg (P.ρ.asModuleEquiv p)
    exact (P.ρ.asModuleEquiv.injective hx.symm) ▸ (RestrictScalars.addEquiv k k[G] N x).2
  · rintro ⟨hsurj, hsup⟩
    refine ⟨(Rep.epi_iff_surjective π).mpr hsurj, fun {X} g hg ↦ ?_⟩
    rw [Rep.epi_iff_surjective]
    exact hsup.surjective_of_surjective_comp (h := (Rep.toModuleMonoidAlgebraMap g).hom)
      ((Rep.epi_iff_surjective (g ≫ π)).mp hg)

variable [Finite G]

/-- Over a field `k` and a finite group `G`, every finite-dimensional representation
`M : Rep.{u} k G` admits a finite-dimensional projective cover `π : P ⟶ M`. -/
theorem exists_projectiveCover (M : Rep.{u} k G) [Module.Finite k M] :
    ∃ (P : Rep.{u} k G) (_ : Module.Finite k P) (_ : Projective P) (π : P ⟶ M),
      TauCeti.IsEssentialEpi π := by
  classical
  have : Module.Finite k k[G] := finite_monoidAlgebra
  have : Module.Finite k M.ρ.asModule := finite_asModule M
  have hMfin : Module.Finite k[G] M.ρ.asModule := Module.Finite.of_restrictScalars_finite k k[G] _
  obtain ⟨Psub, hcov⟩ := TauCeti.exists_isProjectiveCover_of_finite k k[G] M.ρ.asModule
  have : Module.Finite k[G] Psub := @TauCeti.IsProjectiveCover.finite k[G] M.ρ.asModule Psub
    _ _ _ _ _ hMfin _ hcov
  have : Module.Finite k Psub := Module.Finite.trans k[G] Psub
  have : Module.Free k Psub := Module.Free.of_divisionRing k Psub
  let e : Psub ≃ₗ[k] (Fin (Module.finrank k Psub) → k) := (Module.finBasis k Psub).equivFun
  let ρP : Representation k G (Fin (Module.finrank k Psub) → k) :=
    { toFun := fun g ↦ e.toLinearMap ∘ₗ
        { toFun := fun x ↦ (MonoidAlgebra.of k G g) • x
          map_add' := fun x y ↦ smul_add _ x y
          map_smul' := fun r x ↦ by
            simp only [RingHom.id_apply]
            rw [← algebraMap_smul k[G] r x, ← algebraMap_smul k[G] r _,
              ← mul_smul, ← mul_smul, Algebra.commutes] } ∘ₗ e.symm.toLinearMap
      map_one' := LinearMap.ext fun v ↦ by
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, map_one, one_smul,
          LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, one_apply_eq_self]
      map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun v ↦ by simp [mul_apply_eq_comp, ← mul_smul] }
  let P : Rep.{u} k G := Rep.of ρP
  let eMod : Psub ≃ₗ[k[G]] P.ρ.asModule :=
    { toFun := fun x ↦ P.ρ.asModuleEquiv.symm (e x)
      invFun := fun y ↦ e.symm (P.ρ.asModuleEquiv y)
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ by simp
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun r x ↦ by
        induction r using MonoidAlgebra.induction_on with
        | of g =>
          apply P.ρ.asModuleEquiv.injective
          simp only [RingHom.id_apply, Representation.asModuleEquiv_map_smul,
            LinearEquiv.apply_symm_apply]
          change e ((MonoidAlgebra.of k G g) • x) = ρP.asAlgebraHom (MonoidAlgebra.of k G g) (e x)
          rw [Representation.asAlgebraHom_of]; simp [ρP]
        | add _ _ h₁ h₂ => simp only [add_smul, map_add, h₁, h₂]
        | smul _ _ hr => simp only [smul_assoc, RingHom.id_apply, map_smul, hr] }
  have hPproj : Projective P :=
    have : Module.Projective k[G] Psub := hcov.projective
    (projective_iff_moduleProjective_asModule P).mpr (Module.Projective.of_equiv eMod)
  let fMod : P.ρ.asModule →ₗ[k[G]] M.ρ.asModule :=
    (Finsupp.linearCombination k[G] id ∘ₗ Psub.subtype) ∘ₗ eMod.symm.toLinearMap
  let π : P ⟶ M :=
    (Rep.unitIso P).hom ≫ Rep.ofModuleMonoidAlgebra.map (ModuleCat.ofHom fMod) ≫
      (Rep.unitIso M).inv
  have hπ_mod : (Rep.toModuleMonoidAlgebraMap π).hom = fMod := by ext; rfl
  have hπ_sup : TauCeti.IsSuperfluous (LinearMap.ker (Rep.toModuleMonoidAlgebraMap π).hom) := by
    rw [hπ_mod, LinearMap.ker_comp,
      show Submodule.comap eMod.symm.toLinearMap _ = Submodule.map eMod.toLinearMap _ from by
        ext y; simp only [Submodule.mem_comap, Submodule.mem_map, LinearEquiv.coe_coe]
        exact ⟨fun hy ↦ ⟨eMod.symm y, hy, eMod.apply_symm_apply y⟩,
          fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, eMod.symm_apply_apply]; exact hx⟩]
    exact (TauCeti.isSuperfluous_map_equiv_iff eMod).mpr hcov.isSuperfluous_ker
  exact ⟨P, inferInstanceAs (Module.Finite k (Fin _ → k)), hPproj, π,
    (isEssentialEpi_iff_isSuperfluous_ker π).mpr
      ⟨by change Function.Surjective (Rep.toModuleMonoidAlgebraMap π).hom
          rw [hπ_mod]; exact hcov.surjective.comp eMod.symm.surjective, hπ_sup⟩⟩

/-- Over a field `k` and a finite group `G`, every finite-dimensional representation
`M : Rep.{u} k G` admits a finite-dimensional injective hull `ι : M ⟶ I`. -/
theorem exists_injectiveHull (M : Rep.{u} k G) [Module.Finite k M] :
    ∃ (I : Rep.{u} k G) (_ : Module.Finite k I) (_ : Injective I) (ι : M ⟶ I),
      TauCeti.IsEssentialMono ι := by
  have : Module.Finite k M.dual := module_finite_dual M
  obtain ⟨P, _, _, π, hπ⟩ := exists_projectiveCover M.dual
  exact ⟨P.dual, module_finite_dual P, injective_dual_of_projective P,
    (doubleDualIso.{u, v, u} M).hom ≫ dualMap π,
    (TauCeti.isEssentialMono_of_isIso (doubleDualIso.{u, v, u} M).hom).comp
      (isEssentialMono_dualMap_of_isEssentialEpi hπ)⟩

/-- **Indecomposable projective cover criterion**: any epimorphism `π : P ⟶ M` from a
finite-dimensional indecomposable projective representation `P` onto a nontrivial
finite-dimensional representation `M` is an essential epimorphism (projective cover). -/
theorem isEssentialEpi_of_indecomposable_projective {P M : Rep.{u} k G}
    [Module.Finite k M] [Projective P] (hP : Indecomposable P) (hM : Nontrivial M.V)
    (π : P ⟶ M) [Epi π] : TauCeti.IsEssentialEpi π := by
  obtain ⟨P', _, hP'proj, π', hπ'⟩ := exists_projectiveCover M
  obtain ⟨g, hg_comp, hg_split⟩ := hπ'.exists_comp_eq_and_isSplitEpi (f := π) inferInstance
  have := hπ'.epi
  have hP'_nz : ¬ IsZero P' := fun hz ↦
    not_subsingleton M.V ((Rep.isZero_iff M).mp (isZero_of_epi_from_isZero hz π'))
  have hidem : (g ≫ section_ g) ≫ (g ≫ section_ g) = g ≫ section_ g := by
    simp only [Category.assoc, IsSplitEpi.id_assoc]
  rcases TauCeti.idempotent_eq_zero_or_id_of_indecomposable hP hidem with h0 | h1
  · exfalso; apply hP'_nz; rw [IsZero.iff_id_eq_zero]
    calc 𝟙 P' = section_ g ≫ (g ≫ section_ g) ≫ g := by
          simp only [Category.assoc, IsSplitEpi.id_assoc, IsSplitEpi.id]
      _ = 0 := by rw [h0, zero_comp, comp_zero]
  · have : IsIso g := ⟨⟨section_ g, h1, IsSplitEpi.id g⟩⟩
    rw [← hg_comp]; exact (TauCeti.isEssentialEpi_of_isIso g).comp hπ'

/-- Any nonzero finite-dimensional quotient `M` of a finite-dimensional indecomposable projective
representation `P` is indecomposable. -/
theorem indecomposable_of_epi_indecomposable_projective {P M : Rep.{u} k G}
    [Module.Finite k P] [Module.Finite k M] [Projective P] (hP : Indecomposable P)
    (hM : Nontrivial M.V) (π : P ⟶ M) [Epi π] : Indecomposable M := by
  have : IsLocalRing (End P) := (Rep.indecomposable_iff_isLocalRing_end_of_field P).mp hP
  refine ⟨fun hz ↦ not_subsingleton M.V ((Rep.isZero_iff M).mp hz), fun A B e ↦ ?_⟩
  let q : P ⟶ A ⊞ B := π ≫ e.hom
  have hq : TauCeti.IsEssentialEpi q :=
    (isEssentialEpi_of_indecomposable_projective hP hM π).comp (TauCeti.isEssentialEpi_of_isIso _)
  have := hq.epi
  let u : P ⟶ P := Projective.factorThru (q ≫ biprod.fst ≫ biprod.inl) q
  let v : P ⟶ P := Projective.factorThru (q ≫ biprod.snd ≫ biprod.inr) q
  have huv_q : (u + v) ≫ q = q := by
    rw [Preadditive.add_comp, Projective.factorThru_comp, Projective.factorThru_comp,
      ← Preadditive.comp_add, biprod.total, Category.comp_id]
  have huv_epi : Epi (u + v) := hq.epi_of_epi_comp (u + v) (huv_q.symm ▸ ‹Epi q›)
  have huv_bij : Function.Bijective (u + v).hom.toLinearMap :=
    ⟨LinearMap.injective_iff_surjective.mpr ((Rep.epi_iff_surjective (u + v)).mp huv_epi),
      (Rep.epi_iff_surjective (u + v)).mp huv_epi⟩
  let eUV : P ≅ P := Rep.mkIso (Representation.Equiv.mk
    (LinearEquiv.ofBijective (u + v).hom.toLinearMap huv_bij) (u + v).hom.isIntertwining')
  have heUV : eUV.hom = u + v := by ext; rfl
  have huv_unit : IsUnit (End.of u + End.of v) :=
    ⟨⟨End.of (u + v), End.of eUV.inv, End.ext (heUV ▸ eUV.inv_hom_id),
      End.ext (heUV ▸ eUV.hom_inv_id)⟩, rfl⟩
  have hEpiOfUnit : ∀ {f : P ⟶ P}, IsUnit (End.of f) → Epi f := by
    rintro f ⟨w, hw⟩; have hwf : w.val.asHom = f := congrArg End.asHom hw
    exact epi_of_epi_fac
      (show w.inv.asHom ≫ f = 𝟙 P by rw [← hwf]; exact congrArg End.asHom w.mul_inv)
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add huv_unit with hu | hv
  · right; have := hEpiOfUnit hu
    have h0 : u ≫ q ≫ biprod.snd = 0 := by
      rw [← Category.assoc, Projective.factorThru_comp]; simp [Category.assoc]
    have hsnd0 : biprod.snd = (0 : A ⊞ B ⟶ B) :=
      (cancel_epi q).mp ((cancel_epi u).mp (by simpa [Category.assoc] using h0))
    rw [IsZero.iff_id_eq_zero, ← biprod.inr_snd (X := A) (Y := B), hsnd0, comp_zero]
  · left; have := hEpiOfUnit hv
    have h0 : v ≫ q ≫ biprod.fst = 0 := by
      rw [← Category.assoc, Projective.factorThru_comp]; simp [Category.assoc]
    have hfst0 : biprod.fst = (0 : A ⊞ B ⟶ A) :=
      (cancel_epi q).mp ((cancel_epi v).mp (by simpa [Category.assoc] using h0))
    rw [IsZero.iff_id_eq_zero, ← biprod.inl_fst (X := A) (Y := B), hfst0, comp_zero]

end CoversAndHulls

/-! ### 3. Projective-Free Representations and Heller Shift Operators -/

section ProjectiveFreeAndDefs

variable {k : Type u} {G : Type v}

/-- A representation `M : Rep.{w} k G` is **projective-free** (`Rep.IsProjectiveFree M`) if its
underlying `k[G]`-module `M.ρ.asModule` has no nonzero projective direct summand. -/
@[expose] def IsProjectiveFree [CommRing k] [Monoid G] (M : Rep.{w} k G) : Prop :=
  Module.IsProjectiveFree k[G] M.ρ.asModule

/-- Definitional equation for `Rep.IsProjectiveFree`. -/
theorem isProjectiveFree_def [CommRing k] [Monoid G] (M : Rep.{w} k G) :
    IsProjectiveFree M = Module.IsProjectiveFree k[G] M.ρ.asModule := rfl

/-- Unfolding equivalence for `Rep.IsProjectiveFree`. -/
@[simp, grind =]
theorem isProjectiveFree_iff [CommRing k] [Monoid G] (M : Rep.{w} k G) :
    IsProjectiveFree M ↔ Module.IsProjectiveFree k[G] M.ρ.asModule := Iff.rfl

variable [Field k] [Group G]

/-- Projective-freeness is invariant under isomorphism in `Rep.{w} k G`. -/
theorem isProjectiveFree_of_iso {M N : Rep.{w} k G} (e : M ≅ N) (hM : IsProjectiveFree M) :
    IsProjectiveFree N :=
  (((Rep.equivalenceModuleMonoidAlgebra.{w} (k := k) (G := G)).functor.mapIso e)
    |>.toLinearEquiv.isProjectiveFree_iff).mp hM

/-- Isomorphic representations have the same projective-freeness property. -/
theorem isProjectiveFree_congr {M N : Rep.{w} k G} (e : M ≅ N) :
    IsProjectiveFree M ↔ IsProjectiveFree N :=
  ⟨isProjectiveFree_of_iso e, isProjectiveFree_of_iso e.symm⟩

/-- Every zero representation is projective-free. -/
theorem isProjectiveFree_of_isZero {M : Rep.{w} k G} (hM : IsZero M) : IsProjectiveFree M :=
  have : Subsingleton M.V := (Rep.isZero_iff M).mp hM
  have : Subsingleton M.ρ.asModule := M.ρ.asModuleEquiv.toEquiv.subsingleton
  Module.isProjectiveFree_of_subsingleton

private noncomputable def biprodAsModuleIso (A B : Rep.{u} k G) :
    (Rep.equivalenceModuleMonoidAlgebra.{u} (k := k) (G := G)).functor.obj (A ⊞ B) ≅
      ModuleCat.of k[G] (A.ρ.asModule × B.ρ.asModule) :=
  have : PreservesBinaryBiproducts
      (Rep.equivalenceModuleMonoidAlgebra.{u} (k := k) (G := G)).functor :=
    preservesBinaryBiproducts_of_preservesBiproducts _
  (Rep.equivalenceModuleMonoidAlgebra.{u} (k := k) (G := G)).functor.mapBiprod A B ≪≫
    ModuleCat.biprodIsoProd _ _

variable [Finite G]

/-- Categorical split-retract characterization of `Rep.IsProjectiveFree` in `Rep.{u} k G`:
`M` is projective-free if and only if every projective retract of `M` is zero. -/
theorem isProjectiveFree_iff_forall_retract_projective (M : Rep.{u} k G) :
    IsProjectiveFree M ↔ ∀ P : Rep.{u} k G, Projective P → Retract P M → IsZero P := by
  rw [isProjectiveFree_iff, Module.isProjectiveFree_iff_forall_split]
  let E := Rep.equivalenceModuleMonoidAlgebra.{u} (k := k) (G := G)
  constructor
  · intro h P hP r
    have hri : (E.functor.map r.r).hom ∘ₗ (E.functor.map r.i).hom = LinearMap.id :=
      congrArg ModuleCat.Hom.hom (show E.functor.map r.i ≫ E.functor.map r.r = 𝟙 _ by
        rw [← E.functor.map_comp, r.retract, E.functor.map_id])
    have : Subsingleton P.ρ.asModule := @h P.ρ.asModule _ _
      ((projective_iff_moduleProjective_asModule P).mp hP)
      (E.functor.map r.i).hom (E.functor.map r.r).hom hri
    exact (Rep.isZero_iff P).mpr P.ρ.asModuleEquiv.symm.toEquiv.subsingleton
  · intro h P _ _ hPmod i r hri
    let Prep : Rep.{u} k G := E.inverse.obj (ModuleCat.of k[G] P)
    let eP : E.functor.obj Prep ≅ ModuleCat.of k[G] P := E.counitIso.app (ModuleCat.of k[G] P)
    have hPrep : Projective Prep := (projective_iff_moduleProjective_asModule Prep).mpr
      (Module.Projective.of_equiv eP.symm.toLinearEquiv)
    let i' : ModuleCat.of k[G] P ⟶ E.functor.obj M := ModuleCat.ofHom i
    let r' : E.functor.obj M ⟶ ModuleCat.of k[G] P := ModuleCat.ofHom r
    let rRep : Retract Prep M :=
      { i := E.inverse.map i' ≫ (E.unitIso.app M).inv
        r := (E.unitIso.app M).hom ≫ E.inverse.map r'
        retract := by
          rw [Category.assoc, Iso.inv_hom_id_assoc, ← E.inverse.map_comp,
            show i' ≫ r' = 𝟙 (ModuleCat.of k[G] P) from ModuleCat.hom_ext hri, E.inverse.map_id] }
    have : Subsingleton Prep.V := (Rep.isZero_iff Prep).mp (h Prep hPrep rRep)
    have : Subsingleton (E.functor.obj Prep) := Prep.ρ.asModuleEquiv.toEquiv.subsingleton
    exact eP.symm.toLinearEquiv.toEquiv.subsingleton

/-- Any retract of a projective-free representation is projective-free. -/
theorem IsProjectiveFree.of_retract {M N : Rep.{u} k G} (hM : IsProjectiveFree M)
    (r : Retract N M) : IsProjectiveFree N := by
  rw [isProjectiveFree_iff_forall_retract_projective] at hM ⊢
  exact fun P hP rP ↦ hM P hP (rP.trans r)

/-- An indecomposable non-projective representation is projective-free. -/
theorem isProjectiveFree_of_indecomposable_not_projective {M : Rep.{u} k G}
    (hInd : Indecomposable M) (hNotProj : ¬ Projective M) : IsProjectiveFree M := by
  rw [isProjectiveFree_iff_forall_retract_projective]; intro P hP r; by_contra hPnz
  have hidem : (r.r ≫ r.i) ≫ (r.r ≫ r.i) = r.r ≫ r.i := by
    simp only [Category.assoc, Retract.retract_assoc]
  rcases TauCeti.idempotent_eq_zero_or_id_of_indecomposable hInd hidem with h0 | h1
  · apply hPnz; rw [IsZero.iff_id_eq_zero]
    calc 𝟙 P = r.i ≫ (r.r ≫ r.i) ≫ r.r := by
          simp only [Category.assoc, Retract.retract_assoc, r.retract]
      _ = 0 := by rw [h0, zero_comp, comp_zero]
  · have : IsIso r.i := ⟨⟨r.r, r.retract, h1⟩⟩
    exact hNotProj (Projective.of_iso (asIso r.i) hP)

/-- A finite-dimensional biproduct `M₁ ⊞ M₂` is projective-free if and only if both `M₁` and
`M₂` are projective-free. -/
theorem isProjectiveFree_biprod_iff (M₁ M₂ : Rep.{u} k G)
    [Module.Finite k M₁] [Module.Finite k M₂] :
    IsProjectiveFree (M₁ ⊞ M₂ : Rep.{u} k G) ↔ IsProjectiveFree M₁ ∧ IsProjectiveFree M₂ := by
  refine ⟨fun h ↦ ⟨h.of_retract ⟨biprod.inl, biprod.fst, by simp⟩,
    h.of_retract ⟨biprod.inr, biprod.snd, by simp⟩⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  let eBip : (M₁ ⊞ M₂ : Rep.{u} k G).ρ.asModule ≃ₗ[k[G]] (M₁.ρ.asModule × M₂.ρ.asModule) :=
    (biprodAsModuleIso M₁ M₂).toLinearEquiv
  rw [isProjectiveFree_iff, eBip.isProjectiveFree_iff]
  have := isArtinian_asModule M₁; have := isNoetherian_asModule M₁
  have := isArtinian_asModule M₂; have := isNoetherian_asModule M₂
  rw [Module.isProjectiveFree_iff_forall_isIndecomposableModule]
  intro U ⟨V, hUV⟩ hU_ind hU_proj
  let eUV := Submodule.prodEquivOfIsCompl U V hUV
  let r : (M₁.ρ.asModule × M₂.ρ.asModule) →ₗ[k[G]] U :=
    (LinearMap.fst k[G] U V).comp eUV.symm.toLinearMap
  have hri : r.comp U.subtype = LinearMap.id := LinearMap.ext fun x ↦ by
    have h1 : eUV.symm x.1 = (x, 0) := eUV.injective (by simp [eUV])
    change (eUV.symm x.1).1 = x; rw [h1]
  have hne : TauCeti.indecomposableMultiplicity k[G] (M₁.ρ.asModule × M₂.ρ.asModule) U ≠ 0 :=
    (TauCeti.indecomposableMultiplicity_ne_zero_iff_exists_split hU_ind).mpr ⟨U.subtype, r, hri⟩
  rw [TauCeti.indecomposableMultiplicity_prod,
    Module.indecomposableMultiplicity_eq_zero_of_isProjectiveFree h₁,
    Module.indecomposableMultiplicity_eq_zero_of_isProjectiveFree h₂, add_zero] at hne
  exact hne rfl

/-- A finite-dimensional representation `M : Rep.{u} k G` is projective-free if and only if its
dual `M.dual` is projective-free. -/
theorem isProjectiveFree_dual_iff (M : Rep.{u} k G) [Module.Finite k M] :
    IsProjectiveFree M.dual ↔ IsProjectiveFree M := by
  have hfwd : ∀ (N : Rep.{u} k G) [Module.Finite k N],
      IsProjectiveFree N → IsProjectiveFree N.dual := fun N _ hN ↦ by
    rw [isProjectiveFree_iff_forall_retract_projective] at hN ⊢; intro P hP r
    have : Module.Finite k N.dual := module_finite_dual N
    have : Module.Finite k P := module_finite_of_retract' r
    have hPd0 : IsZero P.dual := hN P.dual ((projective_dual_iff P).mpr hP)
      ⟨dualMap r.r ≫ (doubleDualIso.{u, v, u} N).inv, (doubleDualIso.{u, v, u} N).hom ≫ dualMap r.i,
        by rw [Category.assoc, Iso.inv_hom_id_assoc, ← dualMap_comp, r.retract, dualMap_id]⟩
    have : IsZero P.dual.dual := by
      rw [IsZero.iff_id_eq_zero, ← dualMap_id, hPd0.eq_of_src (𝟙 P.dual) 0, dualMap_zero]
    exact this.of_iso (doubleDualIso.{u, v, u} P)
  exact ⟨fun h ↦ (isProjectiveFree_congr (doubleDualIso.{u, v, u} M)).mpr (hfwd M.dual h), hfwd M⟩

/-- **Projective-free / projective core decomposition in `Rep.{u} k G`**: every finite-dimensional
representation `M` decomposes as `M ≅ U₀ ⊞ P` with `U₀` projective-free and `P` projective. -/
theorem exists_iso_biprod_projectiveFree_projective (M : Rep.{u} k G) [Module.Finite k M] :
    ∃ (U₀ P : Rep.{u} k G) (_ : Module.Finite k U₀) (_ : Module.Finite k P),
      IsProjectiveFree U₀ ∧ Projective P ∧ Nonempty (M ≅ U₀ ⊞ P) := by
  have := isArtinian_asModule M
  obtain ⟨U₀m, Pm, _, _, _, _, hU₀m, hPm, ⟨eMod⟩⟩ :=
    Module.exists_linearEquiv_isProjectiveFree_prod_projective (R := k[G]) (M := M.ρ.asModule)
  let E := Rep.equivalenceModuleMonoidAlgebra.{u} (k := k) (G := G)
  let U₀ : Rep.{u} k G := E.inverse.obj (ModuleCat.of k[G] U₀m)
  let P : Rep.{u} k G := E.inverse.obj (ModuleCat.of k[G] Pm)
  let eU : E.functor.obj U₀ ≅ ModuleCat.of k[G] U₀m := E.counitIso.app (ModuleCat.of k[G] U₀m)
  let eP : E.functor.obj P ≅ ModuleCat.of k[G] Pm := E.counitIso.app (ModuleCat.of k[G] Pm)
  let eBip := biprodAsModuleIso U₀ P ≪≫ (eU.toLinearEquiv.prodCongr eP.toLinearEquiv).toModuleIso
  let iso : M ≅ U₀ ⊞ P := E.fullyFaithfulFunctor.preimageIso (eMod.toModuleIso ≪≫ eBip.symm)
  exact ⟨U₀, P,
    module_finite_of_retract' (⟨biprod.inl ≫ iso.inv, iso.hom ≫ biprod.fst, by simp⟩ : Retract _ M),
    module_finite_of_retract' (⟨biprod.inr ≫ iso.inv, iso.hom ≫ biprod.snd, by simp⟩ : Retract _ M),
    (eU.toLinearEquiv.isProjectiveFree_iff).mpr hU₀m,
    (projective_iff_moduleProjective_asModule P).mpr
      (Module.Projective.of_equiv eP.symm.toLinearEquiv), ⟨iso⟩⟩

/-- **Krull–Schmidt uniqueness of the projective-free core**: if `U₀ ⊞ P ≅ U₀' ⊞ P'` with
`U₀, U₀'` finite-dimensional projective-free and `P, P'` finite-dimensional projective, then
`U₀ ≅ U₀'`. -/
theorem nonempty_iso_left_of_biprod_projective_iso {U₀ P U₀' P' : Rep.{u} k G}
    [Module.Finite k U₀] [Module.Finite k P] [Module.Finite k U₀'] [Module.Finite k P']
    (hU₀ : IsProjectiveFree U₀) (hU₀' : IsProjectiveFree U₀')
    (hP : Projective P) (hP' : Projective P') (e : U₀ ⊞ P ≅ U₀' ⊞ P') :
    Nonempty (U₀ ≅ U₀') := by
  let E := Rep.equivalenceModuleMonoidAlgebra.{u} (k := k) (G := G)
  let eMod := ((biprodAsModuleIso U₀ P).symm ≪≫ E.functor.mapIso e ≪≫
    biprodAsModuleIso U₀' P').toLinearEquiv
  have := isArtinian_asModule U₀; have := isArtinian_asModule P
  have := isArtinian_asModule U₀'; have := isNoetherian_asModule U₀'
  have := isArtinian_asModule P'; have := isNoetherian_asModule P'
  have : Module.Projective k[G] P.ρ.asModule := (projective_iff_moduleProjective_asModule P).mp hP
  have : Module.Projective k[G] P'.ρ.asModule :=
    (projective_iff_moduleProjective_asModule P').mp hP'
  obtain ⟨eU⟩ := Module.nonempty_linearEquiv_left_of_isProjectiveFree_prod_projective hU₀ hU₀' eMod
  exact ⟨E.fullyFaithfulFunctor.preimageIso eU.toModuleIso⟩

private noncomputable def chosenCoverObj (M : Rep.{u} k G) [Module.Finite k M] : Rep.{u} k G :=
  (exists_projectiveCover M).choose
private lemma chosenCover_finite (M : Rep.{u} k G) [Module.Finite k M] :
    Module.Finite k (chosenCoverObj M) := (exists_projectiveCover M).choose_spec.choose
private lemma chosenCover_projective (M : Rep.{u} k G) [Module.Finite k M] :
    Projective (chosenCoverObj M) := (exists_projectiveCover M).choose_spec.choose_spec.choose
private noncomputable def chosenCoverHom (M : Rep.{u} k G) [Module.Finite k M] :
    chosenCoverObj M ⟶ M := (exists_projectiveCover M).choose_spec.choose_spec.choose_spec.choose
private lemma chosenCover_isEssentialEpi (M : Rep.{u} k G) [Module.Finite k M] :
    TauCeti.IsEssentialEpi (chosenCoverHom M) :=
  (exists_projectiveCover M).choose_spec.choose_spec.choose_spec.choose_spec
private noncomputable def chosenHullObj (M : Rep.{u} k G) [Module.Finite k M] : Rep.{u} k G :=
  (exists_injectiveHull M).choose
private lemma chosenHull_finite (M : Rep.{u} k G) [Module.Finite k M] :
    Module.Finite k (chosenHullObj M) := (exists_injectiveHull M).choose_spec.choose
private lemma chosenHull_injective (M : Rep.{u} k G) [Module.Finite k M] :
    Injective (chosenHullObj M) := (exists_injectiveHull M).choose_spec.choose_spec.choose
private noncomputable def chosenHullHom (M : Rep.{u} k G) [Module.Finite k M] :
    M ⟶ chosenHullObj M := (exists_injectiveHull M).choose_spec.choose_spec.choose_spec.choose
private lemma chosenHull_isEssentialMono (M : Rep.{u} k G) [Module.Finite k M] :
    TauCeti.IsEssentialMono (chosenHullHom M) :=
  (exists_injectiveHull M).choose_spec.choose_spec.choose_spec.choose_spec

/-- **First Heller syzygy operator `Ω^1(M)`**: kernel of a minimal projective cover of `M`. -/
noncomputable def hellerPos (M : Rep.{u} k G) [Module.Finite k M] : Rep.{u} k G :=
  kernel (chosenCoverHom M)

/-- `Rep.hellerPos M` is finite-dimensional over `k`. -/
instance instModuleFiniteHellerPos (M : Rep.{u} k G) [Module.Finite k M] :
    Module.Finite k (hellerPos M) := by
  change Module.Finite k (kernel (chosenCoverHom M) : Rep.{u} k G)
  have := chosenCover_finite M; exact module_finite_of_mono (kernel.ι (chosenCoverHom M))

/-- **First Heller cosyzygy operator `Ω⁻¹(M)`**: cokernel of a minimal injective hull of `M`. -/
noncomputable def hellerNeg (M : Rep.{u} k G) [Module.Finite k M] : Rep.{u} k G :=
  cokernel (chosenHullHom M)

/-- `Rep.hellerNeg M` is finite-dimensional over `k`. -/
instance instModuleFiniteHellerNeg (M : Rep.{u} k G) [Module.Finite k M] :
    Module.Finite k (hellerNeg M) := by
  change Module.Finite k (cokernel (chosenHullHom M) : Rep.{u} k G)
  have := chosenHull_finite M; exact module_finite_of_epi (cokernel.π (chosenHullHom M))

/-- **Projective-free core `Ω^0(M)`**: chosen projective-free summand with `M ≅ Ω^0(M) ⊞ P`. -/
noncomputable def hellerZero (M : Rep.{u} k G) [Module.Finite k M] : Rep.{u} k G :=
  (exists_iso_biprod_projectiveFree_projective M).choose

/-- `Rep.hellerZero M` is finite-dimensional over `k`. -/
instance instModuleFiniteHellerZero (M : Rep.{u} k G) [Module.Finite k M] :
    Module.Finite k (hellerZero M) :=
  (exists_iso_biprod_projectiveFree_projective M).choose_spec.choose_spec.choose

/-- `Rep.hellerZero M` is projective-free. -/
theorem isProjectiveFree_hellerZero (M : Rep.{u} k G) [Module.Finite k M] :
    IsProjectiveFree (hellerZero M) :=
  (exists_iso_biprod_projectiveFree_projective M).choose_spec.choose_spec.choose_spec.choose_spec.1

/-- Every finite-dimensional `M` satisfies `M ≅ hellerZero M ⊞ P` for a projective `P`. -/
theorem exists_projective_iso_hellerZero_biprod (M : Rep.{u} k G) [Module.Finite k M] :
    ∃ (P : Rep.{u} k G) (_ : Module.Finite k P),
      Projective P ∧ Nonempty (M ≅ hellerZero M ⊞ P) := by
  let h := (exists_iso_biprod_projectiveFree_projective M).choose_spec
  exact ⟨h.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.2.1, h.choose_spec.choose_spec.choose_spec.2.2⟩

private noncomputable def iterFin
    (f : ∀ (M : Rep.{u} k G) [Module.Finite k M], Σ' N : Rep.{u} k G, Module.Finite k N) :
    ℕ → ∀ (M : Rep.{u} k G) [Module.Finite k M], Σ' N : Rep.{u} k G, Module.Finite k N
  | 0, M, _ => f M
  | n + 1, M, _ => let r := iterFin f n M; have := r.2; f r.1

/-- **Integral Heller shift operator `Ω^i(M)`** (`i : ℤ`): `hellerZero M` for `i = 0`, iterated
`hellerPos` for `i > 0`, and iterated `hellerNeg` for `i < 0`. -/
noncomputable def hellerShift : ℤ → ∀ (M : Rep.{u} k G) [Module.Finite k M], Rep.{u} k G
  | Int.ofNat 0, M, _ => hellerZero M
  | Int.ofNat (n + 1), M, _ => (iterFin (fun N _ ↦ ⟨hellerPos N, inferInstance⟩) n M).1
  | Int.negSucc n, M, _ => (iterFin (fun N _ ↦ ⟨hellerNeg N, inferInstance⟩) n M).1

/-- `Rep.hellerShift i M` is finite-dimensional over `k` for every `i : ℤ`. -/
instance instModuleFiniteHellerShift (i : ℤ) (M : Rep.{u} k G) [Module.Finite k M] :
    Module.Finite k (hellerShift i M) := by
  cases i with
  | ofNat n => cases n with
    | zero => exact instModuleFiniteHellerZero M
    | succ n => exact (iterFin (fun N _ ↦ ⟨hellerPos N, inferInstance⟩) n M).2
  | negSucc n => exact (iterFin (fun N _ ↦ ⟨hellerNeg N, inferInstance⟩) n M).2

/-- `Rep.hellerShift 0 M = Rep.hellerZero M`. -/
@[simp] theorem hellerShift_zero (M : Rep.{u} k G) [Module.Finite k M] :
    hellerShift 0 M = hellerZero M := by unfold hellerShift; rfl

/-- `Rep.hellerShift 1 M = Rep.hellerPos M`. -/
@[simp] theorem hellerShift_one (M : Rep.{u} k G) [Module.Finite k M] :
    hellerShift 1 M = hellerPos M := by unfold hellerShift iterFin; rfl

/-- `Rep.hellerShift (-1) M = Rep.hellerNeg M`. -/
@[simp] theorem hellerShift_neg_one (M : Rep.{u} k G) [Module.Finite k M] :
    hellerShift (-1) M = hellerNeg M := by unfold hellerShift iterFin; rfl

/-- Stepping a positive Heller shift by `+1` applies `Rep.hellerPos`. -/
@[simp] theorem hellerShift_ofNat_succ_succ (n : ℕ) (M : Rep.{u} k G) [Module.Finite k M] :
    hellerShift ((n : ℤ) + 2) M = hellerPos (hellerShift ((n : ℤ) + 1) M) := by
  rw [show (n : ℤ) + 2 = Int.ofNat (n + 2) from rfl,
    show (n : ℤ) + 1 = Int.ofNat (n + 1) from rfl]
  rfl

/-- Stepping a negative Heller shift by `-1` applies `Rep.hellerNeg`. -/
@[simp] theorem hellerShift_negSucc_succ (n : ℕ) (M : Rep.{u} k G) [Module.Finite k M] :
    hellerShift (Int.negSucc (n + 1)) M = hellerNeg (hellerShift (Int.negSucc n) M) := by
  change (iterFin (fun N _ ↦ ⟨hellerNeg N, inferInstance⟩) (n + 1) M).1 =
    @hellerNeg k G _ _ _ (iterFin (fun N _ ↦ ⟨hellerNeg N, inferInstance⟩) n M).1
      (instModuleFiniteHellerShift (Int.negSucc n) M)
  rfl

end ProjectiveFreeAndDefs

/-! ### 4. Characterization, Schanuel's Lemma, and Projective-Freeness of Syzygies -/

section CharacterizationAndSchanuel

variable {k : Type u} {G : Type v} [Field k] [Group G] [Finite G]

/-- **Uniqueness of the first syzygy**: for any projective cover `π : P ⟶ M`,
`hellerPos M ≅ kernel π`. -/
theorem hellerPos_iso_kernel_of_isEssentialEpi {P M : Rep.{u} k G} [Module.Finite k M]
    [Projective P] {π : P ⟶ M} (hπ : TauCeti.IsEssentialEpi π) :
    Nonempty (hellerPos M ≅ kernel π) := by
  have := chosenCover_projective M; obtain ⟨e, he⟩ := (chosenCover_isEssentialEpi M).exists_iso hπ
  exact ⟨kernel.mapIso (chosenCoverHom M) π e (Iso.refl M) (by simp [he])⟩

/-- **Uniqueness of the first cosyzygy**: for any injective hull `ι : M ⟶ I`,
`hellerNeg M ≅ cokernel ι`. -/
theorem hellerNeg_iso_cokernel_of_isEssentialMono {M I : Rep.{u} k G} [Module.Finite k M]
    [Injective I] {ι : M ⟶ I} (hι : TauCeti.IsEssentialMono ι) :
    Nonempty (hellerNeg M ≅ cokernel ι) := by
  have := chosenHull_injective M; obtain ⟨e, he⟩ := (chosenHull_isEssentialMono M).exists_iso hι
  exact ⟨cokernel.mapIso (chosenHullHom M) ι (Iso.refl M) e (by simp [he])⟩

/-- `Rep.hellerPos` preserves isomorphism. -/
theorem hellerPos_iso_of_iso {M N : Rep.{u} k G} [Module.Finite k M] [Module.Finite k N]
    (e : M ≅ N) : Nonempty (hellerPos M ≅ hellerPos N) := by
  have := chosenCover_projective M
  obtain ⟨iso⟩ := hellerPos_iso_kernel_of_isEssentialEpi
    ((chosenCover_isEssentialEpi M).comp (TauCeti.isEssentialEpi_of_isIso e.hom))
  exact ⟨kernel.mapIso (chosenCoverHom M) (chosenCoverHom M ≫ e.hom) (Iso.refl _) e (by simp) ≪≫
    iso.symm⟩

/-- `Rep.hellerNeg` preserves isomorphism. -/
theorem hellerNeg_iso_of_iso {M N : Rep.{u} k G} [Module.Finite k M] [Module.Finite k N]
    (e : M ≅ N) : Nonempty (hellerNeg M ≅ hellerNeg N) := by
  have := chosenHull_injective N
  obtain ⟨iso⟩ := hellerNeg_iso_cokernel_of_isEssentialMono
    ((TauCeti.isEssentialMono_of_isIso e.hom).comp (chosenHull_isEssentialMono N))
  exact ⟨iso ≪≫ cokernel.mapIso (e.hom ≫ chosenHullHom N) (chosenHullHom N) e (Iso.refl _)
    (by simp)⟩

/-- `Rep.hellerZero` preserves isomorphism. -/
theorem hellerZero_iso_of_iso {M N : Rep.{u} k G} [Module.Finite k M] [Module.Finite k N]
    (e : M ≅ N) : Nonempty (hellerZero M ≅ hellerZero N) := by
  obtain ⟨PM, _, hPM, ⟨eM⟩⟩ := exists_projective_iso_hellerZero_biprod M
  obtain ⟨PN, _, hPN, ⟨eN⟩⟩ := exists_projective_iso_hellerZero_biprod N
  exact nonempty_iso_left_of_biprod_projective_iso (isProjectiveFree_hellerZero M)
    (isProjectiveFree_hellerZero N) hPM hPN (eM.symm ≪≫ e ≪≫ eN)

/-- `Rep.hellerShift i` preserves isomorphism for every `i : ℤ`. -/
theorem hellerShift_iso_of_iso (i : ℤ) {M N : Rep.{u} k G} [Module.Finite k M]
    [Module.Finite k N] (e : M ≅ N) : Nonempty (hellerShift i M ≅ hellerShift i N) := by
  cases i with
  | ofNat n => cases n with
    | zero => exact hellerZero_iso_of_iso e
    | succ n => induction n with
      | zero => exact hellerPos_iso_of_iso e
      | succ n ih =>
        obtain ⟨h⟩ := ih; obtain ⟨h'⟩ := hellerPos_iso_of_iso h
        exact ⟨eqToIso (hellerShift_ofNat_succ_succ n M) ≪≫ h' ≪≫
          (eqToIso (hellerShift_ofNat_succ_succ n N)).symm⟩
  | negSucc n => induction n with
    | zero => exact hellerNeg_iso_of_iso e
    | succ n ih =>
      obtain ⟨h⟩ := ih; obtain ⟨h'⟩ := hellerNeg_iso_of_iso h
      exact ⟨eqToIso (hellerShift_negSucc_succ n M) ≪≫ h' ≪≫
        (eqToIso (hellerShift_negSucc_succ n N)).symm⟩

/-- A projective-free finite-dimensional representation is isomorphic to its `hellerZero` core. -/
theorem hellerZero_iso_self_of_isProjectiveFree {M : Rep.{u} k G} [Module.Finite k M]
    (hM : IsProjectiveFree M) : Nonempty (hellerZero M ≅ M) := by
  obtain ⟨P, _, hPproj, ⟨eM⟩⟩ := exists_projective_iso_hellerZero_biprod M
  have hP0 := (isProjectiveFree_iff_forall_retract_projective M).mp hM P hPproj
    ⟨biprod.inr ≫ eM.inv, eM.hom ≫ biprod.snd, by simp⟩
  exact ⟨(biprodIsoLeftOfIsZero (hellerZero M) hP0).symm ≪≫ eM.symm⟩

/-- **Syzygies are projective-free**: `hellerPos M` has no nonzero projective direct summand. -/
theorem isProjectiveFree_hellerPos (M : Rep.{u} k G) [Module.Finite k M] :
    IsProjectiveFree (hellerPos M) := by
  rw [isProjectiveFree_iff_forall_retract_projective]; intro Q hQ r
  have : Injective Q := (projective_iff_injective_of_finite Q).mp hQ
  let ιK : hellerPos M ⟶ chosenCoverObj M := kernel.ι (chosenCoverHom M)
  have : Mono ιK := equalizer.ι_mono; have : Mono (r.i ≫ ιK) := mono_comp _ _
  let s : chosenCoverObj M ⟶ Q := Injective.factorThru (𝟙 Q) (r.i ≫ ιK)
  have hs : (r.i ≫ ιK) ≫ s = 𝟙 Q := Injective.comp_factorThru (𝟙 Q) (r.i ≫ ιK)
  have hEpiK : Epi (kernel.ι s ≫ chosenCoverHom M) := (Rep.epi_iff_surjective _).mpr fun m ↦ by
    obtain ⟨p, hp⟩ := (Rep.epi_iff_surjective (chosenCoverHom M)).mp
      (chosenCover_isEssentialEpi M).epi m
    let p' : chosenCoverObj M := p - (r.i ≫ ιK).hom (s.hom p)
    have hsp' : s.hom p' = 0 := by
      simp only [p', map_sub]
      change s.hom p - ((r.i ≫ ιK) ≫ s).hom (s.hom p) = 0; rw [hs]; simp
    obtain ⟨u, hu⟩ := ((Rep.exact_iff_function_exact _).mp (ShortComplex.exact_kernel s) p').mp hsp'
    refine ⟨u, ?_⟩; change (chosenCoverHom M).hom ((kernel.ι s).hom u) = m
    rw [hu]; simp only [p', map_sub, hp]
    have hcomp0 : (r.i ≫ ιK) ≫ chosenCoverHom M = 0 := by
      rw [Category.assoc, show ιK ≫ chosenCoverHom M = 0 from kernel.condition _, comp_zero]
    change m - ((r.i ≫ ιK) ≫ chosenCoverHom M).hom (s.hom p) = m; rw [hcomp0]; simp
  have hEpiKer : Epi (kernel.ι s) := (chosenCover_isEssentialEpi M).epi_of_epi_comp _ hEpiK
  have hs0 : s = 0 := (cancel_epi (kernel.ι s)).mp (by rw [kernel.condition, comp_zero])
  rw [IsZero.iff_id_eq_zero, ← hs, hs0, comp_zero]

/-- **Duality between `hellerPos` and `hellerNeg`**: `(hellerPos M).dual ≅ hellerNeg M.dual`. -/
theorem hellerPos_dual_iso (M : Rep.{u} k G) [Module.Finite k M] :
    have : Module.Finite k M.dual := module_finite_dual M
    Nonempty ((hellerPos M).dual ≅ hellerNeg M.dual) := by
  have := chosenCover_finite M; have := chosenCover_projective M
  have := (chosenCover_isEssentialEpi M).epi
  have hSd := shortExact_dualMap (ShortComplex.ShortExact.mk'
    (ShortComplex.exact_kernel (chosenCoverHom M)) inferInstance inferInstance)
  have : Injective (chosenCoverObj M).dual := injective_dual_of_projective (chosenCoverObj M)
  have : Module.Finite k M.dual := module_finite_dual M
  obtain ⟨iso⟩ := hellerNeg_iso_cokernel_of_isEssentialMono
    (isEssentialMono_dualMap_of_isEssentialEpi (chosenCover_isEssentialEpi M))
  exact ⟨(hSd.gIsCokernel.coconePointUniqueUpToIso (colimit.isColimit _)) ≪≫ iso.symm⟩

/-- **Duality between `hellerNeg` and `hellerPos`**: `(hellerNeg M).dual ≅ hellerPos M.dual`. -/
theorem hellerNeg_dual_iso (M : Rep.{u} k G) [Module.Finite k M] :
    have : Module.Finite k (M.dual : Rep.{u} k G) := module_finite_dual M
    Nonempty (((hellerNeg M).dual : Rep.{u} k G) ≅ hellerPos (M.dual : Rep.{u} k G)) := by
  have : Module.Finite k (M.dual : Rep.{u} k G) := module_finite_dual M
  obtain ⟨iso1⟩ := hellerPos_dual_iso (M.dual : Rep.{u} k G)
  obtain ⟨iso2⟩ := hellerNeg_iso_of_iso (doubleDualIso.{u, v, u} M)
  exact ⟨dualIso (iso2 ≪≫ iso1.symm) ≪≫
    (doubleDualIso.{u, v, u} (hellerPos (M.dual : Rep.{u} k G))).symm⟩

/-- **Cosyzygies are projective-free**: `hellerNeg M` has no nonzero projective direct summand. -/
theorem isProjectiveFree_hellerNeg (M : Rep.{u} k G) [Module.Finite k M] :
    IsProjectiveFree (hellerNeg M) := by
  have : Module.Finite k M.dual := module_finite_dual M
  obtain ⟨iso⟩ := hellerNeg_dual_iso M
  exact (isProjectiveFree_dual_iff (hellerNeg M)).mp
    ((isProjectiveFree_congr iso).mpr (isProjectiveFree_hellerPos M.dual))

/-- Every Heller shift `hellerShift i M` (`i : ℤ`) is projective-free. -/
theorem isProjectiveFree_hellerShift (i : ℤ) (M : Rep.{u} k G) [Module.Finite k M] :
    IsProjectiveFree (hellerShift i M) := by
  cases i with
  | ofNat n => cases n with
    | zero => exact isProjectiveFree_hellerZero M
    | succ n => cases n with
      | zero => exact isProjectiveFree_hellerPos M
      | succ n =>
        exact (isProjectiveFree_congr (eqToIso (hellerShift_ofNat_succ_succ n M))).mpr
          (isProjectiveFree_hellerPos _)
  | negSucc n => cases n with
    | zero => exact isProjectiveFree_hellerNeg M
    | succ n =>
      exact (isProjectiveFree_congr (eqToIso (hellerShift_negSucc_succ n M))).mpr
        (isProjectiveFree_hellerNeg _)

private noncomputable def kernelBiprodDescZeroIso {A B Q : Rep.{u} k G} (f : A ⟶ B) :
    kernel (biprod.desc f (0 : Q ⟶ B)) ≅ kernel f ⊞ Q := by
  let g := biprod.desc f (0 : Q ⟶ B)
  have hg : g = biprod.fst ≫ f := by apply biprod.hom_ext' <;> simp [g]
  have hcomp : biprod.map (kernel.ι f) (𝟙 Q) ≫ g = 0 := by apply biprod.hom_ext' <;> simp [g]
  refine
    { hom := biprod.lift (kernel.lift f (kernel.ι g ≫ biprod.fst)
          (by rw [Category.assoc, ← hg]; exact kernel.condition g)) (kernel.ι g ≫ biprod.snd)
      inv := kernel.lift g (biprod.map (kernel.ι f) (𝟙 Q)) hcomp
      hom_inv_id := by apply equalizer.hom_ext; apply biprod.hom_ext <;> simp [g, Category.assoc]
      inv_hom_id := by
        refine biprod.hom_ext' _ _ (biprod.hom_ext _ _ ?_ ?_) (biprod.hom_ext _ _ ?_ ?_) <;>
          first | (apply equalizer.hom_ext; simp) | simp }

private noncomputable def cokernelBiprodLiftZeroIso {A B Q : Rep.{u} k G} (f : A ⟶ B) :
    cokernel (biprod.lift f (0 : A ⟶ Q)) ≅ cokernel f ⊞ Q := by
  let g := biprod.lift f (0 : A ⟶ Q)
  have hg : g = f ≫ biprod.inl := by apply biprod.hom_ext <;> simp [g]
  have hcomp : g ≫ biprod.map (cokernel.π f) (𝟙 Q) = 0 := by apply biprod.hom_ext <;> simp [g]
  refine
    { hom := cokernel.desc g (biprod.map (cokernel.π f) (𝟙 Q)) hcomp
      inv := biprod.desc (cokernel.desc f (biprod.inl ≫ cokernel.π g)
          (by rw [← Category.assoc, ← hg]; exact cokernel.condition g)) (biprod.inr ≫ cokernel.π g)
      hom_inv_id := by apply coequalizer.hom_ext; apply biprod.hom_ext' <;> simp [g]
      inv_hom_id := by
        refine biprod.hom_ext' _ _ (biprod.hom_ext _ _ ?_ ?_) (biprod.hom_ext _ _ ?_ ?_) <;>
          first | (apply coequalizer.hom_ext; simp) | simp }

/-- **Schanuel's lemma for projective resolutions**: for any short exact sequence
`0 → K → P → M → 0` in `Rep.{u} k G` with `P` finite-dimensional projective, there exists a
finite-dimensional projective `Q` with `K ≅ hellerPos M ⊞ Q`. -/
theorem exists_projective_iso_hellerPos_biprod_of_shortExact
    {S : ShortComplex (Rep.{u} k G)} (hS : S.ShortExact)
    [Module.Finite k S.X₂] [Projective S.X₂] :
    ∃ (Q : Rep.{u} k G) (_ : Module.Finite k Q),
      Projective Q ∧
        have : Module.Finite k S.X₃ :=
          Module.Finite.of_surjective S.g.hom.toLinearMap ((Rep.epi_iff_surjective S.g).mp hS.epi_g)
        Nonempty (S.X₁ ≅ hellerPos S.X₃ ⊞ Q) := by
  have := hS.epi_g; have : Module.Finite k S.X₃ := module_finite_of_epi S.g
  have := chosenCover_projective S.X₃
  obtain ⟨g, hg_comp, hg_split⟩ :=
    (chosenCover_isEssentialEpi S.X₃).exists_comp_eq_and_isSplitEpi (f := S.g) hS.epi_g
  let Q := kernel g
  let rQ : S.X₂ ⟶ Q := kernel.lift g (𝟙 S.X₂ - g ≫ section_ g)
    (by rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, IsSplitEpi.id, Category.comp_id,
      sub_self])
  have hQ_ret : kernel.ι g ≫ rQ = 𝟙 Q := by apply equalizer.hom_ext; simp [Q, rQ]
  let eP : S.X₂ ≅ chosenCoverObj S.X₃ ⊞ Q :=
    TauCeti.isoBiprodOfRetracts (section_ g) g (kernel.ι g) rQ
      (IsSplitEpi.id g) hQ_ret (by simp [rQ])
  have hSg : eP.inv ≫ S.g = biprod.desc (chosenCoverHom S.X₃) (0 : Q ⟶ S.X₃) := by
    apply biprod.hom_ext' <;> simp [eP, ← hg_comp, kernel.condition_assoc]
  have hKerIso := kernel.mapIso S.g (biprod.desc (chosenCoverHom S.X₃) 0) eP (Iso.refl S.X₃)
    (by rw [Iso.refl_hom, Category.comp_id, ← Iso.inv_comp_eq]; exact hSg)
  exact ⟨Q, module_finite_of_mono (kernel.ι g), projective_of_retract ⟨kernel.ι g, rQ, hQ_ret⟩,
    ⟨(hS.fIsKernel.conePointUniqueUpToIso (limit.isLimit _)) ≪≫ hKerIso ≪≫
      kernelBiprodDescZeroIso (chosenCoverHom S.X₃)⟩⟩

/-- **Schanuel's lemma for injective coresolutions**: for any short exact sequence
`0 → M → I → C → 0` in `Rep.{u} k G` with `I` finite-dimensional injective, there exists a
finite-dimensional projective (equivalently injective) `Q` with `C ≅ hellerNeg M ⊞ Q`. -/
theorem exists_projective_iso_hellerNeg_biprod_of_shortExact
    {S : ShortComplex (Rep.{u} k G)} (hS : S.ShortExact)
    [Module.Finite k S.X₂] [Injective S.X₂] :
    ∃ (Q : Rep.{u} k G) (_ : Module.Finite k Q),
      Projective Q ∧
        have : Module.Finite k S.X₁ :=
          Module.Finite.of_injective S.f.hom.toLinearMap
            ((Rep.mono_iff_injective S.f).mp hS.mono_f)
        Nonempty (S.X₃ ≅ hellerNeg S.X₁ ⊞ Q) := by
  have := hS.mono_f; have : Module.Finite k S.X₁ := module_finite_of_mono S.f
  have := chosenHull_injective S.X₁
  obtain ⟨g, hg_comp, hg_split⟩ :=
    (chosenHull_isEssentialMono S.X₁).exists_comp_eq_and_isSplitMono (f := S.f) hS.mono_f
  let Q := cokernel g
  let iQ : Q ⟶ S.X₂ := cokernel.desc g (𝟙 S.X₂ - retraction g ≫ g)
    (by rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, IsSplitMono.id,
      Category.id_comp, sub_self])
  have hQ_ret : iQ ≫ cokernel.π g = 𝟙 Q := by apply coequalizer.hom_ext; simp [Q, iQ]
  let eI : S.X₂ ≅ chosenHullObj S.X₁ ⊞ Q :=
    TauCeti.isoBiprodOfRetracts g (retraction g) iQ (cokernel.π g)
      (IsSplitMono.id g) hQ_ret (by simp [iQ])
  have hSf : S.f ≫ eI.hom = biprod.lift (chosenHullHom S.X₁) (0 : S.X₁ ⟶ Q) := by
    apply biprod.hom_ext <;> simp [eI, ← hg_comp, cokernel.condition]
  have hCokerIso := cokernel.mapIso S.f (biprod.lift (chosenHullHom S.X₁) 0) (Iso.refl S.X₁) eI
    (by simpa using hSf)
  exact ⟨Q, module_finite_of_epi (cokernel.π g),
    (projective_iff_injective_of_finite Q).mpr (injective_of_retract ⟨iQ, cokernel.π g, hQ_ret⟩),
    ⟨(hS.gIsCokernel.coconePointUniqueUpToIso (colimit.isColimit _)) ≪≫ hCokerIso ≪≫
      cokernelBiprodLiftZeroIso (chosenHullHom S.X₁)⟩⟩

end CharacterizationAndSchanuel

/-! ### 5. Full Omnibus Heller Properties -/

section Omnibus

variable {k : Type u} {G : Type v} [Field k] [Group G] [Finite G]

/-- The first syzygy of a finite-dimensional projective representation is zero. -/
theorem isZero_hellerPos_of_projective (P : Rep.{u} k G) [Module.Finite k P] [Projective P] :
    IsZero (hellerPos P) :=
  let ⟨iso⟩ := hellerPos_iso_kernel_of_isEssentialEpi (TauCeti.isEssentialEpi_of_isIso (𝟙 P))
  (isZero_kernel_of_mono (𝟙 P)).of_iso iso

/-- The first cosyzygy of a finite-dimensional projective representation is zero. -/
theorem isZero_hellerNeg_of_projective (P : Rep.{u} k G) [Module.Finite k P] [Projective P] :
    IsZero (hellerNeg P) :=
  have : Injective P := (projective_iff_injective_of_finite P).mp ‹_›
  let ⟨iso⟩ := hellerNeg_iso_cokernel_of_isEssentialMono (TauCeti.isEssentialMono_of_isIso (𝟙 P))
  (isZero_cokernel_of_epi (𝟙 P)).of_iso iso

/-- The projective-free core of a finite-dimensional projective representation is zero. -/
theorem isZero_hellerZero_of_projective (P : Rep.{u} k G) [Module.Finite k P] [Projective P] :
    IsZero (hellerZero P) := by
  obtain ⟨_, _, _, ⟨e⟩⟩ := exists_projective_iso_hellerZero_biprod P
  exact (isProjectiveFree_iff_forall_retract_projective _).mp (isProjectiveFree_hellerZero P) _
    (projective_of_retract ⟨biprod.inl ≫ e.inv, e.hom ≫ biprod.fst, by simp⟩) (Retract.refl _)

omit [Finite G] in
private lemma shortExact_biprodMap {S₁ S₂ : ShortComplex (Rep.{u} k G)}
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) :
    (ShortComplex.mk (biprod.map S₁.f S₂.f) (biprod.map S₁.g S₂.g)
      (by apply biprod.hom_ext' <;> simp)).ShortExact := by
  have := hS₁.mono_f; have := hS₂.mono_f; have := hS₁.epi_g; have := hS₂.epi_g
  have hmono : Mono (biprod.map S₁.f S₂.f) := ⟨fun {Z} a b h ↦ by
    apply biprod.hom_ext
    · exact (cancel_mono S₁.f).mp (by simpa [Category.assoc] using congrArg (· ≫ biprod.fst) h)
    · exact (cancel_mono S₂.f).mp (by simpa [Category.assoc] using congrArg (· ≫ biprod.snd) h)⟩
  have hepi : Epi (biprod.map S₁.g S₂.g) := ⟨fun {Z} a b h ↦ by
    apply biprod.hom_ext'
    · exact (cancel_epi S₁.g).mp (by simpa [Category.assoc] using congrArg (biprod.inl ≫ ·) h)
    · exact (cancel_epi S₂.g).mp (by simpa [Category.assoc] using congrArg (biprod.inr ≫ ·) h)⟩
  refine ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _
    (KernelFork.IsLimit.ofι _ _
      (fun {W} w hw ↦ biprod.lift
        (hS₁.fIsKernel.lift (KernelFork.ofι (w ≫ biprod.fst)
          (by simpa [Category.assoc] using congrArg (· ≫ biprod.fst) hw)))
        (hS₂.fIsKernel.lift (KernelFork.ofι (w ≫ biprod.snd)
          (by simpa [Category.assoc] using congrArg (· ≫ biprod.snd) hw))))
      (fun {W} w hw ↦ by
        apply biprod.hom_ext
        · simpa [Category.assoc] using hS₁.fIsKernel.fac (KernelFork.ofι (w ≫ biprod.fst) _) .zero
        · simpa [Category.assoc] using hS₂.fIsKernel.fac (KernelFork.ofι (w ≫ biprod.snd) _) .zero)
      (fun {W} w hw m hm ↦ (cancel_mono (biprod.map S₁.f S₂.f)).mp (hm.trans (by
        apply biprod.hom_ext
        · simpa [Category.assoc] using
            (hS₁.fIsKernel.fac (KernelFork.ofι (w ≫ biprod.fst) _) .zero).symm
        · simpa [Category.assoc] using
            (hS₂.fIsKernel.fac (KernelFork.ofι (w ≫ biprod.snd) _) .zero).symm))))) hmono hepi

/-- `Rep.hellerPos` commutes with finite biproducts up to isomorphism. -/
theorem hellerPos_biprod_iso (M₁ M₂ : Rep.{u} k G) [Module.Finite k M₁] [Module.Finite k M₂] :
    have : Module.Finite k (M₁ ⊞ M₂ : Rep.{u} k G) := module_finite_biprod M₁ M₂
    Nonempty (hellerPos (M₁ ⊞ M₂ : Rep.{u} k G) ≅ hellerPos M₁ ⊞ hellerPos M₂) := by
  have : Module.Finite k (M₁ ⊞ M₂ : Rep.{u} k G) := module_finite_biprod M₁ M₂
  have := chosenCover_finite M₁; have := chosenCover_finite M₂
  have := chosenCover_projective M₁; have := chosenCover_projective M₂
  have := (chosenCover_isEssentialEpi M₁).epi; have := (chosenCover_isEssentialEpi M₂).epi
  have hS := shortExact_biprodMap
    (ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (chosenCoverHom M₁))
      inferInstance inferInstance)
    (ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (chosenCoverHom M₂))
      inferInstance inferInstance)
  have : Module.Finite k (chosenCoverObj M₁ ⊞ chosenCoverObj M₂ : Rep.{u} k G) :=
    module_finite_biprod _ _
  obtain ⟨Q, _, hQproj, ⟨e0⟩⟩ := exists_projective_iso_hellerPos_biprod_of_shortExact hS
  have e : (hellerPos M₁ ⊞ hellerPos M₂ : Rep.{u} k G) ≅
      hellerPos (M₁ ⊞ M₂ : Rep.{u} k G) ⊞ Q := e0
  have hPF := (isProjectiveFree_biprod_iff (hellerPos M₁) (hellerPos M₂)).mpr
    ⟨isProjectiveFree_hellerPos M₁, isProjectiveFree_hellerPos M₂⟩
  have hQ0 : IsZero Q := (isProjectiveFree_iff_forall_retract_projective _).mp hPF Q hQproj
    ⟨biprod.inr ≫ e.inv, e.hom ≫ biprod.snd, by simp⟩
  exact ⟨(biprodIsoLeftOfIsZero _ hQ0).symm ≪≫ e.symm⟩

/-- `Rep.hellerNeg` commutes with finite biproducts up to isomorphism. -/
theorem hellerNeg_biprod_iso (M₁ M₂ : Rep.{u} k G) [Module.Finite k M₁] [Module.Finite k M₂] :
    have : Module.Finite k (M₁ ⊞ M₂ : Rep.{u} k G) := module_finite_biprod M₁ M₂
    Nonempty (hellerNeg (M₁ ⊞ M₂ : Rep.{u} k G) ≅ hellerNeg M₁ ⊞ hellerNeg M₂) := by
  have : Module.Finite k (M₁ ⊞ M₂ : Rep.{u} k G) := module_finite_biprod M₁ M₂
  have := module_finite_dual M₁; have := module_finite_dual M₂
  have : Module.Finite k (M₁ ⊞ M₂ : Rep.{u} k G).dual := module_finite_dual _
  have : Module.Finite k (M₁.dual ⊞ M₂.dual : Rep.{u} k G) := module_finite_biprod _ _
  obtain ⟨e1⟩ := hellerNeg_dual_iso (M₁ ⊞ M₂ : Rep.{u} k G)
  obtain ⟨e2⟩ := hellerPos_iso_of_iso (dualBiprodIso M₁ M₂)
  obtain ⟨e3⟩ := hellerPos_biprod_iso (M₁.dual : Rep.{u} k G) (M₂.dual : Rep.{u} k G)
  obtain ⟨e4⟩ := hellerNeg_dual_iso M₁; obtain ⟨e5⟩ := hellerNeg_dual_iso M₂
  have hdual : ((hellerNeg (M₁ ⊞ M₂ : Rep.{u} k G)).dual : Rep.{u} k G) ≅
      ((hellerNeg M₁ ⊞ hellerNeg M₂ : Rep.{u} k G).dual : Rep.{u} k G) :=
    e1 ≪≫ e2 ≪≫ e3 ≪≫ biprod.mapIso e4.symm e5.symm ≪≫ (dualBiprodIso _ _).symm
  have : Module.Finite k (hellerNeg M₁ ⊞ hellerNeg M₂ : Rep.{u} k G) := module_finite_biprod _ _
  exact ⟨doubleDualIso.{u, v, u} _ ≪≫ dualIso hdual ≪≫ (doubleDualIso.{u, v, u} _).symm⟩

/-- `Rep.hellerZero` commutes with finite biproducts up to isomorphism. -/
theorem hellerZero_biprod_iso (M₁ M₂ : Rep.{u} k G) [Module.Finite k M₁] [Module.Finite k M₂] :
    have : Module.Finite k (M₁ ⊞ M₂ : Rep.{u} k G) := module_finite_biprod M₁ M₂
    Nonempty (hellerZero (M₁ ⊞ M₂ : Rep.{u} k G) ≅ hellerZero M₁ ⊞ hellerZero M₂) := by
  have : Module.Finite k (M₁ ⊞ M₂ : Rep.{u} k G) := module_finite_biprod M₁ M₂
  obtain ⟨P, _, hPproj, ⟨e⟩⟩ := exists_projective_iso_hellerZero_biprod (M₁ ⊞ M₂ : Rep.{u} k G)
  obtain ⟨P₁, _, _, ⟨e₁⟩⟩ := exists_projective_iso_hellerZero_biprod M₁
  obtain ⟨P₂, _, _, ⟨e₂⟩⟩ := exists_projective_iso_hellerZero_biprod M₂
  have : Module.Finite k (hellerZero M₁ ⊞ hellerZero M₂ : Rep.{u} k G) := module_finite_biprod _ _
  have : Module.Finite k (P₁ ⊞ P₂ : Rep.{u} k G) := module_finite_biprod _ _
  have hre (A B C D : Rep.{u} k G) :
      biprod.lift (biprod.map (biprod.fst (X := A) (Y := B)) (biprod.fst (X := C) (Y := D)))
          (biprod.map (biprod.snd (X := A) (Y := B)) (biprod.snd (X := C) (Y := D))) ≫
        biprod.lift (biprod.map biprod.fst biprod.fst) (biprod.map biprod.snd biprod.snd) =
      𝟙 ((A ⊞ B) ⊞ (C ⊞ D)) := by
    apply biprod.hom_ext <;> apply biprod.hom_ext <;>
      simp only [Category.assoc, biprod.lift_fst_assoc, biprod.lift_snd_assoc,
        biprod.map_fst, biprod.map_snd, biprod.lift_fst, biprod.lift_snd, Category.id_comp]
  exact nonempty_iso_left_of_biprod_projective_iso (isProjectiveFree_hellerZero _)
    ((isProjectiveFree_biprod_iff _ _).mpr
      ⟨isProjectiveFree_hellerZero M₁, isProjectiveFree_hellerZero M₂⟩)
    hPproj inferInstance (e.symm ≪≫ biprod.mapIso e₁ e₂ ≪≫ ⟨_, _, hre _ _ _ _, hre _ _ _ _⟩)

/-- **Additivity of Heller shifts**: for every `i : ℤ` and finite-dimensional `M₁, M₂`,
`hellerShift i (M₁ ⊞ M₂) ≅ hellerShift i M₁ ⊞ hellerShift i M₂`. -/
theorem hellerShift_biprod_iso (i : ℤ) (M₁ M₂ : Rep.{u} k G)
    [Module.Finite k M₁] [Module.Finite k M₂] :
    have : Module.Finite k (M₁ ⊞ M₂ : Rep.{u} k G) := module_finite_biprod M₁ M₂
    Nonempty (hellerShift i (M₁ ⊞ M₂ : Rep.{u} k G) ≅ hellerShift i M₁ ⊞ hellerShift i M₂) := by
  have : Module.Finite k (M₁ ⊞ M₂ : Rep.{u} k G) := module_finite_biprod M₁ M₂
  cases i with
  | ofNat n => cases n with
    | zero => exact hellerZero_biprod_iso M₁ M₂
    | succ n => induction n with
      | zero => exact hellerPos_biprod_iso M₁ M₂
      | succ n ih =>
        obtain ⟨e⟩ := ih
        have : Module.Finite k ((hellerShift ((n + 1 : ℕ) : ℤ) M₁ ⊞
            hellerShift ((n + 1 : ℕ) : ℤ) M₂) : Rep.{u} k G) := module_finite_biprod _ _
        obtain ⟨e1⟩ := hellerPos_iso_of_iso e
        obtain ⟨e2⟩ := hellerPos_biprod_iso
          (hellerShift ((n + 1 : ℕ) : ℤ) M₁) (hellerShift ((n + 1 : ℕ) : ℤ) M₂)
        exact ⟨eqToIso (hellerShift_ofNat_succ_succ n _) ≪≫ e1 ≪≫ e2 ≪≫
          biprod.mapIso (eqToIso (hellerShift_ofNat_succ_succ n M₁)).symm
            (eqToIso (hellerShift_ofNat_succ_succ n M₂)).symm⟩
  | negSucc n => induction n with
    | zero => exact hellerNeg_biprod_iso M₁ M₂
    | succ n ih =>
      obtain ⟨e⟩ := ih
      have : Module.Finite k ((hellerShift (Int.negSucc n) M₁ ⊞
          hellerShift (Int.negSucc n) M₂) : Rep.{u} k G) := module_finite_biprod _ _
      obtain ⟨e1⟩ := hellerNeg_iso_of_iso e
      obtain ⟨e2⟩ := hellerNeg_biprod_iso
        (hellerShift (Int.negSucc n) M₁) (hellerShift (Int.negSucc n) M₂)
      exact ⟨eqToIso (hellerShift_negSucc_succ n _) ≪≫ e1 ≪≫ e2 ≪≫
        biprod.mapIso (eqToIso (hellerShift_negSucc_succ n M₁)).symm
          (eqToIso (hellerShift_negSucc_succ n M₂)).symm⟩

/-- `Rep.hellerZero` commutes with contragredient duality:
`(hellerZero M).dual ≅ hellerZero M.dual`. -/
theorem hellerZero_dual_iso (M : Rep.{u} k G) [Module.Finite k M] :
    have : Module.Finite k M.dual := module_finite_dual M
    Nonempty ((hellerZero M).dual ≅ hellerZero M.dual) := by
  have : Module.Finite k M.dual := module_finite_dual M
  obtain ⟨P, _, hPproj, ⟨eM⟩⟩ := exists_projective_iso_hellerZero_biprod M
  obtain ⟨Q, _, hQproj, ⟨eMd⟩⟩ := exists_projective_iso_hellerZero_biprod M.dual
  have : Module.Finite k (hellerZero M).dual := module_finite_dual _
  have : Module.Finite k P.dual := module_finite_dual _
  exact nonempty_iso_left_of_biprod_projective_iso
    ((isProjectiveFree_dual_iff (hellerZero M)).mpr (isProjectiveFree_hellerZero M))
    (isProjectiveFree_hellerZero M.dual) ((projective_dual_iff P).mpr hPproj) hQproj
    ((dualIso eM ≪≫ dualBiprodIso (hellerZero M) P).symm ≪≫ eMd)

/-- **Duality for Heller shifts**: for every `i : ℤ` and finite-dimensional `M : Rep.{u} k G`,
`(hellerShift i M).dual ≅ hellerShift (-i) M.dual`. -/
theorem hellerShift_dual_iso (i : ℤ) (M : Rep.{u} k G) [Module.Finite k M] :
    have : Module.Finite k M.dual := module_finite_dual M
    Nonempty ((hellerShift i M).dual ≅ hellerShift (-i) M.dual) := by
  have : Module.Finite k M.dual := module_finite_dual M
  cases i with
  | ofNat n => cases n with
    | zero => exact hellerZero_dual_iso M
    | succ n => induction n with
      | zero => exact hellerPos_dual_iso M
      | succ n ih =>
        obtain ⟨e⟩ := ih
        have : Module.Finite k (hellerShift ((n + 1 : ℕ) : ℤ) M).dual := module_finite_dual _
        obtain ⟨e1⟩ := hellerPos_dual_iso (hellerShift ((n + 1 : ℕ) : ℤ) M)
        obtain ⟨e2⟩ := hellerNeg_iso_of_iso e
        exact ⟨dualIso (eqToIso (hellerShift_ofNat_succ_succ n M)) ≪≫ e1 ≪≫ e2 ≪≫
          (eqToIso (hellerShift_negSucc_succ n M.dual)).symm⟩
  | negSucc n => induction n with
    | zero => exact hellerNeg_dual_iso M
    | succ n ih =>
      obtain ⟨e⟩ := ih
      have : Module.Finite k (hellerShift (Int.negSucc n) M).dual := module_finite_dual _
      obtain ⟨e1⟩ := hellerNeg_dual_iso (hellerShift (Int.negSucc n) M)
      obtain ⟨e2⟩ := hellerPos_iso_of_iso e
      exact ⟨dualIso (eqToIso (hellerShift_negSucc_succ n M)) ≪≫ e1 ≪≫ e2 ≪≫
        (eqToIso (hellerShift_ofNat_succ_succ n M.dual)).symm⟩

/-- For any finite-dimensional `M : Rep.{u} k G`, `hellerZero M ≅ hellerPos (hellerNeg M)`. -/
theorem hellerZero_iso_hellerPos_hellerNeg (M : Rep.{u} k G) [Module.Finite k M] :
    Nonempty (hellerZero M ≅ hellerPos (hellerNeg M)) := by
  have := chosenHull_finite M; have := chosenHull_injective M
  have : Projective (chosenHullObj M) := (projective_iff_injective_of_finite _).mpr ‹_›
  have := (chosenHull_isEssentialMono M).mono
  obtain ⟨Q, _, hQproj, ⟨e1⟩⟩ := exists_projective_iso_hellerPos_biprod_of_shortExact
    (ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel (chosenHullHom M))
      inferInstance inferInstance)
  obtain ⟨P, _, hPproj, ⟨eM⟩⟩ := exists_projective_iso_hellerZero_biprod M
  exact nonempty_iso_left_of_biprod_projective_iso (isProjectiveFree_hellerZero M)
    (isProjectiveFree_hellerPos (hellerNeg M)) hPproj hQproj (eM.symm ≪≫ e1)

/-- For any finite-dimensional `M : Rep.{u} k G`, `hellerZero M ≅ hellerNeg (hellerPos M)`. -/
theorem hellerZero_iso_hellerNeg_hellerPos (M : Rep.{u} k G) [Module.Finite k M] :
    Nonempty (hellerZero M ≅ hellerNeg (hellerPos M)) := by
  have := chosenCover_finite M; have := chosenCover_projective M
  have : Injective (chosenCoverObj M) := (projective_iff_injective_of_finite _).mp ‹_›
  have := (chosenCover_isEssentialEpi M).epi
  obtain ⟨Q, _, hQproj, ⟨e1⟩⟩ := exists_projective_iso_hellerNeg_biprod_of_shortExact
    (ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (chosenCoverHom M))
      inferInstance inferInstance)
  obtain ⟨P, _, hPproj, ⟨eM⟩⟩ := exists_projective_iso_hellerZero_biprod M
  exact nonempty_iso_left_of_biprod_projective_iso (isProjectiveFree_hellerZero M)
    (isProjectiveFree_hellerNeg (hellerPos M)) hPproj hQproj (eM.symm ≪≫ e1)

/-- **Projective-free invertibility (`Ω¹ ∘ Ω⁻¹ ≅ id`)**: `M ≅ hellerPos (hellerNeg M)`. -/
theorem iso_hellerPos_hellerNeg {M : Rep.{u} k G} [Module.Finite k M] (hM : IsProjectiveFree M) :
    Nonempty (M ≅ hellerPos (hellerNeg M)) :=
  let ⟨e0⟩ := hellerZero_iso_self_of_isProjectiveFree hM
  let ⟨e1⟩ := hellerZero_iso_hellerPos_hellerNeg M; ⟨e0.symm ≪≫ e1⟩

/-- **Projective-free invertibility (`Ω⁻¹ ∘ Ω¹ ≅ id`)**: `M ≅ hellerNeg (hellerPos M)`. -/
theorem iso_hellerNeg_hellerPos {M : Rep.{u} k G} [Module.Finite k M] (hM : IsProjectiveFree M) :
    Nonempty (M ≅ hellerNeg (hellerPos M)) :=
  let ⟨e0⟩ := hellerZero_iso_self_of_isProjectiveFree hM
  let ⟨e1⟩ := hellerZero_iso_hellerNeg_hellerPos M; ⟨e0.symm ≪≫ e1⟩

/-- Every finite-dimensional `M` is projectively stably isomorphic to `hellerPos (hellerNeg M)`. -/
theorem hellerPos_hellerNeg_stable_iso (M : Rep.{u} k G) [Module.Finite k M] :
    ∃ (P Q : Rep.{u} k G), Module.Finite k P ∧ Module.Finite k Q ∧
      Projective P ∧ Projective Q ∧ Nonempty (M ⊞ P ≅ hellerPos (hellerNeg M) ⊞ Q) := by
  obtain ⟨Q, _, _, ⟨eM⟩⟩ := exists_projective_iso_hellerZero_biprod M
  obtain ⟨e0⟩ := hellerZero_iso_hellerPos_hellerNeg M
  exact exists_stable_of_iso_biprod_right (eM ≪≫ biprod.mapIso e0 (Iso.refl Q))

/-- Every finite-dimensional `M` is projectively stably isomorphic to `hellerNeg (hellerPos M)`. -/
theorem hellerNeg_hellerPos_stable_iso (M : Rep.{u} k G) [Module.Finite k M] :
    ∃ (P Q : Rep.{u} k G), Module.Finite k P ∧ Module.Finite k Q ∧
      Projective P ∧ Projective Q ∧ Nonempty (M ⊞ P ≅ hellerNeg (hellerPos M) ⊞ Q) := by
  obtain ⟨Q, _, _, ⟨eM⟩⟩ := exists_projective_iso_hellerZero_biprod M
  obtain ⟨e0⟩ := hellerZero_iso_hellerNeg_hellerPos M
  exact exists_stable_of_iso_biprod_right (eM ≪≫ biprod.mapIso e0 (Iso.refl Q))

private theorem hellerPos_hellerZero_iso (M : Rep.{u} k G) [Module.Finite k M] :
    Nonempty (hellerPos (hellerZero M) ≅ hellerPos M) := by
  obtain ⟨P, _, _, ⟨eM⟩⟩ := exists_projective_iso_hellerZero_biprod M
  have : Module.Finite k (hellerZero M ⊞ P : Rep.{u} k G) := module_finite_biprod _ _
  obtain ⟨e1⟩ := hellerPos_iso_of_iso eM; obtain ⟨e2⟩ := hellerPos_biprod_iso (hellerZero M) P
  exact ⟨(biprodIsoLeftOfIsZero _ (isZero_hellerPos_of_projective P)).symm ≪≫ e2.symm ≪≫ e1.symm⟩
private theorem hellerNeg_hellerZero_iso (M : Rep.{u} k G) [Module.Finite k M] :
    Nonempty (hellerNeg (hellerZero M) ≅ hellerNeg M) := by
  obtain ⟨P, _, _, ⟨eM⟩⟩ := exists_projective_iso_hellerZero_biprod M
  have : Module.Finite k (hellerZero M ⊞ P : Rep.{u} k G) := module_finite_biprod _ _
  obtain ⟨e1⟩ := hellerNeg_iso_of_iso eM; obtain ⟨e2⟩ := hellerNeg_biprod_iso (hellerZero M) P
  exact ⟨(biprodIsoLeftOfIsZero _ (isZero_hellerNeg_of_projective P)).symm ≪≫ e2.symm ≪≫ e1.symm⟩

/-- Applying `hellerPos` to `hellerShift i M` shifts the index by `+1` up to isomorphism. -/
theorem hellerPos_hellerShift_iso (i : ℤ) (M : Rep.{u} k G) [Module.Finite k M] :
    Nonempty (hellerPos (hellerShift i M) ≅ hellerShift (i + 1) M) := by
  cases i with
  | ofNat n => cases n with
    | zero => exact hellerPos_hellerZero_iso M
    | succ n =>
      exact ⟨(eqToIso (hellerShift_ofNat_succ_succ n M)).symm ≪≫
        eqToIso (congrArg (fun z : ℤ ↦ hellerShift z M)
          (by simp only [Int.ofNat_eq_natCast]; omega))⟩
  | negSucc n => cases n with
    | zero => exact let ⟨e⟩ := hellerZero_iso_hellerPos_hellerNeg M; ⟨e.symm⟩
    | succ n =>
      obtain ⟨e1⟩ := hellerPos_iso_of_iso (eqToIso (hellerShift_negSucc_succ n M))
      obtain ⟨e2⟩ := iso_hellerPos_hellerNeg (isProjectiveFree_hellerShift (Int.negSucc n) M)
      exact ⟨e1 ≪≫ e2.symm ≪≫ eqToIso (congrArg (fun z : ℤ ↦ hellerShift z M) (by omega))⟩

/-- Applying `hellerNeg` to `hellerShift i M` shifts the index by `-1` up to isomorphism. -/
theorem hellerNeg_hellerShift_iso (i : ℤ) (M : Rep.{u} k G) [Module.Finite k M] :
    Nonempty (hellerNeg (hellerShift i M) ≅ hellerShift (i - 1) M) := by
  cases i with
  | ofNat n => cases n with
    | zero => exact hellerNeg_hellerZero_iso M
    | succ n => cases n with
      | zero => exact let ⟨e⟩ := hellerZero_iso_hellerNeg_hellerPos M; ⟨e.symm⟩
      | succ n =>
        obtain ⟨e1⟩ := hellerNeg_iso_of_iso (eqToIso (hellerShift_ofNat_succ_succ n M))
        obtain ⟨e2⟩ := iso_hellerNeg_hellerPos (isProjectiveFree_hellerShift ((n + 1 : ℕ) : ℤ) M)
        exact ⟨e1 ≪≫ e2.symm ≪≫ eqToIso (congrArg (fun z : ℤ ↦ hellerShift z M)
          (by simp only [Int.ofNat_eq_natCast]; omega))⟩
  | negSucc n =>
    exact ⟨(eqToIso (hellerShift_negSucc_succ n M)).symm ≪≫
      eqToIso (congrArg (fun z : ℤ ↦ hellerShift z M) (by omega))⟩

/-- **Exponent additivity**: `hellerShift i (hellerShift j M) ≅ hellerShift (i + j) M`. -/
theorem hellerShift_hellerShift_iso (i j : ℤ) (M : Rep.{u} k G) [Module.Finite k M] :
    Nonempty (hellerShift i (hellerShift j M) ≅ hellerShift (i + j) M) := by
  cases i with
  | ofNat n => cases n with
    | zero => simpa using hellerZero_iso_self_of_isProjectiveFree (isProjectiveFree_hellerShift j M)
    | succ n => induction n with
      | zero => simpa [add_comm] using hellerPos_hellerShift_iso j M
      | succ n ih =>
        obtain ⟨e1⟩ := ih; obtain ⟨e2⟩ := hellerPos_iso_of_iso e1
        obtain ⟨e3⟩ := hellerPos_hellerShift_iso (((n + 1 : ℕ) : ℤ) + j) M
        exact ⟨eqToIso (hellerShift_ofNat_succ_succ n _) ≪≫ e2 ≪≫ e3 ≪≫
          eqToIso (congrArg (fun z : ℤ ↦ hellerShift z M)
            (by simp only [Int.ofNat_eq_natCast]; omega))⟩
  | negSucc n => induction n with
    | zero => simpa [sub_eq_add_neg, add_comm] using hellerNeg_hellerShift_iso j M
    | succ n ih =>
      obtain ⟨e1⟩ := ih; obtain ⟨e2⟩ := hellerNeg_iso_of_iso e1
      obtain ⟨e3⟩ := hellerNeg_hellerShift_iso (Int.negSucc n + j) M
      exact ⟨eqToIso (hellerShift_negSucc_succ n _) ≪≫ e2 ≪≫ e3 ≪≫
        eqToIso (congrArg (fun z : ℤ ↦ hellerShift z M) (by omega))⟩

/-- **Tensor compatibility of `hellerPos`**: `hellerPos M₁ ⊗ M₂` is projectively stably isomorphic
to `hellerPos (M₁ ⊗ M₂)`. -/
theorem hellerPos_tensor_stable_iso (M₁ M₂ : Rep.{u} k G)
    [Module.Finite k M₁] [Module.Finite k M₂] :
    have : Module.Finite k (M₁ ⊗ M₂ : Rep.{u} k G) := module_finite_tensor M₁ M₂
    ∃ (P Q : Rep.{u} k G), Module.Finite k P ∧ Module.Finite k Q ∧
      Projective P ∧ Projective Q ∧ Nonempty (((hellerPos M₁ ⊗ M₂ : Rep.{u} k G) ⊞ P) ≅
        hellerPos (M₁ ⊗ M₂ : Rep.{u} k G) ⊞ Q) := by
  have : Module.Finite k (M₁ ⊗ M₂ : Rep.{u} k G) := module_finite_tensor M₁ M₂
  have := chosenCover_finite M₁; have := chosenCover_projective M₁
  have := (chosenCover_isEssentialEpi M₁).epi
  let S := (ShortComplex.mk (kernel.ι (chosenCoverHom M₁)) (chosenCoverHom M₁)
    (kernel.condition _)).map (tensorRight M₂)
  have hST : S.ShortExact := Rep.shortExact_map_tensorRight_of_flat
    (ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (chosenCoverHom M₁))
      inferInstance inferInstance) M₂
  have : Module.Finite k S.X₂ := module_finite_tensor (chosenCoverObj M₁) M₂
  have : Projective S.X₂ := projective_tensor_left (chosenCoverObj M₁) M₂
  obtain ⟨_, _, _, ⟨e⟩⟩ := exists_projective_iso_hellerPos_biprod_of_shortExact hST
  exact exists_stable_of_iso_biprod_right e

/-- **Tensor compatibility of `hellerNeg`**: for finite-dimensional `M₁, M₂ : Rep.{u} k G`,
`hellerNeg M₁ ⊗ M₂` is projectively stably isomorphic to `hellerNeg (M₁ ⊗ M₂)`. -/
theorem hellerNeg_tensor_stable_iso (M₁ M₂ : Rep.{u} k G)
    [Module.Finite k M₁] [Module.Finite k M₂] :
    have : Module.Finite k (M₁ ⊗ M₂ : Rep.{u} k G) := module_finite_tensor M₁ M₂
    ∃ (P Q : Rep.{u} k G), Module.Finite k P ∧ Module.Finite k Q ∧
      Projective P ∧ Projective Q ∧ Nonempty (((hellerNeg M₁ ⊗ M₂ : Rep.{u} k G) ⊞ P) ≅
        hellerNeg (M₁ ⊗ M₂ : Rep.{u} k G) ⊞ Q) := by
  have : Module.Finite k (M₁ ⊗ M₂ : Rep.{u} k G) := module_finite_tensor M₁ M₂
  have := chosenHull_finite M₁; have := chosenHull_injective M₁
  have : Projective (chosenHullObj M₁) := (projective_iff_injective_of_finite _).mpr ‹_›
  have := (chosenHull_isEssentialMono M₁).mono
  let S := (ShortComplex.mk (chosenHullHom M₁) (cokernel.π (chosenHullHom M₁))
    (cokernel.condition _)).map (tensorRight M₂)
  have hST : S.ShortExact := Rep.shortExact_map_tensorRight_of_flat
    (ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel (chosenHullHom M₁))
      inferInstance inferInstance) M₂
  have : Module.Finite k S.X₂ := module_finite_tensor (chosenHullObj M₁) M₂
  have : Projective S.X₂ := projective_tensor_left (chosenHullObj M₁) M₂
  have : Injective S.X₂ := (projective_iff_injective_of_finite S.X₂).mp ‹_›
  obtain ⟨_, _, _, ⟨e⟩⟩ := exists_projective_iso_hellerNeg_biprod_of_shortExact hST
  exact exists_stable_of_iso_biprod_right e

end Omnibus

/-! ### 6. Concrete Characteristic-2 Witness for `C₂` over `𝔽₂` -/

section ZModTwoWitness

private abbrev C₂ := Multiplicative (ZMod 2)

/-- **Concrete Heller syzygy witness**: over `k = ZMod 2` for `G = Multiplicative (ZMod 2)`,
the augmentation `k[G] ↠ k` is a projective cover of the trivial representation `k` with kernel
isomorphic to `k`, yielding `hellerPos k ≅ k`. -/
theorem hellerPos_trivial_zmod_two_iso :
    Nonempty (hellerPos (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)) ≅
      Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)) := by
  have hZ2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : ¬ IsUnit ((2 : ℕ) : ZMod 2) := by rw [CharP.cast_eq_zero]; exact not_isUnit_zero
  have hG2 : IsPGroup 2 C₂ := IsPGroup.of_card (n := 1) <| by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card, pow_one]
  have hRind := Rep.indecomposable_leftRegular_of_isPGroup hp hG2
  have : Projective (Rep.leftRegular (ZMod 2) C₂) := leftRegular_projective
  let g₁ : C₂ := Multiplicative.ofAdd 1
  have hG : ∀ g : C₂, g = 1 ∨ g = g₁ := fun g ↦
    (hZ2 g.toAdd).imp (Multiplicative.toAdd.injective ·) (Multiplicative.toAdd.injective ·)
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have hg₁ : g₁ * g₁ = 1 := Multiplicative.toAdd.injective h11
  have hne : (1 : C₂) ≠ g₁ := fun h ↦ zero_ne_one (congrArg Multiplicative.toAdd h)
  let aug : Rep.leftRegular (ZMod 2) C₂ ⟶ Rep.trivial (ZMod 2) C₂ (ZMod 2) := Rep.ofHom
    { toLinearMap := MonoidAlgebra.lift (ZMod 2) (ZMod 2) C₂ 1
      isIntertwining' := fun g ↦ MonoidAlgebra.lhom_ext' fun x ↦ LinearMap.ext_ring <| by
        change MonoidAlgebra.lift (ZMod 2) (ZMod 2) C₂ 1
            (Representation.ofMulAction (ZMod 2) _ _ g (MonoidAlgebra.single x (1 : ZMod 2))) = _
        simp [Representation.ofMulAction_single] }
  have haug_s (x : C₂) (c : ZMod 2) : aug.hom (MonoidAlgebra.single x c) = c := by
    change MonoidAlgebra.lift (ZMod 2) (ZMod 2) C₂ 1 (MonoidAlgebra.single x c) = c
    rw [MonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one]
  have haug_epi : Epi aug := (Rep.epi_iff_surjective aug).mpr fun c ↦
    ⟨MonoidAlgebra.single 1 c, haug_s 1 c⟩
  obtain ⟨isoKer⟩ := hellerPos_iso_kernel_of_isEssentialEpi
    (isEssentialEpi_of_indecomposable_projective hRind (inferInstanceAs (Nontrivial (ZMod 2))) aug)
  let norm : MonoidAlgebra (ZMod 2) C₂ := MonoidAlgebra.single 1 1 + MonoidAlgebra.single g₁ 1
  have hfix (g : C₂) : Representation.leftRegular (ZMod 2) C₂ g norm = norm := by
    rcases hG g with rfl | rfl
    · simp [norm]
    · simp only [norm, map_add]
      change Representation.ofMulAction (ZMod 2) _ _ g₁ (MonoidAlgebra.single 1 1) +
          Representation.ofMulAction (ZMod 2) _ _ g₁ (MonoidAlgebra.single g₁ 1) = _
      rw [Representation.ofMulAction_single, Representation.ofMulAction_single]
      change MonoidAlgebra.single (g₁ * 1) 1 + MonoidAlgebra.single (g₁ * g₁) 1 = _
      rw [mul_one, hg₁, add_comm]
  let incl : Rep.trivial (ZMod 2) C₂ (ZMod 2) ⟶ Rep.leftRegular (ZMod 2) C₂ := Rep.ofHom
    { toLinearMap := LinearMap.toSpanSingleton (ZMod 2) _ norm
      isIntertwining' := fun g ↦ LinearMap.ext fun c ↦ by
        change c • norm = Representation.leftRegular _ _ g (c • norm); rw [map_smul, hfix g] }
  have hincl_aug : incl ≫ aug = 0 := Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    LinearMap.ext fun c ↦ by
      change aug.hom (c • norm) = 0; rw [map_smul, map_add, haug_s, haug_s, h11, smul_zero]
  let b := MonoidAlgebra.basis C₂ (ZMod 2)
  have hS : (ShortComplex.mk incl aug hincl_aug).ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ haug_epi
    · rw [Rep.exact_iff_function_exact]; intro x
      have hx : x = b.repr x 1 • b 1 + b.repr x g₁ • b g₁ := by
        have huniv : (Finset.univ : Finset C₂) = {1, g₁} := by ext g; simpa using hG g
        simpa [huniv, Finset.sum_pair hne] using (b.sum_repr x).symm
      refine ⟨fun hax ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ congrArg
        (fun f : Rep.trivial (ZMod 2) C₂ (ZMod 2) ⟶ _ ↦ f.hom c) hincl_aug⟩
      have hsum0 : b.repr x 1 + b.repr x g₁ = 0 := by
        have := congrArg aug.hom hx
        rw [map_add, map_smul, map_smul] at this
        change aug.hom x = b.repr x 1 • aug.hom (MonoidAlgebra.single 1 1) +
          b.repr x g₁ • aug.hom (MonoidAlgebra.single g₁ 1) at this
        rw [haug_s, haug_s, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at this
        exact this.symm.trans hax
      have heq : b.repr x g₁ = b.repr x 1 := by
        rcases hZ2 (b.repr x 1) with h0 | h0 <;> rcases hZ2 (b.repr x g₁) with h1 | h1 <;> simp_all
      refine ⟨b.repr x 1, ?_⟩
      change b.repr x 1 • (b 1 + b g₁) = x; rw [heq, ← smul_add] at hx; exact hx.symm
    · rw [Rep.mono_iff_injective]; intro a b' (hab : a • norm = b' • norm)
      have h1 : b.repr norm 1 = 1 := by
        change b.repr (b 1 + b g₁) 1 = 1; simp [map_add, b.repr_self, hne]
      simpa [map_smul, h1] using congrArg (fun f : MonoidAlgebra (ZMod 2) C₂ ↦ b.repr f 1) hab
  exact ⟨isoKer ≪≫ (hS.fIsKernel.conePointUniqueUpToIso (limit.isLimit _)).symm⟩

end ZModTwoWitness

end Rep
