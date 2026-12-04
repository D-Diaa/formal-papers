module

public import PaperLib.RepresentationTheory.Induction.RelativeProjectivity
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

import PaperLib.RepresentationTheory.Tensor.ProjectiveIdeal
import Mathlib.Algebra.Field.Shrink
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.Shrink
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RepresentationTheory.Equiv
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.RingTheory.Finiteness.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.Projection
import TauCeti.RepresentationTheory.Induction.TrivialSubgroup
import TauCeti.RepresentationTheory.Rep.TensorShortExact

/-!
# Relative Projectivity and Injectivity with Respect to a Module

This module develops projectivity and injectivity relative to a fixed representation `M` in
`Rep k G`, Higman's Lemma characterizing `M`-projective modules as retracts of tensor products
`X ⊗ M`, and the Frobenius reciprocity bridge equating subgroup relative projectivity
`P.IsRelProjective H` with module relative projectivity `IsRelProjectiveTo (Ind_H^G k) P`.

## Main declarations

- `Rep.IsRelProjectiveTo`, `Rep.IsRelInjectiveTo`, `_def`, `_iff`, `_iff_shortComplex`.
- Closure under projectivity/injectivity, zero, isomorphisms, retracts, binary and finite
  biproducts, and monotonicity in `M` (`of_retract_left`, `congr_left`, `of_subsingleton_left`).
- `Rep.isRelProjectiveTo_tfae`, `Rep.isRelProjectiveTo_tfae_monoidal`,
  `Rep.isRelProjectiveTo_iff_isRelInjectiveTo`, `Rep.isRelProjectiveTo_iff_exists_retract_tensor`,
  `Rep.isRelProjectiveTo_iff_exists_retract_tprod`, `Rep.IsRelProjectiveTo.exists_retract_tprod`,
  `Rep.isRelProjectiveTo_tprod_right`, `Rep.isRelProjectiveTo_self`, `Rep.isRelInjectiveTo_self`,
  `Rep.IsRelProjectiveTo.tprodLeft`, `Rep.IsRelProjectiveTo.tprodRight`,
  `Rep.IsRelProjectiveTo.tensorLeft`, `Rep.IsRelProjectiveTo.tensorRight`,
  `Rep.isRelProjectiveTo_leftRegular_iff_projective`: Higman's Lemma and tensor-ideal closure.
- `Rep.isRelProjective_iff_isRelProjectiveTo_indTrivial`,
  `Rep.isRelProjectiveTo_biproduct_indTrivial_of_isRelProjective`: Frobenius reciprocity bridge.
- Modular witnesses over `ZMod 2`.
-/

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory _root_.TensorProduct MonoidAlgebra

universe u v w w'

namespace Rep

noncomputable section

section Helpers

private lemma small_of_nontrivial_field {k : Type u} {V : Type w} [Field k]
    [AddCommGroup V] [Module k V] [Nontrivial V] : Small.{w} k := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  exact small_of_injective (smul_left_injective k hv₀)

private lemma small_of_finite_of_small {k : Type u} {V : Type w'} [Field k]
    [AddCommGroup V] [Module k V] [Module.Finite k V] [Small.{w} k] : Small.{w} V :=
  small_of_injective ((Module.finBasis k V).equivFun.toEquiv.trans
    (Equiv.piCongrRight fun _ ↦ equivShrink k)).injective

private def conjRep {k : Type u} {G : Type v} [CommRing k] [Monoid G]
    {V : Type w} {W : Type w'} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : Representation k G V) (e : V ≃ₗ[k] W) : Representation k G W where
  toFun g := e.toLinearMap ∘ₗ ρ g ∘ₗ e.symm.toLinearMap
  map_one' := by ext x; simp
  map_mul' g₁ g₂ := by ext x; simp

private def conjRepEquiv {k : Type u} {G : Type v} [CommRing k] [Monoid G]
    {V : Type w} {W : Type w'} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : Representation k G V) (e : V ≃ₗ[k] W) : ρ.Equiv (conjRep ρ e) where
  toLinearEquiv := e
  isIntertwining' g := by ext x; simp [conjRep]

section RingHelpers

variable {k : Type u} {G : Type v} [Ring k] [Monoid G]

private lemma shortExact_of_exact_pair {X Y Z : Rep.{w} k G} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : Mono f) (hg : Epi g)
    (hfg : LinearMap.range f.hom.toLinearMap = LinearMap.ker g.hom.toLinearMap) :
    (ShortComplex.mk f g (by
      ext x; have hx : f.hom x ∈ LinearMap.ker g.hom.toLinearMap :=
        hfg ▸ LinearMap.mem_range_self _ x; exact hx)).ShortExact :=
  ShortComplex.ShortExact.mk'
    ((Rep.exact_iff_function_exact _).mpr (LinearMap.exact_iff.mpr hfg.symm)) hf hg

private lemma exact_pair_of_shortExact (S : ShortComplex (Rep.{w} k G)) (hS : S.ShortExact) :
    LinearMap.range S.f.hom.toLinearMap = LinearMap.ker S.g.hom.toLinearMap :=
  (LinearMap.exact_iff.mp ((Rep.exact_iff_function_exact S).mp hS.exact)).symm

private lemma exact_pair_of_epi {Y Z : Rep.{w} k G} (g : Y ⟶ Z) (hg : Epi g) :
    LinearMap.range (kernel.ι g).hom.toLinearMap = LinearMap.ker g.hom.toLinearMap :=
  exact_pair_of_shortExact _
    (ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel g) inferInstance hg)

private lemma exact_pair_of_mono {X Y : Rep.{w} k G} (f : X ⟶ Y) (hf : Mono f) :
    LinearMap.range f.hom.toLinearMap = LinearMap.ker (cokernel.π f).hom.toLinearMap :=
  exact_pair_of_shortExact _
    (ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel f) hf inferInstance)

end RingHelpers

section CommRingHelpers

variable {k : Type u} {G : Type v} [CommRing k] [Monoid G]

private abbrev tprodObj (M X : Rep.{w} k G) : Rep.{w} k G := Rep.of (M.ρ.tprod X.ρ)

private def tprodWhiskerLeft (M : Rep.{w} k G) {X Y : Rep.{w} k G} (f : X ⟶ Y) :
    tprodObj M X ⟶ tprodObj M Y :=
  Rep.ofHom (Representation.IntertwiningMap.lTensor M.ρ f.hom)

private def tprodWhiskerRight {M₁ M₂ : Rep.{w} k G} (h : M₁ ⟶ M₂) (X : Rep.{w} k G) :
    tprodObj M₁ X ⟶ tprodObj M₂ X :=
  Rep.ofHom (Representation.IntertwiningMap.rTensor X.ρ h.hom)

private def tprodLeftFunctor (M : Rep.{w} k G) : Rep.{w} k G ⥤ Rep.{w} k G where
  obj := tprodObj M
  map := tprodWhiskerLeft M
  map_id X := by ext1; simp [tprodWhiskerLeft]
  map_comp _ _ := by
    ext1; exact Representation.IntertwiningMap.ext (TensorProduct.ext' fun _ _ ↦ rfl)

private instance instAdditiveTprodLeftFunctor (M : Rep.{w} k G) :
    (tprodLeftFunctor M).Additive where
  map_add {X Y} f g := by
    ext1; exact Representation.IntertwiningMap.ext
      (TensorProduct.ext' fun m x ↦ TensorProduct.tmul_add m (f.hom x) (g.hom x))

private lemma tprodWhiskerLeft_id (M X : Rep.{w} k G) :
    tprodWhiskerLeft M (𝟙 X) = 𝟙 (tprodObj M X) := (tprodLeftFunctor M).map_id X

private lemma tprodWhiskerLeft_comp (M : Rep.{w} k G) {X Y Z : Rep.{w} k G}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    tprodWhiskerLeft M (f ≫ g) = tprodWhiskerLeft M f ≫ tprodWhiskerLeft M g :=
  (tprodLeftFunctor M).map_comp f g

private lemma tprodWhiskerRight_id (M X : Rep.{w} k G) :
    tprodWhiskerRight (𝟙 M) X = 𝟙 (tprodObj M X) := by
  ext1; exact Representation.IntertwiningMap.ext (TensorProduct.ext' fun _ _ ↦ rfl)

private lemma tprodWhiskerRight_comp {M₁ M₂ M₃ : Rep.{w} k G}
    (h₁ : M₁ ⟶ M₂) (h₂ : M₂ ⟶ M₃) (X : Rep.{w} k G) :
    tprodWhiskerRight (h₁ ≫ h₂) X = tprodWhiskerRight h₁ X ≫ tprodWhiskerRight h₂ X := by
  ext1; exact Representation.IntertwiningMap.ext (TensorProduct.ext' fun _ _ ↦ rfl)

private lemma tprodWhisker_exchange {M₁ M₂ X Y : Rep.{w} k G} (h : M₁ ⟶ M₂) (f : X ⟶ Y) :
    tprodWhiskerRight h X ≫ tprodWhiskerLeft M₂ f =
      tprodWhiskerLeft M₁ f ≫ tprodWhiskerRight h Y := by
  ext1; exact Representation.IntertwiningMap.ext (TensorProduct.ext' fun _ _ ↦ rfl)

private def tprodLeftMapBiprod (M X Y : Rep.{w} k G) :
    tprodObj M (X ⊞ Y) ≅ tprodObj M X ⊞ tprodObj M Y :=
  have : PreservesBinaryBiproducts (tprodLeftFunctor M) :=
    preservesBinaryBiproducts_of_preservesBiproducts (tprodLeftFunctor M)
  (tprodLeftFunctor M).mapBiprod X Y

private lemma tprodLeftMapBiprod_naturality (M : Rep.{w} k G) {X X' Y Y' : Rep.{w} k G}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    tprodWhiskerLeft M (biprod.map f g) ≫ (tprodLeftMapBiprod M X' Y').hom =
      (tprodLeftMapBiprod M X Y).hom ≫
        biprod.map (tprodWhiskerLeft M f) (tprodWhiskerLeft M g) := by
  have : PreservesBinaryBiproducts (tprodLeftFunctor M) :=
    preservesBinaryBiproducts_of_preservesBiproducts (tprodLeftFunctor M)
  apply biprod.hom_ext
  · change ((tprodLeftFunctor M).map (biprod.map f g) ≫
        ((tprodLeftFunctor M).mapBiprod X' Y').hom) ≫ biprod.fst =
      (((tprodLeftFunctor M).mapBiprod X Y).hom ≫
        biprod.map ((tprodLeftFunctor M).map f) ((tprodLeftFunctor M).map g)) ≫ biprod.fst
    rw [Functor.mapBiprod_hom, Functor.mapBiprod_hom,
      Category.assoc, Category.assoc, biprod.lift_fst, biprod.map_fst, ← Category.assoc,
      biprod.lift_fst, ← Functor.map_comp, ← Functor.map_comp, biprod.map_fst]
  · change ((tprodLeftFunctor M).map (biprod.map f g) ≫
        ((tprodLeftFunctor M).mapBiprod X' Y').hom) ≫ biprod.snd =
      (((tprodLeftFunctor M).mapBiprod X Y).hom ≫
        biprod.map ((tprodLeftFunctor M).map f) ((tprodLeftFunctor M).map g)) ≫ biprod.snd
    rw [Functor.mapBiprod_hom, Functor.mapBiprod_hom,
      Category.assoc, Category.assoc, biprod.lift_snd, biprod.map_snd, ← Category.assoc,
      biprod.lift_snd, ← Functor.map_comp, ← Functor.map_comp, biprod.map_snd]

private def tprodLeftUnitor (X : Rep.{w} k G) [Small.{w} k] :
    tprodObj (Rep.trivial k G (Shrink.{w} k)) X ≅ X :=
  let e : Shrink.{w} k ⊗[k] X.V ≃ₗ[k] X.V :=
    (TensorProduct.congr (Shrink.linearEquiv (R := k) (α := k)) (LinearEquiv.refl k X.V)).trans
      (TensorProduct.lid k X.V)
  Rep.mkIso (Representation.Equiv.mk e fun _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [e, map_smul])

private def tprodAssoc (X Y Z : Rep.{w} k G) :
    tprodObj (tprodObj X Y) Z ≅ tprodObj X (tprodObj Y Z) :=
  Rep.mkIso (Representation.TensorProduct.assoc X.ρ Y.ρ Z.ρ)

private def tprodComm (X Y : Rep.{w} k G) : tprodObj X Y ≅ tprodObj Y X :=
  Rep.mkIso (Representation.TensorProduct.comm X.ρ Y.ρ)

private def tprodSwap12 (A B C : Rep.{w} k G) :
    tprodObj A (tprodObj B C) ≅ tprodObj B (tprodObj A C) :=
  let e : A.V ⊗[k] (B.V ⊗[k] C.V) ≃ₗ[k] B.V ⊗[k] (A.V ⊗[k] C.V) :=
    (TensorProduct.assoc k A.V B.V C.V).symm.trans
      ((TensorProduct.congr (TensorProduct.comm k A.V B.V) (LinearEquiv.refl k C.V)).trans
        (TensorProduct.assoc k B.V A.V C.V))
  Rep.mkIso (Representation.Equiv.mk e fun _ ↦ TensorProduct.ext' fun _ x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul _ _ => rfl
    | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢; rw [h₁, h₂])

private lemma tprodSwap12_hom_tmul (A B C : Rep.{w} k G) (a : A.V) (b : B.V) (c : C.V) :
    (tprodSwap12 A B C).hom.hom (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = b ⊗ₜ[k] (a ⊗ₜ[k] c) := rfl

private lemma exact_pair_biprod_inl {X Y P K : Rep.{w} k G} (f : X ⟶ Y) (g : Y ⟶ P)
    (hfg : LinearMap.range f.hom.toLinearMap = LinearMap.ker g.hom.toLinearMap) :
    LinearMap.range (f ≫ biprod.inl : X ⟶ Y ⊞ K).hom.toLinearMap =
      LinearMap.ker (biprod.map g (𝟙 K) : Y ⊞ K ⟶ P ⊞ K).hom.toLinearMap := by
  ext z; simp only [LinearMap.mem_range, LinearMap.mem_ker]
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    change ((f ≫ biprod.inl) ≫ biprod.map g (𝟙 K)).hom x = 0
    have hcomp : f ≫ g = 0 := by
      ext x'; have hx' : f.hom x' ∈ LinearMap.ker g.hom.toLinearMap :=
        hfg ▸ LinearMap.mem_range_self _ x'; exact hx'
    rw [Category.assoc, biprod.inl_map, ← Category.assoc, hcomp, zero_comp]; rfl
  · change (biprod.map g (𝟙 K)).hom z = 0 at hz
    have hfst : g.hom ((biprod.fst : Y ⊞ K ⟶ Y).hom z) = 0 := by
      have h1 := congrArg (biprod.fst : P ⊞ K ⟶ P).hom hz
      rw [← Rep.comp_apply, biprod.map_fst, Rep.comp_apply, map_zero] at h1; exact h1
    have hsnd : (biprod.snd : Y ⊞ K ⟶ K).hom z = 0 := by
      have h1 := congrArg (biprod.snd : P ⊞ K ⟶ K).hom hz
      rw [← Rep.comp_apply, biprod.map_snd, Category.comp_id, map_zero] at h1; exact h1
    obtain ⟨x, hx⟩ : (biprod.fst : Y ⊞ K ⟶ Y).hom z ∈ LinearMap.range f.hom.toLinearMap := by
      rw [hfg]; exact hfst
    refine ⟨x, ?_⟩
    have htot := congrArg (fun k : Y ⊞ K ⟶ Y ⊞ K ↦ k.hom z) (biprod.total (X := Y) (Y := K))
    change (biprod.inl : Y ⟶ Y ⊞ K).hom ((biprod.fst : Y ⊞ K ⟶ Y).hom z) +
      (biprod.inr : K ⟶ Y ⊞ K).hom ((biprod.snd : Y ⊞ K ⟶ K).hom z) = z at htot
    change (biprod.inl : Y ⟶ Y ⊞ K).hom (f.hom.toLinearMap x) = z
    rw [hsnd, map_zero, add_zero] at htot; rw [hx]; exact htot

private lemma exact_pair_biprod_fst {P Y Z K : Rep.{w} k G} (f : P ⟶ Y) (g : Y ⟶ Z)
    (hfg : LinearMap.range f.hom.toLinearMap = LinearMap.ker g.hom.toLinearMap) :
    LinearMap.range (biprod.map f (𝟙 K) : P ⊞ K ⟶ Y ⊞ K).hom.toLinearMap =
      LinearMap.ker (biprod.fst ≫ g : Y ⊞ K ⟶ Z).hom.toLinearMap := by
  ext z; simp only [LinearMap.mem_range, LinearMap.mem_ker]
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨w, rfl⟩
    change (biprod.map f (𝟙 K) ≫ biprod.fst ≫ g).hom w = 0
    have hcomp : f ≫ g = 0 := by
      ext p'; have hp' : f.hom p' ∈ LinearMap.ker g.hom.toLinearMap :=
        hfg ▸ LinearMap.mem_range_self _ p'; exact hp'
    rw [← Category.assoc, biprod.map_fst, Category.assoc, hcomp, comp_zero]; rfl
  · obtain ⟨p, hp⟩ : (biprod.fst : Y ⊞ K ⟶ Y).hom z ∈ LinearMap.range f.hom.toLinearMap := by
      rw [hfg]; exact hz
    refine ⟨(biprod.inl : P ⟶ P ⊞ K).hom p +
      (biprod.inr : K ⟶ P ⊞ K).hom ((biprod.snd : Y ⊞ K ⟶ K).hom z), ?_⟩
    have htot := congrArg (fun k : Y ⊞ K ⟶ Y ⊞ K ↦ k.hom z) (biprod.total (X := Y) (Y := K))
    change (biprod.inl : Y ⟶ Y ⊞ K).hom ((biprod.fst : Y ⊞ K ⟶ Y).hom z) +
      (biprod.inr : K ⟶ Y ⊞ K).hom ((biprod.snd : Y ⊞ K ⟶ K).hom z) = z at htot
    change (biprod.map f (𝟙 K)).hom ((biprod.inl : P ⟶ P ⊞ K).hom p +
      (biprod.inr : K ⟶ P ⊞ K).hom ((biprod.snd : Y ⊞ K ⟶ K).hom z)) = z
    rw [map_add, ← Rep.comp_apply, ← Rep.comp_apply, biprod.inl_map, biprod.inr_map,
      Category.id_comp, Rep.comp_apply]
    exact (congrArg (fun y ↦ (biprod.inl : Y ⟶ Y ⊞ K).hom y +
      (biprod.inr : K ⟶ Y ⊞ K).hom ((biprod.snd : Y ⊞ K ⟶ K).hom z)) hp).trans htot

private def retractBiprodIso {P Q : Rep.{w} k G} (ret : CategoryTheory.Retract P Q) :
    P ⊞ kernel ret.r ≅ Q where
  hom := biprod.desc ret.i (kernel.ι ret.r)
  inv := biprod.lift ret.r (kernel.lift ret.r (𝟙 Q - ret.r ≫ ret.i) (by
    simp [Preadditive.sub_comp, Category.assoc, ret.retract]))
  hom_inv_id := by
    apply biprod.hom_ext <;> apply biprod.hom_ext'
    · simp only [Category.assoc, biprod.lift_fst, biprod.inl_desc_assoc, Category.id_comp,
        biprod.inl_fst, ret.retract]
    · simp only [Category.assoc, biprod.lift_fst, biprod.inr_desc_assoc, Category.id_comp,
        biprod.inr_fst, kernel.condition]
    · rw [← cancel_mono (kernel.ι ret.r)]
      simp only [Category.assoc, biprod.lift_snd, biprod.inl_desc_assoc, Category.id_comp,
        biprod.inl_snd, zero_comp, kernel.lift_ι, Preadditive.comp_sub, Category.comp_id,
        ← Category.assoc ret.i ret.r, ret.retract, sub_self]
    · rw [← cancel_mono (kernel.ι ret.r)]
      simp only [Category.assoc, biprod.lift_snd, biprod.inr_desc_assoc, Category.id_comp,
        biprod.inr_snd, kernel.lift_ι, Preadditive.comp_sub, Category.comp_id,
        ← Category.assoc (kernel.ι ret.r) ret.r, kernel.condition, zero_comp, sub_zero]
  inv_hom_id := by rw [biprod.lift_desc, kernel.lift_ι]; abel

private lemma eqToHom_biproduct_ι {ι : Type*} (F : ι → Rep.{w} k G) [HasBiproduct F]
    {i j : ι} (h : i = j) :
    eqToHom (congrArg F h) ≫ biproduct.ι F j = biproduct.ι F i := by subst h; simp

private def biproductReindexIso {ι ι' : Type*} (e : ι ≃ ι') (F : ι' → Rep.{w} k G)
    [HasBiproduct (F ∘ e)] [HasBiproduct F] : (⨁ (F ∘ e)) ≅ (⨁ F) where
  hom := biproduct.desc fun i ↦ biproduct.ι F (e i)
  inv := biproduct.desc fun j ↦
    eqToHom (congrArg F (e.apply_symm_apply j).symm) ≫ biproduct.ι (F ∘ e) (e.symm j)
  hom_inv_id := by
    apply biproduct.hom_ext'; intro i
    rw [← Category.assoc, biproduct.ι_desc, biproduct.ι_desc, Category.comp_id]
    exact eqToHom_biproduct_ι (F ∘ e) (e.symm_apply_apply i).symm
  inv_hom_id := by
    apply biproduct.hom_ext'; intro j
    rw [← Category.assoc, biproduct.ι_desc, Category.assoc, biproduct.ι_desc, Category.comp_id]
    exact eqToHom_biproduct_ι F (e.apply_symm_apply j).symm

end CommRingHelpers

end Helpers

end

end Rep

public section

namespace Rep

noncomputable section

/-! ### Relative Projectivity and Injectivity -/

section RelProjectiveTo

variable {k : Type u} {G : Type v} [CommRing k] [Monoid G]

/-- A representation `P` is **projective relative to `M`** (`Rep.IsRelProjectiveTo M P`) if every
short exact sequence `0 → X → Y → P → 0` splits whenever its tensor product with `M` splits. -/
@[expose]
def IsRelProjectiveTo (M P : Rep.{w} k G) : Prop :=
  ∀ ⦃X Y : Rep.{w} k G⦄ (f : X ⟶ Y) (g : Y ⟶ P),
    Mono f → Epi g → LinearMap.range f.hom.toLinearMap = LinearMap.ker g.hom.toLinearMap →
    (∃ s : Rep.of (M.ρ.tprod P.ρ) ⟶ Rep.of (M.ρ.tprod Y.ρ),
      s ≫ Rep.ofHom (Representation.IntertwiningMap.lTensor M.ρ g.hom) =
        𝟙 (Rep.of (M.ρ.tprod P.ρ))) →
    ∃ t : P ⟶ Y, t ≫ g = 𝟙 P

/-- Definitional unfolding of `Rep.IsRelProjectiveTo`. -/
theorem isRelProjectiveTo_def (M P : Rep.{w} k G) :
    IsRelProjectiveTo M P =
      (∀ ⦃X Y : Rep.{w} k G⦄ (f : X ⟶ Y) (g : Y ⟶ P),
        Mono f → Epi g → LinearMap.range f.hom.toLinearMap = LinearMap.ker g.hom.toLinearMap →
        (∃ s : Rep.of (M.ρ.tprod P.ρ) ⟶ Rep.of (M.ρ.tprod Y.ρ),
          s ≫ Rep.ofHom (Representation.IntertwiningMap.lTensor M.ρ g.hom) =
            𝟙 (Rep.of (M.ρ.tprod P.ρ))) →
        ∃ t : P ⟶ Y, t ≫ g = 𝟙 P) := rfl

/-- Monoidal form of `Rep.IsRelProjectiveTo` over `Rep.{u} k G`. -/
theorem isRelProjectiveTo_iff (M P : Rep.{u} k G) :
    IsRelProjectiveTo M P ↔
      ∀ ⦃X Y : Rep.{u} k G⦄ (f : X ⟶ Y) (g : Y ⟶ P),
        Mono f → Epi g → LinearMap.range f.hom.toLinearMap = LinearMap.ker g.hom.toLinearMap →
        (∃ s : (M ⊗ P : Rep.{u} k G) ⟶ (M ⊗ Y : Rep.{u} k G),
          s ≫ (M ◁ g) = 𝟙 (M ⊗ P : Rep.{u} k G)) →
        ∃ t : P ⟶ Y, t ≫ g = 𝟙 P := Iff.rfl

/-- A representation `P` is **injective relative to `M`** (`Rep.IsRelInjectiveTo M P`) if every
short exact sequence `0 → P → Y → Z → 0` splits whenever its tensor product with `M` splits. -/
@[expose]
def IsRelInjectiveTo (M P : Rep.{w} k G) : Prop :=
  ∀ ⦃Y Z : Rep.{w} k G⦄ (f : P ⟶ Y) (g : Y ⟶ Z),
    Mono f → Epi g → LinearMap.range f.hom.toLinearMap = LinearMap.ker g.hom.toLinearMap →
    (∃ r : Rep.of (M.ρ.tprod Y.ρ) ⟶ Rep.of (M.ρ.tprod P.ρ),
      Rep.ofHom (Representation.IntertwiningMap.lTensor M.ρ f.hom) ≫ r =
        𝟙 (Rep.of (M.ρ.tprod P.ρ))) →
    ∃ r : Y ⟶ P, f ≫ r = 𝟙 P

/-- Definitional unfolding of `Rep.IsRelInjectiveTo`. -/
theorem isRelInjectiveTo_def (M P : Rep.{w} k G) :
    IsRelInjectiveTo M P =
      (∀ ⦃Y Z : Rep.{w} k G⦄ (f : P ⟶ Y) (g : Y ⟶ Z),
        Mono f → Epi g → LinearMap.range f.hom.toLinearMap = LinearMap.ker g.hom.toLinearMap →
        (∃ r : Rep.of (M.ρ.tprod Y.ρ) ⟶ Rep.of (M.ρ.tprod P.ρ),
          Rep.ofHom (Representation.IntertwiningMap.lTensor M.ρ f.hom) ≫ r =
            𝟙 (Rep.of (M.ρ.tprod P.ρ))) →
        ∃ r : Y ⟶ P, f ≫ r = 𝟙 P) := rfl

/-- Monoidal form of `Rep.IsRelInjectiveTo` over `Rep.{u} k G`. -/
theorem isRelInjectiveTo_iff (M P : Rep.{u} k G) :
    IsRelInjectiveTo M P ↔
      ∀ ⦃Y Z : Rep.{u} k G⦄ (f : P ⟶ Y) (g : Y ⟶ Z),
        Mono f → Epi g → LinearMap.range f.hom.toLinearMap = LinearMap.ker g.hom.toLinearMap →
        (∃ r : (M ⊗ Y : Rep.{u} k G) ⟶ (M ⊗ P : Rep.{u} k G),
          (M ◁ f) ≫ r = 𝟙 (M ⊗ P : Rep.{u} k G)) →
        ∃ r : Y ⟶ P, f ≫ r = 𝟙 P := Iff.rfl

/-- Short-complex characterization of `Rep.IsRelProjectiveTo`. -/
theorem isRelProjectiveTo_iff_shortComplex (M P : Rep.{u} k G) :
    IsRelProjectiveTo M P ↔
      ∀ (S : ShortComplex (Rep.{u} k G)), S.ShortExact →
        (∃ s : (M ⊗ S.X₃ : Rep.{u} k G) ⟶ (M ⊗ S.X₂ : Rep.{u} k G),
          s ≫ (M ◁ S.g) = 𝟙 (M ⊗ S.X₃ : Rep.{u} k G)) →
        Nonempty (S.X₃ ≅ P) → ∃ t : S.X₃ ⟶ S.X₂, t ≫ S.g = 𝟙 S.X₃ := by
  refine ⟨fun hMP S hS ⟨s, hs⟩ ⟨e⟩ ↦ ?_, fun hS X Y f g hf hg hfg ⟨s, hs⟩ ↦ ?_⟩
  · have := hS.mono_f; have := hS.epi_g
    have hker : LinearMap.range S.f.hom.toLinearMap =
        LinearMap.ker (S.g ≫ e.hom).hom.toLinearMap := by
      rw [exact_pair_of_shortExact S hS]; ext y
      simp only [LinearMap.mem_ker, Rep.hom_comp,
        Representation.IntertwiningMap.comp_toLinearMap, LinearMap.comp_apply]
      exact (map_eq_zero_iff e.hom.hom ((Rep.mono_iff_injective e.hom).mp inferInstance)).symm
    obtain ⟨t', ht'⟩ := hMP S.f (S.g ≫ e.hom) inferInstance inferInstance hker
      ⟨(M ◁ e.inv) ≫ s, by
        change ((M ◁ e.inv) ≫ s) ≫ (M ◁ (S.g ≫ e.hom)) = 𝟙 (M ⊗ P : Rep.{u} k G)
        rw [Category.assoc, MonoidalCategory.whiskerLeft_comp, ← Category.assoc s, hs,
          Category.id_comp, ← MonoidalCategory.whiskerLeft_comp, e.inv_hom_id,
          MonoidalCategory.whiskerLeft_id]⟩
    refine ⟨e.hom ≫ t', ?_⟩
    rw [← CategoryTheory.cancel_mono e.hom, Category.assoc, Category.assoc, ht', Category.comp_id,
      Category.id_comp]
  · exact hS (ShortComplex.mk f g (by
      ext x; have hx : f.hom x ∈ LinearMap.ker g.hom.toLinearMap :=
        hfg ▸ LinearMap.mem_range_self _ x; exact hx))
      (shortExact_of_exact_pair f g hf hg hfg) ⟨s, hs⟩ ⟨Iso.refl P⟩

/-- Short-complex characterization of `Rep.IsRelInjectiveTo`. -/
theorem isRelInjectiveTo_iff_shortComplex (M P : Rep.{u} k G) :
    IsRelInjectiveTo M P ↔
      ∀ (S : ShortComplex (Rep.{u} k G)), S.ShortExact →
        (∃ r : (M ⊗ S.X₂ : Rep.{u} k G) ⟶ (M ⊗ S.X₁ : Rep.{u} k G),
          (M ◁ S.f) ≫ r = 𝟙 (M ⊗ S.X₁ : Rep.{u} k G)) →
        Nonempty (S.X₁ ≅ P) → ∃ r : S.X₂ ⟶ S.X₁, S.f ≫ r = 𝟙 S.X₁ := by
  refine ⟨fun hMP S hS ⟨r, hr⟩ ⟨e⟩ ↦ ?_, fun hS Y Z f g hf hg hfg ⟨r, hr⟩ ↦ ?_⟩
  · have := hS.mono_f; have := hS.epi_g
    have hker : LinearMap.range (e.inv ≫ S.f).hom.toLinearMap =
        LinearMap.ker S.g.hom.toLinearMap := by
      rw [← exact_pair_of_shortExact S hS]; ext y
      refine ⟨fun ⟨p, hp⟩ ↦ ⟨e.inv.hom p, hp⟩, fun ⟨x, hx⟩ ↦ ⟨e.hom.hom x, ?_⟩⟩
      change (e.inv ≫ S.f).hom (e.hom.hom x) = y
      rw [← Rep.comp_apply, ← Category.assoc, e.hom_inv_id, Category.id_comp]; exact hx
    obtain ⟨r', hr'⟩ := hMP (e.inv ≫ S.f) S.g inferInstance inferInstance hker
      ⟨r ≫ (M ◁ e.hom), by
        change ((M ◁ (e.inv ≫ S.f)) ≫ r) ≫ (M ◁ e.hom) = 𝟙 (M ⊗ P : Rep.{u} k G)
        rw [MonoidalCategory.whiskerLeft_comp, Category.assoc (M ◁ e.inv), hr, Category.comp_id,
          ← MonoidalCategory.whiskerLeft_comp, e.inv_hom_id, MonoidalCategory.whiskerLeft_id]⟩
    refine ⟨r' ≫ e.inv, ?_⟩
    rw [← CategoryTheory.cancel_epi e.inv, ← Category.assoc, ← Category.assoc, hr',
      Category.id_comp, Category.comp_id]
  · exact hS (ShortComplex.mk f g (by
      ext x; have hx : f.hom x ∈ LinearMap.ker g.hom.toLinearMap :=
        hfg ▸ LinearMap.mem_range_self _ x; exact hx))
      (shortExact_of_exact_pair f g hf hg hfg) ⟨r, hr⟩ ⟨Iso.refl P⟩

/-- Every categorically projective representation is projective relative to any `M`. -/
theorem isRelProjectiveTo_of_projective (M P : Rep.{w} k G) [Projective P] :
    IsRelProjectiveTo M P :=
  fun _ _ _ g _ _ _ _ ↦ ⟨Projective.factorThru (𝟙 P) g, by simp⟩

/-- Every categorically injective representation is injective relative to any `M`. -/
theorem isRelInjectiveTo_of_injective (M P : Rep.{w} k G) [Injective P] :
    IsRelInjectiveTo M P :=
  fun _ _ f _ _ _ _ _ ↦ ⟨Injective.factorThru (𝟙 P) f, by simp⟩

/-- The zero representation is projective relative to any `M`. -/
@[simp]
theorem isRelProjectiveTo_zero (M : Rep.{w} k G) : IsRelProjectiveTo M (⊥_ (Rep.{w} k G)) :=
  have : Projective (⊥_ (Rep.{w} k G)) := Limits.initialIsInitial.isZero.projective
  isRelProjectiveTo_of_projective M (⊥_ (Rep.{w} k G))

/-- The zero representation is injective relative to any `M`. -/
@[simp]
theorem isRelInjectiveTo_zero (M : Rep.{w} k G) : IsRelInjectiveTo M (⊥_ (Rep.{w} k G)) :=
  have : Injective (⊥_ (Rep.{w} k G)) := Limits.initialIsInitial.isZero.injective
  isRelInjectiveTo_of_injective M (⊥_ (Rep.{w} k G))

/-- Relative `M`-projectivity is preserved along isomorphisms in the target. -/
theorem IsRelProjectiveTo.of_iso {M P Q : Rep.{w} k G} (hP : IsRelProjectiveTo M P) (e : P ≅ Q) :
    IsRelProjectiveTo M Q := by
  intro X Y f g hf hg hfg ⟨s, hs⟩
  have hker : LinearMap.range f.hom.toLinearMap = LinearMap.ker (g ≫ e.inv).hom.toLinearMap := by
    rw [hfg]; ext y; simp only [LinearMap.mem_ker]
    exact (map_eq_zero_iff e.inv.hom ((Rep.mono_iff_injective e.inv).mp inferInstance)).symm
  have hs₀ : s ≫ tprodWhiskerLeft M g = 𝟙 (tprodObj M Q) := hs
  obtain ⟨t, ht⟩ := hP f (g ≫ e.inv) hf inferInstance hker
    ⟨tprodWhiskerLeft M e.hom ≫ s, by
      change (tprodWhiskerLeft M e.hom ≫ s) ≫ tprodWhiskerLeft M (g ≫ e.inv) = 𝟙 _
      rw [tprodWhiskerLeft_comp, Category.assoc, ← Category.assoc s, hs₀, Category.id_comp,
        ← tprodWhiskerLeft_comp, e.hom_inv_id, tprodWhiskerLeft_id]⟩
  refine ⟨e.inv ≫ t, ?_⟩
  rw [← CategoryTheory.cancel_mono e.inv, Category.assoc, Category.assoc, ht, Category.comp_id,
    Category.id_comp]

/-- Isomorphic representations have the same relative `M`-projectivity. -/
theorem isRelProjectiveTo_congr {M P Q : Rep.{w} k G} (e : P ≅ Q) :
    IsRelProjectiveTo M P ↔ IsRelProjectiveTo M Q :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Relative `M`-injectivity is preserved along isomorphisms in the target. -/
theorem IsRelInjectiveTo.of_iso {M P Q : Rep.{w} k G} (hP : IsRelInjectiveTo M P) (e : P ≅ Q) :
    IsRelInjectiveTo M Q := by
  intro Y Z f g hf hg hfg ⟨r, hr⟩
  have hker : LinearMap.range (e.hom ≫ f).hom.toLinearMap = LinearMap.ker g.hom.toLinearMap := by
    rw [← hfg]; ext y
    refine ⟨fun ⟨p, hp⟩ ↦ ⟨e.hom.hom p, hp⟩, fun ⟨p, hp⟩ ↦ ⟨e.inv.hom p, ?_⟩⟩
    change (e.hom ≫ f).hom (e.inv.hom p) = y
    rw [← Rep.comp_apply, ← Category.assoc, e.inv_hom_id, Category.id_comp]; exact hp
  have hr₀ : tprodWhiskerLeft M f ≫ r = 𝟙 (tprodObj M Q) := hr
  obtain ⟨r', hr'⟩ := hP (e.hom ≫ f) g inferInstance hg hker
    ⟨r ≫ tprodWhiskerLeft M e.inv, by
      change (tprodWhiskerLeft M (e.hom ≫ f) ≫ r) ≫ tprodWhiskerLeft M e.inv = 𝟙 _
      rw [tprodWhiskerLeft_comp, Category.assoc (tprodWhiskerLeft M e.hom), hr₀, Category.comp_id,
        ← tprodWhiskerLeft_comp, e.hom_inv_id, tprodWhiskerLeft_id]⟩
  refine ⟨r' ≫ e.hom, ?_⟩
  rw [← CategoryTheory.cancel_epi e.hom, ← Category.assoc, ← Category.assoc, hr', Category.id_comp,
    Category.comp_id]

/-- Isomorphic representations have the same relative `M`-injectivity. -/
theorem isRelInjectiveTo_congr {M P Q : Rep.{w} k G} (e : P ≅ Q) :
    IsRelInjectiveTo M P ↔ IsRelInjectiveTo M Q :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Relative `M`-projectivity is inherited by retracts. -/
theorem IsRelProjectiveTo.of_retract {M P Q : Rep.{w} k G}
    (ret : CategoryTheory.Retract P Q) (hQ : IsRelProjectiveTo M Q) :
    IsRelProjectiveTo M P := by
  intro X Y f g hf hg hfg ⟨s, hs⟩
  let K := kernel ret.r
  let g' : Y ⊞ K ⟶ P ⊞ K := biprod.map g (𝟙 K)
  let s' : tprodObj M (P ⊞ K) ⟶ tprodObj M (Y ⊞ K) :=
    (tprodLeftMapBiprod M P K).hom ≫ biprod.map s (𝟙 (tprodObj M K)) ≫
      (tprodLeftMapBiprod M Y K).inv
  have hs' : s' ≫ tprodWhiskerLeft M g' = 𝟙 (tprodObj M (P ⊞ K)) := by
    have hnat := tprodLeftMapBiprod_naturality M g (𝟙 K)
    rw [tprodWhiskerLeft_id] at hnat
    have hcomm : (tprodLeftMapBiprod M Y K).inv ≫ tprodWhiskerLeft M g' =
        biprod.map (tprodWhiskerLeft M g) (𝟙 (tprodObj M K)) ≫ (tprodLeftMapBiprod M P K).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]; exact hnat
    have hs₀ : s ≫ tprodWhiskerLeft M g = 𝟙 (tprodObj M P) := hs
    have hcomp : biprod.map s (𝟙 (tprodObj M K)) ≫
        biprod.map (tprodWhiskerLeft M g) (𝟙 (tprodObj M K)) =
        𝟙 (tprodObj M P ⊞ tprodObj M K) := by
      apply biprod.hom_ext'
      · rw [biprod.inl_map_assoc, biprod.inl_map, ← Category.assoc, hs₀, Category.id_comp,
          Category.comp_id]
      · simp
    rw [Category.assoc, Category.assoc, hcomm, ← Category.assoc (biprod.map s _), hcomp,
      Category.id_comp, Iso.hom_inv_id]
  obtain ⟨t', ht'⟩ := (hQ.of_iso (retractBiprodIso ret).symm) (f ≫ biprod.inl) g'
    inferInstance inferInstance (exact_pair_biprod_inl f g hfg) ⟨s', hs'⟩
  refine ⟨biprod.inl ≫ t' ≫ biprod.fst, ?_⟩
  rw [Category.assoc, Category.assoc, show (biprod.fst : Y ⊞ K ⟶ Y) ≫ g = g' ≫ biprod.fst by
    simp [g'], ← Category.assoc t', ht', Category.id_comp, biprod.inl_fst]

/-- Relative `M`-injectivity is inherited by retracts. -/
theorem IsRelInjectiveTo.of_retract {M P Q : Rep.{w} k G}
    (ret : CategoryTheory.Retract P Q) (hQ : IsRelInjectiveTo M Q) :
    IsRelInjectiveTo M P := by
  intro Y Z f g hf hg hfg ⟨r, hr⟩
  let K := kernel ret.r
  let f' : P ⊞ K ⟶ Y ⊞ K := biprod.map f (𝟙 K)
  let r' : tprodObj M (Y ⊞ K) ⟶ tprodObj M (P ⊞ K) :=
    (tprodLeftMapBiprod M Y K).hom ≫ biprod.map r (𝟙 (tprodObj M K)) ≫
      (tprodLeftMapBiprod M P K).inv
  have hr' : tprodWhiskerLeft M f' ≫ r' = 𝟙 (tprodObj M (P ⊞ K)) := by
    have hnat := tprodLeftMapBiprod_naturality M f (𝟙 K)
    rw [tprodWhiskerLeft_id] at hnat
    have hr₀ : tprodWhiskerLeft M f ≫ r = 𝟙 (tprodObj M P) := hr
    have hcomp : biprod.map (tprodWhiskerLeft M f) (𝟙 (tprodObj M K)) ≫
        biprod.map r (𝟙 (tprodObj M K)) = 𝟙 (tprodObj M P ⊞ tprodObj M K) := by
      apply biprod.hom_ext'
      · rw [biprod.inl_map_assoc, biprod.inl_map, ← Category.assoc, hr₀, Category.id_comp,
          Category.comp_id]
      · simp
    rw [← Category.assoc, hnat, Category.assoc, ← Category.assoc (biprod.map _ _), hcomp,
      Category.id_comp, Iso.hom_inv_id]
  obtain ⟨t', ht'⟩ := (hQ.of_iso (retractBiprodIso ret).symm) f' (biprod.fst ≫ g)
    inferInstance inferInstance (exact_pair_biprod_fst f g hfg) ⟨r', hr'⟩
  refine ⟨biprod.inl ≫ t' ≫ biprod.fst, ?_⟩
  change (f ≫ biprod.inl) ≫ t' ≫ biprod.fst = 𝟙 P
  rw [show f ≫ (biprod.inl : Y ⟶ Y ⊞ K) = biprod.inl ≫ f' by simp [f'], Category.assoc,
    ← Category.assoc f' t', ht', Category.id_comp, biprod.inl_fst]

/-- Binary biproducts preserve relative `M`-projectivity. -/
theorem IsRelProjectiveTo.biprod {M P Q : Rep.{w} k G}
    (hP : IsRelProjectiveTo M P) (hQ : IsRelProjectiveTo M Q) :
    IsRelProjectiveTo M (P ⊞ Q) := by
  intro X Y f g hf hg hfg ⟨s, hs⟩
  have hs₀ : s ≫ tprodWhiskerLeft M g = 𝟙 (tprodObj M (P ⊞ Q)) := hs
  let gQ : Y ⟶ Q := g ≫ biprod.snd
  have hgQ : Epi gQ := inferInstance
  obtain ⟨tQ, htQ⟩ := hQ (kernel.ι gQ) gQ inferInstance hgQ (exact_pair_of_epi gQ hgQ)
    ⟨tprodWhiskerLeft M biprod.inr ≫ s, by
      change (tprodWhiskerLeft M biprod.inr ≫ s) ≫ tprodWhiskerLeft M gQ = 𝟙 _
      rw [tprodWhiskerLeft_comp, Category.assoc, ← Category.assoc s, hs₀, Category.id_comp,
        ← tprodWhiskerLeft_comp, biprod.inr_snd, tprodWhiskerLeft_id]⟩
  let rP : Y ⟶ kernel gQ := kernel.lift gQ (𝟙 Y - gQ ≫ tQ)
    (by simp [Preadditive.sub_comp, Category.assoc, htQ])
  let gP : kernel gQ ⟶ P := kernel.ι gQ ≫ g ≫ biprod.fst
  have hgP : Epi gP := (Rep.epi_iff_surjective gP).mpr fun p ↦ by
    obtain ⟨y, hy⟩ := (Rep.epi_iff_surjective g).mp hg ((biprod.inl : P ⟶ P ⊞ Q).hom p)
    refine ⟨rP.hom y, ?_⟩
    change (rP ≫ kernel.ι gQ ≫ g ≫ biprod.fst).hom y = p
    rw [← Category.assoc, kernel.lift_ι, Preadditive.sub_comp, Category.id_comp]
    change (g ≫ biprod.fst).hom y - (tQ ≫ g ≫ biprod.fst).hom (gQ.hom y) = p
    have h0 : gQ.hom y = 0 := by
      change (g ≫ biprod.snd).hom y = 0
      rw [Rep.comp_apply, hy, ← Rep.comp_apply, biprod.inl_snd]; rfl
    rw [Rep.comp_apply, hy, ← Rep.comp_apply, biprod.inl_fst, Rep.id_apply, h0, map_zero, sub_zero]
  have hrgP : rP ≫ gP = g ≫ (biprod.fst - biprod.snd ≫ tQ ≫ g ≫ biprod.fst) := by
    rw [← Category.assoc, kernel.lift_ι, Preadditive.sub_comp, Category.id_comp,
      Preadditive.comp_sub]
    simp [gQ, Category.assoc]
  obtain ⟨tP, htP⟩ := hP (kernel.ι gP) gP inferInstance hgP (exact_pair_of_epi gP hgP)
    ⟨tprodWhiskerLeft M biprod.inl ≫ s ≫ tprodWhiskerLeft M rP, by
      change (tprodWhiskerLeft M biprod.inl ≫ s ≫ tprodWhiskerLeft M rP) ≫
        tprodWhiskerLeft M gP = 𝟙 _
      rw [Category.assoc, Category.assoc, ← tprodWhiskerLeft_comp, hrgP, tprodWhiskerLeft_comp,
        ← Category.assoc s, hs₀, Category.id_comp, ← tprodWhiskerLeft_comp,
        show (biprod.inl : P ⟶ P ⊞ Q) ≫ (biprod.fst - biprod.snd ≫ tQ ≫ g ≫ biprod.fst) = 𝟙 P by
          simp [Preadditive.comp_sub, ← Category.assoc], tprodWhiskerLeft_id]⟩
  let t₁ : P ⟶ Y := tP ≫ kernel.ι gQ
  let t₂ : Q ⟶ Y := tQ - (tQ ≫ g ≫ biprod.fst) ≫ t₁
  refine ⟨biprod.desc t₁ t₂, ?_⟩
  have hP1 : t₁ ≫ g ≫ biprod.fst = 𝟙 P := by simpa [t₁, Category.assoc, gP] using htP
  have hP0 : t₁ ≫ g ≫ biprod.snd = 0 := by simp [t₁, Category.assoc, gQ]
  apply biprod.hom_ext' <;> apply biprod.hom_ext
  · simp [hP1]
  · simp [hP0]
  · simp [t₂, Preadditive.sub_comp, Category.assoc, hP1]
  · simp [t₂, Preadditive.sub_comp, Category.assoc, hP0, show tQ ≫ g ≫ biprod.snd = 𝟙 Q from htQ]

/-- Binary biproducts preserve relative `M`-injectivity. -/
theorem IsRelInjectiveTo.biprod {M P Q : Rep.{w} k G}
    (hP : IsRelInjectiveTo M P) (hQ : IsRelInjectiveTo M Q) :
    IsRelInjectiveTo M (P ⊞ Q) := by
  intro Y Z f g hf hg hfg ⟨r, hr⟩
  have hr₀ : tprodWhiskerLeft M f ≫ r = 𝟙 (tprodObj M (P ⊞ Q)) := hr
  let fQ : Q ⟶ Y := biprod.inr ≫ f
  have hfQ : Mono fQ := inferInstance
  obtain ⟨rQ, hrQ⟩ := hQ fQ (cokernel.π fQ) hfQ inferInstance (exact_pair_of_mono fQ hfQ)
    ⟨r ≫ tprodWhiskerLeft M biprod.snd, by
      change (tprodWhiskerLeft M fQ ≫ r) ≫ tprodWhiskerLeft M biprod.snd = 𝟙 _
      rw [show tprodWhiskerLeft M fQ = tprodWhiskerLeft M biprod.inr ≫ tprodWhiskerLeft M f from
        tprodWhiskerLeft_comp M biprod.inr f, Category.assoc (tprodWhiskerLeft M biprod.inr),
        hr₀, Category.comp_id, ← tprodWhiskerLeft_comp, biprod.inr_snd, tprodWhiskerLeft_id]⟩
  let iP : cokernel fQ ⟶ Y := cokernel.desc fQ (𝟙 Y - rQ ≫ fQ)
    (by simp [Preadditive.comp_sub, ← Category.assoc, hrQ])
  let fP : P ⟶ cokernel fQ := biprod.inl ≫ f ≫ cokernel.π fQ
  have hfP : Mono fP := (Rep.mono_iff_injective fP).mpr fun p₁ p₂ hp ↦ by
    have hsub : f.hom ((biprod.inl : P ⟶ P ⊞ Q).hom (p₁ - p₂)) ∈
        LinearMap.range fQ.hom.toLinearMap := by
      rw [exact_pair_of_mono fQ hfQ, LinearMap.mem_ker]
      change (cokernel.π fQ).hom (f.hom ((biprod.inl : P ⟶ P ⊞ Q).hom (p₁ - p₂))) = 0
      rw [← Rep.comp_apply, ← Rep.comp_apply, ← Category.assoc, map_sub]; exact sub_eq_zero.mpr hp
    obtain ⟨q, hq⟩ := hsub
    have heq : (biprod.inl : P ⟶ P ⊞ Q).hom (p₁ - p₂) = (biprod.inr : Q ⟶ P ⊞ Q).hom q :=
      (Rep.mono_iff_injective f).mp hf hq.symm
    have h1 := congrArg (biprod.fst : P ⊞ Q ⟶ P).hom heq
    rw [← Rep.comp_apply, ← Rep.comp_apply, biprod.inl_fst, biprod.inr_fst, Rep.id_apply] at h1
    exact sub_eq_zero.mp h1
  have hfPiP : fP ≫ iP = (biprod.inl - biprod.inl ≫ f ≫ rQ ≫ biprod.inr) ≫ f := by
    rw [Category.assoc, Category.assoc, cokernel.π_desc, Preadditive.comp_sub, Category.comp_id,
      Preadditive.sub_comp]
    simp [fQ, Category.assoc]
  obtain ⟨rP, hrP⟩ := hP fP (cokernel.π fP) hfP inferInstance (exact_pair_of_mono fP hfP)
    ⟨tprodWhiskerLeft M iP ≫ r ≫ tprodWhiskerLeft M biprod.fst, by
      change (tprodWhiskerLeft M fP ≫ tprodWhiskerLeft M iP) ≫
        r ≫ tprodWhiskerLeft M biprod.fst = 𝟙 (tprodObj M P)
      rw [← tprodWhiskerLeft_comp, hfPiP, tprodWhiskerLeft_comp, Category.assoc,
        ← Category.assoc _ r,
        hr₀, Category.id_comp, ← tprodWhiskerLeft_comp,
        show (biprod.inl - biprod.inl ≫ f ≫ rQ ≫ biprod.inr) ≫ biprod.fst = 𝟙 P by
          simp [Preadditive.sub_comp, Category.assoc], tprodWhiskerLeft_id]⟩
  let r₁ : Y ⟶ P := cokernel.π fQ ≫ rP
  let r₂ : Y ⟶ Q := rQ - r₁ ≫ (biprod.inl ≫ f ≫ rQ)
  refine ⟨biprod.lift r₁ r₂, ?_⟩
  have hP1 : biprod.inl ≫ f ≫ r₁ = 𝟙 P := by simpa [r₁, fP, Category.assoc] using hrP
  have hQ0 : biprod.inr ≫ f ≫ r₁ = 0 := by
    change fQ ≫ cokernel.π fQ ≫ rP = 0; rw [← Category.assoc, cokernel.condition, zero_comp]
  apply biprod.hom_ext <;> apply biprod.hom_ext'
  · simp [Category.assoc, hP1]
  · simp [Category.assoc, hQ0]
  · simp only [Category.assoc, biprod.lift_snd, Category.id_comp, biprod.inl_snd, r₂,
      Preadditive.comp_sub]
    have h1 : biprod.inl ≫ f ≫ r₁ ≫ biprod.inl ≫ f ≫ rQ = biprod.inl ≫ f ≫ rQ := by
      rw [← Category.assoc biprod.inl f, ← Category.assoc (biprod.inl ≫ f) r₁,
        Category.assoc biprod.inl f r₁, hP1, Category.id_comp]
    rw [h1, sub_self]
  · simp only [Category.assoc, biprod.lift_snd, Category.id_comp, biprod.inr_snd, r₂,
      Preadditive.comp_sub]
    have h1 : biprod.inr ≫ f ≫ r₁ ≫ biprod.inl ≫ f ≫ rQ = 0 := by
      rw [← Category.assoc biprod.inr f, ← Category.assoc (biprod.inr ≫ f) r₁,
        Category.assoc biprod.inr f r₁, hQ0, zero_comp]
    rw [h1, sub_zero]; simpa [fQ, Category.assoc] using hrQ

/-- A binary biproduct is relatively `M`-projective iff both summands are. -/
@[simp]
theorem isRelProjectiveTo_biprod_iff (M P Q : Rep.{w} k G) :
    IsRelProjectiveTo M (P ⊞ Q) ↔ IsRelProjectiveTo M P ∧ IsRelProjectiveTo M Q :=
  ⟨fun h ↦ ⟨h.of_retract ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩,
      h.of_retract ⟨biprod.inr, biprod.snd, biprod.inr_snd⟩⟩,
    fun h ↦ IsRelProjectiveTo.biprod h.1 h.2⟩

/-- A binary biproduct is relatively `M`-injective iff both summands are. -/
@[simp]
theorem isRelInjectiveTo_biprod_iff (M P Q : Rep.{w} k G) :
    IsRelInjectiveTo M (P ⊞ Q) ↔ IsRelInjectiveTo M P ∧ IsRelInjectiveTo M Q :=
  ⟨fun h ↦ ⟨h.of_retract ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩,
      h.of_retract ⟨biprod.inr, biprod.snd, biprod.inr_snd⟩⟩,
    fun h ↦ IsRelInjectiveTo.biprod h.1 h.2⟩

private lemma biproduct_fin_induction {P : Rep.{w} k G → Prop}
    (hzero : P (⊥_ (Rep.{w} k G)))
    (hiso : ∀ {A B : Rep.{w} k G}, P A → (A ≅ B) → P B)
    (hbiprod : ∀ {A B : Rep.{w} k G}, P A → P B → P (A ⊞ B)) :
    ∀ {n : ℕ} (F : Fin n → Rep.{w} k G) [HasBiproduct F], (∀ i, P (F i)) → P (⨁ F) := by
  have : HasFiniteBiproducts (Rep.{w} k G) := Abelian.hasFiniteBiproducts
  intro n; induction n with
  | zero =>
    intro F _ _
    exact hiso hzero (Limits.initialIsInitial.isZero.iso (TauCeti.isZero_biproduct_of_isEmpty F))
  | succ n ih =>
    intro F _ hF
    let eOpt : Option (Fin n) ≃ Fin (n + 1) :=
      { toFun := fun o ↦ o.elim (Fin.last n) Fin.castSucc
        invFun := fun i ↦ if h : i.1 < n then some ⟨i.1, h⟩ else none
        left_inv := fun o ↦ by cases o with | none => simp | some _ => simp
        right_inv := fun i ↦ by
          by_cases h : i.1 < n
          · simp [h]
          · have hi : i = Fin.last n := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
            subst hi; simp }
    have hOpt : P (⨁ (F ∘ eOpt)) :=
      hiso (hbiprod (hF _) (ih _ fun _ ↦ hF _)) (TauCeti.biproductOptionIso (F ∘ eOpt)).symm
    exact hiso hOpt (biproductReindexIso eOpt F)

private lemma biproduct_finite_closure {ι : Type*} [Finite ι] {P : Rep.{w} k G → Prop}
    (hzero : P (⊥_ (Rep.{w} k G)))
    (hiso : ∀ {A B : Rep.{w} k G}, P A → (A ≅ B) → P B)
    (hbiprod : ∀ {A B : Rep.{w} k G}, P A → P B → P (A ⊞ B))
    (F : ι → Rep.{w} k G) [HasBiproduct F] (hF : ∀ i, P (F i)) : P (⨁ F) := by
  have : HasFiniteBiproducts (Rep.{w} k G) := Abelian.hasFiniteBiproducts
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact hiso (biproduct_fin_induction hzero hiso hbiprod (F ∘ e.symm) fun _ ↦ hF _)
    (biproductReindexIso e.symm F)

/-- Finite biproducts preserve relative `M`-projectivity. -/
theorem IsRelProjectiveTo.biproduct {ι : Type*} [Finite ι] {M : Rep.{w} k G}
    {P : ι → Rep.{w} k G} [HasBiproduct P] (hP : ∀ i, IsRelProjectiveTo M (P i)) :
    IsRelProjectiveTo M (⨁ P) :=
  biproduct_finite_closure (P := IsRelProjectiveTo M) (isRelProjectiveTo_zero M)
    (fun h e ↦ h.of_iso e) (fun h₁ h₂ ↦ h₁.biprod h₂) P hP

/-- A finite biproduct is relatively `M`-projective iff every summand is. -/
theorem isRelProjectiveTo_biproduct_iff {ι : Type*} [Finite ι] (M : Rep.{w} k G)
    (P : ι → Rep.{w} k G) [HasBiproduct P] :
    IsRelProjectiveTo M (⨁ P) ↔ ∀ i, IsRelProjectiveTo M (P i) :=
  ⟨fun h i ↦ h.of_retract ⟨biproduct.ι P i, biproduct.π P i, biproduct.ι_π_self P i⟩,
    IsRelProjectiveTo.biproduct⟩

/-- Finite biproducts preserve relative `M`-injectivity. -/
theorem IsRelInjectiveTo.biproduct {ι : Type*} [Finite ι] {M : Rep.{w} k G}
    {P : ι → Rep.{w} k G} [HasBiproduct P] (hP : ∀ i, IsRelInjectiveTo M (P i)) :
    IsRelInjectiveTo M (⨁ P) :=
  biproduct_finite_closure (P := IsRelInjectiveTo M) (isRelInjectiveTo_zero M)
    (fun h e ↦ h.of_iso e) (fun h₁ h₂ ↦ h₁.biprod h₂) P hP

/-- A finite biproduct is relatively `M`-injective iff every summand is. -/
theorem isRelInjectiveTo_biproduct_iff {ι : Type*} [Finite ι] (M : Rep.{w} k G)
    (P : ι → Rep.{w} k G) [HasBiproduct P] :
    IsRelInjectiveTo M (⨁ P) ↔ ∀ i, IsRelInjectiveTo M (P i) :=
  ⟨fun h i ↦ h.of_retract ⟨biproduct.ι P i, biproduct.π P i, biproduct.ι_π_self P i⟩,
    IsRelInjectiveTo.biproduct⟩

/-- Monotonicity of relative projectivity in the test module: if `M₁` is a retract of `M₂`, then
every `M₁`-projective representation is `M₂`-projective. -/
theorem IsRelProjectiveTo.of_retract_left {M₁ M₂ P : Rep.{w} k G}
    (ret : CategoryTheory.Retract M₁ M₂) (hP : IsRelProjectiveTo M₁ P) :
    IsRelProjectiveTo M₂ P := by
  intro X Y f g hf hg hfg ⟨s, hs⟩
  have hs₀ : s ≫ tprodWhiskerLeft M₂ g = 𝟙 (tprodObj M₂ P) := hs
  refine hP f g hf hg hfg ⟨tprodWhiskerRight ret.i P ≫ s ≫ tprodWhiskerRight ret.r Y, ?_⟩
  change (tprodWhiskerRight ret.i P ≫ s ≫ tprodWhiskerRight ret.r Y) ≫
    tprodWhiskerLeft M₁ g = 𝟙 (tprodObj M₁ P)
  rw [Category.assoc, Category.assoc, tprodWhisker_exchange, ← Category.assoc s, hs₀,
    Category.id_comp, ← tprodWhiskerRight_comp, ret.retract, tprodWhiskerRight_id]

/-- Isomorphic test modules determine the same relative projectivity predicate. -/
theorem isRelProjectiveTo_congr_left {M₁ M₂ P : Rep.{w} k G} (e : M₁ ≅ M₂) :
    IsRelProjectiveTo M₁ P ↔ IsRelProjectiveTo M₂ P :=
  ⟨fun h ↦ h.of_retract_left (CategoryTheory.Retract.ofIso e),
    fun h ↦ h.of_retract_left (CategoryTheory.Retract.ofIso e.symm)⟩

/-- Monotonicity of relative injectivity in the test module: if `M₁` is a retract of `M₂`, then
every `M₁`-injective representation is `M₂`-injective. -/
theorem IsRelInjectiveTo.of_retract_left {M₁ M₂ P : Rep.{w} k G}
    (ret : CategoryTheory.Retract M₁ M₂) (hP : IsRelInjectiveTo M₁ P) :
    IsRelInjectiveTo M₂ P := by
  intro Y Z f g hf hg hfg ⟨r, hr⟩
  have hr₀ : tprodWhiskerLeft M₂ f ≫ r = 𝟙 (tprodObj M₂ P) := hr
  refine hP f g hf hg hfg ⟨tprodWhiskerRight ret.i Y ≫ r ≫ tprodWhiskerRight ret.r P, ?_⟩
  change tprodWhiskerLeft M₁ f ≫ (tprodWhiskerRight ret.i Y ≫ r ≫
    tprodWhiskerRight ret.r P) = 𝟙 (tprodObj M₁ P)
  rw [← Category.assoc, ← tprodWhisker_exchange, Category.assoc, ← Category.assoc _ r, hr₀,
    Category.id_comp, ← tprodWhiskerRight_comp, ret.retract, tprodWhiskerRight_id]

/-- Isomorphic test modules determine the same relative injectivity predicate. -/
theorem isRelInjectiveTo_congr_left {M₁ M₂ P : Rep.{w} k G} (e : M₁ ≅ M₂) :
    IsRelInjectiveTo M₁ P ↔ IsRelInjectiveTo M₂ P :=
  ⟨fun h ↦ h.of_retract_left (CategoryTheory.Retract.ofIso e),
    fun h ↦ h.of_retract_left (CategoryTheory.Retract.ofIso e.symm)⟩

/-- A representation projective relative to a subsingleton module is projective relative to every
module `N`. -/
theorem IsRelProjectiveTo.of_subsingleton_left {M P : Rep.{w} k G} [Subsingleton M]
    (hP : IsRelProjectiveTo M P) (N : Rep.{w} k G) :
    IsRelProjectiveTo N P := by
  intro X Y f g hf hg hfg _
  have hSub : Subsingleton (tprodObj M P).V := ⟨fun x y ↦ by
    have h0 : ∀ z : M.V ⊗[k] P.V, z = 0 := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul m p => rw [Subsingleton.elim m 0, TensorProduct.zero_tmul]
      | add z₁ z₂ hz₁ hz₂ => rw [hz₁, hz₂, add_zero]
    rw [h0 x, h0 y]⟩
  exact hP f g hf hg hfg ⟨0, by ext x; exact Subsingleton.elim _ _⟩

end RelProjectiveTo

/-! ### Higman's Lemma -/

section HigmanLemma

variable {k : Type u} {G : Type v} [Field k] [Group G]

private def dualRepSameUniv (V : Rep.{w} k G) [Nontrivial V] [Module.Finite k V] : Rep.{w} k G :=
  have : Small.{w} k := small_of_nontrivial_field (k := k) (V := V.V)
  have : Small.{w} (Module.Dual k V.V) := small_of_finite_of_small (k := k) (V := Module.Dual k V.V)
  Rep.of (conjRep V.ρ.dual (Shrink.linearEquiv (R := k) (α := Module.Dual k V.V)).symm)

private def dualRepSameUnivEquiv (V : Rep.{w} k G) [Nontrivial V] [Module.Finite k V] :
    V.ρ.dual.Equiv (dualRepSameUniv V).ρ :=
  have : Small.{w} k := small_of_nontrivial_field (k := k) (V := V.V)
  have : Small.{w} (Module.Dual k V.V) := small_of_finite_of_small (k := k) (V := Module.Dual k V.V)
  conjRepEquiv V.ρ.dual (Shrink.linearEquiv (R := k) (α := Module.Dual k V.V)).symm

private lemma casimir_invariant (V : Rep.{w} k G) [Nontrivial V] [Module.Finite k V] (g : G) :
    ((dualRepSameUniv V).ρ.tprod V.ρ) g
      (∑ i, dualRepSameUnivEquiv V ((Module.finBasis k V.V).coord i) ⊗ₜ[k]
        Module.finBasis k V.V i) =
      ∑ i, dualRepSameUnivEquiv V ((Module.finBasis k V.V).coord i) ⊗ₜ[k]
        Module.finBasis k V.V i := by
  let eD := dualRepSameUnivEquiv V; let b := Module.finBasis k V.V
  simp only [map_sum, Representation.tprod_apply, TensorProduct.map_tmul]
  have h1 : ∀ i, (dualRepSameUniv V).ρ g (eD (b.coord i)) = eD (V.ρ.dual g (b.coord i)) :=
    fun i ↦ (LinearMap.congr_fun (eD.isIntertwining' g) (b.coord i)).symm
  have hterm : ∀ i, (dualRepSameUniv V).ρ g (eD (b.coord i)) ⊗ₜ[k] V.ρ g (b i) =
      ∑ j, (b.coord j (V.ρ g (b i)) • eD (V.ρ.dual g (b.coord i))) ⊗ₜ[k] b j := fun i ↦ by
    rw [h1 i]
    conv_lhs => rw [← b.sum_repr (V.ρ g (b i))]
    rw [TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← b.coord_apply]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← TensorProduct.sum_tmul]; congr 1
  have hlin : ∀ i, b.coord j (V.ρ g (b i)) • eD (V.ρ.dual g (b.coord i)) =
      eD ((V.ρ.dual g⁻¹ (b.coord j)) (b i) • V.ρ.dual g (b.coord i)) := fun i ↦ by
    rw [← map_smul]; congr 2
    rw [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply, inv_inv]
  rw [Finset.sum_congr rfl fun i _ ↦ hlin i, ← map_sum]; congr 1
  have happ := congrArg (V.ρ.dual g) (b.sum_dual_apply_smul_coord (V.ρ.dual g⁻¹ (b.coord j)))
  rw [map_sum] at happ; refine happ.trans ?_
  change (V.ρ.dual g * V.ρ.dual g⁻¹) (b.coord j) = b.coord j
  rw [← map_mul, mul_inv_cancel, map_one]; exact one_apply_eq_self (b.coord j)

private def evDual (M : Rep.{w} k G) [Nontrivial M] [Module.Finite k M] :
    (dualRepSameUniv M).V ⊗[k] M.V →ₗ[k] k :=
  TensorProduct.lift (LinearMap.mk₂ k (fun φ m ↦ ((dualRepSameUnivEquiv M).symm φ) m)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))

private def evalLeft (M W : Rep.{w} k G) [Nontrivial M] [Module.Finite k M] :
    tprodObj (dualRepSameUniv M) (tprodObj M W) ⟶ W :=
  Rep.ofHom
    { toLinearMap := (TensorProduct.lid k W.V).toLinearMap.comp
        ((TensorProduct.map (evDual M) LinearMap.id).comp
          (TensorProduct.assoc k (dualRepSameUniv M).V M.V W.V).symm.toLinearMap)
      isIntertwining' := fun h ↦ TensorProduct.ext' fun φ x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul m w =>
          change ((dualRepSameUnivEquiv M).symm ((dualRepSameUniv M).ρ h φ) (M.ρ h m)) •
              (W.ρ h w) = W.ρ h (((dualRepSameUnivEquiv M).symm φ m) • w)
          have hint : (dualRepSameUnivEquiv M).symm ((dualRepSameUniv M).ρ h φ) =
              M.ρ.dual h ((dualRepSameUnivEquiv M).symm φ) :=
            LinearMap.congr_fun ((dualRepSameUnivEquiv M).symm.isIntertwining' h) φ
          rw [hint, Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
            show M.ρ h⁻¹ (M.ρ h m) = m by simp, map_smul]
        | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢; rw [h₁, h₂] }

private lemma evalLeft_tmul (M W : Rep.{w} k G) [Nontrivial M] [Module.Finite k M]
    (φ : (dualRepSameUniv M).V) (m : M.V) (w : W.V) :
    (evalLeft M W).hom (φ ⊗ₜ[k] (m ⊗ₜ[k] w)) = ((dualRepSameUnivEquiv M).symm φ m) • w := rfl

private lemma evalLeft_naturality (M : Rep.{w} k G) [Nontrivial M] [Module.Finite k M]
    {W₁ W₂ : Rep.{w} k G} (f : W₁ ⟶ W₂) :
    tprodWhiskerLeft (dualRepSameUniv M) (tprodWhiskerLeft M f) ≫ evalLeft M W₂ =
      evalLeft M W₁ ≫ f := by
  ext1; refine Representation.IntertwiningMap.ext (TensorProduct.ext' fun φ x ↦ ?_)
  induction x using TensorProduct.inductionOn with
  | tmul m w =>
    change (evalLeft M W₂).hom (φ ⊗ₜ[k] (m ⊗ₜ[k] f.hom w)) =
      f.hom ((evalLeft M W₁).hom (φ ⊗ₜ[k] (m ⊗ₜ[k] w)))
    rw [evalLeft_tmul, evalLeft_tmul, map_smul]
  | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]

private def coevalLeft (M W : Rep.{w} k G) [Nontrivial M] [Module.Finite k M] :
    W ⟶ tprodObj (dualRepSameUniv M) (tprodObj M W) :=
  let eD := dualRepSameUnivEquiv M
  let b := Module.finBasis k M.V
  let coev : k →ₗ[k] (dualRepSameUniv M).V ⊗[k] M.V :=
    LinearMap.toSpanSingleton k _ (∑ i, eD (b.coord i) ⊗ₜ[k] b i)
  Rep.ofHom
    { toLinearMap := (TensorProduct.assoc k (dualRepSameUniv M).V M.V W.V).toLinearMap.comp
        ((TensorProduct.map coev LinearMap.id).comp (TensorProduct.lid k W.V).symm.toLinearMap)
      isIntertwining' := fun h ↦ LinearMap.ext fun w ↦ by
        let liftF : ((dualRepSameUniv M).V ⊗[k] M.V) →ₗ[k]
            (tprodObj (dualRepSameUniv M) (tprodObj M W)).V :=
          (TensorProduct.assoc k (dualRepSameUniv M).V M.V W.V).toLinearMap.comp
            ((TensorProduct.mk k ((dualRepSameUniv M).V ⊗[k] M.V) W.V).flip (W.ρ h w))
        have h1 : (TensorProduct.assoc k (dualRepSameUniv M).V M.V W.V)
            ((TensorProduct.map coev LinearMap.id) ((TensorProduct.lid k W.V).symm (W.ρ h w))) =
            liftF (∑ i, eD (b.coord i) ⊗ₜ[k] b i) := by
          simp [coev, liftF, TensorProduct.sum_tmul, map_sum]
        have h2 : ((tprodObj (dualRepSameUniv M) (tprodObj M W)).ρ h)
            ((TensorProduct.assoc k (dualRepSameUniv M).V M.V W.V)
              ((TensorProduct.map coev LinearMap.id) ((TensorProduct.lid k W.V).symm w))) =
            liftF (∑ i, (dualRepSameUniv M).ρ h (eD (b.coord i)) ⊗ₜ[k] M.ρ h (b i)) := by
          simp [coev, liftF, TensorProduct.sum_tmul, map_sum]
        have hcas : (∑ i, eD (b.coord i) ⊗ₜ[k] b i) =
            ∑ i, (dualRepSameUniv M).ρ h (eD (b.coord i)) ⊗ₜ[k] M.ρ h (b i) := by
          simpa [map_sum] using (casimir_invariant M h).symm
        simpa [LinearMap.comp_apply] using h1.trans ((congrArg liftF hcas).trans h2.symm) }

private lemma coevalLeft_apply (M W : Rep.{w} k G) [Nontrivial M] [Module.Finite k M] (w : W.V) :
    (coevalLeft M W).hom w =
      ∑ i, dualRepSameUnivEquiv M ((Module.finBasis k M.V).coord i) ⊗ₜ[k]
        (Module.finBasis k M.V i ⊗ₜ[k] w) := by
  simp [coevalLeft, TensorProduct.sum_tmul, map_sum]

private lemma coevalLeft_naturality (M : Rep.{w} k G) [Nontrivial M] [Module.Finite k M]
    {W₁ W₂ : Rep.{w} k G} (f : W₁ ⟶ W₂) :
    f ≫ coevalLeft M W₂ =
      coevalLeft M W₁ ≫ tprodWhiskerLeft (dualRepSameUniv M) (tprodWhiskerLeft M f) := by
  ext1; refine Representation.IntertwiningMap.ext (LinearMap.ext fun w ↦ ?_)
  change (coevalLeft M W₂).hom (f.hom w) =
    (tprodWhiskerLeft (dualRepSameUniv M) (tprodWhiskerLeft M f)).hom ((coevalLeft M W₁).hom w)
  rw [coevalLeft_apply, coevalLeft_apply, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

private def evalLeftSwap (M W : Rep.{w} k G) [Nontrivial M] [Module.Finite k M] :
    tprodObj M (tprodObj (dualRepSameUniv M) W) ⟶ W :=
  (tprodSwap12 M (dualRepSameUniv M) W).hom ≫ evalLeft M W

private def coevalLeftSwap (M W : Rep.{w} k G) [Nontrivial M] [Module.Finite k M] :
    W ⟶ tprodObj M (tprodObj (dualRepSameUniv M) W) :=
  coevalLeft M W ≫ (tprodSwap12 (dualRepSameUniv M) M W).hom

private lemma triangle_eval (M W : Rep.{w} k G) [Nontrivial M] [Module.Finite k M] :
    coevalLeftSwap M (tprodObj M W) ≫ tprodWhiskerLeft M (evalLeft M W) = 𝟙 (tprodObj M W) := by
  let b := Module.finBasis k M.V; let eD := dualRepSameUnivEquiv M
  ext1; refine Representation.IntertwiningMap.ext (TensorProduct.ext' fun m w ↦ ?_)
  change (tprodWhiskerLeft M (evalLeft M W)).hom
    ((tprodSwap12 (dualRepSameUniv M) M (tprodObj M W)).hom.hom
      ((coevalLeft M (tprodObj M W)).hom (m ⊗ₜ[k] w))) = m ⊗ₜ[k] w
  rw [coevalLeft_apply, map_sum, map_sum]
  have hterm : ∀ i, (tprodWhiskerLeft M (evalLeft M W)).hom
      ((tprodSwap12 (dualRepSameUniv M) M (tprodObj M W)).hom.hom
        (eD (b.coord i) ⊗ₜ[k] (b i ⊗ₜ[k] (m ⊗ₜ[k] w)))) = (b.coord i m • b i) ⊗ₜ[k] w := fun i ↦ by
    rw [tprodSwap12_hom_tmul]
    change b i ⊗ₜ[k] (evalLeft M W).hom (eD (b.coord i) ⊗ₜ[k] (m ⊗ₜ[k] w)) = _
    rw [evalLeft_tmul, eD.symm_apply_apply, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  have hm : (∑ a, b.coord a m • b a) = m := b.sum_repr m
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← TensorProduct.sum_tmul, hm]

private lemma triangle_coeval (M W : Rep.{w} k G) [Nontrivial M] [Module.Finite k M] :
    tprodWhiskerLeft M (coevalLeft M W) ≫ evalLeftSwap M (tprodObj M W) = 𝟙 (tprodObj M W) := by
  let b := Module.finBasis k M.V; let eD := dualRepSameUnivEquiv M
  ext1; refine Representation.IntertwiningMap.ext (TensorProduct.ext' fun m w ↦ ?_)
  change (evalLeft M (tprodObj M W)).hom
    ((tprodSwap12 M (dualRepSameUniv M) (tprodObj M W)).hom.hom
      (m ⊗ₜ[k] (coevalLeft M W).hom w)) = m ⊗ₜ[k] w
  rw [coevalLeft_apply, TensorProduct.tmul_sum, map_sum, map_sum]
  have hterm : ∀ i, (evalLeft M (tprodObj M W)).hom
      ((tprodSwap12 M (dualRepSameUniv M) (tprodObj M W)).hom.hom
        (m ⊗ₜ[k] (eD (b.coord i) ⊗ₜ[k] (b i ⊗ₜ[k] w)))) = (b.coord i m • b i) ⊗ₜ[k] w := fun i ↦ by
    rw [tprodSwap12_hom_tmul, evalLeft_tmul, eD.symm_apply_apply, TensorProduct.smul_tmul']
  have hm : (∑ a, b.coord a m • b a) = m := b.sum_repr m
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← TensorProduct.sum_tmul, hm]

private lemma isRelProjectiveTo_tprod_left (M Z : Rep.{w} k G) [Nontrivial M] [Module.Finite k M] :
    IsRelProjectiveTo M (tprodObj M Z) := by
  intro X Y f g hf hg hfg ⟨s, hs⟩
  have hs₀ : s ≫ tprodWhiskerLeft M g = 𝟙 (tprodObj M (tprodObj M Z)) := hs
  let α : tprodObj M Z ⟶ tprodObj (dualRepSameUniv M) (tprodObj M (tprodObj M Z)) :=
    tprodWhiskerLeft M (coevalLeft M Z) ≫ (tprodSwap12 M (dualRepSameUniv M) (tprodObj M Z)).hom
  refine ⟨α ≫ tprodWhiskerLeft (dualRepSameUniv M) s ≫ evalLeft M Y, ?_⟩
  rw [Category.assoc, Category.assoc, Category.assoc, ← evalLeft_naturality,
    ← Category.assoc (tprodWhiskerLeft _ s), ← tprodWhiskerLeft_comp, hs₀, tprodWhiskerLeft_id,
    Category.id_comp]
  exact triangle_coeval M Z

/-- Every tensor product `Z ⊗ M` with a nontrivial finite-dimensional `M` is relatively
`M`-projective (with no finiteness hypothesis on `Z` or `G`). -/
theorem isRelProjectiveTo_tprod_right (M Z : Rep.{w} k G) [Nontrivial M] [Module.Finite k M] :
    IsRelProjectiveTo M (Rep.of (Z.ρ.tprod M.ρ)) :=
  (isRelProjectiveTo_tprod_left M Z).of_iso (tprodComm M Z)

private lemma isRelInjectiveTo_tprod_left (M Z : Rep.{w} k G) [Nontrivial M] [Module.Finite k M] :
    IsRelInjectiveTo M (tprodObj M Z) := by
  intro Y C f g hf hg hfg ⟨r, hr⟩
  have hr₀ : tprodWhiskerLeft M f ≫ r = 𝟙 (tprodObj M (tprodObj M Z)) := hr
  let β : tprodObj (dualRepSameUniv M) (tprodObj M (tprodObj M Z)) ⟶ tprodObj M Z :=
    (tprodSwap12 (dualRepSameUniv M) M (tprodObj M Z)).hom ≫ tprodWhiskerLeft M (evalLeft M Z)
  refine ⟨coevalLeft M Y ≫ tprodWhiskerLeft (dualRepSameUniv M) r ≫ β, ?_⟩
  rw [← Category.assoc f, coevalLeft_naturality, Category.assoc,
    ← Category.assoc (tprodWhiskerLeft _ _), ← tprodWhiskerLeft_comp, hr₀, tprodWhiskerLeft_id,
    Category.id_comp]
  exact triangle_eval M Z

private lemma isRelInjectiveTo_tprod_right (M Z : Rep.{w} k G) [Nontrivial M] [Module.Finite k M] :
    IsRelInjectiveTo M (tprodObj Z M) :=
  (isRelInjectiveTo_tprod_left M Z).of_iso (tprodComm M Z)

/-- Any representation `P` (not necessarily finite-dimensional) that is projective relative to a
nontrivial finite-dimensional `M` is a retract of `(M* ⊗ P) ⊗ M`. -/
theorem IsRelProjectiveTo.exists_retract_tprod {M P : Rep.{w} k G}
    [Nontrivial M] [Module.Finite k M] (hMP : IsRelProjectiveTo M P) :
    ∃ X : Rep.{w} k G, (Module.Finite k P → Module.Finite k X) ∧
      Nonempty (CategoryTheory.Retract P (Rep.of (X.ρ.tprod M.ρ))) := by
  let eD := dualRepSameUnivEquiv M; let b := Module.finBasis k M.V
  have : Module.Finite k (dualRepSameUniv M) := Module.Finite.equiv eD.toLinearEquiv
  let X : Rep.{w} k G := tprodObj (dualRepSameUniv M) P
  let g : tprodObj M X ⟶ P := evalLeftSwap M P
  have hgEpi : Epi g := by
    rw [Rep.epi_iff_surjective]
    let i₀ : Fin (Module.finrank k M.V) := ⟨0, Module.finrank_pos⟩
    intro p; refine ⟨b i₀ ⊗ₜ[k] (eD (b.coord i₀) ⊗ₜ[k] p), ?_⟩
    change (evalLeft M P).hom (eD (b.coord i₀) ⊗ₜ[k] (b i₀ ⊗ₜ[k] p)) = p
    rw [evalLeft_tmul, eD.symm_apply_apply, b.coord_apply, b.repr_self, Finsupp.single_eq_same,
      one_smul]
  let s : tprodObj M P ⟶ tprodObj M (tprodObj M X) :=
    coevalLeftSwap M (tprodObj M P) ≫ tprodWhiskerLeft M (tprodSwap12 M (dualRepSameUniv M) P).inv
  have hs : s ≫ tprodWhiskerLeft M g = 𝟙 (tprodObj M P) := by
    rw [Category.assoc, ← tprodWhiskerLeft_comp]
    have hcomp : (tprodSwap12 M (dualRepSameUniv M) P).inv ≫ g = evalLeft M P := by
      simp [g, evalLeftSwap]
    rw [hcomp]; exact triangle_eval M P
  obtain ⟨t, ht⟩ := hMP (kernel.ι g) g inferInstance hgEpi (exact_pair_of_epi g hgEpi) ⟨s, hs⟩
  exact ⟨X, fun _ ↦ Module.Finite.tensorProduct k (dualRepSameUniv M).V P.V,
    ⟨(⟨t, g, ht⟩ : CategoryTheory.Retract P (tprodObj M X)).trans
      (CategoryTheory.Retract.ofIso (tprodComm M X))⟩⟩

private lemma higman_backward_retract (M P : Rep.{w} k G) [Nontrivial M] [Module.Finite k M]
    [Module.Finite k P] (hMP : IsRelInjectiveTo M P) :
    ∃ X : Rep.{w} k G, Module.Finite k X ∧ Nonempty (CategoryTheory.Retract P (tprodObj X M)) := by
  let eD := dualRepSameUnivEquiv M; let b := Module.finBasis k M.V
  have : Module.Finite k (dualRepSameUniv M) := Module.Finite.equiv eD.toLinearEquiv
  let X : Rep.{w} k G := tprodObj (dualRepSameUniv M) P
  let f : P ⟶ tprodObj M X := coevalLeftSwap M P
  have hfMono : Mono f := by
    rw [Rep.mono_iff_injective]
    let i₀ : Fin (Module.finrank k M.V) := ⟨0, Module.finrank_pos⟩
    let ev₀ : (dualRepSameUniv M).V →ₗ[k] k :=
      { toFun := fun φ ↦ (eD.symm φ) (b i₀), map_add' := fun _ _ ↦ by simp,
        map_smul' := fun _ _ ↦ by simp }
    let retLin : (tprodObj M X).V →ₗ[k] P.V :=
      (TensorProduct.lid k P.V).toLinearMap.comp
        ((TensorProduct.map (b.coord i₀)
          ((TensorProduct.lid k P.V).toLinearMap.comp (TensorProduct.map ev₀ LinearMap.id))))
    refine Function.LeftInverse.injective (g := retLin) fun p ↦ ?_
    change retLin ((tprodSwap12 (dualRepSameUniv M) M P).hom.hom ((coevalLeft M P).hom p)) = p
    rw [coevalLeft_apply, map_sum, map_sum]
    have hterm : ∀ i : Fin (Module.finrank k M.V),
        retLin ((tprodSwap12 (dualRepSameUniv M) M P).hom.hom
          (eD (b.coord i) ⊗ₜ[k] (b i ⊗ₜ[k] p))) = if i = i₀ then p else 0 := fun i ↦ by
      rw [tprodSwap12_hom_tmul]
      change b.coord i₀ (b i) • (eD.symm (eD (b.coord i)) (b i₀) • p) = _
      rw [eD.symm_apply_apply, b.coord_apply, b.coord_apply, b.repr_self, b.repr_self,
        Finsupp.single_apply, Finsupp.single_apply]
      by_cases hi : i = i₀
      · subst hi; simp
      · simp [hi, Ne.symm hi]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]; simp
  let r : tprodObj M (tprodObj M X) ⟶ tprodObj M P :=
    tprodWhiskerLeft M (tprodSwap12 (dualRepSameUniv M) M P).inv ≫ evalLeftSwap M (tprodObj M P)
  have hr : tprodWhiskerLeft M f ≫ r = 𝟙 (tprodObj M P) := by
    rw [← Category.assoc, ← tprodWhiskerLeft_comp]
    have hcomp : f ≫ (tprodSwap12 (dualRepSameUniv M) M P).inv = coevalLeft M P := by
      simp [f, coevalLeftSwap]
    rw [hcomp]; exact triangle_coeval M P
  obtain ⟨t, ht⟩ := hMP f (cokernel.π f) hfMono inferInstance (exact_pair_of_mono f hfMono) ⟨r, hr⟩
  exact ⟨X, Module.Finite.tensorProduct k (dualRepSameUniv M).V P.V,
    ⟨(⟨f, t, ht⟩ : CategoryTheory.Retract P (tprodObj M X)).trans
      (CategoryTheory.Retract.ofIso (tprodComm M X))⟩⟩

/-- **Higman's Lemma**: for finite-dimensional representations `M` and `P` over a field `k` with
`M` nontrivial, relative `M`-projectivity, relative `M`-injectivity, and being a retract of
`X ⊗ M` for some finite-dimensional `X` are equivalent. -/
theorem isRelProjectiveTo_tfae (M P : Rep.{w} k G) [Nontrivial M] [Module.Finite k M]
    [Module.Finite k P] :
    List.TFAE
      [IsRelProjectiveTo M P,
       IsRelInjectiveTo M P,
       ∃ X : Rep.{w} k G, Module.Finite k X ∧
         Nonempty (CategoryTheory.Retract P (Rep.of (X.ρ.tprod M.ρ)))] := by
  tfae_have 1 → 3 := fun h ↦ by
    obtain ⟨X, hX, hret⟩ := h.exists_retract_tprod
    exact ⟨X, hX inferInstance, hret⟩
  tfae_have 2 → 3 := higman_backward_retract M P
  tfae_have 3 → 1 := fun ⟨X, _, ⟨ret⟩⟩ ↦
    IsRelProjectiveTo.of_retract ret (isRelProjectiveTo_tprod_right M X)
  tfae_have 3 → 2 := fun ⟨X, _, ⟨ret⟩⟩ ↦
    IsRelInjectiveTo.of_retract ret (isRelInjectiveTo_tprod_right M X)
  tfae_finish

/-- Monoidal version of Higman's Lemma over `Rep.{u} k G`. -/
theorem isRelProjectiveTo_tfae_monoidal (M P : Rep.{u} k G) [Nontrivial M] [Module.Finite k M]
    [Module.Finite k P] :
    List.TFAE
      [IsRelProjectiveTo M P,
       IsRelInjectiveTo M P,
       ∃ X : Rep.{u} k G, Module.Finite k X ∧
         Nonempty (CategoryTheory.Retract P (X ⊗ M : Rep.{u} k G))] :=
  isRelProjectiveTo_tfae M P

/-- Equivalence of relative `M`-projectivity and relative `M`-injectivity for finite-dimensional
representations over a field with `M` nontrivial. -/
theorem isRelProjectiveTo_iff_isRelInjectiveTo (M P : Rep.{w} k G) [Nontrivial M]
    [Module.Finite k M] [Module.Finite k P] :
    IsRelProjectiveTo M P ↔ IsRelInjectiveTo M P :=
  (isRelProjectiveTo_tfae M P).out 1 2

/-- Retract characterization of relative `M`-projectivity in monoidal form over `Rep.{u} k G`. -/
theorem isRelProjectiveTo_iff_exists_retract_tensor (M P : Rep.{u} k G) [Nontrivial M]
    [Module.Finite k M] [Module.Finite k P] :
    IsRelProjectiveTo M P ↔
      ∃ X : Rep.{u} k G, Module.Finite k X ∧
        Nonempty (CategoryTheory.Retract P (X ⊗ M : Rep.{u} k G)) :=
  (isRelProjectiveTo_tfae M P).out 1 3

/-- Retract characterization of relative `M`-projectivity in `tprod` form over `Rep.{w} k G`. -/
theorem isRelProjectiveTo_iff_exists_retract_tprod (M P : Rep.{w} k G) [Nontrivial M]
    [Module.Finite k M] [Module.Finite k P] :
    IsRelProjectiveTo M P ↔
      ∃ X : Rep.{w} k G, Module.Finite k X ∧
        Nonempty (CategoryTheory.Retract P (Rep.of (X.ρ.tprod M.ρ))) :=
  (isRelProjectiveTo_tfae M P).out 1 3

private lemma projective_iff_module_projective [Finite G] (P : Rep.{w} k G) :
    Projective P ↔ Module.Projective k[G] P.ρ.asModule := by
  by_cases hP : Nontrivial P.V
  · have : Small.{w} k := small_of_nontrivial_field (k := k) (V := P.V)
    have : Small.{w} k[G] := small_of_finite_of_small (k := k) (V := k[G])
    refine ⟨fun h ↦ (IsProjective.iff_projective P.ρ.asModule).mpr
      (Functor.PreservesProjectiveObjects.projective_obj
        (F := Rep.toModuleMonoidAlgebra.{w} (k := k) (G := G)) h),
      fun h ↦ Rep.equivalenceModuleMonoidAlgebra.toAdjunction.projective_of_map_projective P
        ((IsProjective.iff_projective P.ρ.asModule).mp h)⟩
  · have hPsub : Subsingleton P.V := not_nontrivial_iff_subsingleton.mp hP
    have : Subsingleton P.ρ.asModule := P.ρ.asModuleEquiv.toEquiv.subsingleton
    have : Module.Free k[G] P.ρ.asModule :=
      Module.Free.of_equiv (LinearEquiv.ofSubsingleton (Fin 0 → k[G]) P.ρ.asModule)
    exact iff_of_true ((Rep.isZero_iff P).mpr hPsub).projective Module.Projective.of_free

private lemma isRelProjectiveTo_of_subsingleton [Finite G] (M P : Rep.{w} k G)
    [Subsingleton M] (hMP : IsRelProjectiveTo M P) : Projective P := by
  by_cases hP : Nontrivial P.V
  · have : Small.{w} k := small_of_nontrivial_field (k := k) (V := P.V)
    have : Small.{w} k[G] := small_of_finite_of_small (k := k) (V := k[G])
    let Q₀ : Rep.{max u v w} k G := Rep.of (Representation.free k G P.V)
    have : Small.{w} Q₀.V := small_of_injective
      (Finsupp.mapRange.equiv (Shrink.linearEquiv (R := k) (α := k[G])).symm.toEquiv
        (map_zero (Shrink.linearEquiv (R := k) (α := k[G])).symm)).injective
    let eSh := (Shrink.linearEquiv (R := k) (α := Q₀.V)).symm
    let Q : Rep.{w} k G := Rep.of (conjRep Q₀.ρ eSh)
    let eQ : Q₀.ρ.Equiv Q.ρ := conjRepEquiv Q₀.ρ eSh
    have : Module.Free k[G] Q.ρ.asModule := Module.Free.of_basis
      ((Representation.freeAsModuleBasis k G P.V).map
        (TauCeti.Representation.asModuleLinearEquivOfEquiv eQ))
    have : Projective Q := (projective_iff_module_projective Q).mpr Module.Projective.of_free
    let g : Q ⟶ P := Rep.ofHom ((Representation.freeLift P.ρ id).comp eQ.symm.toIntertwiningMap)
    have hg : Epi g := (Rep.epi_iff_surjective g).mpr fun p ↦
      ⟨eQ (Finsupp.single p (MonoidAlgebra.single 1 1)), by
        change (Representation.freeLift P.ρ id)
          (eQ.symm (eQ (Finsupp.single p (MonoidAlgebra.single 1 1)))) = p
        rw [eQ.symm_apply_apply]; simp⟩
    have hSubP : Subsingleton (tprodObj M P).V := ⟨fun x y ↦ by
      have h0 : ∀ z : M.V ⊗[k] P.V, z = 0 := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul m p => rw [Subsingleton.elim m 0, TensorProduct.zero_tmul]
        | add z₁ z₂ hz₁ hz₂ => rw [hz₁, hz₂, add_zero]
      rw [h0 x, h0 y]⟩
    obtain ⟨t, ht⟩ := hMP (kernel.ι g) g inferInstance hg (exact_pair_of_epi g hg)
      ⟨0, by ext x; exact Subsingleton.elim _ _⟩
    exact ⟨fun {Y Z} f e he ↦ ⟨t ≫ Projective.factorThru (g ≫ f) e, by
      rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc, ht, Category.id_comp]⟩⟩
  · exact ((Rep.isZero_iff P).mpr (not_nontrivial_iff_subsingleton.mp hP)).projective

/-- Over a field for a finite group, projectivity relative to a zero representation coincides with
categorical projectivity. -/
theorem isRelProjectiveTo_iff_projective_of_subsingleton [Finite G] (M P : Rep.{w} k G)
    [Subsingleton M] : IsRelProjectiveTo M P ↔ Projective P :=
  ⟨isRelProjectiveTo_of_subsingleton M P, fun _ ↦ isRelProjectiveTo_of_projective M P⟩

/-- Every finite-dimensional representation `M` over a field is projective relative to itself. -/
theorem isRelProjectiveTo_self (M : Rep.{w} k G) [Module.Finite k M] :
    IsRelProjectiveTo M M := by
  by_cases hM : Nontrivial M.V
  · have : Small.{w} k := small_of_nontrivial_field (k := k) (V := M.V)
    exact IsRelProjectiveTo.of_iso
      (isRelProjectiveTo_tprod_right M (Rep.trivial k G (Shrink.{w} k))) (tprodLeftUnitor M)
  · have : Projective M :=
      ((Rep.isZero_iff M).mpr (not_nontrivial_iff_subsingleton.mp hM)).projective
    exact isRelProjectiveTo_of_projective M M

/-- Every finite-dimensional representation `M` over a field is injective relative to itself. -/
theorem isRelInjectiveTo_self (M : Rep.{w} k G) [Module.Finite k M] :
    IsRelInjectiveTo M M := by
  by_cases hM : Nontrivial M.V
  · have : Small.{w} k := small_of_nontrivial_field (k := k) (V := M.V)
    exact IsRelInjectiveTo.of_iso
      (isRelInjectiveTo_tprod_right M (Rep.trivial k G (Shrink.{w} k))) (tprodLeftUnitor M)
  · have : Injective M :=
      ((Rep.isZero_iff M).mpr (not_nontrivial_iff_subsingleton.mp hM)).injective
    exact isRelInjectiveTo_of_injective M M

private lemma projective_tprod_of_projective_left [Finite G] (N P : Rep.{w} k G) [Projective P] :
    Projective (tprodObj N P) := by
  have : Module.Projective k[G] P.ρ.asModule :=
    (projective_iff_module_projective P).mp inferInstance
  exact (projective_iff_module_projective (tprodObj N P)).mpr
    (Representation.instProjectiveAsModuleTprodRight P.ρ N.ρ)

private lemma projective_tprod_of_projective_right [Finite G] (P N : Rep.{w} k G) [Projective P] :
    Projective (tprodObj P N) :=
  Projective.of_iso (tprodComm N P) (projective_tprod_of_projective_left N P)

/-- Tensoring on the left preserves relative `M`-projectivity (with no finiteness hypothesis on
`P` or `N`). -/
theorem IsRelProjectiveTo.tprodLeft [Finite G] {M P : Rep.{w} k G} (N : Rep.{w} k G)
    [Module.Finite k M] (hP : IsRelProjectiveTo M P) :
    IsRelProjectiveTo M (Rep.of (N.ρ.tprod P.ρ)) := by
  by_cases hM : Nontrivial M.V
  · obtain ⟨X, _, ⟨ret⟩⟩ := hP.exists_retract_tprod
    have ret' : CategoryTheory.Retract (tprodObj N P) (tprodObj (tprodObj N X) M) :=
      { i := tprodWhiskerLeft N ret.i ≫ (tprodAssoc N X M).inv
        r := (tprodAssoc N X M).hom ≫ tprodWhiskerLeft N ret.r
        retract := by
          rw [Category.assoc, ← Category.assoc (tprodAssoc N X M).inv, Iso.inv_hom_id,
            Category.id_comp, ← tprodWhiskerLeft_comp, ret.retract, tprodWhiskerLeft_id] }
    exact IsRelProjectiveTo.of_retract ret' (isRelProjectiveTo_tprod_right M (tprodObj N X))
  · have : Subsingleton M.V := not_nontrivial_iff_subsingleton.mp hM
    have : Projective P := isRelProjectiveTo_of_subsingleton M P hP
    have : Projective (tprodObj N P) := projective_tprod_of_projective_left N P
    exact isRelProjectiveTo_of_projective M (tprodObj N P)

/-- Tensoring on the right preserves relative `M`-projectivity (with no finiteness hypothesis on
`P` or `N`). -/
theorem IsRelProjectiveTo.tprodRight [Finite G] {M P : Rep.{w} k G} (N : Rep.{w} k G)
    [Module.Finite k M] (hP : IsRelProjectiveTo M P) :
    IsRelProjectiveTo M (Rep.of (P.ρ.tprod N.ρ)) :=
  IsRelProjectiveTo.of_iso (hP.tprodLeft N) (tprodComm N P)

/-- Monoidal left tensor preserves relative `M`-projectivity over `Rep.{u} k G`. -/
theorem IsRelProjectiveTo.tensorLeft [Finite G] {M P : Rep.{u} k G} (N : Rep.{u} k G)
    [Module.Finite k M] (hP : IsRelProjectiveTo M P) :
    IsRelProjectiveTo M (N ⊗ P : Rep.{u} k G) := hP.tprodLeft N

/-- Monoidal right tensor preserves relative `M`-projectivity over `Rep.{u} k G`. -/
theorem IsRelProjectiveTo.tensorRight [Finite G] {M P : Rep.{u} k G} (N : Rep.{u} k G)
    [Module.Finite k M] (hP : IsRelProjectiveTo M P) :
    IsRelProjectiveTo M (P ⊗ N : Rep.{u} k G) := hP.tprodRight N

private lemma projective_leftRegular_any_univ [Finite G] :
    Projective (Rep.leftRegular k G : Rep.{max u v} k G) := by
  have : Module.Free k[G] (Representation.ofMulAction k G G).asModule :=
    Module.Free.of_equiv Representation.ofMulActionSelfAsModuleEquiv.symm
  exact (projective_iff_module_projective (Rep.leftRegular k G)).mpr Module.Projective.of_free

/-- Over `Rep.{max u v} k G` for a finite group `G`, projectivity relative to `Rep.leftRegular k G`
is equivalent to categorical projectivity. -/
theorem isRelProjectiveTo_leftRegular_iff_projective [Finite G] (P : Rep.{max u v} k G) :
    IsRelProjectiveTo (Rep.leftRegular k G) P ↔ Projective P := by
  refine ⟨fun hP ↦ ?_, fun _ ↦ isRelProjectiveTo_of_projective (Rep.leftRegular k G) P⟩
  let F : Rep.{max u v} k G := Rep.of (Representation.free k G P.V)
  have : Module.Free k[G] F.ρ.asModule := Representation.free_asModule_free k G P.V
  have : Projective F := (projective_iff_module_projective F).mpr Module.Projective.of_free
  let g : F ⟶ P := Rep.ofHom (Representation.freeLift P.ρ id)
  have hg : Epi g := by
    rw [Rep.epi_iff_surjective]; intro p
    refine ⟨Finsupp.single p (MonoidAlgebra.single 1 1), ?_⟩
    change (Representation.freeLift P.ρ id).toLinearMap
      (Finsupp.single p (MonoidAlgebra.single 1 1)) = p
    simp
  have : Projective (Rep.leftRegular k G : Rep.{max u v} k G) := projective_leftRegular_any_univ
  have : Projective (tprodObj (Rep.leftRegular k G) P) :=
    projective_tprod_of_projective_right (Rep.leftRegular k G) P
  have : Epi (tprodWhiskerLeft (Rep.leftRegular k G) g) := by
    rw [Rep.epi_iff_surjective]
    exact LinearMap.lTensor_surjective (Rep.leftRegular k G).V ((Rep.epi_iff_surjective g).mp hg)
  have hfac := Projective.factorThru_comp
    (𝟙 (tprodObj (Rep.leftRegular k G) P)) (tprodWhiskerLeft (Rep.leftRegular k G) g)
  obtain ⟨t, ht⟩ := hP (kernel.ι g) g inferInstance hg (exact_pair_of_epi g hg)
    ⟨Projective.factorThru (𝟙 (tprodObj (Rep.leftRegular k G) P))
      (tprodWhiskerLeft (Rep.leftRegular k G) g), hfac⟩
  exact ⟨fun {Y Z} f e he ↦ ⟨t ≫ Projective.factorThru (g ≫ f) e, by
    rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc, ht, Category.id_comp]⟩⟩

end HigmanLemma

/-! ### Frobenius Reciprocity Bridge to Subgroup Relative Projectivity -/

section FrobeniusBridge

variable {k : Type u} {G : Type v} [CommRing k] [Group G]

private def indResTprodIso (H : Subgroup G) (P : Rep.{max u v} k G) :
    Rep.ind H.subtype (Rep.res H.subtype P) ≅
      tprodObj (Rep.ind H.subtype (Rep.trivial k H k)) P := by
  let eL : ((Representation.trivial k H k).tprod (P.ρ.comp H.subtype)).Equiv
      (P.ρ.comp H.subtype) :=
    Representation.Equiv.mk (TensorProduct.lid k P.V) fun h ↦ TensorProduct.ext' fun r p ↦ by
      simp [map_smul]
  exact ((Rep.indFunctor k H.subtype).mapIso (Rep.mkIso eL).symm) ≪≫
    Rep.mkIso (TauCeti.indProjectionEquiv H.subtype (Representation.trivial k H k) P.ρ)

private lemma res_tprodWhiskerLeft_split {H : Subgroup G} {M A B : Rep.{max u v} k G}
    (g : A ⟶ B) (sH : Rep.res H.subtype B ⟶ Rep.res H.subtype A)
    (hsH : sH ≫ (Rep.resFunctor H.subtype).map g = 𝟙 (Rep.res H.subtype B)) :
    ∃ s : Rep.res H.subtype (tprodObj M B) ⟶ Rep.res H.subtype (tprodObj M A),
      s ≫ (Rep.resFunctor H.subtype).map (tprodWhiskerLeft M g) =
        𝟙 (Rep.res H.subtype (tprodObj M B)) := by
  let s : Rep.res H.subtype (tprodObj M B) ⟶ Rep.res H.subtype (tprodObj M A) := Rep.ofHom
    { toLinearMap := LinearMap.lTensor M.V sH.hom.toLinearMap
      isIntertwining' := fun h ↦ TensorProduct.ext' fun m b ↦ by
        change M.ρ (h : G) m ⊗ₜ[k] sH.hom (B.ρ (h : G) b) =
          M.ρ (h : G) m ⊗ₜ[k] A.ρ (h : G) (sH.hom b)
        exact congrArg (M.ρ (h : G) m ⊗ₜ[k] ·) (LinearMap.congr_fun (sH.hom.isIntertwining' h) b) }
  refine ⟨s, Rep.hom_ext (Representation.IntertwiningMap.ext (TensorProduct.ext' fun m b ↦ ?_))⟩
  have hpt : g.hom (sH.hom b) = b :=
    congrArg (fun φ : Rep.res H.subtype B ⟶ Rep.res H.subtype B ↦ φ.hom b) hsH
  change m ⊗ₜ[k] g.hom (sH.hom b) = m ⊗ₜ[k] b; rw [hpt]

/-- **Frobenius reciprocity bridge**: over any commutative ring `k` and arbitrary group `G`, a
representation `P : Rep.{max u v} k G` is relatively `H`-projective (`P.IsRelProjective H`) if and
only if it is projective relative to the induced trivial module `Ind_H^G(k)`. -/
theorem isRelProjective_iff_isRelProjectiveTo_indTrivial (H : Subgroup G)
    (P : Rep.{max u v} k G) :
    P.IsRelProjective H ↔ IsRelProjectiveTo (Rep.ind H.subtype (Rep.trivial k H k)) P := by
  let MH : Rep.{max u v} k G := Rep.ind H.subtype (Rep.trivial k H k)
  let Q : Rep.{max u v} k G := Rep.ofMulAction k G (G ⧸ H)
  let ePerm : MH ≅ Q := TauCeti.indTrivialIso k H
  constructor
  · intro hP X Y f g hf hg hfg ⟨s, hs⟩
    have hs₀ : s ≫ tprodWhiskerLeft MH g = 𝟙 (tprodObj MH P) := hs
    let s' : tprodObj Q P ⟶ tprodObj Q Y :=
      tprodWhiskerRight ePerm.inv P ≫ s ≫ tprodWhiskerRight ePerm.hom Y
    have hs' : s' ≫ tprodWhiskerLeft Q g = 𝟙 (tprodObj Q P) := by
      rw [Category.assoc, Category.assoc, tprodWhisker_exchange, ← Category.assoc s, hs₀,
        Category.id_comp, ← tprodWhiskerRight_comp, ePerm.inv_hom_id, tprodWhiskerRight_id]
    let q0 : G ⧸ H := QuotientGroup.mk (1 : G)
    have hfix : ∀ (h : H), (h : G) • q0 = q0 := fun h ↦ by
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq]; simp
    let i₀ : Rep.res H.subtype P ⟶ Rep.res H.subtype (tprodObj Q P) := Rep.ofHom
      { toLinearMap := TensorProduct.mk k Q.V P.V (MonoidAlgebra.single q0 1)
        isIntertwining' := fun h ↦ LinearMap.ext fun p ↦ by
          change MonoidAlgebra.single q0 1 ⊗ₜ[k] P.ρ (h : G) p =
            (Representation.ofMulAction k G (G ⧸ H) (h : G)
              (MonoidAlgebra.single q0 1)) ⊗ₜ[k] P.ρ (h : G) p
          rw [Representation.ofMulAction_single, hfix h] }
    let ev1 : Q.V →ₗ[k] k :=
      (Finsupp.lapply q0).comp (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
    have hev1 : ∀ (h : H) (φ : Q.V),
        ev1 (Representation.ofMulAction k G (G ⧸ H) (h : G) φ) = ev1 φ := fun h φ ↦ by
      change (Finsupp.mapDomain ((h : G) • ·) (MonoidAlgebra.coeffLinearEquiv k φ)) q0 =
        (MonoidAlgebra.coeffLinearEquiv k φ) q0
      conv_lhs => rw [← hfix h]
      exact Finsupp.mapDomain_apply_of_injective (MulAction.injective (h : G)) _ q0
    let p₀ : ∀ W : Rep.{max u v} k G,
        Rep.res H.subtype (tprodObj Q W) ⟶ Rep.res H.subtype W := fun W ↦ Rep.ofHom
      { toLinearMap := (TensorProduct.lid k W.V).toLinearMap.comp
          (TensorProduct.map ev1 LinearMap.id)
        isIntertwining' := fun h ↦ TensorProduct.ext' fun φ w ↦ by
          change ev1 (Representation.ofMulAction k G (G ⧸ H) (h : G) φ) • W.ρ (h : G) w =
            W.ρ (h : G) (ev1 φ • w)
          rw [hev1 h φ, map_smul] }
    have hnat : (Rep.resFunctor H.subtype).map (tprodWhiskerLeft Q g) ≫ p₀ P =
        p₀ Y ≫ (Rep.resFunctor H.subtype).map g := by
      ext1; refine Representation.IntertwiningMap.ext (TensorProduct.ext' fun φ y ↦ ?_)
      change ev1 φ • g.hom y = g.hom (ev1 φ • y); rw [map_smul]
    have hi₀p₀ : i₀ ≫ p₀ P = 𝟙 (Rep.res H.subtype P) := by
      ext1; refine Representation.IntertwiningMap.ext (LinearMap.ext fun p ↦ ?_)
      change (Finsupp.single q0 (1 : k)) q0 • p = p; rw [Finsupp.single_eq_same, one_smul]
    have hsecH : (i₀ ≫ (Rep.resFunctor H.subtype).map s' ≫ p₀ Y) ≫
        (Rep.resFunctor H.subtype).map g = 𝟙 (Rep.res H.subtype P) := by
      rw [Category.assoc, Category.assoc, ← hnat, ← Category.assoc ((Rep.resFunctor _).map s'),
        ← (Rep.resFunctor H.subtype).map_comp, hs', (Rep.resFunctor H.subtype).map_id,
        Category.id_comp, hi₀p₀]
    exact (Rep.isRelProjective_iff_forall_lifting.mp hP) g (𝟙 P) ⟨_, hsecH⟩
  · intro hMP
    let adj := Rep.indResAdjunction.{max u v} k H.subtype
    let ε := adj.counit.app P; let η := adj.unit.app (Rep.res H.subtype P)
    have htri : η ≫ (Rep.resFunctor H.subtype).map ε = 𝟙 (Rep.res H.subtype P) :=
      adj.right_triangle_components P
    have hεEpi : Epi ε := (Rep.epi_iff_surjective ε).mpr fun p ↦
      ⟨η.hom p, congrArg (fun φ : Rep.res H.subtype P ⟶ Rep.res H.subtype P ↦ φ.hom p) htri⟩
    have hMHP_rel : (tprodObj MH P).IsRelProjective H :=
      (Rep.isRelProjective_ind H (Rep.res H.subtype P)).of_iso (indResTprodIso H P)
    obtain ⟨s, hs⟩ := (Rep.isRelProjective_iff_forall_lifting.mp hMHP_rel)
      (tprodWhiskerLeft MH ε) (𝟙 (tprodObj MH P)) (res_tprodWhiskerLeft_split ε η htri)
    exact hMP (kernel.ι ε) ε inferInstance hεEpi (exact_pair_of_epi ε hεEpi) ⟨s, hs⟩

/-- If `P` is relatively `χ i`-projective for one subgroup in a finite family `χ : ι → Subgroup G`,
then `P` is projective relative to the finite biproduct `⨁ j, Ind_{χ j}^G(k)`. -/
theorem isRelProjectiveTo_biproduct_indTrivial_of_isRelProjective {ι : Type*}
    (χ : ι → Subgroup G)
    [HasBiproduct (fun j ↦ Rep.ind (χ j).subtype (Rep.trivial k (χ j) k))]
    {P : Rep.{max u v} k G} (i : ι) (hP : P.IsRelProjective (χ i)) :
    IsRelProjectiveTo (⨁ fun j ↦ Rep.ind (χ j).subtype (Rep.trivial k (χ j) k)) P :=
  ((isRelProjective_iff_isRelProjectiveTo_indTrivial (χ i) P).mp hP).of_retract_left
    ⟨biproduct.ι _ i, biproduct.π _ i, biproduct.ι_π_self _ i⟩

end FrobeniusBridge

/-! ### Modular Separation Witnesses over `ZMod 2` -/

section ModularWitnesses

/-- Positive modular witness: the regular representation of `C₂ = Multiplicative (ZMod 2)` over
`ZMod 2` is projective relative to itself. -/
theorem isRelProjectiveTo_leftRegular_self_zmod_two :
    IsRelProjectiveTo (Rep.leftRegular (ZMod 2) (Multiplicative (ZMod 2)))
      (Rep.leftRegular (ZMod 2) (Multiplicative (ZMod 2))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact isRelProjectiveTo_self (Rep.leftRegular (ZMod 2) (Multiplicative (ZMod 2)))

/-- Positive modular witness: the one-dimensional trivial representation of
`Multiplicative (ZMod 2)` over `ZMod 2` is projective relative to itself. -/
theorem isRelProjectiveTo_trivial_self_zmod_two :
    IsRelProjectiveTo (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2))
      (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact isRelProjectiveTo_self (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2))

/-- Negative modular witness: the trivial representation of `Multiplicative (ZMod 2)` over `ZMod 2`
is not projective relative to `Rep.leftRegular`. -/
theorem not_isRelProjectiveTo_leftRegular_trivial_zmod_two :
    ¬ IsRelProjectiveTo (Rep.leftRegular (ZMod 2) (Multiplicative (ZMod 2)))
      (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)) := by
  intro h
  have hInd : IsRelProjectiveTo
      (Rep.ind (⊥ : Subgroup (Multiplicative (ZMod 2))).subtype
        (Rep.trivial (ZMod 2) (⊥ : Subgroup (Multiplicative (ZMod 2))) (ZMod 2)))
      (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)) :=
    (isRelProjectiveTo_congr_left Rep.indBotIsoLeftRegular).mpr h
  exact Rep.not_isRelProjective_bot_trivial_zmod_two
    ((isRelProjective_iff_isRelProjectiveTo_indTrivial ⊥ _).mpr hInd)

/-- Nontrivial positive witness for `Rep.IsRelProjectiveTo` over `ZMod 2`. -/
theorem exists_nontrivial_isRelProjectiveTo :
    ∃ M P : Rep.{0} (ZMod 2) (Multiplicative (ZMod 2)),
      Nontrivial M.V ∧ Nontrivial P.V ∧ IsRelProjectiveTo M P :=
  ⟨Rep.leftRegular (ZMod 2) (Multiplicative (ZMod 2)),
    Rep.leftRegular (ZMod 2) (Multiplicative (ZMod 2)),
    inferInstance, inferInstance, isRelProjectiveTo_leftRegular_self_zmod_two⟩

/-- Nontrivial negative witness separating `Rep.IsRelProjectiveTo` from vacuity over `ZMod 2`. -/
theorem exists_nontrivial_not_isRelProjectiveTo :
    ∃ M P : Rep.{0} (ZMod 2) (Multiplicative (ZMod 2)),
      Nontrivial M.V ∧ Nontrivial P.V ∧ ¬ IsRelProjectiveTo M P :=
  ⟨Rep.leftRegular (ZMod 2) (Multiplicative (ZMod 2)),
    Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2),
    inferInstance, inferInstance, not_isRelProjectiveTo_leftRegular_trivial_zmod_two⟩

end ModularWitnesses

end

end Rep
