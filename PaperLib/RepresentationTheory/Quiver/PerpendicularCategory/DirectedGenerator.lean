module

public import PaperLib.RepresentationTheory.Quiver.PerpendicularCategory.GabrielInvariants
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

import Mathlib.CategoryTheory.Category.Quiv
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.ObjectProperty.Equivalence
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Directed Projective Generators and Morita Realization for Wide Subcategories

This module develops the Morita-equivalence half of the Gabriel–Morita–Hereditary realization for
wide subcategories of `QuiverRep k Q`:

1. **`IsDirectedWideGenerator`**: bundles a finite `W`-projective brick generator `G : Fin m →
   QuiverRep k Q` of a wide subcategory `W ≤ fdRep k Q` with directedness (`j < i →
   Subsingleton (G i ⟶ G j)`), together with invariance under `k`-linear wide equivalences
   (`IsDirectedWideGenerator.ofWideEquiv`).
2. **Covariant Hom Morita equivalence (`morita_equiv_fdMod_of_directed_generator`)**: for a small
   quiver `Q₀ : Type` `[Quiver.{0} Q₀]` `[Finite Q₀]`, setting `PW := ⨁_{i : Fin m} G i` in
   `W.FullSubcategory` and `Λ := (End PW)ᵐᵒᵖ`, the covariant Hom functor
   `preadditiveCoyonedaObj PW` restricts to a `k`-linear categorical equivalence
   `W.FullSubcategory ≌ (fdModObj k Λ).FullSubcategory` onto finite-dimensional left `Λ`-modules.
3. **Universe-lifting quiver (`ULiftQuiver`) and wide subcategory transport (`wideImage`)**:
   lifts any small `Quiver.{0}` to arbitrary vertex/arrow universes `(v, w)` and transports wide
   subcategories across `k`-linear `fdRep` equivalences.

## Main declarations

* `TauCeti.QuiverRep.IsDirectedWideGenerator`,
  `TauCeti.QuiverRep.IsDirectedWideGenerator.ofWideEquiv`.
* `TauCeti.QuiverRep.fdModObj`,
  `TauCeti.QuiverRep.morita_equiv_fdMod_of_directed_generator`.
* `TauCeti.QuiverRep.ULiftQuiver`, `TauCeti.QuiverRep.card_uLiftQuiver`,
  `TauCeti.QuiverRep.isAcyclic_uLiftQuiver`, `TauCeti.QuiverRep.fdRepULiftQuiverEquiv`.
* `TauCeti.QuiverRep.wideImage`, `TauCeti.QuiverRep.instIsWideWideImage`,
  `TauCeti.QuiverRep.wideImageEquiv`.

## Source correspondence

* A. Schofield, *Representations of rings over skew fields*, J. London Math. Soc. (2) **43**
  (1991), Theorem 2.3 & Theorem 2.5.
* H. Bass, *Algebraic K-Theory*, W. A. Benjamin (1968), Chapter II (projective generator Morita
  equivalence).
-/

public section

namespace TauCeti.QuiverRep

open CategoryTheory CategoryTheory.Limits TauCeti
open PaperLib.RepresentationTheory.Quiver
open scoped BigOperators ZeroObject ModuleCat

universe u v w t v' w' t'

/-! ### 1. Directed Projective Generators of Wide Subcategories -/

section GeneratorDef

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]

/-- A finite family `G : Fin m → QuiverRep k Q` is a **directed projective generator** of a wide
subcategory `W ≤ fdRep k Q` when each `G i` lies in `W`, has `1`-dimensional endomorphism algebra,
admits no nonzero morphisms `G i ⟶ G j` for `j < i`, is `Ext¹`-projective in `W`, and jointly
detects non-zero objects of `W`. -/
structure IsDirectedWideGenerator
    (W : ObjectProperty (QuiverRep.{u, v, w, t} k Q)) [IsWide W]
    {m : ℕ} (G : Fin m → QuiverRep.{u, v, w, t} k Q) : Prop where
  /-- Every object of `W` is pointwise finite-dimensional. -/
  le_fdRep : W ≤ fdRep k Q
  /-- Every generator `G i` belongs to `W`. -/
  mem : ∀ i, W (G i)
  /-- Every generator `G i` is a `k`-brick (`dim_k End(G i) = 1`). -/
  end_finrank_one : ∀ i, Module.finrank k (G i ⟶ G i) = 1
  /-- Directedness: there are no nonzero morphisms `G i ⟶ G j` for `j < i`. -/
  hom_zero_of_lt : ∀ ⦃i j : Fin m⦄, j < i → Subsingleton (G i ⟶ G j)
  /-- `Ext¹`-projectivity inside `W`: `Ext¹(G i, M) = 0` for all `M ∈ W`. -/
  extZero : ∀ ⦃i : Fin m⦄ ⦃M : QuiverRep.{u, v, w, t} k Q⦄, W M → ExtZero (G i) M
  /-- Joint generation: an object `M ∈ W` receiving only zero morphisms from every `G i` is zero. -/
  generates : ∀ ⦃M : QuiverRep.{u, v, w, t} k Q⦄, W M →
    (∀ i, Subsingleton (G i ⟶ M)) → IsZero M

/-- Transport `IsDirectedWideGenerator` along any `k`-linear categorical equivalence between wide
subcategories of `fdRep`. -/
theorem IsDirectedWideGenerator.ofWideEquiv
    {Q' : Type v'} [Quiver.{w'} Q']
    {W : ObjectProperty (QuiverRep.{u, v, w, t} k Q)} [IsWide W]
    {R : ObjectProperty (QuiverRep.{u, v', w', t'} k Q')} [IsWide R]
    (hR : R ≤ fdRep.{u, v', w', t'} k Q')
    (E : W.FullSubcategory ≌ R.FullSubcategory) [E.functor.Linear k]
    {m : ℕ} {G : Fin m → QuiverRep.{u, v, w, t} k Q}
    (hG : IsDirectedWideGenerator W G) :
    IsDirectedWideGenerator R (fun i ↦ (E.functor.obj ⟨G i, hG.mem i⟩).obj) where
  le_fdRep := hR
  mem i := (E.functor.obj ⟨G i, hG.mem i⟩).property
  end_finrank_one i := by
    rw [← (wideEquivHomLinearEquiv E ⟨G i, hG.mem i⟩ ⟨G i, hG.mem i⟩).finrank_eq]
    exact hG.end_finrank_one i
  hom_zero_of_lt i j hij := by
    have _ : Subsingleton (G i ⟶ G j) := hG.hom_zero_of_lt hij
    exact (wideEquivHomLinearEquiv E ⟨G i, hG.mem i⟩ ⟨G j, hG.mem j⟩).symm.toEquiv.subsingleton
  extZero i M hM := by
    let Ms : R.FullSubcategory := ⟨M, hM⟩
    let X₀ : W.FullSubcategory := E.inverse.obj Ms
    have hExt₀ : ExtZero (G i) X₀.obj := hG.extZero X₀.property
    have hExt₁ : ExtZero ((E.functor.obj ⟨G i, hG.mem i⟩).obj) ((E.functor.obj X₀).obj) :=
      (wideEquiv_extZero_iff E ⟨G i, hG.mem i⟩ X₀).mpr hExt₀
    exact (extZero_congr (Iso.refl _) (R.ι.mapIso (E.counitIso.app Ms))).mp hExt₁
  generates M hM hSub := by
    have _ : E.functor.Additive := E.functor.additive_of_preserves_binary_products
    have _ : E.inverse.Additive := E.inverse.additive_of_preserves_binary_products
    let Ms : R.FullSubcategory := ⟨M, hM⟩
    let X₀ : W.FullSubcategory := E.inverse.obj Ms
    have hSub₀ : ∀ i, Subsingleton (G i ⟶ X₀.obj) := fun i ↦ by
      have hIso : (E.functor.obj X₀).obj ≅ M := R.ι.mapIso (E.counitIso.app Ms)
      have e₁ := wideEquivHomLinearEquiv E ⟨G i, hG.mem i⟩ X₀
      have hSub' : Subsingleton
          ((E.functor.obj ⟨G i, hG.mem i⟩).obj ⟶ (E.functor.obj X₀).obj) := by
        have _ := hSub i
        exact Equiv.subsingleton
          { toFun := fun f ↦ f ≫ hIso.hom
            invFun := fun g ↦ g ≫ hIso.inv
            left_inv := fun f ↦ by simp
            right_inv := fun g ↦ by simp }
      exact e₁.toEquiv.subsingleton
    have hZeroX₀ : IsZero X₀.obj := hG.generates X₀.property hSub₀
    have hZeroX₀_sub : IsZero X₀ := by
      rw [IsZero.iff_id_eq_zero] at hZeroX₀ ⊢
      exact ObjectProperty.hom_ext _ hZeroX₀
    have hZeroMs : IsZero Ms :=
      (E.counitIso.app Ms).isZero_iff.mp (E.functor.map_isZero hZeroX₀_sub)
    exact R.ι.map_isZero hZeroMs

end GeneratorDef

/-! ### 2. Covariant Hom Morita Equivalence onto Finite-Dimensional `Λ`-Modules -/

/-- Object property selecting left `Λ`-modules in `ModuleCat.{u} Λ` that are finite-dimensional
over the base field `k`. -/
def fdModObj (k : Type u) [Field k] (Λ : Type u) [Ring Λ] [Algebra k Λ] :
    ObjectProperty (ModuleCat.{u} Λ) :=
  fun M ↦ FiniteDimensional k M

theorem fdModObj_def (k : Type u) [Field k] (Λ : Type u) [Ring Λ] [Algebra k Λ] :
    fdModObj k Λ = fun M : ModuleCat.{u} Λ ↦ FiniteDimensional k M :=
  (rfl)

@[simp]
theorem mem_fdModObj_iff {k : Type u} [Field k] {Λ : Type u} [Ring Λ] [Algebra k Λ]
    (M : ModuleCat.{u} Λ) :
    fdModObj k Λ M ↔ FiniteDimensional k M :=
  Iff.rfl

instance instIsClosedUnderIsomorphismsFdModObj (k : Type u) [Field k]
    (Λ : Type u) [Ring Λ] [Algebra k Λ] :
    (fdModObj k Λ).IsClosedUnderIsomorphisms :=
  ⟨fun {X Y} e hX ↦ by
    rw [mem_fdModObj_iff] at hX ⊢
    exact Module.Finite.equiv (e.toLinearEquiv.restrictScalars k)⟩

section SmallMorita

variable {k : Type u} [Field k]
  {Q₀ : Type} [Quiver.{0} Q₀] [Finite Q₀]
  {W : ObjectProperty (QuiverRep.{u, 0, 0, u} k Q₀)} [IsWide W]

omit [Finite Q₀] in
private lemma pw_lift_of_epi {m : ℕ} {G : Fin m → QuiverRep.{u, 0, 0, u} k Q₀}
    (hG : IsDirectedWideGenerator W G)
    {X Y : W.FullSubcategory} (p : X ⟶ Y) [Epi p]
    (g : biproduct (fun i : Fin m ↦ (⟨G i, hG.mem i⟩ : W.FullSubcategory)) ⟶ Y) :
    ∃ h : biproduct (fun i : Fin m ↦ (⟨G i, hG.mem i⟩ : W.FullSubcategory)) ⟶ X, h ≫ p = g := by
  let Gs : Fin m → W.FullSubcategory := fun i ↦ ⟨G i, hG.mem i⟩
  let S_sub : ShortComplex W.FullSubcategory :=
    ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  have hS_sub : S_sub.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p)
      mono_f := inferInstance
      epi_g := inferInstance }
  have hS : (S_sub.map W.ι).ShortExact := (ShortExact.shortExact_map_iff W.ι).mpr hS_sub
  have hComp : ∀ i : Fin m, ∃ hi : Gs i ⟶ X, hi ≫ p = biproduct.ι Gs i ≫ g := fun i ↦ by
    have _ : Subsingleton (extSpace (G i) (S_sub.map W.ι).X₁) :=
      (extZero_iff_subsingleton (G i) (kernel p).obj).mp (hG.extZero (kernel p).property)
    have hδ : extSpaceConnectingRight hS (G i) (biproduct.ι Gs i ≫ g).hom = 0 :=
      Subsingleton.elim _ _
    obtain ⟨ψ, hψ⟩ := (extSpace_covariant_exact_hom_to_ext hS (G i)
      (biproduct.ι Gs i ≫ g).hom).mp hδ
    exact ⟨ObjectProperty.homMk ψ, ObjectProperty.hom_ext _ hψ⟩
  choose hi hhi using hComp
  refine ⟨biproduct.desc hi, ?_⟩
  apply biproduct.hom_ext'
  intro i
  rw [biproduct.ι_desc_assoc, hhi i]

/-- **Projective Generator Morita Equivalence**: for `PW = ⨁_{i : Fin m} G i` in
`W.FullSubcategory` and `Λ = (End PW)ᵐᵒᵖ`, `preadditiveCoyonedaObj PW` restricts to a `k`-linear
categorical equivalence `W.FullSubcategory ≌ (fdModObj k Λ).FullSubcategory`. -/
theorem morita_equiv_fdMod_of_directed_generator
    {m : ℕ} {G : Fin m → QuiverRep.{u, 0, 0, u} k Q₀}
    (hG : IsDirectedWideGenerator W G) :
    let Gs : Fin m → W.FullSubcategory := fun i ↦ ⟨G i, hG.mem i⟩
    let PW : W.FullSubcategory := biproduct Gs
    ∃ (E : W.FullSubcategory ≌ (fdModObj k (End PW)ᵐᵒᵖ).FullSubcategory),
      (∀ X, Nonempty ((E.functor.obj X).obj ≅ (preadditiveCoyonedaObj PW).obj X)) ∧
      Nonempty (E.functor.Linear k) := by
  classical
  intro Gs PW
  let Λ := (End PW)ᵐᵒᵖ
  let CY₀ : W.FullSubcategory ⥤ ModuleCat.{u} Λ := preadditiveCoyonedaObj PW
  have hPW_fd : IsFinDim k Q₀ PW.obj := (mem_fdRep_iff PW.obj).mp (hG.le_fdRep PW.obj PW.property)
  have hCY_k_smul : ∀ (X : W.FullSubcategory) (c : k) (f : PW ⟶ X),
      (CY₀.obj X).moduleOfAlgebraModule.smul c f = c • f := by
    intro X c f
    change (c • 𝟙 PW) ≫ f = c • f
    rw [Linear.smul_comp, Category.id_comp]
  have hCY_fd : ∀ X : W.FullSubcategory, FiniteDimensional k (CY₀.obj X) := fun X ↦ by
    have hX_fd : IsFinDim k Q₀ X.obj := (mem_fdRep_iff X.obj).mp (hG.le_fdRep X.obj X.property)
    let _ : FiniteDimensional k (PW.obj ⟶ X.obj) := finiteDimensional_hom hPW_fd hX_fd
    let e₁ : (PW ⟶ X) ≃ₗ[k] (PW.obj ⟶ X.obj) := InducedCategory.homLinearEquiv
    let e₂ : (PW ⟶ X) ≃ₗ[k] CY₀.obj X :=
      { toFun := fun f ↦ f
        invFun := fun f ↦ f
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun c f ↦ (hCY_k_smul X c f).symm
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact (e₁.symm.trans e₂).finiteDimensional
  have hFaithful : CY₀.Faithful :=
    { map_injective := fun {X Y} f₁ f₂ hf ↦ by
        let d := f₁ - f₂
        have hd0 : CY₀.map d = 0 := by
          rw [CY₀.map_sub, hf, sub_self]
        have hcomp0 : ∀ g : PW ⟶ X, g ≫ d = 0 := fun g ↦
          congrArg (fun φ : CY₀.obj X ⟶ CY₀.obj Y ↦ φ.hom g) hd0
        let im := Abelian.image d
        let p : X ⟶ im := Abelian.factorThruImage d
        let ι_im : im ⟶ Y := Abelian.image.ι d
        have hSub : ∀ i : Fin m, Subsingleton (G i ⟶ im.obj) := fun i ↦
          Subsingleton.intro fun α₁ α₂ ↦ by
            let δ : Gs i ⟶ im := ObjectProperty.homMk (α₁ - α₂)
            obtain ⟨h, hh⟩ := pw_lift_of_epi hG p (biproduct.π Gs i ≫ δ)
            have h1 : biproduct.π Gs i ≫ δ ≫ ι_im = 0 := by
              rw [← Category.assoc, ← hh, Category.assoc, Abelian.image.fac d]
              exact hcomp0 h
            have h2 : δ ≫ ι_im = 0 := by
              simpa using biproduct.ι Gs i ≫= h1
            have hδ0 : δ = 0 := (cancel_mono ι_im).mp (by simp [h2])
            exact sub_eq_zero.mp (congrArg (fun m ↦ m.hom) hδ0)
        have hImZero : IsZero im.obj := hG.generates im.property hSub
        have hImSubZero : IsZero im := by
          rw [IsZero.iff_id_eq_zero] at hImZero ⊢
          exact ObjectProperty.hom_ext _ hImZero
        have hd_eq : d = 0 := by
          rw [← Abelian.image.fac d]
          change p ≫ ι_im = 0
          rw [hImSubZero.eq_of_tgt p 0, zero_comp]
        exact sub_eq_zero.mp hd_eq }
  let copyPW (r : ℕ) : W.FullSubcategory := biproduct (fun _ : Fin r ↦ PW)
  have hIdCopy : ∀ r : ℕ,
      𝟙 (CY₀.obj (copyPW r)) =
        ∑ s : Fin r,
          CY₀.map (biproduct.π (fun _ : Fin r ↦ PW) s) ≫
            CY₀.map (biproduct.ι (fun _ : Fin r ↦ PW) s) := by
    intro r
    rw [← CY₀.map_id]
    have htot : 𝟙 (copyPW r) =
        ∑ s : Fin r, biproduct.π (fun _ : Fin r ↦ PW) s ≫ biproduct.ι (fun _ : Fin r ↦ PW) s :=
      biproduct.total.symm
    rw [htot, CY₀.map_sum]
    exact Finset.sum_congr rfl fun s _ ↦ CY₀.map_comp _ _
  have hFullCopy : ∀ {r : ℕ} {M : W.FullSubcategory} (Φ_hom : CY₀.obj (copyPW r) ⟶ CY₀.obj M),
      ∃ h : copyPW r ⟶ M, CY₀.map h = Φ_hom := by
    intro r M Φ_hom
    let hr : Fin r → (PW ⟶ M) := fun s ↦
      (CY₀.map (biproduct.ι (fun _ : Fin r ↦ PW) s) ≫ Φ_hom).hom (𝟙 PW)
    refine ⟨biproduct.desc hr, ?_⟩
    calc
      CY₀.map (biproduct.desc hr)
        = 𝟙 (CY₀.obj (copyPW r)) ≫ CY₀.map (biproduct.desc hr) := (Category.id_comp _).symm
      _ = (∑ s : Fin r,
            CY₀.map (biproduct.π (fun _ : Fin r ↦ PW) s) ≫
              CY₀.map (biproduct.ι (fun _ : Fin r ↦ PW) s)) ≫
            CY₀.map (biproduct.desc hr) := by rw [hIdCopy r]
      _ = (∑ s : Fin r,
            CY₀.map (biproduct.π (fun _ : Fin r ↦ PW) s) ≫
              CY₀.map (biproduct.ι (fun _ : Fin r ↦ PW) s)) ≫ Φ_hom := by
          rw [Preadditive.sum_comp, Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Category.assoc, Category.assoc]
          congr 1
          rw [← CY₀.map_comp, biproduct.ι_desc]
          apply ModuleCat.hom_ext
          ext g
          let g' : PW ⟶ PW := g
          let idPW : CY₀.obj PW := (𝟙 PW : PW ⟶ PW)
          have hg : g = MulOpposite.op (End.of g') • idPW := by
            change g' = g' ≫ 𝟙 PW
            rw [Category.comp_id]
          conv_rhs => rw [hg]
          rw [LinearMap.map_smul]
          rfl
      _ = 𝟙 (CY₀.obj (copyPW r)) ≫ Φ_hom := by rw [← hIdCopy r]
      _ = Φ_hom := Category.id_comp _
  have hCover : ∀ M : W.FullSubcategory, ∃ (r : ℕ) (π_M : copyPW r ⟶ M), Epi π_M := by
    intro M
    have hM_fd : IsFinDim k Q₀ M.obj := (mem_fdRep_iff M.obj).mp (hG.le_fdRep M.obj M.property)
    let _ : FiniteDimensional k (PW.obj ⟶ M.obj) := finiteDimensional_hom hPW_fd hM_fd
    let eHom : (PW ⟶ M) ≃ₗ[k] (PW.obj ⟶ M.obj) := InducedCategory.homLinearEquiv
    let _ : FiniteDimensional k (PW ⟶ M) := eHom.symm.finiteDimensional
    let r := Module.finrank k (PW ⟶ M)
    let b := Module.finBasis k (PW ⟶ M)
    let π_M : copyPW r ⟶ M := biproduct.desc b
    refine ⟨r, π_M, ?_⟩
    let C := cokernel π_M
    let q : M ⟶ C := cokernel.π π_M
    have hSub : ∀ i : Fin m, Subsingleton (G i ⟶ C.obj) := fun i ↦
      Subsingleton.intro fun α₁ α₂ ↦ by
        let δ : Gs i ⟶ C := ObjectProperty.homMk (α₁ - α₂)
        obtain ⟨β, hβ⟩ := pw_lift_of_epi hG q (biproduct.π Gs i ≫ δ)
        have hβ_sum : β = ∑ s : Fin r, b.repr β s • b s := (b.sum_repr β).symm
        let u : PW ⟶ copyPW r := ∑ s : Fin r,
          b.repr β s • biproduct.ι (fun _ : Fin r ↦ PW) s
        have hu : u ≫ π_M = β := by
          simp only [u, π_M, Preadditive.sum_comp, Linear.smul_comp, biproduct.ι_desc]
          exact hβ_sum.symm
        have hδq : biproduct.π Gs i ≫ δ = 0 := by
          rw [← hβ, ← hu, Category.assoc, cokernel.condition, comp_zero]
        have hδ0 : δ = 0 := by simpa using biproduct.ι Gs i ≫= hδq
        exact sub_eq_zero.mp (congrArg (fun m ↦ m.hom) hδ0)
    have hCZero : IsZero C.obj := hG.generates C.property hSub
    have hCSubZero : IsZero C := by
      rw [IsZero.iff_id_eq_zero] at hCZero ⊢
      exact ObjectProperty.hom_ext _ hCZero
    exact ⟨fun {Z} z₁ z₂ hz ↦ by
      let d := cokernel.desc π_M (z₁ - z₂) (sub_eq_zero.mpr hz)
      have hd : q ≫ d = z₁ - z₂ := cokernel.π_desc _ _ _
      rw [hCSubZero.eq_of_src d 0, comp_zero] at hd
      exact sub_eq_zero.mp hd.symm⟩
  have hMapEpi : ∀ {X Y : W.FullSubcategory} (p : X ⟶ Y) [Epi p],
      Function.Surjective (CY₀.map p).hom := fun p _ y ↦ pw_lift_of_epi hG p y
  have hFull : CY₀.Full :=
    { map_surjective := fun {X Y} Φ_hom ↦ by
        obtain ⟨r₁, p₁, _⟩ := hCover X
        obtain ⟨r₀, p₀, _⟩ := hCover (kernel p₁)
        let u : copyPW r₀ ⟶ copyPW r₁ := p₀ ≫ kernel.ι p₁
        obtain ⟨w, hw⟩ := hFullCopy (CY₀.map p₁ ≫ Φ_hom)
        have huw_map : CY₀.map (u ≫ w) = 0 := by
          rw [CY₀.map_comp, hw, ← Category.assoc, ← CY₀.map_comp,
            Category.assoc, kernel.condition, comp_zero, CY₀.map_zero, zero_comp]
        have huw : u ≫ w = 0 := hFaithful.map_injective (by rw [huw_map, CY₀.map_zero])
        have hkw : kernel.ι p₁ ≫ w = 0 := (cancel_epi p₀).mp (by simpa [u] using huw)
        have hEx : (ShortComplex.mk (kernel.ι p₁) p₁ (kernel.condition p₁)).Exact :=
          ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p₁)
        let f : X ⟶ Y := hEx.gIsCokernel.desc (CokernelCofork.ofπ w hkw)
        have hpf : p₁ ≫ f = w := hEx.gIsCokernel.fac (CokernelCofork.ofπ w hkw)
          WalkingParallelPair.one
        refine ⟨f, ?_⟩
        have hEpiMap : Epi (CY₀.map p₁) := (ModuleCat.epi_iff_surjective _).mpr (hMapEpi p₁)
        apply (cancel_epi (CY₀.map p₁)).mp
        rw [← CY₀.map_comp, hpf, hw] }
  let CY : W.FullSubcategory ⥤ (fdModObj k Λ).FullSubcategory :=
    ObjectProperty.lift (fdModObj k Λ) CY₀ hCY_fd
  have _ : CY.Full :=
    { map_surjective := fun {X Y} g ↦ ⟨CY₀.preimage g.hom, ObjectProperty.hom_ext _
        (CY₀.map_preimage g.hom)⟩ }
  have _ : CY.Faithful :=
    { map_injective := fun h ↦ hFaithful.map_injective (congrArg (fun m ↦ m.hom) h) }
  have hFreeCover : ∀ V : (fdModObj k Λ).FullSubcategory,
      ∃ (r : ℕ) (q : CY₀.obj (copyPW r) ⟶ V.obj), Function.Surjective q.hom := by
    intro V
    let _ : FiniteDimensional k V.obj := V.property
    let r := Module.finrank k V.obj
    let b := Module.finBasis k V.obj
    let compMap : Fin r → (CY₀.obj PW ⟶ V.obj) := fun s ↦
      ModuleCat.ofHom
        { toFun := fun g ↦ MulOpposite.op (End.of g) • b s
          map_add' := fun g₁ g₂ ↦ by
            have : MulOpposite.op (End.of (g₁ + g₂)) =
                MulOpposite.op (End.of g₁) + MulOpposite.op (End.of g₂) := rfl
            rw [this, add_smul]
          map_smul' := fun x g ↦ by
            have : MulOpposite.op (End.of (x • g)) = x * MulOpposite.op (End.of g) := rfl
            simpa only [RingHom.id_apply, mul_smul] using congrArg (· • b s) this }
    let q : CY₀.obj (copyPW r) ⟶ V.obj :=
      ∑ t : Fin r, CY₀.map (biproduct.π (fun _ : Fin r ↦ PW) t) ≫ compMap t
    refine ⟨r, q, fun v ↦ ?_⟩
    have hv : v = ∑ s : Fin r, b.repr v s • b s := (b.sum_repr v).symm
    let pre : CY₀.obj (copyPW r) := ∑ s : Fin r,
      (CY₀.map (biproduct.ι (fun _ : Fin r ↦ PW) s)).hom (b.repr v s • 𝟙 PW)
    refine ⟨pre, ?_⟩
    simp only [pre, map_sum]
    conv_rhs => rw [hv]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hcomp : CY₀.map (biproduct.ι (fun _ : Fin r ↦ PW) s) ≫ q = compMap s := by
      simp only [q, Preadditive.comp_sum, ← Category.assoc, ← CY₀.map_comp]
      rw [Finset.sum_eq_single s]
      · rw [biproduct.ι_π_self, CY₀.map_id, Category.id_comp]
      · intro t _ hts
        rw [biproduct.ι_π_ne _ (Ne.symm hts), CY₀.map_zero, zero_comp]
      · simp
    change (CY₀.map (biproduct.ι (fun _ : Fin r ↦ PW) s) ≫ q).hom (b.repr v s • 𝟙 PW) = _
    rw [hcomp]
    change MulOpposite.op (End.of (b.repr v s • 𝟙 PW)) • b s = b.repr v s • b s
    have hAlg : MulOpposite.op (End.of (b.repr v s • 𝟙 PW)) = algebraMap k Λ (b.repr v s) := rfl
    rw [hAlg]
    exact algebra_compatible_smul Λ (b.repr v s) (b s)
  have _ : CY.EssSurj :=
    { mem_essImage := fun V ↦ by
        obtain ⟨r₁, q₁, hq₁⟩ := hFreeCover V
        let K_sub : Submodule Λ (CY₀.obj (copyPW r₁)) := LinearMap.ker q₁.hom
        have hK_fd : FiniteDimensional k K_sub := by
          let _ : FiniteDimensional k (CY₀.obj (copyPW r₁)) := hCY_fd (copyPW r₁)
          exact inferInstanceAs (FiniteDimensional k (K_sub.restrictScalars k))
        let K_obj : (fdModObj k Λ).FullSubcategory := ⟨ModuleCat.of Λ K_sub, hK_fd⟩
        obtain ⟨r₀, q₀, hq₀⟩ := hFreeCover K_obj
        let U : CY₀.obj (copyPW r₀) ⟶ CY₀.obj (copyPW r₁) :=
          q₀ ≫ ModuleCat.ofHom K_sub.subtype
        obtain ⟨u, hu⟩ := hFullCopy U
        let X : W.FullSubcategory := cokernel u
        let π_u : copyPW r₁ ⟶ X := cokernel.π u
        have hπ_surj : Function.Surjective (CY₀.map π_u).hom := hMapEpi π_u
        have hKerEq : LinearMap.ker (CY₀.map π_u).hom = LinearMap.ker q₁.hom := by
          ext g
          rw [LinearMap.mem_ker]
          constructor
          · intro hg
            let g' : PW ⟶ copyPW r₁ := g
            have hg' : g' ≫ π_u = 0 := hg
            have hEx : (ShortComplex.mk u π_u (cokernel.condition u)).Exact :=
              ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel u)
            let p_k : copyPW r₀ ⟶ kernel π_u := kernel.lift π_u u (cokernel.condition u)
            have _ : Epi p_k := hEx.epi_kernelLift
            let α : PW ⟶ kernel π_u := kernel.lift π_u g' hg'
            obtain ⟨β, hβ⟩ := pw_lift_of_epi hG p_k α
            have hgu : (CY₀.map u).hom β = g := by
              change β ≫ u = g'
              have hu_fac : p_k ≫ kernel.ι π_u = u := kernel.lift_ι π_u u _
              rw [← hu_fac, ← Category.assoc, hβ, kernel.lift_ι]
            rw [hu] at hgu
            rw [← hgu]
            exact (q₀.hom β).2
          · intro hg
            obtain ⟨z, hz⟩ := hq₀ ⟨g, hg⟩
            let z' : PW ⟶ copyPW r₀ := z
            have hUz : U.hom z = g := congrArg Subtype.val hz
            rw [← hu] at hUz
            rw [← hUz]
            change (z' ≫ u) ≫ π_u = 0
            rw [Category.assoc, cokernel.condition, comp_zero]
        let eIso₀ : CY₀.obj X ≅ V.obj :=
          LinearEquiv.toModuleIso
            (((CY₀.map π_u).hom.quotKerEquivOfSurjective hπ_surj).symm.trans
              ((Submodule.quotEquivOfEq _ _ hKerEq).trans
                (q₁.hom.quotKerEquivOfSurjective hq₁)))
        exact ⟨X, ⟨ObjectProperty.isoMk _ eIso₀⟩⟩ }
  have _ : CY.IsEquivalence := {}
  let E := CY.asEquivalence
  have hLin : E.functor.Linear k :=
    { map_smul := fun {X Y} f c ↦ by
        apply ObjectProperty.hom_ext
        apply ModuleCat.hom_ext
        ext g
        let g' : PW ⟶ X := g
        change g' ≫ (c • f) = (CY₀.obj Y).moduleOfAlgebraModule.smul c (g' ≫ f)
        rw [Linear.comp_smul]
        exact (hCY_k_smul Y c (g' ≫ f)).symm }
  exact ⟨E, fun X ↦ ⟨Iso.refl ((preadditiveCoyonedaObj PW).obj X)⟩, ⟨hLin⟩⟩

end SmallMorita

/-! ### 3. Universe Lifting of Small Quivers and Transport of Wide Subcategories -/

section PolymorphicLift

/-- Lift a `Type 0`, `Quiver.{0}` quiver `Q₀` to vertex universe `v` and arrow universe `w`. -/
structure ULiftQuiver (Q₀ : Type) : Type v where
  /-- Universe-lifted underlying vertex. -/
  down : ULift.{v} Q₀

instance instDecidableEqULiftQuiver {Q₀ : Type} [DecidableEq Q₀] :
    DecidableEq (ULiftQuiver.{v} Q₀) :=
  fun a b ↦ decidable_of_iff (a.down.down = b.down.down)
    (by cases a with | mk a => cases a; cases b with | mk b => cases b; simp)

instance instFintypeULiftQuiver {Q₀ : Type} [Fintype Q₀] : Fintype (ULiftQuiver.{v} Q₀) :=
  Fintype.ofEquiv Q₀
    { toFun := fun x ↦ ⟨ULift.up x⟩
      invFun := fun x ↦ x.down.down
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_⟩⟩ ↦ rfl }

@[simp]
theorem card_uLiftQuiver {Q₀ : Type} [Fintype Q₀] :
    Fintype.card (ULiftQuiver.{v} Q₀) = Fintype.card Q₀ :=
  Fintype.card_congr
    { toFun := fun (x : ULiftQuiver.{v} Q₀) ↦ x.down.down
      invFun := fun x ↦ ⟨ULift.up x⟩
      left_inv := fun ⟨⟨_⟩⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance instQuiverULiftQuiver {Q₀ : Type} [Quiver.{0} Q₀] : Quiver.{w} (ULiftQuiver.{v} Q₀) where
  Hom a b := ULift.{w, 0} (a.down.down ⟶ b.down.down)

instance instFintypeULiftQuiverHom {Q₀ : Type} [Quiver.{0} Q₀] [∀ a b : Q₀, Fintype (a ⟶ b)]
    (a b : ULiftQuiver.{v} Q₀) :
    Fintype (@Quiver.Hom (ULiftQuiver.{v} Q₀) instQuiverULiftQuiver a b) :=
  Fintype.ofEquiv (a.down.down ⟶ b.down.down) Equiv.ulift.symm

/-- `ULiftQuiver` preserves quiver acyclicity. -/
theorem isAcyclic_uLiftQuiver {Q₀ : Type} [Quiver.{0} Q₀] (h : Quiver.IsAcyclic Q₀) :
    @Quiver.IsAcyclic (ULiftQuiver.{v} Q₀) (instQuiverULiftQuiver.{v, w}) := by
  let _ : Quiver.{w} (ULiftQuiver.{v} Q₀) := instQuiverULiftQuiver.{v, w}
  let P : ULiftQuiver.{v} Q₀ ⥤q Q₀ :=
    { obj := fun x ↦ x.down.down
      map := ULift.down }
  rw [Quiver.isAcyclic_def] at h ⊢
  intro a p
  have hp : P.mapPath p = Quiver.Path.nil := h (P.mapPath p)
  have hlen := congrArg Quiver.Path.length hp
  rw [Prefunctor.length_mapPath, Quiver.Path.length_nil] at hlen
  exact Quiver.Path.eq_nil_of_length_zero p hlen

/-- `k`-linear categorical equivalence between `(fdRep.{u, 0, 0, t} k Q₀).FullSubcategory` and
`(fdRep.{u, v, w, t} k (ULiftQuiver.{v} Q₀)).FullSubcategory`. -/
noncomputable def fdRepULiftQuiverEquiv {k : Type u} [Field k] {Q₀ : Type} [Quiver.{0} Q₀] :
    (fdRep.{u, 0, 0, t} k Q₀).FullSubcategory ≌
      (@fdRep.{u, v, w, t} k (ULiftQuiver.{v} Q₀) _
        (instQuiverULiftQuiver.{v, w})).FullSubcategory := by
  let _ : Quiver.{w} (ULiftQuiver.{v} Q₀) := instQuiverULiftQuiver.{v, w}
  let P_down : ULiftQuiver.{v} Q₀ ⥤q Q₀ :=
    { obj := fun x ↦ x.down.down
      map := ULift.down }
  let P_up : Q₀ ⥤q ULiftQuiver.{v} Q₀ :=
    { obj := fun x ↦ ⟨ULift.up x⟩
      map := ULift.up }
  let F_path : Paths (ULiftQuiver.{v} Q₀) ⥤ Paths Q₀ := Cat.freeMap P_down
  let G_path : Paths Q₀ ⥤ Paths (ULiftQuiver.{v} Q₀) := Cat.freeMap P_up
  have hFG : F_path ⋙ G_path = 𝟭 _ := by
    rw [← Cat.freeMap_comp]
    have : P_down ⋙q P_up = 𝟭q _ :=
      Prefunctor.ext' (fun ⟨⟨_⟩⟩ ↦ rfl) fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ ⟨_⟩ ↦ rfl
    rw [this, Cat.freeMap_id]
  have hGF : G_path ⋙ F_path = 𝟭 _ := by
    rw [← Cat.freeMap_comp]
    have : P_up ⋙q P_down = 𝟭q _ := Prefunctor.ext' (fun _ ↦ rfl) fun _ _ _ ↦ rfl
    rw [this, Cat.freeMap_id]
  have hFF : F_path.FullyFaithful :=
    { preimage := fun {X Y} g ↦
        eqToHom (congrArg (fun H : Paths _ ⥤ Paths _ ↦ H.obj X) hFG).symm ≫ G_path.map g ≫
          eqToHom (congrArg (fun H : Paths _ ⥤ Paths _ ↦ H.obj Y) hFG)
      map_preimage := fun {X Y} g ↦ by
        have hg := Functor.congr_hom hGF g
        simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hg
        simp only [Functor.map_comp, eqToHom_map]
        rw [hg]
        simp
      preimage_map := fun {X Y} f ↦ by
        have hf := Functor.congr_hom hFG f
        simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hf
        rw [hf]
        simp }
  have _ : F_path.Full := hFF.full
  have _ : F_path.Faithful := hFF.faithful
  have _ : F_path.EssSurj :=
    { mem_essImage := fun Y ↦ ⟨G_path.obj Y,
        ⟨eqToIso (congrArg (fun H : Paths Q₀ ⥤ Paths Q₀ ↦ H.obj Y) hGF)⟩⟩ }
  have _ : F_path.IsEquivalence := {}
  let E_amb : QuiverRep.{u, 0, 0, t} k Q₀ ≌ QuiverRep.{u, v, w, t} k (ULiftQuiver.{v} Q₀) :=
    F_path.asEquivalence.congrLeft.symm
  exact E_amb.congrFullSubcategory (by
    ext M
    dsimp only [ObjectProperty.inverseImage]
    rw [mem_fdRep_iff, mem_fdRep_iff, isFinDim_iff, isFinDim_iff]
    constructor
    · intro h x
      exact h ((Paths.of (ULiftQuiver.{v} Q₀)).obj ⟨ULift.up x⟩)
    · intro h x
      exact h ((Paths.of Q₀).obj x.down.down))

instance instLinearFdRepULiftQuiverEquivFunctor {k : Type u} [Field k]
    {Q₀ : Type} [Quiver.{0} Q₀] :
    (fdRepULiftQuiverEquiv.{u, v, w, t} (k := k) (Q₀ := Q₀)).functor.Linear k where
  map_smul {_ _ _ _} := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦ rfl))

/-- Image of a wide subcategory `W ≤ fdRep k Q` across an equivalence
`E : (fdRep k Q).FullSubcategory ≌ (fdRep k Q').FullSubcategory`. -/
def wideImage {k : Type u} [Field k]
    {Q : Type v} [Quiver.{w} Q] {Q' : Type v'} [Quiver.{w'} Q']
    (W : ObjectProperty (QuiverRep.{u, v, w, t} k Q))
    (E : (fdRep.{u, v, w, t} k Q).FullSubcategory ≌ (fdRep.{u, v', w', t'} k Q').FullSubcategory) :
    ObjectProperty (QuiverRep.{u, v', w', t'} k Q') :=
  fun M ↦ ∃ hM : fdRep k Q' M, W (E.inverse.obj ⟨M, hM⟩).obj

theorem wideImage_le_fdRep {k : Type u} [Field k]
    {Q : Type v} [Quiver.{w} Q] {Q' : Type v'} [Quiver.{w'} Q']
    (W : ObjectProperty (QuiverRep.{u, v, w, t} k Q))
    (E : (fdRep.{u, v, w, t} k Q).FullSubcategory ≌ (fdRep.{u, v', w', t'} k Q').FullSubcategory) :
    wideImage W E ≤ fdRep k Q' :=
  fun _ ⟨hM, _⟩ ↦ hM

instance instIsWideWideImage {k : Type u} [Field k]
    {Q : Type v} [Quiver.{w} Q] {Q' : Type v'} [Quiver.{w'} Q']
    (W : ObjectProperty (QuiverRep.{u, v, w, t} k Q)) [IsWide W]
    (E : (fdRep.{u, v, w, t} k Q).FullSubcategory ≌ (fdRep.{u, v', w', t'} k Q').FullSubcategory) :
    IsWide (wideImage W E) := by
  have _ : E.inverse.Additive := E.inverse.additive_of_preserves_binary_products
  have h0_fd : fdRep k Q' 0 := (fdRep k Q').prop_zero
  have h0_sub : IsZero (⟨0, h0_fd⟩ : (fdRep k Q').FullSubcategory) := by
    rw [IsZero.iff_id_eq_zero]
    exact ObjectProperty.hom_ext _ ((IsZero.iff_id_eq_zero _).mp (isZero_zero _))
  have h0 : wideImage W E 0 := ⟨h0_fd,
    W.prop_of_isZero ((fdRep k Q).ι.map_isZero (E.inverse.map_isZero h0_sub))⟩
  have hiso : (wideImage W E).IsClosedUnderIsomorphisms :=
    ⟨fun {X Y} e ⟨hX, hWX⟩ ↦ by
      have hY : fdRep k Q' Y := (fdRep k Q').prop_of_iso e hX
      exact ⟨hY, W.prop_of_iso
        ((fdRep k Q).ι.mapIso (E.inverse.mapIso (ObjectProperty.isoMk _ e))) hWX⟩⟩
  have hker : (wideImage W E).IsClosedUnderKernels :=
    ⟨fun _ ⟨f, kf, hkf, ⟨hX, hWX⟩, ⟨hY, hWY⟩⟩ ↦ by
      have hKer_fd : fdRep k Q' (kernel f) :=
        (fdRep k Q').prop_of_isLimit_kernelFork (limit.isLimit (parallelPair f 0)) hX hY
      let f_sub : (⟨_, hX⟩ : (fdRep k Q').FullSubcategory) ⟶ ⟨_, hY⟩ :=
        ObjectProperty.homMk f
      have hKerIso : (kernel f_sub).obj ≅ kernel f :=
        PreservesKernel.iso (fdRep k Q').ι f_sub
      have hMapKer : E.inverse.obj (kernel f_sub) ≅ kernel (E.inverse.map f_sub) :=
        PreservesKernel.iso E.inverse f_sub
      have hAmbKer : (kernel (E.inverse.map f_sub)).obj ≅ kernel (E.inverse.map f_sub).hom :=
        PreservesKernel.iso (fdRep k Q).ι (E.inverse.map f_sub)
      have hMemKer : W (kernel (E.inverse.map f_sub).hom) :=
        W.prop_of_isLimit_kernelFork (limit.isLimit (parallelPair _ 0)) hWX hWY
      have hW_ker : wideImage W E (kernel f) :=
        ⟨hKer_fd, W.prop_of_iso
          (hAmbKer.symm ≪≫ (fdRep k Q).ι.mapIso hMapKer.symm ≪≫
            (fdRep k Q).ι.mapIso (E.inverse.mapIso (ObjectProperty.isoMk _ hKerIso)))
          hMemKer⟩
      let eIso : kernel f ≅ kf.pt :=
        (limit.isLimit (parallelPair f 0)).conePointUniqueUpToIso hkf
      exact (wideImage W E).prop_of_iso eIso hW_ker⟩
  have hcoker : (wideImage W E).IsClosedUnderCokernels :=
    ⟨fun _ ⟨f, cf, hcf, ⟨hX, hWX⟩, ⟨hY, hWY⟩⟩ ↦ by
      have hCok_fd : fdRep k Q' (cokernel f) :=
        (fdRep k Q').prop_of_isColimit_cokernelCofork (colimit.isColimit (parallelPair f 0)) hX hY
      let f_sub : (⟨_, hX⟩ : (fdRep k Q').FullSubcategory) ⟶ ⟨_, hY⟩ :=
        ObjectProperty.homMk f
      have hCokIso : (cokernel f_sub).obj ≅ cokernel f :=
        PreservesCokernel.iso (fdRep k Q').ι f_sub
      have hMapCok : E.inverse.obj (cokernel f_sub) ≅ cokernel (E.inverse.map f_sub) :=
        PreservesCokernel.iso E.inverse f_sub
      have hAmbCok : (cokernel (E.inverse.map f_sub)).obj ≅ cokernel (E.inverse.map f_sub).hom :=
        PreservesCokernel.iso (fdRep k Q).ι (E.inverse.map f_sub)
      have hMemCok : W (cokernel (E.inverse.map f_sub).hom) :=
        W.prop_of_isColimit_cokernelCofork (colimit.isColimit (parallelPair _ 0)) hWX hWY
      have hW_cok : wideImage W E (cokernel f) :=
        ⟨hCok_fd, W.prop_of_iso
          (hAmbCok.symm ≪≫ (fdRep k Q).ι.mapIso hMapCok.symm ≪≫
            (fdRep k Q).ι.mapIso (E.inverse.mapIso (ObjectProperty.isoMk _ hCokIso)))
          hMemCok⟩
      let eIso : cokernel f ≅ cf.pt :=
        (colimit.isColimit (parallelPair f 0)).coconePointUniqueUpToIso hcf
      exact (wideImage W E).prop_of_iso eIso hW_cok⟩
  have hext : (wideImage W E).IsClosedUnderExtensions :=
    ⟨fun {S} hS ⟨hA, hWA⟩ ⟨hC, hWC⟩ ↦ by
      refine ⟨(fdRep k Q').prop_X₂_of_shortExact hS hA hC, ?_⟩
      let S_fd' : ShortComplex (fdRep k Q').FullSubcategory :=
        ShortComplex.mk (X₁ := ⟨S.X₁, hA⟩)
          (X₂ := ⟨S.X₂, (fdRep k Q').prop_X₂_of_shortExact hS hA hC⟩)
          (X₃ := ⟨S.X₃, hC⟩)
          (ObjectProperty.homMk S.f) (ObjectProperty.homMk S.g) (ObjectProperty.hom_ext _ S.zero)
      have hmap : S_fd'.map (fdRep k Q').ι = S := by cases S; rfl
      have hS_fd' : S_fd'.ShortExact :=
        (ShortExact.shortExact_map_iff (fdRep k Q').ι).mp (hmap.symm ▸ hS)
      have hS_inv : (S_fd'.map E.inverse).ShortExact := hS_fd'.map_of_exact E.inverse
      have hS_amb : ((S_fd'.map E.inverse).map (fdRep k Q).ι).ShortExact :=
        (ShortExact.shortExact_map_iff (fdRep k Q).ι).mpr hS_inv
      exact W.prop_X₂_of_shortExact hS_amb hWA hWC⟩
  exact IsWide.mk' (wideImage W E) h0

/-- Forward functor `W.FullSubcategory ⥤ (wideImage W E).FullSubcategory`. -/
noncomputable def wideImageFunctor {k : Type u} [Field k]
    {Q : Type v} [Quiver.{w} Q] {Q' : Type v'} [Quiver.{w'} Q']
    {W : ObjectProperty (QuiverRep.{u, v, w, t} k Q)} [IsWide W]
    (hW : W ≤ fdRep k Q)
    (E : (fdRep.{u, v, w, t} k Q).FullSubcategory ≌ (fdRep.{u, v', w', t'} k Q').FullSubcategory) :
    W.FullSubcategory ⥤ (wideImage W E).FullSubcategory where
  obj X :=
    ⟨(E.functor.obj ⟨X.obj, hW X.obj X.property⟩).obj,
      ⟨(E.functor.obj ⟨X.obj, hW X.obj X.property⟩).property, by
        let eIso : X.obj ≅ (E.inverse.obj (E.functor.obj ⟨X.obj, hW X.obj X.property⟩)).obj :=
          (fdRep k Q).ι.mapIso (E.unitIso.app ⟨X.obj, hW X.obj X.property⟩)
        exact W.prop_of_iso eIso X.property⟩⟩
  map {X Y} f := ObjectProperty.homMk
    (E.functor.map (ObjectProperty.homMk (X := ⟨X.obj, hW X.obj X.property⟩)
      (Y := ⟨Y.obj, hW Y.obj Y.property⟩) f.hom)).hom
  map_id X := ObjectProperty.hom_ext _
    (congrArg (fun m ↦ m.hom) (E.functor.map_id ⟨X.obj, hW X.obj X.property⟩))
  map_comp {X Y Z} f g := by
    apply ObjectProperty.hom_ext
    have := E.functor.map_comp
      (ObjectProperty.homMk (X := ⟨X.obj, hW X.obj X.property⟩)
        (Y := ⟨Y.obj, hW Y.obj Y.property⟩) f.hom)
      (ObjectProperty.homMk (X := ⟨Y.obj, hW Y.obj Y.property⟩)
        (Y := ⟨Z.obj, hW Z.obj Z.property⟩) g.hom)
    exact congrArg (fun m ↦ m.hom) this

instance instIsEquivalenceWideImageFunctor {k : Type u} [Field k]
    {Q : Type v} [Quiver.{w} Q] {Q' : Type v'} [Quiver.{w'} Q']
    {W : ObjectProperty (QuiverRep.{u, v, w, t} k Q)} [IsWide W]
    (hW : W ≤ fdRep k Q)
    (E : (fdRep.{u, v, w, t} k Q).FullSubcategory ≌ (fdRep.{u, v', w', t'} k Q').FullSubcategory) :
    (wideImageFunctor hW E).IsEquivalence := by
  let F := wideImageFunctor hW E
  have hFF : F.FullyFaithful :=
    { preimage := fun {X Y} g ↦ ObjectProperty.homMk
        (E.functor.preimage (ObjectProperty.homMk g.hom)).hom
      map_preimage := fun {X Y} g ↦ ObjectProperty.hom_ext _
        (congrArg (fun m ↦ m.hom) (E.functor.map_preimage (ObjectProperty.homMk g.hom)))
      preimage_map := fun {X Y} f ↦ by
        apply ObjectProperty.hom_ext
        have h1 : ObjectProperty.homMk
            (X := E.functor.obj ⟨X.obj, hW X.obj X.property⟩)
            (Y := E.functor.obj ⟨Y.obj, hW Y.obj Y.property⟩) (F.map f).hom =
            E.functor.map (ObjectProperty.homMk f.hom) :=
          ObjectProperty.hom_ext _ rfl
        change (E.functor.preimage (ObjectProperty.homMk (F.map f).hom)).hom = f.hom
        rw [h1, E.functor.preimage_map]
        rfl }
  have _ : F.Full := hFF.full
  have _ : F.Faithful := hFF.faithful
  have _ : F.EssSurj :=
    { mem_essImage := fun Y ↦ by
        obtain ⟨hY_fd, hWY⟩ := Y.property
        let X : W.FullSubcategory := ⟨(E.inverse.obj ⟨Y.obj, hY_fd⟩).obj, hWY⟩
        have hIso : (F.obj X).obj ≅ Y.obj :=
          (fdRep k Q').ι.mapIso (E.counitIso.app ⟨Y.obj, hY_fd⟩)
        exact ⟨X, ⟨ObjectProperty.isoMk _ hIso⟩⟩ }
  exact {}

/-- `k`-linear categorical equivalence `W.FullSubcategory ≌ (wideImage W E).FullSubcategory`. -/
noncomputable def wideImageEquiv {k : Type u} [Field k]
    {Q : Type v} [Quiver.{w} Q] {Q' : Type v'} [Quiver.{w'} Q']
    {W : ObjectProperty (QuiverRep.{u, v, w, t} k Q)} [IsWide W]
    (hW : W ≤ fdRep k Q)
    (E : (fdRep.{u, v, w, t} k Q).FullSubcategory ≌ (fdRep.{u, v', w', t'} k Q').FullSubcategory) :
    W.FullSubcategory ≌ (wideImage W E).FullSubcategory :=
  (wideImageFunctor hW E).asEquivalence

instance instAdditiveWideImageFunctor {k : Type u} [Field k]
    {Q : Type v} [Quiver.{w} Q] {Q' : Type v'} [Quiver.{w'} Q']
    {W : ObjectProperty (QuiverRep.{u, v, w, t} k Q)} [IsWide W]
    (hW : W ≤ fdRep k Q)
    (E : (fdRep.{u, v, w, t} k Q).FullSubcategory ≌ (fdRep.{u, v', w', t'} k Q').FullSubcategory) :
    (wideImageFunctor hW E).Additive :=
  (wideImageFunctor hW E).additive_of_preserves_binary_products

instance instLinearWideImageFunctor {k : Type u} [Field k]
    {Q : Type v} [Quiver.{w} Q] {Q' : Type v'} [Quiver.{w'} Q']
    {W : ObjectProperty (QuiverRep.{u, v, w, t} k Q)} [IsWide W]
    (hW : W ≤ fdRep k Q)
    (E : (fdRep.{u, v, w, t} k Q).FullSubcategory ≌ (fdRep.{u, v', w', t'} k Q').FullSubcategory)
    [E.functor.Linear k] :
    (wideImageFunctor hW E).Linear k where
  map_smul {X Y f c} := ObjectProperty.hom_ext _
    (congrArg (fun m ↦ m.hom) (Functor.map_smul E.functor c
      (ObjectProperty.homMk (X := ⟨X.obj, hW X.obj X.property⟩)
        (Y := ⟨Y.obj, hW Y.obj Y.property⟩) f.hom)))

instance instLinearWideImageEquivFunctor {k : Type u} [Field k]
    {Q : Type v} [Quiver.{w} Q] {Q' : Type v'} [Quiver.{w'} Q']
    {W : ObjectProperty (QuiverRep.{u, v, w, t} k Q)} [IsWide W]
    (hW : W ≤ fdRep k Q)
    (E : (fdRep.{u, v, w, t} k Q).FullSubcategory ≌ (fdRep.{u, v', w', t'} k Q').FullSubcategory)
    [E.functor.Linear k] :
    (wideImageEquiv hW E).functor.Linear k :=
  instLinearWideImageFunctor hW E

end PolymorphicLift

end TauCeti.QuiverRep
