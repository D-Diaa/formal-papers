module

public import PaperLib.CategoryTheory.ModularTensorExtension.AffineSl2Modularity
public import PaperLib.CategoryTheory.ModularTensorExtension.DeligneProduct
public import PaperLib.CategoryTheory.ModularTensorExtension.FusionSubcategory
public import PaperLib.CategoryTheory.ModularTensorExtension.RibbonSemisimplify

import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Modular Realization Closure Under the Categorical Deligne Product

Establishes closure of categorical modular realizations (`IsModularRealization`,
`HasModularRealization`, and `ExistsModularRealization`) under `ModularFusionRing.deligneProd` on
`DeligneTensorProd ℂ C₁ C₂`, via the split-generator family `deligneGen e₁ e₂`, and provides
concrete non-degenerate witnesses for $\mathrm{Sem} \boxtimes \overline{\mathrm{Sem}}$ and
$\mathrm{Fib} \boxtimes \mathrm{Sem}$ under standard Lean axioms.

## Main declarations

- `CategoryTheory.deligneGen`, `CategoryTheory.isSplitGeneratorFamily_deligneGen`: finite split
  generator family of embedded pairs `(e₁ p₁).repr ⊠ (e₂ p₂).repr` in `DeligneTensorProd ℂ C₁ C₂`.
- `CategoryTheory.deligneUnitIso`, `CategoryTheory.finDim_deligneUnit`: unit isomorphism and
  finite-dimensionality of `End (𝟙_ (DeligneTensorProd ℂ C₁ C₂))`.
- `CategoryTheory.IsModularRealization.deligneProd`,
  `CategoryTheory.HasModularRealization.deligneProd`,
  `CategoryTheory.ExistsModularRealization.deligneProd`: closure of categorical modular
  realizations under `ModularFusionRing.deligneProd`.
- `CategoryTheory.existsModularRealization_semion_deligneProd_semion_rev`,
  `CategoryTheory.existsModularRealization_fibonacci_deligneProd_semion`: concrete
  non-degenerate witnesses under standard Lean axioms.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory ExactPairing
open scoped TensorProduct

namespace CategoryTheory

/-! ### Split Generator Family, Modular Realization Closure, and Concrete Witnesses -/

section ModularClosure

variable {I₁ I₂ : Type}
variable {C₁ C₂ : Type 1} [Category.{0} C₁] [Category.{0} C₂]
variable [Abelian C₁] [Abelian C₂] [Linear ℂ C₁] [Linear ℂ C₂]
variable [TauCeti.IsFiniteSemisimpleCategory C₁] [TauCeti.IsFiniteSemisimpleCategory C₂]
variable [MonoidalCategory C₁] [MonoidalCategory C₂]
variable [MonoidalPreadditive C₁] [MonoidalPreadditive C₂]
variable [MonoidalLinear ℂ C₁] [MonoidalLinear ℂ C₂]
variable [RigidCategory C₁] [RigidCategory C₂]
variable [Simple (𝟙_ C₁)] [Simple (𝟙_ C₂)]
variable [FiniteDimensional ℂ (𝟙_ C₁ ⟶ 𝟙_ C₁)] [FiniteDimensional ℂ (𝟙_ C₂ ⟶ 𝟙_ C₂)]

private theorem finiteDimensional_end_of_simple {C : Type 1} [Category.{0} C] [Abelian C]
    [Linear ℂ C] [TauCeti.IsFiniteSemisimpleCategory C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [Simple (𝟙_ C)] [FiniteDimensional ℂ (𝟙_ C ⟶ 𝟙_ C)] (S : C) :
    FiniteDimensional ℂ (S ⟶ S) := by
  let e₁ : (S ⟶ S) ≃ₗ[ℂ] (𝟙_ C ⊗ S ⟶ S) :=
    { toFun := ((λ_ S).hom ≫ ·), invFun := ((λ_ S).inv ≫ ·)
      map_add' := fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _
      map_smul' := fun _ _ ↦ Linear.comp_smul _ _ _ _ _ _
      left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp }
  let e₂ := TauCeti.tensorRightHomLinearEquiv ℂ (𝟙_ C) S Sᘁ S
  obtain ⟨ι, hι, f, hf, hbf, ⟨d⟩⟩ :=
    TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples (S ⊗ Sᘁ)
  let _ := hι; let _ := hf; let _ := hbf
  let e₃ : (𝟙_ C ⟶ S ⊗ Sᘁ) ≃ₗ[ℂ] (∀ a : ι, 𝟙_ C ⟶ f a) :=
    { toFun := fun g a ↦ g ≫ d.hom ≫ biproduct.π f a
      invFun := fun h ↦ biproduct.lift h ≫ d.inv
      map_add' := fun _ _ ↦ by ext a; simp
      map_smul' := fun _ _ ↦ by ext a; simp
      left_inv := fun g ↦ by rw [← cancel_mono d.hom]; apply biproduct.hom_ext; intro a; simp
      right_inv := fun h ↦ by ext a; simp }
  have hfin (a : ι) : FiniteDimensional ℂ (𝟙_ C ⟶ f a) := by
    by_cases hiso : Nonempty (𝟙_ C ≅ f a)
    · obtain ⟨iso⟩ := hiso
      exact Module.Finite.equiv
        ({ toFun := (· ≫ iso.hom), invFun := (· ≫ iso.inv)
           map_add' := fun _ _ ↦ Preadditive.add_comp _ _ _ _ _ _
           map_smul' := fun _ _ ↦ Linear.smul_comp _ _ _ _ _ _
           left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp } :
          (𝟙_ C ⟶ 𝟙_ C) ≃ₗ[ℂ] (𝟙_ C ⟶ f a))
    · have _ : Subsingleton (𝟙_ C ⟶ f a) := ⟨fun g₁ g₂ ↦ by
        have h0 : ∀ g : 𝟙_ C ⟶ f a, g = 0 := fun g ↦ by
          by_contra hne; have : IsIso g := isIso_of_hom_simple hne; exact hiso ⟨asIso g⟩
        rw [h0 g₁, h0 g₂]⟩
      infer_instance
  let _ := hfin
  exact Module.Finite.equiv ((e₁.trans e₂).trans e₃).symm

/-- Generating family `deligneGen e₁ e₂ (p₁, p₂)` in `DeligneTensorProd ℂ C₁ C₂` given by the
embedded external pairs `(e₁ p₁).repr ⊠ (e₂ p₂).repr`. -/
def deligneGen (e₁ : I₁ ≃ TauCeti.SimpleClasses C₁) (e₂ : I₂ ≃ TauCeti.SimpleClasses C₂)
    (p : I₁ × I₂) : DeligneTensorProd ℂ C₁ C₂ :=
  (Mat_.embedding (TensorProdCat ℂ C₁ C₂)).obj ⟨(e₁ p.1).repr, (e₂ p.2).repr⟩

private def embeddingPairBiproductIso {α β : Type} [Fintype α] [Fintype β]
    {A : C₁} {B : C₂} {f : α → C₁} {g : β → C₂} [HasBiproduct f] [HasBiproduct g]
    (d₁ : A ≅ ⨁ f) (d₂ : B ≅ ⨁ g) :
    (Mat_.embedding (TensorProdCat ℂ C₁ C₂)).obj ⟨A, B⟩ ≅
      ⨁ fun p : α × β ↦ (Mat_.embedding (TensorProdCat ℂ C₁ C₂)).obj ⟨f p.1, g p.2⟩ := by
  classical
  let E := Mat_.embedding (TensorProdCat ℂ C₁ C₂)
  refine
    { hom := biproduct.lift fun p : α × β ↦
        E.map (TensorProdCat.tmulHom (X := ⟨A, B⟩) (Y := ⟨f p.1, g p.2⟩)
          (d₁.hom ≫ biproduct.π f p.1) (d₂.hom ≫ biproduct.π g p.2))
      inv := biproduct.desc fun p : α × β ↦
        E.map (TensorProdCat.tmulHom (X := ⟨f p.1, g p.2⟩) (Y := ⟨A, B⟩)
          (biproduct.ι f p.1 ≫ d₁.inv) (biproduct.ι g p.2 ≫ d₂.inv))
      hom_inv_id := by
        rw [biproduct.lift_desc]
        have hsum :
            (∑ p : α × β,
                E.map (TensorProdCat.tmulHom (X := ⟨A, B⟩) (Y := ⟨f p.1, g p.2⟩)
                  (d₁.hom ≫ biproduct.π f p.1) (d₂.hom ≫ biproduct.π g p.2)) ≫
                E.map (TensorProdCat.tmulHom (X := ⟨f p.1, g p.2⟩) (Y := ⟨A, B⟩)
                  (biproduct.ι f p.1 ≫ d₁.inv) (biproduct.ι g p.2 ≫ d₂.inv))) =
              E.map (TensorProdCat.tmulHom (X := ⟨A, B⟩) (Y := ⟨A, B⟩)
                (∑ a : α, d₁.hom ≫ biproduct.π f a ≫ biproduct.ι f a ≫ d₁.inv)
                (∑ b : β, d₂.hom ≫ biproduct.π g b ≫ biproduct.ι g b ≫ d₂.inv)) := by
          simp only [← E.map_comp, TensorProdCat.tmul_comp_tmul, Category.assoc, ← E.map_sum]
          congr 1
          change ∑ p : α × β,
              (d₁.hom ≫ biproduct.π f p.1 ≫ biproduct.ι f p.1 ≫ d₁.inv) ⊗ₜ[ℂ]
                (d₂.hom ≫ biproduct.π g p.2 ≫ biproduct.ι g p.2 ≫ d₂.inv) =
            (∑ a : α, d₁.hom ≫ biproduct.π f a ≫ biproduct.ι f a ≫ d₁.inv) ⊗ₜ[ℂ]
              (∑ b : β, d₂.hom ≫ biproduct.π g b ≫ biproduct.ι g b ≫ d₂.inv)
          rw [Fintype.sum_prod_type, TensorProduct.sum_tmul]
          exact Finset.sum_congr rfl fun a _ ↦
            (TensorProduct.tmul_sum (d₁.hom ≫ biproduct.π f a ≫ biproduct.ι f a ≫ d₁.inv)
              Finset.univ (fun b : β ↦ d₂.hom ≫ biproduct.π g b ≫ biproduct.ι g b ≫ d₂.inv)).symm
        rw [hsum]
        have h1 : (∑ a : α, d₁.hom ≫ biproduct.π f a ≫ biproduct.ι f a ≫ d₁.inv) = 𝟙 A := by
          simp only [← Category.assoc]; rw [← Preadditive.sum_comp]
          simp only [Category.assoc, ← Preadditive.comp_sum, biproduct.total, Category.comp_id,
            Iso.hom_inv_id]
        have h2 : (∑ b : β, d₂.hom ≫ biproduct.π g b ≫ biproduct.ι g b ≫ d₂.inv) = 𝟙 B := by
          simp only [← Category.assoc]; rw [← Preadditive.sum_comp]
          simp only [Category.assoc, ← Preadditive.comp_sum, biproduct.total, Category.comp_id,
            Iso.hom_inv_id]
        rw [h1, h2, ← TensorProdCat.id_eq_tmul, E.map_id]
      inv_hom_id := by
        apply biproduct.hom_ext'; rintro ⟨a₁, b₁⟩; apply biproduct.hom_ext; rintro ⟨a₂, b₂⟩
        simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, ← E.map_comp,
          TensorProdCat.tmul_comp_tmul, Category.comp_id]
        rw [d₁.inv_hom_id_assoc, d₂.inv_hom_id_assoc]
        by_cases h1 : a₁ = a₂
        · subst h1
          by_cases h2 : b₁ = b₂
          · subst h2
            rw [biproduct.ι_π_self, biproduct.ι_π_self, biproduct.ι_π_self,
              ← TensorProdCat.id_eq_tmul, E.map_id]
          · have hne : (a₁, b₁) ≠ (a₁, b₂) := fun h ↦ h2 (Prod.mk.inj h).2
            rw [biproduct.ι_π_ne _ h2, biproduct.ι_π_ne _ hne, TensorProdCat.tmulHom_zero,
              E.map_zero]
        · have hne : (a₁, b₁) ≠ (a₂, b₂) := fun h ↦ h1 (Prod.mk.inj h).1
          rw [biproduct.ι_π_ne _ h1, biproduct.ι_π_ne _ hne, TensorProdCat.zero_tmulHom,
            E.map_zero] }

/-- `deligneGen e₁ e₂` is a finite split generator family for `DeligneTensorProd ℂ C₁ C₂`. -/
theorem isSplitGeneratorFamily_deligneGen
    (e₁ : I₁ ≃ TauCeti.SimpleClasses C₁) (e₂ : I₂ ≃ TauCeti.SimpleClasses C₂) :
    IsSplitGeneratorFamily (deligneGen e₁ e₂) := by
  classical
  let E := Mat_.embedding (TensorProdCat ℂ C₁ C₂)
  have hfin₁ (i : I₁) : FiniteDimensional ℂ ((e₁ i).repr ⟶ (e₁ i).repr) :=
    finiteDimensional_end_of_simple (e₁ i).repr
  have hfin₂ (j : I₂) : FiniteDimensional ℂ ((e₂ j).repr ⟶ (e₂ j).repr) :=
    finiteDimensional_end_of_simple (e₂ j).repr
  refine ⟨fun p q hpq f ↦ ?_, fun p f ↦ ?_, fun p h0 ↦ ?_, fun M ↦ ?_⟩
  · ext ⟨⟩ ⟨⟩
    have hcases : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
      by_contra h; push Not at h; exact hpq (Prod.ext h.1 h.2)
    have hzero : ∀ g : (⟨(e₁ p.1).repr, (e₂ p.2).repr⟩ : TensorProdCat ℂ C₁ C₂) ⟶
        ⟨(e₁ q.1).repr, (e₂ q.2).repr⟩, g = 0 := fun g ↦ by
      induction g using TensorProduct.inductionOn with
      | add x y hx hy => rw [hx, hy, add_zero]
      | tmul g₁ g₂ =>
        rcases hcases with h1 | h2
        · have hg₁ : g₁ = 0 := by
            by_contra hne
            have hcl := TauCeti.SimpleClasses.classOf_eq_iff_exists_ne_zero.mpr ⟨g₁, hne⟩
            rw [TauCeti.SimpleClasses.classOf_repr, TauCeti.SimpleClasses.classOf_repr] at hcl
            exact h1 (e₁.injective hcl)
          rw [hg₁, TensorProduct.zero_tmul]
        · have hg₂ : g₂ = 0 := by
            by_contra hne
            have hcl := TauCeti.SimpleClasses.classOf_eq_iff_exists_ne_zero.mpr ⟨g₂, hne⟩
            rw [TauCeti.SimpleClasses.classOf_repr, TauCeti.SimpleClasses.classOf_repr] at hcl
            exact h2 (e₂.injective hcl)
          rw [hg₂, TensorProduct.tmul_zero]
    exact hzero (f PUnit.unit PUnit.unit)
  · let _ := hfin₁ p.1; let _ := hfin₂ p.2
    have hspan : ∀ g : (⟨(e₁ p.1).repr, (e₂ p.2).repr⟩ : TensorProdCat ℂ C₁ C₂) ⟶
        ⟨(e₁ p.1).repr, (e₂ p.2).repr⟩, ∃ c : ℂ, g = c • 𝟙 _ := fun g ↦ by
      induction g using TensorProduct.inductionOn with
      | add x y hx hy =>
        rcases hx with ⟨c₁, rfl⟩; rcases hy with ⟨c₂, rfl⟩
        exact ⟨c₁ + c₂, (add_smul c₁ c₂ _).symm⟩
      | tmul g₁ g₂ =>
        obtain ⟨c₁, hc₁⟩ := endomorphism_simple_eq_smul_id (𝕜 := ℂ) g₁
        obtain ⟨c₂, hc₂⟩ := endomorphism_simple_eq_smul_id (𝕜 := ℂ) g₂
        refine ⟨c₁ * c₂, ?_⟩; rw [← hc₁, ← hc₂]
        change TensorProdCat.tmulHom (X := ⟨(e₁ p.1).repr, (e₂ p.2).repr⟩)
            (Y := ⟨(e₁ p.1).repr, (e₂ p.2).repr⟩)
            (c₁ • 𝟙 (e₁ p.1).repr) (c₂ • 𝟙 (e₂ p.2).repr) =
          (c₁ * c₂) • 𝟙 (⟨(e₁ p.1).repr, (e₂ p.2).repr⟩ : TensorProdCat ℂ C₁ C₂)
        rw [TensorProdCat.smul_tmulHom, TensorProdCat.tmulHom_smul, smul_smul,
          TensorProdCat.id_eq_tmul]
    obtain ⟨c, hc⟩ := hspan (f PUnit.unit PUnit.unit)
    refine ⟨c, ?_⟩
    have hsm : (c • 𝟙 (deligneGen e₁ e₂ p)) PUnit.unit PUnit.unit =
        c • 𝟙 (⟨(e₁ p.1).repr, (e₂ p.2).repr⟩ : TensorProdCat ℂ C₁ C₂) := by
      have h1 := Mat_.smul_apply c (𝟙 (deligneGen e₁ e₂ p)) PUnit.unit PUnit.unit
      have h2 := Mat_.id_apply_self (deligneGen e₁ e₂ p) PUnit.unit
      exact h1.trans (congrArg (c • ·) h2)
    ext ⟨⟩ ⟨⟩
    exact hc.trans hsm.symm
  · let _ := hfin₁ p.1; let _ := hfin₂ p.2
    let φ₁ : ((e₁ p.1).repr ⟶ (e₁ p.1).repr) →ₗ[ℂ] ℂ :=
      ⟨⟨fun g ↦ TauCeti.endAlgEquivOfSimple ℂ (e₁ p.1).repr (End.of g),
        fun a b ↦ map_add (TauCeti.endAlgEquivOfSimple ℂ (e₁ p.1).repr) (End.of a) (End.of b)⟩,
        fun r a ↦ map_smul (TauCeti.endAlgEquivOfSimple ℂ (e₁ p.1).repr) r (End.of a)⟩
    let φ₂ : ((e₂ p.2).repr ⟶ (e₂ p.2).repr) →ₗ[ℂ] ℂ :=
      ⟨⟨fun g ↦ TauCeti.endAlgEquivOfSimple ℂ (e₂ p.2).repr (End.of g),
        fun a b ↦ map_add (TauCeti.endAlgEquivOfSimple ℂ (e₂ p.2).repr) (End.of a) (End.of b)⟩,
        fun r a ↦ map_smul (TauCeti.endAlgEquivOfSimple ℂ (e₂ p.2).repr) r (End.of a)⟩
    let φ : (((e₁ p.1).repr ⟶ (e₁ p.1).repr) ⊗[ℂ] ((e₂ p.2).repr ⟶ (e₂ p.2).repr)) →ₗ[ℂ] ℂ :=
      (TensorProduct.lid ℂ ℂ).toLinearMap.comp (TensorProduct.map φ₁ φ₂)
    have h1 : φ (𝟙 (⟨(e₁ p.1).repr, (e₂ p.2).repr⟩ : TensorProdCat ℂ C₁ C₂)) = 1 := by
      change (TauCeti.endAlgEquivOfSimple ℂ (e₁ p.1).repr 1) *
        (TauCeti.endAlgEquivOfSimple ℂ (e₂ p.2).repr 1) = 1
      rw [map_one, map_one, mul_one]
    have h0' : (𝟙 (⟨(e₁ p.1).repr, (e₂ p.2).repr⟩ : TensorProdCat ℂ C₁ C₂)) = 0 :=
      (Mat_.id_apply_self (deligneGen e₁ e₂ p) PUnit.unit).symm.trans
        (congrFun (congrFun h0 PUnit.unit) PUnit.unit)
    rw [h0', map_zero] at h1; exact zero_ne_one h1
  · have hpair (X : TensorProdCat ℂ C₁ C₂) :
        ∃ (κ : Type) (_ : Fintype κ) (c : κ → I₁ × I₂),
          Nonempty (E.obj X ≅ ⨁ fun r ↦ deligneGen e₁ e₂ (c r)) := by
      have : HasFiniteBiproducts C₁ := Abelian.hasFiniteBiproducts
      have : HasFiniteBiproducts C₂ := Abelian.hasFiniteBiproducts
      obtain ⟨α, hα, f, hf, hbf, ⟨d₁⟩⟩ :=
        TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples X.fst
      obtain ⟨β, hβ, g, hg, hbg, ⟨d₂⟩⟩ :=
        TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples X.snd
      let _ := hα; let _ := hβ; let _ := hf; let _ := hg; let _ := hbf; let _ := hbg
      let c₁ : α → I₁ := fun a ↦ e₁.symm (TauCeti.SimpleClasses.classOf (f a))
      let c₂ : β → I₂ := fun b ↦ e₂.symm (TauCeti.SimpleClasses.classOf (g b))
      let d₁' : X.fst ≅ ⨁ fun a ↦ (e₁ (c₁ a)).repr := d₁ ≪≫ biproduct.mapIso fun a ↦
        (TauCeti.SimpleClasses.classOfReprIso (f a)).symm ≪≫
          eqToIso (congrArg TauCeti.SimpleClasses.repr (e₁.apply_symm_apply _).symm)
      let d₂' : X.snd ≅ ⨁ fun b ↦ (e₂ (c₂ b)).repr := d₂ ≪≫ biproduct.mapIso fun b ↦
        (TauCeti.SimpleClasses.classOfReprIso (g b)).symm ≪≫
          eqToIso (congrArg TauCeti.SimpleClasses.repr (e₂.apply_symm_apply _).symm)
      exact ⟨α × β, inferInstance, fun p ↦ (c₁ p.1, c₂ p.2), ⟨embeddingPairBiproductIso d₁' d₂'⟩⟩
    choose κ hκ c hIso using fun j : M.ι ↦ hpair (M.X j)
    let _ := hκ
    exact ⟨Σ j : M.ι, κ j, inferInstance, fun p ↦ c p.1 p.2,
      ⟨Mat_.isoBiproductEmbedding M ≪≫ biproduct.mapIso (fun j ↦ (hIso j).some) ≪≫
        biproductBiproductIso κ (fun j r ↦ deligneGen e₁ e₂ (c j r))⟩⟩

omit [TauCeti.IsFiniteSemisimpleCategory C₁] [TauCeti.IsFiniteSemisimpleCategory C₂]
  [RigidCategory C₁] [RigidCategory C₂] in
private lemma endAlgEquivOfSimple_deligneUnit
    [Abelian (DeligneTensorProd ℂ C₁ C₂)] [Simple (𝟙_ (DeligneTensorProd ℂ C₁ C₂))]
    [FiniteDimensional ℂ (𝟙_ (DeligneTensorProd ℂ C₁ C₂) ⟶ 𝟙_ (DeligneTensorProd ℂ C₁ C₂))]
    (u₁ : 𝟙_ C₁ ⟶ 𝟙_ C₁) (u₂ : 𝟙_ C₂ ⟶ 𝟙_ C₂) :
    TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (DeligneTensorProd ℂ C₁ C₂))
        (End.of ((Mat_.embeddingUnitIso (C := TensorProdCat ℂ C₁ C₂)).hom ≫
          (Mat_.embedding (TensorProdCat ℂ C₁ C₂)).map
            (TensorProdCat.tmulHom (X := 𝟙_ _) (Y := 𝟙_ _) u₁ u₂) ≫
          (Mat_.embeddingUnitIso (C := TensorProdCat ℂ C₁ C₂)).inv)) =
      TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C₁) (End.of u₁) *
        TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C₂) (End.of u₂) := by
  rw [TauCeti.endAlgEquivOfSimple_apply_eq_iff]
  set c₁ := TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C₁) (End.of u₁)
  set c₂ := TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C₂) (End.of u₂)
  have h1 : u₁ = c₁ • 𝟙 (𝟙_ C₁) := (TauCeti.endAlgEquivOfSimple_smul_id (k := ℂ) (End.of u₁)).symm
  have h2 : u₂ = c₂ • 𝟙 (𝟙_ C₂) := (TauCeti.endAlgEquivOfSimple_smul_id (k := ℂ) (End.of u₂)).symm
  change (Mat_.embeddingUnitIso (C := TensorProdCat ℂ C₁ C₂)).hom ≫
      (Mat_.embedding (TensorProdCat ℂ C₁ C₂)).map
        (TensorProdCat.tmulHom (X := 𝟙_ _) (Y := 𝟙_ _) u₁ u₂) ≫
      (Mat_.embeddingUnitIso (C := TensorProdCat ℂ C₁ C₂)).inv = (c₁ * c₂) • 𝟙 _
  rw [h1, h2, TensorProdCat.smul_tmulHom, TensorProdCat.tmulHom_smul, smul_smul]
  have hid : TensorProdCat.tmulHom (X := 𝟙_ (TensorProdCat ℂ C₁ C₂))
      (Y := 𝟙_ (TensorProdCat ℂ C₁ C₂)) (𝟙 (𝟙_ C₁)) (𝟙 (𝟙_ C₂)) =
      𝟙 (𝟙_ (TensorProdCat ℂ C₁ C₂)) := rfl
  rw [hid, Functor.map_smul, Functor.map_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Iso.hom_inv_id]

section ModularRealizationClosure

variable [BraidedCategory C₁] [BraidedCategory C₂]
variable [TauCeti.PivotalCategory C₁] [TauCeti.PivotalCategory C₂]
variable [TauCeti.SphericalCategory C₁] [TauCeti.SphericalCategory C₂]
variable [TauCeti.BalancedCategory C₁] [TauCeti.BalancedCategory C₂]
variable [TauCeti.RibbonCategory C₁] [TauCeti.RibbonCategory C₂]

/-- Canonical unit isomorphism `deligneGen e₁ e₂ (M₁.unit, M₂.unit) ≅ 𝟙_ (DeligneTensorProd ℂ
C₁ C₂)` induced by modular realizations of `M₁` and `M₂`. -/
def deligneUnitIso [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    {M₁ : ModularFusionRing I₁} {M₂ : ModularFusionRing I₂}
    {e₁ : I₁ ≃ TauCeti.SimpleClasses C₁} {e₂ : I₂ ≃ TauCeti.SimpleClasses C₂}
    (h₁ : IsModularRealization M₁ C₁ e₁) (h₂ : IsModularRealization M₂ C₂ e₂) :
    deligneGen e₁ e₂ (M₁.unit, M₂.unit) ≅ 𝟙_ (DeligneTensorProd ℂ C₁ C₂) :=
  (Mat_.embedding (TensorProdCat ℂ C₁ C₂)).mapIso
    (TensorProdCat.isoMk
      ((eqToIso (congrArg TauCeti.SimpleClasses.repr h₁.map_unit)) ≪≫
        TauCeti.SimpleClasses.classOfReprIso (𝟙_ C₁))
      ((eqToIso (congrArg TauCeti.SimpleClasses.repr h₂.map_unit)) ≪≫
        TauCeti.SimpleClasses.classOfReprIso (𝟙_ C₂))) ≪≫
  (Mat_.embeddingUnitIso (C := TensorProdCat ℂ C₁ C₂)).symm

/-- Finite-dimensionality of `End (𝟙_ (DeligneTensorProd ℂ C₁ C₂))` from modular realizations of
`M₁` and `M₂`. -/
theorem finDim_deligneUnit [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    {M₁ : ModularFusionRing I₁} {M₂ : ModularFusionRing I₂}
    {e₁ : I₁ ≃ TauCeti.SimpleClasses C₁} {e₂ : I₂ ≃ TauCeti.SimpleClasses C₂}
    (h₁ : IsModularRealization M₁ C₁ e₁) (h₂ : IsModularRealization M₂ C₂ e₂) :
    FiniteDimensional ℂ (𝟙_ (DeligneTensorProd ℂ C₁ C₂) ⟶ 𝟙_ (DeligneTensorProd ℂ C₁ C₂)) := by
  have _ := (isSplitGeneratorFamily_deligneGen e₁ e₂).finDim_hom (M₁.unit, M₂.unit)
    (𝟙_ (DeligneTensorProd ℂ C₁ C₂))
  let u := deligneUnitIso h₁ h₂
  exact Module.Finite.equiv
    ({ toFun := (u.inv ≫ ·), invFun := (u.hom ≫ ·)
       map_add' := fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _
       map_smul' := fun _ _ ↦ Linear.comp_smul _ _ _ _ _ _
       left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp } :
      (deligneGen e₁ e₂ (M₁.unit, M₂.unit) ⟶ 𝟙_ (DeligneTensorProd ℂ C₁ C₂)) ≃ₗ[ℂ]
        (𝟙_ (DeligneTensorProd ℂ C₁ C₂) ⟶ 𝟙_ (DeligneTensorProd ℂ C₁ C₂)))

/-- Categorical modular realization of `M₁.deligneProd M₂` on `DeligneTensorProd ℂ C₁ C₂`. -/
theorem IsModularRealization.deligneProd [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    {M₁ : ModularFusionRing I₁} {M₂ : ModularFusionRing I₂}
    {e₁ : I₁ ≃ TauCeti.SimpleClasses C₁} {e₂ : I₂ ≃ TauCeti.SimpleClasses C₂}
    (h₁ : IsModularRealization M₁ C₁ e₁) (h₂ : IsModularRealization M₂ C₂ e₂) :
    let hGen := isSplitGeneratorFamily_deligneGen e₁ e₂
    let _ : Abelian (DeligneTensorProd ℂ C₁ C₂) := abelianOfSplitGenerators hGen
    let _ : TauCeti.IsFiniteSemisimpleCategory (DeligneTensorProd ℂ C₁ C₂) :=
      isFiniteSemisimple_of_splitGenerators hGen
    let _ : Simple (𝟙_ (DeligneTensorProd ℂ C₁ C₂)) :=
      let _ := simple_of_splitGenerators hGen (M₁.unit, M₂.unit)
      Simple.of_iso (deligneUnitIso h₁ h₂).symm
    let _ : FiniteDimensional ℂ (𝟙_ (DeligneTensorProd ℂ C₁ C₂) ⟶ 𝟙_ (DeligneTensorProd ℂ C₁ C₂)) :=
      finDim_deligneUnit h₁ h₂
    IsModularRealization (M₁.deligneProd M₂) (DeligneTensorProd ℂ C₁ C₂)
      (simpleClassesEquivOfSplitGenerators hGen) := by
  classical
  dsimp only
  let hGen := isSplitGeneratorFamily_deligneGen e₁ e₂
  let _ : Abelian (DeligneTensorProd ℂ C₁ C₂) := abelianOfSplitGenerators hGen
  let _ : TauCeti.IsFiniteSemisimpleCategory (DeligneTensorProd ℂ C₁ C₂) :=
    isFiniteSemisimple_of_splitGenerators hGen
  let _ : ∀ p, Simple (deligneGen e₁ e₂ p) := simple_of_splitGenerators hGen
  let E := Mat_.embedding (TensorProdCat ℂ C₁ C₂)
  let _ : Simple (𝟙_ (DeligneTensorProd ℂ C₁ C₂)) := Simple.of_iso (deligneUnitIso h₁ h₂).symm
  let _ : FiniteDimensional ℂ (𝟙_ (DeligneTensorProd ℂ C₁ C₂) ⟶ 𝟙_ (DeligneTensorProd ℂ C₁ C₂)) :=
    finDim_deligneUnit h₁ h₂
  let e := simpleClassesEquivOfSplitGenerators hGen
  let hrepr (p : I₁ × I₂) : (e p).repr ≅ deligneGen e₁ e₂ p :=
    TauCeti.SimpleClasses.classOfReprIso (deligneGen e₁ e₂ p)
  refine ⟨?_, fun p q r ↦ ?_, fun p ↦ ?_, fun p ↦ ?_, fun p q ↦ ?_⟩
  · change TauCeti.SimpleClasses.classOf (deligneGen e₁ e₂ (M₁.unit, M₂.unit)) = _
    exact (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).2 ⟨deligneUnitIso h₁ h₂⟩
  · have : HasFiniteBiproducts C₁ := Abelian.hasFiniteBiproducts
    have : HasFiniteBiproducts C₂ := Abelian.hasFiniteBiproducts
    rw [TauCeti.simpleMultiplicities_eq_of_iso (tensorIso (hrepr p) (hrepr q))]
    obtain ⟨α, hα, f, hf, hbf, ⟨d₁⟩⟩ :=
      TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples ((e₁ p.1).repr ⊗ (e₁ q.1).repr)
    obtain ⟨β, hβ, g, hg, hbg, ⟨d₂⟩⟩ :=
      TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples ((e₂ p.2).repr ⊗ (e₂ q.2).repr)
    let _ := hα; let _ := hβ; let _ := hf; let _ := hg; let _ := hbf; let _ := hbg
    let c₁ : α → I₁ := fun a ↦ e₁.symm (TauCeti.SimpleClasses.classOf (f a))
    let c₂ : β → I₂ := fun b ↦ e₂.symm (TauCeti.SimpleClasses.classOf (g b))
    let d₁' : (e₁ p.1).repr ⊗ (e₁ q.1).repr ≅ ⨁ fun a ↦ (e₁ (c₁ a)).repr :=
      d₁ ≪≫ biproduct.mapIso fun a ↦ (TauCeti.SimpleClasses.classOfReprIso (f a)).symm ≪≫
        eqToIso (congrArg TauCeti.SimpleClasses.repr (e₁.apply_symm_apply _).symm)
    let d₂' : (e₂ p.2).repr ⊗ (e₂ q.2).repr ≅ ⨁ fun b ↦ (e₂ (c₂ b)).repr :=
      d₂ ≪≫ biproduct.mapIso fun b ↦ (TauCeti.SimpleClasses.classOfReprIso (g b)).symm ≪≫
        eqToIso (congrArg TauCeti.SimpleClasses.repr (e₂.apply_symm_apply _).symm)
    let dProd : deligneGen e₁ e₂ p ⊗ deligneGen e₁ e₂ q ≅
        ⨁ fun x : α × β ↦ deligneGen e₁ e₂ (c₁ x.1, c₂ x.2) :=
      Mat_.embeddingTensorIso _ _ ≪≫
        embeddingPairBiproductIso (f := fun a ↦ (e₁ (c₁ a)).repr)
          (g := fun b ↦ (e₂ (c₂ b)).repr) d₁' d₂'
    rw [TauCeti.simpleMultiplicities_apply_eq_card
      (fun x : α × β ↦ deligneGen e₁ e₂ (c₁ x.1, c₂ x.2)) dProd (e r)]
    have hm₁ : M₁.fusion p.1 q.1 r.1 = Nat.card {a : α // c₁ a = r.1} := by
      rw [← h₁.map_fusion p.1 q.1 r.1,
        TauCeti.simpleMultiplicities_apply_eq_card (fun a ↦ (e₁ (c₁ a)).repr) d₁' (e₁ r.1)]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ by
        rw [TauCeti.SimpleClasses.classOf_repr, e₁.injective.eq_iff])
    have hm₂ : M₂.fusion p.2 q.2 r.2 = Nat.card {b : β // c₂ b = r.2} := by
      rw [← h₂.map_fusion p.2 q.2 r.2,
        TauCeti.simpleMultiplicities_apply_eq_card (fun b ↦ (e₂ (c₂ b)).repr) d₂' (e₂ r.2)]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun b ↦ by
        rw [TauCeti.SimpleClasses.classOf_repr, e₂.injective.eq_iff])
    rw [ModularFusionRing.deligneProd_fusion, hm₁, hm₂, ← Nat.card_prod]
    exact Nat.card_congr
      { toFun := fun ⟨⟨a, b⟩, hab⟩ ↦
          have heq : (c₁ a, c₂ b) = r := e.injective hab
          (⟨a, (Prod.mk.inj heq).1⟩, ⟨b, (Prod.mk.inj heq).2⟩)
        invFun := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦
          ⟨(a, b), by change e (c₁ a, c₂ b) = e r; rw [ha, hb]⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  · rw [TauCeti.quantumDim_congr (hrepr p)]
    dsimp only [deligneGen]
    rw [Functor.quantumDim_map, Mat_.embedding_ε, Mat_.embedding_η, TensorProdCat.quantumDim_mk,
      endAlgEquivOfSimple_deligneUnit, h₁.map_qdim p.1, h₂.map_qdim p.2]
    simp
  · have hnat := TauCeti.BalancedCategory.twist.hom.naturality (hrepr p).hom
    dsimp only [Functor.id_map, Functor.id_obj] at hnat
    have htw : TauCeti.BalancedCategory.twist.hom.app (deligneGen e₁ e₂ p) =
        (M₁.twist p.1 * M₂.twist p.2) • 𝟙 (deligneGen e₁ e₂ p) := by
      change TauCeti.BalancedCategory.twist.hom.app
          (E.obj ⟨(e₁ p.1).repr, (e₂ p.2).repr⟩) =
        (M₁.twist p.1 * M₂.twist p.2) •
          𝟙 (E.obj ⟨(e₁ p.1).repr, (e₂ p.2).repr⟩)
      rw [deligneProd_twist_hom_app_embedding, TensorProdCat.twist_hom_app_eq, h₁.map_twist p.1,
        h₂.map_twist p.2, TensorProdCat.smul_tmulHom, TensorProdCat.tmulHom_smul, smul_smul,
        ← TensorProdCat.id_eq_tmul, Functor.map_smul]
      congr 1; exact Functor.map_id _ _
    rw [← cancel_mono (hrepr p).hom, ← hnat, htw, Linear.comp_smul, Category.comp_id,
      Linear.smul_comp, ModularFusionRing.deligneProd_twist]
    erw [Category.id_comp]
  · rw [hopfLink_eq_of_iso (hrepr p) (hrepr q)]
    have hhl : hopfLink (deligneGen e₁ e₂ p) (deligneGen e₁ e₂ q) =
        (Mat_.embeddingUnitIso (C := TensorProdCat ℂ C₁ C₂)).hom ≫
          E.map (hopfLink (⟨(e₁ p.1).repr, (e₂ p.2).repr⟩ : TensorProdCat ℂ C₁ C₂)
            ⟨(e₁ q.1).repr, (e₂ q.2).repr⟩) ≫
          (Mat_.embeddingUnitIso (C := TensorProdCat ℂ C₁ C₂)).inv := by
      rw [hopfLink_def, hopfLink_def, ← Mat_.embedding_ε, ← Mat_.embedding_η,
        ← Functor.trace_map E]
      let μIso := Functor.Monoidal.μIso E
        (⟨(e₁ p.1).repr, (e₂ p.2).repr⟩ : TensorProdCat ℂ C₁ C₂) ⟨(e₁ q.1).repr, (e₂ q.2).repr⟩
      dsimp only [deligneGen]
      rw [← TauCeti.trace_conj μIso]
      congr 1
      have hbr {X Y : TensorProdCat ℂ C₁ C₂} :
          (β_ (E.obj X) (E.obj Y)).hom =
            Functor.LaxMonoidal.μ E X Y ≫ E.map (β_ X Y).hom ≫ Functor.OplaxMonoidal.δ E Y X := by
        rw [← cancel_mono (Functor.LaxMonoidal.μ E Y X), Category.assoc, Category.assoc,
          Functor.Monoidal.δ_μ, Category.comp_id, Functor.LaxBraided.braided]
      change Functor.OplaxMonoidal.δ E _ _ ≫
          ((β_ (E.obj _) (E.obj _)).hom ≫ (β_ (E.obj _) (E.obj _)).hom) ≫
          Functor.LaxMonoidal.μ E _ _ = _
      rw [hbr, hbr]
      simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc, Functor.Monoidal.δ_μ,
        Category.comp_id, Functor.map_comp]
    rw [hhl, TensorProdCat.hopfLink_mk, endAlgEquivOfSimple_deligneUnit,
      h₁.map_sMatrix p.1 q.1, h₂.map_sMatrix p.2 q.2, ModularFusionRing.deligneProd_sMatrix]

/-- `HasModularRealization` is closed under `DeligneTensorProd ℂ C₁ C₂`. -/
theorem HasModularRealization.deligneProd [Fintype I₁] [DecidableEq I₁]
    [Fintype I₂] [DecidableEq I₂] {M₁ : ModularFusionRing I₁} {M₂ : ModularFusionRing I₂}
    (h₁ : HasModularRealization M₁ C₁) (h₂ : HasModularRealization M₂ C₂) :
    ExistsModularRealization (M₁.deligneProd M₂) := by
  obtain ⟨e₁, he₁⟩ := h₁; obtain ⟨e₂, he₂⟩ := h₂
  let hGen := isSplitGeneratorFamily_deligneGen e₁ e₂
  let _ : Abelian (DeligneTensorProd ℂ C₁ C₂) := abelianOfSplitGenerators hGen
  let _ : TauCeti.IsFiniteSemisimpleCategory (DeligneTensorProd ℂ C₁ C₂) :=
    isFiniteSemisimple_of_splitGenerators hGen
  let _ : Simple (deligneGen e₁ e₂ (M₁.unit, M₂.unit)) :=
    simple_of_splitGenerators hGen (M₁.unit, M₂.unit)
  let _ : Simple (𝟙_ (DeligneTensorProd ℂ C₁ C₂)) := Simple.of_iso (deligneUnitIso he₁ he₂).symm
  let _ : FiniteDimensional ℂ (𝟙_ (DeligneTensorProd ℂ C₁ C₂) ⟶ 𝟙_ (DeligneTensorProd ℂ C₁ C₂)) :=
    finDim_deligneUnit he₁ he₂
  exact ⟨DeligneTensorProd ℂ C₁ C₂, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    simpleClassesEquivOfSplitGenerators hGen, he₁.deligneProd he₂⟩

end ModularRealizationClosure

end ModularClosure

/-- **Deligne product closure of categorical modular realizations.** If two modular Verlinde
fusion rings `M₁` and `M₂` admit categorical modular realizations, then their Deligne product
`M₁.deligneProd M₂` admits a categorical modular realization on `DeligneTensorProd ℂ C₁ C₂`. -/
theorem ExistsModularRealization.deligneProd
    {I₁ I₂ : Type} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    {M₁ : ModularFusionRing I₁} {M₂ : ModularFusionRing I₂}
    (h₁ : ExistsModularRealization M₁) (h₂ : ExistsModularRealization M₂) :
    ExistsModularRealization (M₁.deligneProd M₂) := by
  obtain ⟨C₁, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hM₁⟩ := h₁
  obtain ⟨C₂, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hM₂⟩ := h₂
  exact hM₁.deligneProd hM₂

/-- Concrete non-degenerate witness under standard Lean axioms: the Drinfeld center
$\mathrm{Sem} \boxtimes \overline{\mathrm{Sem}}$ admits a categorical modular realization. -/
theorem existsModularRealization_semion_deligneProd_semion_rev :
    ExistsModularRealization
      (ModularFusionRing.semion.deligneProd ModularFusionRing.semion.rev) := by
  obtain ⟨_, hK1, hR1⟩ := affine_sl2_wzw_modularity_proof 1 (by decide)
  have hSem : ExistsModularRealization ModularFusionRing.semion :=
    ExistsModularRealization.semion_of_sl2_one hK1 hR1
  exact hSem.deligneProd hSem.rev

/-- Concrete non-degenerate witness under standard Lean axioms: the rank-$4$ modular fusion ring
$\mathrm{Fib} \boxtimes \mathrm{Sem}$ admits a categorical modular realization. -/
theorem existsModularRealization_fibonacci_deligneProd_semion :
    ExistsModularRealization
      (ModularFusionRing.fibonacci.deligneProd ModularFusionRing.semion) := by
  obtain ⟨_, hK1, hR1⟩ := affine_sl2_wzw_modularity_proof 1 (by decide)
  obtain ⟨_, hK3, hR3⟩ := affine_sl2_wzw_modularity_proof 3 (by decide)
  exact (ExistsModularRealization.fibonacci_of_sl2_three hK3 hR3).deligneProd
    (ExistsModularRealization.semion_of_sl2_one hK1 hR1)

end CategoryTheory
