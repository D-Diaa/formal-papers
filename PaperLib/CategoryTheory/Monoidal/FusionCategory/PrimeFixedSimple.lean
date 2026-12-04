module

public import PaperLib.CategoryTheory.Monoidal.FusionCategory.NilpotentObstruction

/-!
# Prime-Order Fixed Simple Objects and Cyclic De-Equivariantization Helpers

This module provides categorical and cyclic de-equivariantization helper lemmas together with
the fixed-simple existence theorem used in the prime-dimension adjoint obstruction for braided
nilpotent fusion categories (`[DGNO10, Theorem 1.1]`):

1. Categorical helpers (`simple_tensor_invertible_left`, `isSplitEpi_of_nonzero_to_simple`,
   `exists_simple_to_tensor_middle_of_nonzero`, `selfBraiding_eq_one_or_neg_one_of_transparent`).
2. Cyclic de-equivariantization helpers (`comapFreeModIso`, `cyclicAut_comp`, `comapCompIso`,
   `freeModGPowIsoUnit`, `simple_freeMod_of_no_fixed`, `exists_simple_mod_not_galois_fixed`).
3. Simple decomposition of a split adjoint subcategory (`exists_gPow_tensor_iso_of_adjoint_split`)
   and existence of a simple object fixed by a prime-order invertible in the adjoint subcategory
   (`exists_fixed_simple_of_adjoint_split`).

## References
- `[DGNO10]` V. Drinfeld, S. Gelaki, D. Nikshych, V. Ostrik,
  *On braided fusion categories, I*, Selecta Math. (N.S.) 16 (2010), 1–119, Theorem 1.1.
  DOI: `10.1007/s00029-010-0017-z`.
- `[GN08]` S. Gelaki, D. Nikshych,
  *Nilpotent fusion categories*, Adv. Math. 217 (2008), 1053–1071.
  DOI: `10.1016/j.aim.2007.08.001`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.BraidedCategory TauCeti
open scoped MonObj

namespace PaperLib.CategoryTheory

noncomputable section

universe v u

/-! ### 1. Categorical and Cyclic De-Equivariantization Helpers -/

section Helpers

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)]

/-- Tensoring a simple object on the left with an invertible simple class yields a simple
object. -/
lemma simple_tensor_invertible_left [EssentiallySmall.{0} C] [Finite (SimpleClasses C)]
    (g : InvertibleSimpleClasses.{0} ℂ C) (Y : C) [Simple Y] :
    Simple (g.1.repr ⊗ Y) := by
  let _ : Fintype (SimpleClasses C) := Fintype.ofFinite _
  apply simple_of_finrank_end_eq_one
  have hinv : g⁻¹ * g = 1 := inv_mul_cancel g
  have hinv_val : (g⁻¹).1 = g.1.dual := rfl
  have he : g.1.reprᘁ ⊗ g.1.repr ≅ 𝟙_ C :=
    tensorIso ((SimpleClasses.dualReprIso g.1).symm ≪≫
        eqToIso (congrArg SimpleClasses.repr hinv_val.symm)) (Iso.refl _) ≪≫
      (invertibleSimpleClassesMulReprIso ℂ g⁻¹ g).symm ≪≫
      eqToIso (congrArg (fun x : InvertibleSimpleClasses.{0} ℂ C ↦ x.1.repr) hinv) ≪≫
      eqToIso (congrArg SimpleClasses.repr (invertibleSimpleClasses_one_val ℂ)) ≪≫
      SimpleClasses.classOfReprIso (𝟙_ C)
  let e1 : (g.1.repr ⊗ Y ⟶ g.1.repr ⊗ Y) ≃ₗ[ℂ] (g.1.reprᘁ ⊗ (g.1.repr ⊗ Y) ⟶ Y) :=
    (TauCeti.tensorLeftHomLinearEquiv ℂ (g.1.repr ⊗ Y) g.1.repr g.1.reprᘁ Y).symm
  let e2 : g.1.reprᘁ ⊗ (g.1.repr ⊗ Y) ≅ Y :=
    (α_ g.1.reprᘁ g.1.repr Y).symm ≪≫ tensorIso he (Iso.refl Y) ≪≫ λ_ Y
  rw [e1.finrank_eq, (Linear.homCongr ℂ e2 (Iso.refl Y)).finrank_eq, finrank_hom_simple_simple]
  simp

omit [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] in
/-- Any nonzero morphism `f : X ⟶ Y` into a simple object `Y` in a finite semisimple abelian
category is a split epimorphism. -/
lemma isSplitEpi_of_nonzero_to_simple {X Y : C} [Simple Y] {f : X ⟶ Y} (hf : f ≠ 0) :
    IsSplitEpi f := by
  let _ : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  obtain ⟨ι, hι, s, hs, hbf, ⟨e⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X
  let _ := hι; let _ := hs; let _ := hbf
  let _ : Fintype ι := Fintype.ofFinite ι
  have hex : ∃ i : ι, biproduct.ι s i ≫ e.inv ≫ f ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hf
    have htot : ∑ i : ι, biproduct.π s i ≫ biproduct.ι s i = 𝟙 (⨁ s) := biproduct.total
    calc f = e.hom ≫ 𝟙 (⨁ s) ≫ e.inv ≫ f := by simp
      _ = e.hom ≫ (∑ i : ι, biproduct.π s i ≫ biproduct.ι s i) ≫ e.inv ≫ f := by rw [htot]
      _ = e.hom ≫ ∑ i : ι, biproduct.π s i ≫ (biproduct.ι s i ≫ e.inv ≫ f) := by
            rw [Preadditive.sum_comp]
            refine congrArg (e.hom ≫ ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
            simp only [Category.assoc]
      _ = 0 := by simp [hall]
  obtain ⟨i, hi⟩ := hex
  let g : s i ⟶ Y := biproduct.ι s i ≫ e.inv ≫ f
  have _ : IsSplitMono g := isSplitMono_of_nonzero_from_simple hi
  have _ : IsIso g := (Simple.mono_isIso_iff_nonzero g).mpr hi
  refine IsSplitEpi.mk' ⟨inv g ≫ biproduct.ι s i ≫ e.inv, ?_⟩
  simp [g, Category.assoc]

omit [Linear ℂ C] [MonoidalLinear ℂ C] [RigidCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] in
/-- If `f : (W ⊗ X) ⊗ Z ⟶ Z'` is nonzero, then there exists a simple class `S` and a nonzero
morphism `g : S.repr ⟶ X` such that `((W ◁ g) ▷ Z) ≫ f ≠ 0`. -/
lemma exists_simple_to_tensor_middle_of_nonzero {W X Z Z' : C}
    (f : (W ⊗ X) ⊗ Z ⟶ Z') (hf : f ≠ 0) :
    ∃ S : SimpleClasses C, ∃ g : S.repr ⟶ X, g ≠ 0 ∧ ((W ◁ g) ▷ Z) ≫ f ≠ 0 := by
  let _ : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  obtain ⟨ι, hι, s, hs, hbf, ⟨e⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X
  let _ := hι; let _ := hs; let _ := hbf
  let _ : Fintype ι := Fintype.ofFinite ι
  have hsum : ∑ i : ι, (e.hom ≫ biproduct.π s i ≫ biproduct.ι s i ≫ e.inv) = 𝟙 X := by
    have htot : ∑ i : ι, biproduct.π s i ≫ biproduct.ι s i = 𝟙 (⨁ s) := biproduct.total
    calc ∑ i : ι, (e.hom ≫ biproduct.π s i ≫ biproduct.ι s i ≫ e.inv)
        = e.hom ≫ ∑ i : ι, ((biproduct.π s i ≫ biproduct.ι s i) ≫ e.inv) := by
            rw [Preadditive.comp_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Category.assoc]
      _ = e.hom ≫ (∑ i : ι, biproduct.π s i ≫ biproduct.ι s i) ≫ e.inv := by
            rw [Preadditive.sum_comp]
      _ = e.hom ≫ 𝟙 (⨁ s) ≫ e.inv := by rw [htot]
      _ = 𝟙 X := by simp
  have hex : ∃ i : ι, ((W ◁ (biproduct.ι s i ≫ e.inv)) ▷ Z) ≫ f ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hf
    calc f = ((W ◁ 𝟙 X) ▷ Z) ≫ f := by simp
      _ = ((W ◁ ∑ i : ι, (e.hom ≫ biproduct.π s i ≫ biproduct.ι s i ≫ e.inv)) ▷ Z) ≫ f := by
            rw [hsum]
      _ = ∑ i : ι, ((W ◁ (e.hom ≫ biproduct.π s i)) ▷ Z) ≫
            (((W ◁ (biproduct.ι s i ≫ e.inv)) ▷ Z) ≫ f) := by
            rw [whiskerLeft_sum, sum_whiskerRight, Preadditive.sum_comp]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
      _ = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [hall i, comp_zero]
  obtain ⟨i, hi⟩ := hex
  let S : SimpleClasses C := SimpleClasses.classOf (s i)
  let eS : S.repr ≅ s i := SimpleClasses.classOfReprIso (s i)
  refine ⟨S, eS.hom ≫ biproduct.ι s i ≫ e.inv, ?_, ?_⟩
  · intro h0
    have h1 : biproduct.ι s i ≫ e.inv = 0 := by
      simpa [Category.assoc] using congrArg (eS.inv ≫ ·) h0
    apply hi
    rw [h1, MonoidalPreadditive.whiskerLeft_zero, MonoidalPreadditive.zero_whiskerRight, zero_comp]
  · intro h0
    apply hi
    have h1 : ((W ◁ (biproduct.ι s i ≫ e.inv)) ▷ Z) ≫ f =
        ((W ◁ eS.inv) ▷ Z) ≫ (((W ◁ (eS.hom ≫ biproduct.ι s i ≫ e.inv)) ▷ Z) ≫ f) := by
      rw [← Category.assoc, ← comp_whiskerRight, ← whiskerLeft_comp, Iso.inv_hom_id_assoc]
    rw [h1, h0, comp_zero]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)] in
/-- A transparent invertible simple object `g` satisfies `(β_ g g).hom = ±𝟙 (g ⊗ g)`. -/
lemma selfBraiding_eq_one_or_neg_one_of_transparent [BraidedCategory C]
    {g : C} [Simple (g ⊗ g)]
    (htrans : (β_ g g).hom ≫ (β_ g g).hom = 𝟙 (g ⊗ g)) :
    (β_ g g).hom = 𝟙 (g ⊗ g) ∨ (β_ g g).hom = -𝟙 (g ⊗ g) := by
  let c : ℂ := endAlgEquivOfSimple ℂ (g ⊗ g) (End.of (β_ g g).hom)
  have hc : (β_ g g).hom = c • 𝟙 (g ⊗ g) :=
    (endAlgEquivOfSimple_smul_id (k := ℂ) (End.of (β_ g g).hom)).symm
  have hc2 : (c ^ 2) • (𝟙 (g ⊗ g) : g ⊗ g ⟶ g ⊗ g) = (1 : ℂ) • 𝟙 (g ⊗ g) := by
    calc (c ^ 2) • (𝟙 (g ⊗ g) : g ⊗ g ⟶ g ⊗ g)
        = (c • 𝟙 (g ⊗ g)) ≫ (c • 𝟙 (g ⊗ g)) := by
            rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, sq]
      _ = (β_ g g).hom ≫ (β_ g g).hom := by rw [← hc]
      _ = (1 : ℂ) • 𝟙 (g ⊗ g) := by rw [htrans, one_smul]
  have hsq : c ^ 2 = 1 := smul_left_injective ℂ (CategoryTheory.id_ne_zero (g ⊗ g)) hc2
  rcases sq_eq_one_iff.mp hsq with hc1 | hc1
  · left; simpa [hc1] using hc
  · right; simpa [hc1] using hc

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] in
/-- Restriction of scalars along a cyclic automorphism fixes every free `d.algebra`-module up to
canonical isomorphism. -/
def comapFreeModIso [BraidedCategory C] (d : CyclicBosonAlgebra C) (ζ : ℂ) (hζ : ζ ^ d.q = 1)
    (Y : C) :
    let _ := d.monObj
    let _ := d.isMonHom_cyclicAut ζ hζ
    (Mod.comap (d.cyclicAut ζ hζ).hom).obj ((TauCeti.freeMod d.algebra).obj Y) ≅
      (TauCeti.freeMod d.algebra).obj Y :=
  let _ := d.monObj
  let _ : IsMonHom (d.cyclicAut ζ hζ).hom := d.isMonHom_cyclicAut ζ hζ
  let _ : IsMonHom (d.cyclicAut ζ hζ).inv := d.isMonHom_cyclicAut_inv ζ hζ
  let α := d.cyclicAut ζ hζ
  let M := (Mod.comap α.hom).obj ((TauCeti.freeMod d.algebra).obj Y)
  let N := (TauCeti.freeMod d.algebra).obj Y
  { hom := Mod.Hom.mk' (A := d.algebra) (M := M) (N := N) (α.inv ▷ Y) (by
      change (α.hom ▷ (d.algebra ⊗ Y) ≫ N.mod.smul) ≫ α.inv ▷ Y =
        d.algebra ◁ (α.inv ▷ Y) ≫ N.mod.smul
      rw [TauCeti.freeMod_smul]
      rw [Category.assoc, Category.assoc, ← comp_whiskerRight, IsMonHom.mul_hom (f := α.inv),
        comp_whiskerRight, associator_inv_naturality_left_assoc,
        MonoidalCategory.tensorHom_def, comp_whiskerRight_assoc,
        ← comp_whiskerRight_assoc (α.hom ▷ d.algebra), ← comp_whiskerRight,
        α.hom_inv_id, id_whiskerRight, id_whiskerRight, Category.id_comp,
        ← associator_inv_naturality_middle_assoc])
    inv := Mod.Hom.mk' (A := d.algebra) (M := N) (N := M) (α.hom ▷ Y) (by
      change N.mod.smul ≫ α.hom ▷ Y =
        d.algebra ◁ (α.hom ▷ Y) ≫ α.hom ▷ (d.algebra ⊗ Y) ≫ N.mod.smul
      rw [TauCeti.freeMod_smul]
      rw [Category.assoc, ← comp_whiskerRight, IsMonHom.mul_hom (f := α.hom), comp_whiskerRight,
        MonoidalCategory.tensorHom_def, comp_whiskerRight_assoc,
        ← associator_inv_naturality_left_assoc, ← associator_inv_naturality_middle_assoc,
        whisker_exchange_assoc])
    hom_inv_id := by
      apply Mod.Hom.ext
      change α.inv ▷ Y ≫ α.hom ▷ Y = 𝟙 (d.algebra ⊗ Y)
      rw [← comp_whiskerRight, α.inv_hom_id, id_whiskerRight]
    inv_hom_id := by
      apply Mod.Hom.ext
      change α.hom ▷ Y ≫ α.inv ▷ Y = 𝟙 (d.algebra ⊗ Y)
      rw [← comp_whiskerRight, α.hom_inv_id, id_whiskerRight] }

omit [RigidCategory C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] in
/-- The underlying morphism of `(comapFreeModIso d ζ hζ Y).hom` is `(d.cyclicAut ζ hζ).inv ▷ Y`. -/
@[simp]
lemma comapFreeModIso_hom_hom [BraidedCategory C] (d : CyclicBosonAlgebra C) (ζ : ℂ)
    (hζ : ζ ^ d.q = 1) (Y : C) :
    let _ := d.monObj
    let _ := d.isMonHom_cyclicAut ζ hζ
    (comapFreeModIso d ζ hζ Y).hom.hom = (d.cyclicAut ζ hζ).inv ▷ Y := by rfl

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] in
/-- Composition of cyclic automorphisms satisfies `α_{ζ₁} ≫ α_{ζ₂} = α_{ζ₁ * ζ₂}`. -/
lemma cyclicAut_comp [BraidedCategory C] (d : CyclicBosonAlgebra C)
    (ζ₁ ζ₂ : ℂ) (h₁ : ζ₁ ^ d.q = 1) (h₂ : ζ₂ ^ d.q = 1) :
    (d.cyclicAut ζ₁ h₁).hom ≫ (d.cyclicAut ζ₂ h₂).hom =
      (d.cyclicAut (ζ₁ * ζ₂) (by rw [mul_pow, h₁, h₂, mul_one])).hom := by
  let _ : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  apply biproduct.hom_ext'
  intro k
  rw [← Category.assoc, d.ι_cyclicAut_hom ζ₁ h₁ k, Linear.smul_comp, d.ι_cyclicAut_hom ζ₂ h₂ k,
    d.ι_cyclicAut_hom (ζ₁ * ζ₂) _ k, smul_smul, mul_pow, mul_comm (ζ₁ ^ k.1)]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] in
/-- Restriction of scalars along `cyclicAut` is strictly compatible with multiplication of roots
of unity. -/
def comapCompIso [BraidedCategory C] (d : CyclicBosonAlgebra C)
    (ζ₁ ζ₂ : ℂ) (h₁ : ζ₁ ^ d.q = 1) (h₂ : ζ₂ ^ d.q = 1) :
    let _ := d.monObj
    let _ := d.isMonHom_cyclicAut ζ₁ h₁
    let _ := d.isMonHom_cyclicAut ζ₂ h₂
    let _ := d.isMonHom_cyclicAut (ζ₁ * ζ₂) (by rw [mul_pow, h₁, h₂, mul_one])
    ∀ M : CategoryTheory.Mod C d.algebra,
      (Mod.comap (d.cyclicAut ζ₁ h₁).hom).obj ((Mod.comap (d.cyclicAut ζ₂ h₂).hom).obj M) ≅
        (Mod.comap (d.cyclicAut (ζ₁ * ζ₂) (by rw [mul_pow, h₁, h₂, mul_one])).hom).obj M :=
  let _ := d.monObj
  let _ := d.isMonHom_cyclicAut ζ₁ h₁
  let _ := d.isMonHom_cyclicAut ζ₂ h₂
  let _ := d.isMonHom_cyclicAut (ζ₁ * ζ₂) (by rw [mul_pow, h₁, h₂, mul_one])
  fun M ↦
    have hcomp : (d.cyclicAut ζ₁ h₁).hom ▷ M.X ≫ (d.cyclicAut ζ₂ h₂).hom ▷ M.X =
        (d.cyclicAut (ζ₁ * ζ₂) (by rw [mul_pow, h₁, h₂, mul_one])).hom ▷ M.X := by
      rw [← comp_whiskerRight, cyclicAut_comp d ζ₁ ζ₂ h₁ h₂]
    { hom := Mod.Hom.mk' (A := d.algebra) (𝟙 M.X) (by
        change ((d.cyclicAut ζ₁ h₁).hom ▷ M.X ≫ (d.cyclicAut ζ₂ h₂).hom ▷ M.X ≫ M.mod.smul) ≫
            𝟙 M.X =
          d.algebra ◁ 𝟙 M.X ≫
            (d.cyclicAut (ζ₁ * ζ₂) (by rw [mul_pow, h₁, h₂, mul_one])).hom ▷ M.X ≫ M.mod.smul
        rw [Category.comp_id, whiskerLeft_id, Category.id_comp, ← Category.assoc, hcomp])
      inv := Mod.Hom.mk' (A := d.algebra) (𝟙 M.X) (by
        change ((d.cyclicAut (ζ₁ * ζ₂) (by rw [mul_pow, h₁, h₂, mul_one])).hom ▷ M.X ≫
            M.mod.smul) ≫ 𝟙 M.X =
          d.algebra ◁ 𝟙 M.X ≫ (d.cyclicAut ζ₁ h₁).hom ▷ M.X ≫
            (d.cyclicAut ζ₂ h₂).hom ▷ M.X ≫ M.mod.smul
        rw [Category.comp_id, whiskerLeft_id, Category.id_comp,
          ← Category.assoc ((d.cyclicAut ζ₁ h₁).hom ▷ M.X), hcomp])
      hom_inv_id := by apply Mod.Hom.ext; exact Category.id_comp _
      inv_hom_id := by apply Mod.Hom.ext; exact Category.id_comp _ }

/-- For any `k : Fin d.q`, the free module `(freeMod d.algebra).obj (gPow d.g k.1)` is isomorphic
to the monoidal unit `𝟙_ (Mod C d.algebra)`. -/
def freeModGPowIsoUnit [BraidedCategory C] [PivotalCategory C]
    [EssentiallySmall.{0} C] [Finite (SimpleClasses C)]
    (d : CyclicBosonAlgebra C)
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (hg_ord : ∀ (k : Fin d.q), k.1 ≠ 0 → IsEmpty (gPow d.g k.1 ≅ 𝟙_ C))
    (k : Fin d.q) :
    let _ := d.monObj
    let _ := d.isCommMonObj
    let _ := preservesColimits_tensorLeft (C := C)
    let _ := preservesColimits_tensorRight (C := C)
    (TauCeti.freeMod d.algebra).obj (gPow d.g k.1) ≅ 𝟙_ (CategoryTheory.Mod C d.algebra) :=
  let _ := d.monObj
  let _ : IsCommMonObj d.algebra := d.isCommMonObj
  let _ : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X) := preservesColimits_tensorLeft
  let _ : ∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X) :=
    preservesColimits_tensorRight
  let _ : Abelian (Mod C d.algebra) := modAbelian (C := C) (A := d.algebra)
  let _ : Linear ℂ (Mod C d.algebra) := modLinear (C := C) (A := d.algebra)
  let _ : MonoidalPreadditive (Mod C d.algebra) := modMonoidalPreadditive (C := C) (A := d.algebra)
  let _ : MonoidalLinear ℂ (Mod C d.algebra) := modMonoidalLinear (C := C) (A := d.algebra)
  let _ : ∀ M N : Mod C d.algebra, FiniteDimensional ℂ (M ⟶ N) := modFiniteDimensional
  let _ := d.invertibleOrder ℂ
  let _ : IsFiniteSemisimpleCategory (Mod C d.algebra) := d.modIsFiniteSemisimpleCategory ℂ
  let _ : Finite (SimpleClasses (Mod C d.algebra)) := d.modFiniteSimpleClasses ℂ
  let _ : Simple (𝟙_ (Mod C d.algebra)) := d.modSimpleUnit ℂ hg_ord
  let _ : EssentiallySmall.{0} (Mod C d.algebra) := d.modEssentiallySmall ℂ
  let _ : RigidCategory (Mod C d.algebra) := d.modRigidCategory ℂ
  let _ : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  have hfp_gpow : ∀ n : ℕ, TauCeti.frobeniusPerronDim.{0} ℂ (gPow d.g n) = 1 := fun n ↦ by
    induction n with
    | zero => exact frobeniusPerronDim_tensorUnit ℂ
    | succ n ih =>
      rw [gPow_succ, frobeniusPerronDim_tensorObj, ih, d.frobeniusPerronDim_g, one_mul]
  have hfp_free : TauCeti.frobeniusPerronDim.{0} ℂ
      ((TauCeti.freeMod d.algebra).obj (gPow d.g k.1)) = 1 := by
    rw [d.freeMod_frobeniusPerronDim hpos hg_ord (gPow d.g k.1), hfp_gpow k.1]
  have _ : Simple ((TauCeti.freeMod d.algebra).obj (gPow d.g k.1)) :=
    simple_of_frobeniusPerronDim_eq_one ℂ hfp_free
  let f : (TauCeti.freeMod d.algebra).obj (gPow d.g k.1) ⟶ 𝟙_ (Mod C d.algebra) :=
    TauCeti.freeModDesc d.algebra (𝟙_ (Mod C d.algebra))
      (biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) k)
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have h1 : TauCeti.freeModι d.algebra (gPow d.g k.1) ≫ f.hom =
        biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) k :=
      TauCeti.freeModι_desc d.algebra (𝟙_ (Mod C d.algebra)) _
    have hf0 : f.hom = 0 := (congrArg Mod.Hom.hom h0).trans modPreadditive_zero_hom
    rw [hf0, comp_zero] at h1
    change (0 : gPow d.g k.1 ⟶ d.algebra) = biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) k at h1
    have h2 : (𝟙 (gPow d.g k.1) : gPow d.g k.1 ⟶ gPow d.g k.1) = 0 := by
      have := congrArg (· ≫ biproduct.π (fun m : Fin d.q ↦ gPow d.g m.1) k) h1.symm
      rw [biproduct.ι_π_self, Limits.zero_comp] at this
      exact this
    have _ : Simple (gPow d.g k.1) := d.gPow_simple k
    exact Simple.not_isZero (gPow d.g k.1) ((Limits.IsZero.iff_id_eq_zero _).mpr h2)
  have _ : IsSplitMono f := isSplitMono_of_nonzero_from_simple hf_ne
  have _ : IsIso f := (Simple.mono_isIso_iff_nonzero f).mpr hf_ne
  asIso f

private def gPowMapIso {X Y : C} (e : X ≅ Y) : ∀ n : ℕ, gPow X n ≅ gPow Y n
  | 0 => Iso.refl _
  | n + 1 => tensorIso (gPowMapIso e n) e

/-- If `Y : C` is a simple object not fixed by any nontrivial power `gPow d.g k.1` (`0 < k < q`),
then `(freeMod d.algebra).obj Y` is simple in `Mod C d.algebra`. -/
lemma simple_freeMod_of_no_fixed [BraidedCategory C]
    [EssentiallySmall.{0} C] [Finite (SimpleClasses C)]
    (d : CyclicBosonAlgebra C) (Y : C) [Simple Y]
    (hno : ∀ k : Fin d.q, k.1 ≠ 0 → IsEmpty (gPow d.g k.1 ⊗ Y ≅ Y)) :
    let _ := d.monObj
    let _ := modAbelian (C := C) (A := d.algebra)
    Simple ((TauCeti.freeMod d.algebra).obj Y) := by
  dsimp only
  let _ := d.monObj
  let _ : IsCommMonObj d.algebra := d.isCommMonObj
  let _ : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X) := preservesColimits_tensorLeft
  let _ : ∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X) :=
    preservesColimits_tensorRight
  let _ : Abelian (Mod C d.algebra) := modAbelian (C := C) (A := d.algebra)
  let _ : Linear ℂ (Mod C d.algebra) := modLinear (C := C) (A := d.algebra)
  let _ : ∀ M N : Mod C d.algebra, FiniteDimensional ℂ (M ⟶ N) := modFiniteDimensional
  let _ := d.invertibleOrder ℂ
  let _ : IsFiniteSemisimpleCategory (Mod C d.algebra) := d.modIsFiniteSemisimpleCategory ℂ
  let _ : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  apply simple_of_finrank_end_eq_one
  let FY := (TauCeti.freeMod d.algebra).obj Y
  have h1 : Module.finrank ℂ (FY ⟶ FY) = Module.finrank ℂ (Y ⟶ d.algebra ⊗ Y) :=
    (d.freeModHomLinearEquiv Y FY).finrank_eq
  let eHom : (Y ⟶ d.algebra ⊗ Y) ≃ₗ[ℂ] (∀ k : Fin d.q, Y ⟶ gPow d.g k.1 ⊗ Y) :=
    { toFun := fun f k ↦ f ≫ biproduct.π (fun m : Fin d.q ↦ gPow d.g m.1) k ▷ Y
      map_add' := fun f g ↦ by ext k; simp [Preadditive.add_comp]
      map_smul' := fun c f ↦ by ext k; simp [Linear.smul_comp]
      invFun := fun v ↦ ∑ k : Fin d.q, v k ≫ biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) k ▷ Y
      left_inv := fun f ↦ by
        simp only [Category.assoc, ← comp_whiskerRight, ← Preadditive.comp_sum,
          ← sum_whiskerRight, biproduct.total, id_whiskerRight, Category.comp_id]
      right_inv := fun v ↦ by
        ext k
        dsimp only
        rw [Preadditive.sum_comp, Finset.sum_eq_single k]
        · rw [Category.assoc, ← comp_whiskerRight, biproduct.ι_π_self, id_whiskerRight,
            Category.comp_id]
        · intro j _ hjk
          rw [Category.assoc, ← comp_whiskerRight, biproduct.ι_π_ne _ hjk,
            MonoidalPreadditive.zero_whiskerRight, comp_zero]
        · intro hk; exact (hk (Finset.mem_univ k)).elim }
  have hterm : ∀ k : Fin d.q,
      Module.finrank ℂ (Y ⟶ gPow d.g k.1 ⊗ Y) = if k.1 = 0 then 1 else 0 := fun k ↦ by
    by_cases hk : k.1 = 0
    · simp only [hk, ↓reduceIte]
      have e0 : gPow d.g k.1 ⊗ Y ≅ Y :=
        eqToIso (congrArg (fun n ↦ gPow d.g n ⊗ Y) hk) ≪≫ λ_ Y
      let eL : (Y ⟶ gPow d.g k.1 ⊗ Y) ≃ₗ[ℂ] (Y ⟶ Y) :=
        { toFun := fun f ↦ f ≫ e0.hom
          map_add' := fun _ _ ↦ Preadditive.add_comp _ _ _ _ _ _
          map_smul' := fun _ _ ↦ Linear.smul_comp _ _ _ _ _ _
          invFun := fun f ↦ f ≫ e0.inv
          left_inv := fun f ↦ by simp
          right_inv := fun f ↦ by simp }
      rw [eL.finrank_eq, finrank_hom_simple_simple]
      simp
    · simp only [hk, ↓reduceIte]
      have hsub : Subsingleton (Y ⟶ gPow d.g k.1 ⊗ Y) :=
        ⟨fun f₁ f₂ ↦ by
          have hz : ∀ f : Y ⟶ gPow d.g k.1 ⊗ Y, f = 0 := fun f ↦ by
            by_contra hf
            have _ : Simple d.g := by
              have _ : Simple (gPow d.g 1) := d.gPow_simple ⟨1, by have := k.2; omega⟩
              exact Simple.of_iso (λ_ d.g).symm
            have _ : Simple (gPow d.g k.1 ⊗ Y) := by
              have hg_inv : IsInvertibleSimpleClass.{0} ℂ (SimpleClasses.classOf d.g) := by
                rw [isInvertibleSimpleClass_def,
                  frobeniusPerronDim_eq_of_iso ℂ (SimpleClasses.classOfReprIso d.g)]
                exact d.frobeniusPerronDim_g
              let g' : InvertibleSimpleClasses.{0} ℂ C := ⟨SimpleClasses.classOf d.g, hg_inv⟩
              obtain ⟨ep⟩ := gPow_nonempty_iso_pow_repr g' k.1
              have e' : gPow d.g k.1 ≅ (g' ^ k.1).1.repr :=
                (gPowMapIso (SimpleClasses.classOfReprIso d.g).symm k.1) ≪≫ ep
              have _ : Simple ((g' ^ k.1).1.repr ⊗ Y) :=
                simple_tensor_invertible_left (g' ^ k.1) Y
              exact Simple.of_iso (tensorIso e' (Iso.refl Y))
            have _ : IsSplitMono f := isSplitMono_of_nonzero_from_simple hf
            have _ : IsIso f := (Simple.mono_isIso_iff_nonzero f).mpr hf
            exact (hno k hk).false (asIso f).symm
          rw [hz f₁, hz f₂]⟩
      exact Module.finrank_zero_of_subsingleton
  rw [h1, eHom.finrank_eq, Module.finrank_pi_fintype]
  simp only [hterm]
  rw [Finset.sum_eq_single ⟨0, d.hq⟩]
  · simp
  · intro k _ hk
    have hk0 : k.1 ≠ 0 := fun h0 ↦ hk (Fin.ext h0)
    simp [hk0]
  · intro h; exact (h (Finset.mem_univ _)).elim

private def actPowLocal (g Z : C) (ψ : g ⊗ Z ≅ Z) : ∀ n : ℕ, gPow g n ⊗ Z ≅ Z
  | 0 => λ_ Z
  | n + 1 =>
    α_ (gPow g n) g Z ≪≫ tensorIso (Iso.refl (gPow g n)) ψ ≪≫ actPowLocal g Z ψ n

omit [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] in
private lemma actPowLocal_add (g Z : C) (ψ : g ⊗ Z ≅ Z) (a b : ℕ) :
    (gPowAddIso g a b).hom ▷ Z ≫ (actPowLocal g Z ψ (a + b)).hom =
      (α_ (gPow g a) (gPow g b) Z).hom ≫
        gPow g a ◁ (actPowLocal g Z ψ b).hom ≫ (actPowLocal g Z ψ a).hom := by
  induction b with
  | zero =>
    dsimp only [Nat.add_zero, actPowLocal]
    rw [gPowAddIso_zero_right]
    have htri : (ρ_ (gPow g a)).hom ▷ Z =
        (α_ (gPow g a) (𝟙_ C) Z).hom ≫ gPow g a ◁ (λ_ Z).hom := by monoidal_coherence
    rw [htri, Category.assoc]
  | succ b ih =>
    dsimp only [Nat.add_succ, actPowLocal, Iso.trans_hom, tensorIso_hom, Iso.refl_hom]
    rw [id_tensorHom, id_tensorHom, gPowAddIso_succ_right, Iso.trans_hom, Iso.symm_hom,
      tensorIso_hom, Iso.refl_hom, comp_whiskerRight_assoc]
    have h1 : ((gPowAddIso g a b).hom ⊗ₘ 𝟙 g) ▷ Z ≫ (α_ (gPow g (a + b)) g Z).hom ≫
        gPow g (a + b) ◁ ψ.hom =
        (α_ (gPow g a ⊗ gPow g b) g Z).hom ≫ (gPow g a ⊗ gPow g b) ◁ ψ.hom ≫
          (gPowAddIso g a b).hom ▷ Z := by
      rw [tensorHom_id, associator_naturality_left_assoc, ← whisker_exchange]
    rw [reassoc_of% h1, ih]
    have hp : (α_ (gPow g a) (gPow g b) g).inv ▷ Z ≫ (α_ (gPow g a ⊗ gPow g b) g Z).hom =
        (α_ (gPow g a) (gPow g b ⊗ g) Z).hom ≫ gPow g a ◁ (α_ (gPow g b) g Z).hom ≫
          (α_ (gPow g a) (gPow g b) (g ⊗ Z)).inv := by monoidal_coherence
    rw [reassoc_of% hp]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [← associator_inv_naturality_right_assoc, Iso.inv_hom_id_assoc]

omit [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] in
private lemma actPowLocal_smul (g Z : C) (ψ : g ⊗ Z ≅ Z) (r : ℂ) (hr : r ≠ 0) :
    let ψ' : g ⊗ Z ≅ Z :=
      { hom := r • ψ.hom
        inv := r⁻¹ • ψ.inv
        hom_inv_id := by
          rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hr, one_smul,
            ψ.hom_inv_id]
        inv_hom_id := by
          rw [Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hr, one_smul,
            ψ.inv_hom_id] }
    ∀ n : ℕ, (actPowLocal g Z ψ' n).hom = (r ^ n) • (actPowLocal g Z ψ n).hom := by
  intro ψ' n
  induction n with
  | zero => simp [actPowLocal]
  | succ n ih =>
    dsimp only [actPowLocal, Iso.trans_hom, tensorIso_hom, Iso.refl_hom]
    have hψ' : ψ'.hom = r • ψ.hom := rfl
    rw [id_tensorHom, id_tensorHom, hψ', MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul, ih, Linear.comp_smul, Linear.comp_smul, smul_smul, pow_succ']

omit [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] in
private lemma actPowLocal_gPowRed [BraidedCategory C] (d : CyclicBosonAlgebra C) (Z : C)
    (ψ' : d.g ⊗ Z ≅ Z)
    (hφ : (actPowLocal d.g Z ψ' d.q).hom = d.φ.hom ▷ Z ≫ (λ_ Z).hom) :
    ∀ n : ℕ, (gPowRed d.g d.hq d.φ n).hom ▷ Z ≫ (actPowLocal d.g Z ψ' (n % d.q)).hom =
      (actPowLocal d.g Z ψ' n).hom := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hlt : n < d.q
    · have hmod : n % d.q = n := Nat.mod_eq_of_lt hlt
      have h1 : (gPowRed d.g d.hq d.φ n).hom =
          eqToHom (congrArg (gPow d.g) hmod.symm) := by
        rw [gPowRed_of_lt d.g d.hq d.φ hlt]; rfl
      rw [h1]; clear h1 hlt ih
      generalize_proofs hp; revert hp; rw [hmod]; intro _; simp
    · have hge : d.q ≤ n := le_of_not_gt hlt
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, d.q + m = n := ⟨n - d.q, Nat.add_sub_cancel' hge⟩
      have hih := ih m (Nat.lt_add_of_pos_left d.hq)
      have hstep := gPowRed_add_q_left d.g d.hq d.φ m
      have hmod : (d.q + m) % d.q = m % d.q := Nat.add_mod_left d.q m
      have hred : (gPowRed d.g d.hq d.φ (d.q + m)).hom ▷ Z ≫
            (actPowLocal d.g Z ψ' ((d.q + m) % d.q)).hom =
          ((gPowAddIso d.g d.q m).inv ≫ d.φ.hom ▷ gPow d.g m ≫
            (λ_ (gPow d.g m)).hom ≫ (gPowRed d.g d.hq d.φ m).hom) ▷ Z ≫
          (actPowLocal d.g Z ψ' (m % d.q)).hom := by
        have hstep' : (gPowRed d.g d.hq d.φ (d.q + m)).hom =
            (gPowAddIso d.g d.q m).inv ≫ d.φ.hom ▷ gPow d.g m ≫
            (λ_ (gPow d.g m)).hom ≫ (gPowRed d.g d.hq d.φ m).hom ≫
            eqToHom (congrArg (gPow d.g) hmod.symm) := by
          have h := congrArg (· ≫ eqToHom (congrArg (gPow d.g) hmod.symm)) hstep
          simpa [Category.assoc] using h.symm
        rw [hstep']
        simp only [comp_whiskerRight, Category.assoc]
        congr 1; congr 1; congr 1; congr 1
        have heq : ∀ (a b : ℕ) (hab : a = b),
            (eqToHom (congrArg (gPow d.g) hab)) ▷ Z ≫ (actPowLocal d.g Z ψ' b).hom =
              (actPowLocal d.g Z ψ' a).hom := by rintro a _ rfl; simp
        exact heq (m % d.q) ((d.q + m) % d.q) hmod.symm
      rw [hred, comp_whiskerRight_assoc, comp_whiskerRight_assoc, comp_whiskerRight_assoc, hih]
      have h2 : (d.φ.hom ▷ gPow d.g m) ▷ Z ≫ (λ_ (gPow d.g m)).hom ▷ Z ≫
          (actPowLocal d.g Z ψ' m).hom =
          (α_ (gPow d.g d.q) (gPow d.g m) Z).hom ≫
          gPow d.g d.q ◁ (actPowLocal d.g Z ψ' m).hom ≫ (actPowLocal d.g Z ψ' d.q).hom := by
        rw [hφ, whisker_exchange_assoc, ← associator_naturality_left_assoc]
        congr 1; rw [leftUnitor_naturality, ← Category.assoc]; congr 1; monoidal_coherence
      rw [h2, ← actPowLocal_add d.g Z ψ' d.q m, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
        id_whiskerRight, Category.id_comp]

omit [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)] in
/-- Given a simple object `Z : C` fixed by `d.g` (`Nonempty (d.g ⊗ Z ≅ Z)`), there exists a simple
`d.algebra`-module `M₀` with underlying object `Z` whose nontrivial Galois twists `τ_j M₀`
(`0 < j < d.q`) are all non-isomorphic to `M₀`. -/
lemma exists_simple_mod_not_galois_fixed [BraidedCategory C]
    (d : CyclicBosonAlgebra C) (Z : C) [Simple Z] (hfix : Nonempty (d.g ⊗ Z ≅ Z)) :
    let _ := d.monObj
    let _ := modAbelian (C := C) (A := d.algebra)
    ∃ M₀ : CategoryTheory.Mod C d.algebra,
      M₀.X = Z ∧ Simple M₀ ∧
      ∀ (j : Fin d.q), j.1 ≠ 0 →
        let _ := d.isMonHom_cyclicAut (d.primRoot ^ j.1) (d.primRoot_pow_q j.1)
        ¬ Nonempty
          ((Mod.comap (d.cyclicAut (d.primRoot ^ j.1)
            (d.primRoot_pow_q j.1)).hom).obj M₀ ≅ M₀) := by
  dsimp only
  let _ := d.monObj
  let _ : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  let _ : Abelian (Mod C d.algebra) := modAbelian (C := C) (A := d.algebra)
  obtain ⟨ψ⟩ := hfix
  let e : Z ⟶ Z := (actPowLocal d.g Z ψ d.q).inv ≫ d.φ.hom ▷ Z ≫ (λ_ Z).hom
  let c : ℂ := TauCeti.endAlgEquivOfSimple ℂ Z (End.of e)
  have he : e = c • 𝟙 Z := (TauCeti.endAlgEquivOfSimple_smul_id (k := ℂ) (End.of e)).symm
  have hc0 : c ≠ 0 := by
    intro h0
    have he0 : e = 0 := by rw [he, h0, zero_smul]
    have _ : IsIso e := by dsimp only [e]; infer_instance
    have h0' : (0 : Z ⟶ Z) ≫ inv e = 𝟙 Z := by
      simpa only [← he0] using IsIso.hom_inv_id e
    rw [zero_comp] at h0'
    exact (Simple.not_isZero Z) ((Limits.IsZero.iff_id_eq_zero _).mpr h0'.symm)
  let r : ℂ := Complex.exp (Complex.log c / (d.q : ℂ))
  have hr0 : r ≠ 0 := Complex.exp_ne_zero _
  have hrq : r ^ d.q = c := by
    dsimp only [r]
    rw [← Complex.exp_nat_mul]
    have hq : (d.q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.hq.ne'
    have hmul : (d.q : ℂ) * (Complex.log c / (d.q : ℂ)) = Complex.log c := by field_simp [hq]
    rw [hmul, Complex.exp_log hc0]
  let ψ' : d.g ⊗ Z ≅ Z :=
    { hom := r • ψ.hom
      inv := r⁻¹ • ψ.inv
      hom_inv_id := by
        rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hr0, one_smul,
          ψ.hom_inv_id]
      inv_hom_id := by
        rw [Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hr0, one_smul,
          ψ.inv_hom_id] }
  have hφ : (actPowLocal d.g Z ψ' d.q).hom = d.φ.hom ▷ Z ≫ (λ_ Z).hom := by
    rw [actPowLocal_smul d.g Z ψ r hr0 d.q, hrq]
    calc c • (actPowLocal d.g Z ψ d.q).hom
        = (actPowLocal d.g Z ψ d.q).hom ≫ (c • 𝟙 Z) := by rw [Linear.comp_smul, Category.comp_id]
      _ = (actPowLocal d.g Z ψ d.q).hom ≫ e := by rw [← he]
      _ = d.φ.hom ▷ Z ≫ (λ_ Z).hom := by dsimp only [e]; rw [Iso.hom_inv_id_assoc]
  let γZ : d.algebra ⊗ Z ⟶ Z :=
    ∑ k : Fin d.q, biproduct.π (fun m : Fin d.q ↦ gPow d.g m.1) k ▷ Z ≫
      (actPowLocal d.g Z ψ' k.1).hom
  have hι_γZ : ∀ k : Fin d.q,
      biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) k ▷ Z ≫ γZ =
        (actPowLocal d.g Z ψ' k.1).hom := by
    intro k
    dsimp only [γZ]
    rw [Preadditive.comp_sum, Finset.sum_eq_single k]
    · rw [← comp_whiskerRight_assoc, biproduct.ι_π_self, id_whiskerRight, Category.id_comp]
    · intro j _ hjk
      rw [← comp_whiskerRight_assoc, biproduct.ι_π_ne _ (Ne.symm hjk),
        MonoidalPreadditive.zero_whiskerRight, zero_comp]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  let modZ : ModObj d.algebra Z :=
    { smul := γZ
      one_smul := by
        simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso]
        rw [d.monObj_one, d.oneHom_eq, hι_γZ ⟨0, d.hq⟩]; rfl
      mul_smul := by
        simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
          selfLeftAction_actionAssocIso]
        have htot : ∑ i : Fin d.q,
            biproduct.π (fun m : Fin d.q ↦ gPow d.g m.1) i ≫
              biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) i = 𝟙 d.algebra :=
          biproduct.total
        have htot2 : ∑ i : Fin d.q, ∑ j : Fin d.q,
            ((biproduct.π (fun m : Fin d.q ↦ gPow d.g m.1) i ≫
              biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) i) ⊗ₘ
              (biproduct.π (fun m : Fin d.q ↦ gPow d.g m.1) j ≫
                biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) j)) ▷ Z =
            𝟙 ((d.algebra ⊗ d.algebra) ⊗ Z) := by
          simp_rw [← sum_whiskerRight, ← tensor_sum, ← sum_tensor, htot, tensorHom_id,
            id_whiskerRight]
        rw [← Category.id_comp (μ[d.algebra] ▷ Z ≫ γZ), ← htot2,
          ← Category.id_comp ((α_ d.algebra d.algebra Z).hom ≫ d.algebra ◁ γZ ≫ γZ), ← htot2,
          Preadditive.sum_comp, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Preadditive.sum_comp, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← tensorHom_comp_tensorHom, comp_whiskerRight_assoc, comp_whiskerRight_assoc]
        congr 1
        have hL : (biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) i ⊗ₘ
            biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) j) ▷ Z ≫ μ[d.algebra] ▷ Z ≫ γZ =
            (gPowAddIso d.g i.1 j.1).hom ▷ Z ≫ (actPowLocal d.g Z ψ' (i.1 + j.1)).hom := by
          rw [← comp_whiskerRight_assoc, d.monObj_mul, d.ι_tensor_ι_mulHom,
            comp_whiskerRight_assoc, hι_γZ, d.mulCompIso_hom, comp_whiskerRight_assoc,
            actPowLocal_gPowRed d Z ψ' hφ (i.1 + j.1)]
        have hR : (biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) i ⊗ₘ
            biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) j) ▷ Z ≫
            (α_ d.algebra d.algebra Z).hom ≫ d.algebra ◁ γZ ≫ γZ =
            (α_ (gPow d.g i.1) (gPow d.g j.1) Z).hom ≫
            gPow d.g i.1 ◁ (actPowLocal d.g Z ψ' j.1).hom ≫ (actPowLocal d.g Z ψ' i.1).hom := by
          rw [MonoidalCategory.tensorHom_def, comp_whiskerRight_assoc,
            associator_naturality_middle_assoc, associator_naturality_left_assoc,
            ← whiskerLeft_comp_assoc, hι_γZ j]
          slice_lhs 2 3 => rw [← whisker_exchange]
          simp only [Category.assoc, hι_γZ i]
        rw [hL, hR, actPowLocal_add] }
  let M₀ : Mod C d.algebra := let _ := modZ; CategoryTheory.Mod.mk Z
  have hM₀_simple : Simple M₀ := by
    refine ⟨fun {N} f _ ↦ ⟨fun _ h0 ↦ ?_, fun hne ↦ ?_⟩⟩
    · have h1 : (inv f).hom ≫ (0 : N ⟶ M₀).hom = 𝟙 Z := by
        simpa only [← h0, Mod.comp_hom', Mod.id_hom'] using
          congrArg Mod.Hom.hom (IsIso.inv_hom_id f)
      rw [modPreadditive_zero_hom, comp_zero] at h1
      exact Simple.not_isZero Z ((Limits.IsZero.iff_id_eq_zero _).mpr h1.symm)
    · have hmono : Mono f.hom := by
        refine ⟨fun {W} g₁ g₂ h ↦ ?_⟩
        apply (TauCeti.freeModHomEquiv d.algebra W N).symm.injective
        apply (cancel_mono f).mp
        apply TauCeti.freeMod_hom_ext
        rw [Mod.comp_hom', Mod.comp_hom', ← Category.assoc, ← Category.assoc,
          ← TauCeti.freeModHomEquiv_apply, ← TauCeti.freeModHomEquiv_apply,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply, h]
      have hf0 : f.hom ≠ 0 := fun h0 ↦ hne (Mod.Hom.ext (h0.trans modPreadditive_zero_hom.symm))
      have _ : IsIso f.hom := (Simple.mono_isIso_iff_nonzero f.hom).mpr hf0
      let finv : M₀ ⟶ N := Mod.Hom.mk' (A := d.algebra) (M := M₀) (N := N) (inv f.hom) (by
        change M₀.mod.smul ≫ inv f.hom = d.algebra ◁ inv f.hom ≫ N.mod.smul
        rw [← cancel_epi (d.algebra ◁ f.hom), ← cancel_mono f.hom]
        simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, ← whiskerLeft_comp_assoc,
          IsIso.hom_inv_id, whiskerLeft_id, Category.id_comp]
        exact f.isModHom.smul_hom.symm)
      exact ⟨⟨finv, Mod.Hom.ext (IsIso.hom_inv_id f.hom), Mod.Hom.ext (IsIso.inv_hom_id f.hom)⟩⟩
  refine ⟨M₀, rfl, hM₀_simple, fun j hj0 ⟨eIso⟩ ↦ ?_⟩
  let _ := d.isMonHom_cyclicAut (d.primRoot ^ j.1) (d.primRoot_pow_q j.1)
  let hhom : Z ⟶ Z := eIso.hom.hom
  let hinv : Z ⟶ Z := eIso.inv.hom
  let s : ℂ := endAlgEquivOfSimple ℂ Z (End.of hhom)
  have hs : hhom = s • 𝟙 Z := (endAlgEquivOfSimple_smul_id (k := ℂ) (End.of hhom)).symm
  have hs0 : s ≠ 0 := fun h0 ↦ by
    have hcomp : hhom ≫ hinv = 𝟙 Z := by
      have h := congrArg Mod.Hom.hom eIso.hom_inv_id
      rw [Mod.comp_hom', Mod.id_hom'] at h
      exact h
    rw [hs, h0, zero_smul, zero_comp] at hcomp
    exact Simple.not_isZero Z ((Limits.IsZero.iff_id_eq_zero _).mpr hcomp.symm)
  have hmod : ((d.cyclicAut (d.primRoot ^ j.1) (d.primRoot_pow_q j.1)).hom ▷ Z ≫ γZ) ≫ hhom =
      d.algebra ◁ hhom ≫ γZ := eIso.hom.isModHom.smul_hom
  let k1 : Fin d.q := ⟨1, by have := j.2; omega⟩
  have h1 := congrArg (biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) k1 ▷ Z ≫ ·) hmod
  have hLHS : biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) k1 ▷ Z ≫
      ((d.cyclicAut (d.primRoot ^ j.1) (d.primRoot_pow_q j.1)).hom ▷ Z ≫ γZ) ≫ hhom =
      (d.primRoot ^ j.1 * s) • (actPowLocal d.g Z ψ' 1).hom := by
    rw [← Category.assoc, ← Category.assoc, ← comp_whiskerRight,
      d.ι_cyclicAut_hom (d.primRoot ^ j.1) (d.primRoot_pow_q j.1) k1, pow_one,
      MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.smul_comp, hι_γZ k1,
      hs, Linear.comp_smul, Category.comp_id, smul_smul, mul_comm]
  have hRHS : biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) k1 ▷ Z ≫ (d.algebra ◁ hhom ≫ γZ) =
      s • (actPowLocal d.g Z ψ' 1).hom := by
    rw [hs, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp, Category.id_comp,
      Linear.comp_smul, hι_γZ k1]
  rw [hLHS, hRHS] at h1
  have hact_ne : (actPowLocal d.g Z ψ' 1).hom ≠ 0 := fun h0 ↦ by
    have hcomp : (actPowLocal d.g Z ψ' 1).inv ≫ (actPowLocal d.g Z ψ' 1).hom = 𝟙 Z :=
      (actPowLocal d.g Z ψ' 1).inv_hom_id
    rw [h0, comp_zero] at hcomp
    exact Simple.not_isZero Z ((Limits.IsZero.iff_id_eq_zero _).mpr hcomp.symm)
  have hsc : d.primRoot ^ j.1 * s = s := smul_left_injective ℂ hact_ne h1
  have hζ1 : d.primRoot ^ j.1 = 1 := mul_right_cancel₀ hs0 (hsc.trans (one_mul s).symm)
  exact d.primRoot_pow_ne_one hj0 j.2 hζ1

end Helpers

/-! ### 2. Adjoint-Split Simple Decomposition and Fixed Simple Existence -/

section FixedSimple

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C]
  [PivotalCategory C] [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  [Simple (𝟙_ C)] [EssentiallySmall.{0} C] [Fintype (SimpleClasses C)]

/-- If `C_ad` splits into fusion subcategories `A, D ≤ C_ad` with `FPdim(A) = q` prime,
`FPdim(D) = dD` coprime to `q`, `FPdim(C_ad) = q * dD`, and `g ∈ A` is an invertible simple of
order `q`, then every simple object `S` of `C_ad` is isomorphic to `gPow g.1.repr k.1 ⊗ Y.repr.obj`
for some `k : Fin q` and `Y : SimpleClasses D.FullSubcategory`. -/
theorem exists_gPow_tensor_iso_of_adjoint_split
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (A D : ObjectProperty C) [IsFusionSubcategory A] [IsFusionSubcategory D]
    (hA_ad : A ≤ adjointSubcatProp C) (hD_ad : D ≤ adjointSubcatProp C)
    {q dD : ℕ} (_hq : Nat.Prime q) (hcopD : Nat.Coprime q dD)
    (hA_dim : let _ := fullSubcategoryRigidCategory A
      TauCeti.frobeniusPerronGlobalDim.{0} ℂ A.FullSubcategory = (q : ℝ))
    (hD_dim : let _ := fullSubcategoryRigidCategory D
      TauCeti.frobeniusPerronGlobalDim.{0} ℂ D.FullSubcategory = (dD : ℝ))
    (hCad_dim : let _ := fullSubcategoryRigidCategory (adjointSubcatProp C)
      TauCeti.frobeniusPerronGlobalDim.{0} ℂ (adjointSubcatProp C).FullSubcategory =
        ((q * dD : ℕ) : ℝ))
    (g : InvertibleSimpleClasses.{0} ℂ C) (hord : orderOf g = q) (hgA : A g.1.repr)
    (S : C) [Simple S] (hS_ad : adjointSubcatProp C S) :
    let _ := fullSubcategoryRigidCategory D
    ∃ (k : Fin q) (Y : SimpleClasses D.FullSubcategory),
      Nonempty (S ≅ gPow g.1.repr k.1 ⊗ Y.repr.obj) := by
  classical
  let _ := fullSubcategoryRigidCategory A
  let _ := fullSubcategoryRigidCategory D
  let _ := fullSubcategoryRigidCategory (adjointSubcatProp C)
  dsimp only
  have hpow_inj : ∀ {k₁ k₂ : Fin q}, g ^ k₁.1 = g ^ k₂.1 → k₁ = k₂ := by
    intro k₁ k₂ hpow
    rcases lt_trichotomy k₁.1 k₂.1 with hlt | heq | hgt
    · have h1 : g ^ (k₂.1 - k₁.1) = 1 := by
        have hmul : g ^ (k₂.1 - k₁.1) * g ^ k₁.1 = g ^ k₁.1 := by
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt), hpow]
        exact mul_right_cancel (hmul.trans (one_mul _).symm)
      have hdvd : q ∣ k₂.1 - k₁.1 := by
        have h := orderOf_dvd_of_pow_eq_one h1
        rwa [hord] at h
      have hpos_sub : 0 < k₂.1 - k₁.1 := Nat.sub_pos_of_lt hlt
      have hlt_sub : k₂.1 - k₁.1 < q := lt_of_le_of_lt (Nat.sub_le _ _) k₂.2
      exact absurd (Nat.le_of_dvd hpos_sub hdvd) (not_le_of_gt hlt_sub)
    · exact Fin.ext heq
    · have h1 : g ^ (k₁.1 - k₂.1) = 1 := by
        have hmul : g ^ (k₁.1 - k₂.1) * g ^ k₂.1 = g ^ k₂.1 := by
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt hgt), hpow]
        exact mul_right_cancel (hmul.trans (one_mul _).symm)
      have hdvd : q ∣ k₁.1 - k₂.1 := by
        have h := orderOf_dvd_of_pow_eq_one h1
        rwa [hord] at h
      have hpos_sub : 0 < k₁.1 - k₂.1 := Nat.sub_pos_of_lt hgt
      have hlt_sub : k₁.1 - k₂.1 < q := lt_of_le_of_lt (Nat.sub_le _ _) k₁.2
      exact absurd (Nat.le_of_dvd hpos_sub hdvd) (not_le_of_gt hlt_sub)
  have hsimple_gpow : ∀ (n : ℕ) (X : C) [Simple X], Simple (gPow g.1.repr n ⊗ X) := fun n X _ ↦ by
    obtain ⟨ep⟩ := gPow_nonempty_iso_pow_repr g n
    have _ : Simple ((g ^ n).1.repr ⊗ X) := simple_tensor_invertible_left (g ^ n) X
    exact Simple.of_iso (tensorIso ep (Iso.refl X))
  let φ : Fin q × SimpleClasses D.FullSubcategory →
      SimpleClasses (adjointSubcatProp C).FullSubcategory := fun p ↦
    let _ : Simple p.2.repr.obj := (simple_iff_simple_obj p.2.repr).1 p.2.2
    let _ : Simple (gPow g.1.repr p.1.1 ⊗ p.2.repr.obj) := hsimple_gpow p.1.1 p.2.repr.obj
    let obj : (adjointSubcatProp C).FullSubcategory :=
      ⟨gPow g.1.repr p.1.1 ⊗ p.2.repr.obj,
        (adjointSubcatProp C).prop_tensor (hA_ad _ (prop_gPow hgA p.1.1))
          (hD_ad _ p.2.repr.property)⟩
    have _ : Simple obj := (simple_iff_simple_obj obj).2 inferInstance
    SimpleClasses.classOf obj
  have hφ_inj : Function.Injective φ := by
    rintro ⟨k₁, Y₁⟩ ⟨k₂, Y₂⟩ h
    have _ : Simple Y₁.repr.obj := (simple_iff_simple_obj Y₁.repr).1 Y₁.2
    have _ : Simple Y₂.repr.obj := (simple_iff_simple_obj Y₂.repr).1 Y₂.2
    have _ : Simple (gPow g.1.repr k₁.1 ⊗ Y₁.repr.obj) := hsimple_gpow k₁.1 Y₁.repr.obj
    have _ : Simple (gPow g.1.repr k₂.1 ⊗ Y₂.repr.obj) := hsimple_gpow k₂.1 Y₂.repr.obj
    let obj₁ : (adjointSubcatProp C).FullSubcategory :=
      ⟨gPow g.1.repr k₁.1 ⊗ Y₁.repr.obj,
        (adjointSubcatProp C).prop_tensor (hA_ad _ (prop_gPow hgA k₁.1))
          (hD_ad _ Y₁.repr.property)⟩
    let obj₂ : (adjointSubcatProp C).FullSubcategory :=
      ⟨gPow g.1.repr k₂.1 ⊗ Y₂.repr.obj,
        (adjointSubcatProp C).prop_tensor (hA_ad _ (prop_gPow hgA k₂.1))
          (hD_ad _ Y₂.repr.property)⟩
    have _ : Simple obj₁ := (simple_iff_simple_obj obj₁).2 inferInstance
    have _ : Simple obj₂ := (simple_iff_simple_obj obj₂).2 inferInstance
    have h' : SimpleClasses.classOf obj₁ = SimpleClasses.classOf obj₂ := h
    obtain ⟨e⟩ := (SimpleClasses.classOf_eq_iff_nonempty_iso obj₁ obj₂).mp h'
    have eC : gPow g.1.repr k₁.1 ⊗ Y₁.repr.obj ≅ gPow g.1.repr k₂.1 ⊗ Y₂.repr.obj :=
      (adjointSubcatProp C).ι.mapIso e
    obtain ⟨ep1⟩ := gPow_nonempty_iso_pow_repr g k₁.1
    obtain ⟨ep2⟩ := gPow_nonempty_iso_pow_repr g k₂.1
    have hfp_g : ∀ n : ℕ, TauCeti.frobeniusPerronDim.{0} ℂ (gPow g.1.repr n) = 1 := fun n ↦ by
      obtain ⟨ep⟩ := gPow_nonempty_iso_pow_repr g n
      rw [frobeniusPerronDim_eq_of_iso ℂ ep]; exact (g ^ n).2
    have hgk_simple : ∀ n : ℕ, Simple (gPow g.1.repr n) := fun n ↦
      simple_of_frobeniusPerronDim_eq_one ℂ (hfp_g n)
    have hY12 : ∃ f : gPow g.1.repr k₁.1 ⊗ (gPow g.1.repr k₂.1)ᘁ ⟶
        Y₂.repr.obj ⊗ Y₁.repr.objᘁ, f ≠ 0 := by
      have h1 : ∃ f : (gPow g.1.repr k₁.1 ⊗ (gPow g.1.repr k₂.1)ᘁ) ⊗ Y₁.repr.obj ⟶
          Y₂.repr.obj, f ≠ 0 := by
        let eL : (gPow g.1.repr k₁.1 ⊗ (gPow g.1.repr k₂.1)ᘁ) ⊗ Y₁.repr.obj ≅
            (gPow g.1.repr k₂.1)ᘁ ⊗ (gPow g.1.repr k₁.1 ⊗ Y₁.repr.obj) :=
          whiskerRightIso (β_ _ _) _ ≪≫ α_ _ _ _
        let f1 : (gPow g.1.repr k₁.1 ⊗ (gPow g.1.repr k₂.1)ᘁ) ⊗ Y₁.repr.obj ⟶ Y₂.repr.obj :=
          eL.hom ≫ (gPow g.1.repr k₂.1)ᘁ ◁ eC.hom ≫ (α_ _ _ _).inv ≫
            (ε_ (gPow g.1.repr k₂.1) (gPow g.1.repr k₂.1)ᘁ ▷ Y₂.repr.obj) ≫ (λ_ Y₂.repr.obj).hom
        refine ⟨f1, fun h0 ↦ ?_⟩
        have _ : Simple (gPow g.1.repr k₂.1) := hgk_simple k₂.1
        have hfp_ev : TauCeti.frobeniusPerronDim.{0} ℂ
            ((gPow g.1.repr k₂.1)ᘁ ⊗ gPow g.1.repr k₂.1) = 1 := by
          rw [frobeniusPerronDim_tensorObj, frobeniusPerronDim_rightDual, hfp_g k₂.1, mul_one]
        have _ : Simple ((gPow g.1.repr k₂.1)ᘁ ⊗ gPow g.1.repr k₂.1) :=
          simple_of_frobeniusPerronDim_eq_one ℂ hfp_ev
        have hev_ne : ε_ (gPow g.1.repr k₂.1) (gPow g.1.repr k₂.1)ᘁ ≠ 0 := fun hz ↦ by
          have htri := ExactPairing.coevaluation_evaluation
            (X := gPow g.1.repr k₂.1) (Y := (gPow g.1.repr k₂.1)ᘁ)
          rw [hz, MonoidalPreadditive.zero_whiskerRight, comp_zero, comp_zero] at htri
          have h1 : 𝟙 ((gPow g.1.repr k₂.1)ᘁ ⊗ 𝟙_ C) = 0 := by
            simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, zero_comp] using
              congrArg (· ≫ (λ_ _).hom ≫ (ρ_ _).inv) htri.symm
          exact Simple.not_isZero (gPow g.1.repr k₂.1)ᘁ
            (((Limits.IsZero.iff_id_eq_zero _).mpr h1).of_iso (ρ_ _).symm)
        have _ : IsSplitMono (ε_ (gPow g.1.repr k₂.1) (gPow g.1.repr k₂.1)ᘁ) :=
          isSplitMono_of_nonzero_from_simple hev_ne
        have _ : IsIso (ε_ (gPow g.1.repr k₂.1) (gPow g.1.repr k₂.1)ᘁ) :=
          (Simple.mono_isIso_iff_nonzero _).mpr hev_ne
        have _ : IsIso f1 := by dsimp only [f1]; infer_instance
        have h2 := congrArg (inv f1 ≫ ·) h0
        rw [IsIso.inv_hom_id, comp_zero] at h2
        exact Simple.not_isZero Y₂.repr.obj ((Limits.IsZero.iff_id_eq_zero _).mpr h2)
      exact (exists_nonzero_hom_tensor_rightDual_iff _ Y₂.repr.obj Y₁.repr.obj).mpr
        (exists_nonzero_from_simple_iff_exists_nonzero_to_simple.mpr h1)
    obtain ⟨f12, hf12⟩ := hY12
    have _ : Simple (gPow g.1.repr k₁.1 ⊗ (gPow g.1.repr k₂.1)ᘁ) := by
      have hfp : TauCeti.frobeniusPerronDim.{0} ℂ
          (gPow g.1.repr k₁.1 ⊗ (gPow g.1.repr k₂.1)ᘁ) = 1 := by
        rw [frobeniusPerronDim_tensorObj, frobeniusPerronDim_rightDual, hfp_g k₁.1, hfp_g k₂.1,
          mul_one]
      exact simple_of_frobeniusPerronDim_eq_one ℂ hfp
    have _ : IsSplitMono f12 := isSplitMono_of_nonzero_from_simple hf12
    have hAD : D (gPow g.1.repr k₁.1 ⊗ (gPow g.1.repr k₂.1)ᘁ) :=
      prop_of_isSplitMono f12 (D.prop_tensor Y₂.repr.property
        (IsFusionSubcategory.rightDual Y₁.repr.property))
    have hAA : A (gPow g.1.repr k₁.1 ⊗ (gPow g.1.repr k₂.1)ᘁ) :=
      A.prop_tensor (prop_gPow hgA k₁.1) (IsFusionSubcategory.rightDual (prop_gPow hgA k₂.1))
    obtain ⟨e1⟩ := coprime_inter_nonempty_iso_unit hpos A D hcopD hA_dim hD_dim hAA hAD
    have hinv_eq : g ^ k₁.1 * (g ^ k₂.1)⁻¹ = 1 := by
      have h3 : (g ^ k₁.1).1.repr ⊗ (g ^ k₂.1).1.reprᘁ ≅ 𝟙_ C :=
        tensorIso ep1.symm ep2.rightAdjointMate ≪≫ e1
      have hinv_val : ((g ^ k₂.1)⁻¹).1 = (g ^ k₂.1).1.dual := rfl
      have hmul_iso : ((g ^ k₁.1) * (g ^ k₂.1)⁻¹).1.repr ≅ 𝟙_ C :=
        invertibleSimpleClassesMulReprIso ℂ (g ^ k₁.1) (g ^ k₂.1)⁻¹ ≪≫
          tensorIso (Iso.refl _)
            (eqToIso (congrArg SimpleClasses.repr hinv_val) ≪≫
              SimpleClasses.dualReprIso (g ^ k₂.1).1) ≪≫ h3
      exact Subtype.ext <| by
        rw [invertibleSimpleClasses_one_val ℂ]
        exact (SimpleClasses.eq_iff_nonempty_iso _ _).mpr
          ⟨hmul_iso ≪≫ (SimpleClasses.classOfReprIso (𝟙_ C)).symm⟩
    have hk12 : k₁ = k₂ := hpow_inj (mul_inv_eq_one.mp hinv_eq)
    subst hk12
    have hinv : (g ^ k₁.1)⁻¹ * (g ^ k₁.1) = 1 := inv_mul_cancel _
    have heq1 : ((g ^ k₁.1)⁻¹).1.repr ⊗ (g ^ k₁.1).1.repr ≅ 𝟙_ C :=
      (invertibleSimpleClassesMulReprIso ℂ (g ^ k₁.1)⁻¹ (g ^ k₁.1)).symm ≪≫
        eqToIso (congrArg (fun x : InvertibleSimpleClasses.{0} ℂ C ↦ x.1.repr) hinv) ≪≫
        eqToIso (congrArg SimpleClasses.repr (invertibleSimpleClasses_one_val ℂ)) ≪≫
        SimpleClasses.classOfReprIso (𝟙_ C)
    have eg_inv : ((g ^ k₁.1)⁻¹).1.repr ⊗ gPow g.1.repr k₁.1 ≅ 𝟙_ C :=
      whiskerLeftIso _ ep1 ≪≫ heq1
    have eY12 : Y₁.repr.obj ≅ Y₂.repr.obj :=
      (λ_ Y₁.repr.obj).symm ≪≫ whiskerRightIso eg_inv.symm Y₁.repr.obj ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso _ eC ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso eg_inv Y₂.repr.obj ≪≫ λ_ Y₂.repr.obj
    have hY_eq : Y₁ = Y₂ :=
      (SimpleClasses.eq_iff_nonempty_iso Y₁ Y₂).mpr
        ⟨⟨D.homMk eY12.hom, D.homMk eY12.inv,
          ObjectProperty.hom_ext _ eY12.hom_inv_id,
          ObjectProperty.hom_ext _ eY12.inv_hom_id⟩⟩
    rw [hY_eq]
  have hsum_img :
      ∑ W ∈ Finset.univ.image φ,
        TauCeti.frobeniusPerronDim.{0} ℂ W.repr ^ 2 = ((q * dD : ℕ) : ℝ) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hφ_inj h), Fintype.sum_prod_type]
    have hterm : ∀ (k : Fin q) (Y : SimpleClasses D.FullSubcategory),
        TauCeti.frobeniusPerronDim.{0} ℂ (φ (k, Y)).repr ^ 2 =
          TauCeti.frobeniusPerronDim.{0} ℂ Y.repr ^ 2 := fun k Y ↦ by
      congr 1
      have _ : Simple Y.repr.obj := (simple_iff_simple_obj Y.repr).1 Y.2
      have _ : Simple (gPow g.1.repr k.1 ⊗ Y.repr.obj) := hsimple_gpow k.1 Y.repr.obj
      let obj : (adjointSubcatProp C).FullSubcategory :=
        ⟨gPow g.1.repr k.1 ⊗ Y.repr.obj,
          (adjointSubcatProp C).prop_tensor (hA_ad _ (prop_gPow hgA k.1))
            (hD_ad _ Y.repr.property)⟩
      have _ : Simple obj := (simple_iff_simple_obj obj).2 inferInstance
      rw [frobeniusPerronDim_fullSubcategory_eq (adjointSubcatProp C) ℂ (φ (k, Y)).repr]
      change TauCeti.frobeniusPerronDim.{0} ℂ
          ((adjointSubcatProp C).ι.obj (SimpleClasses.classOf obj).repr) = _
      rw [frobeniusPerronDim_eq_of_iso ℂ
          ((adjointSubcatProp C).ι.mapIso (SimpleClasses.classOfReprIso obj))]
      change TauCeti.frobeniusPerronDim.{0} ℂ (gPow g.1.repr k.1 ⊗ Y.repr.obj) = _
      rw [frobeniusPerronDim_tensorObj]
      obtain ⟨ep⟩ := gPow_nonempty_iso_pow_repr g k.1
      rw [frobeniusPerronDim_eq_of_iso ℂ ep, (g ^ k.1).2, one_mul,
        frobeniusPerronDim_fullSubcategory_eq D ℂ Y.repr]
    simp_rw [hterm]
    simp only [← frobeniusPerronGlobalDim_def, hD_dim, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast; rfl
  let S_ad_obj : (adjointSubcatProp C).FullSubcategory := ⟨S, hS_ad⟩
  have _ : Simple S_ad_obj := (simple_iff_simple_obj S_ad_obj).2 inferInstance
  let S_ad : SimpleClasses (adjointSubcatProp C).FullSubcategory :=
    SimpleClasses.classOf S_ad_obj
  have hmem : S_ad ∈ Finset.univ.image φ := by
    by_contra hnot
    have hle : ∑ W ∈ insert S_ad (Finset.univ.image φ),
        TauCeti.frobeniusPerronDim.{0} ℂ W.repr ^ 2 ≤ ((q * dD : ℕ) : ℝ) := by
      rw [← hCad_dim, frobeniusPerronGlobalDim_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ ↦ sq_nonneg _)
    rw [Finset.sum_insert hnot, hsum_img] at hle
    have hposS : 0 < TauCeti.frobeniusPerronDim.{0} ℂ S_ad.repr :=
      frobeniusPerronDim_pos_of_simple ℂ S_ad.repr
    nlinarith
  obtain ⟨⟨k, Y⟩, _, hφeq⟩ := Finset.mem_image.mp hmem
  have _ : Simple Y.repr.obj := (simple_iff_simple_obj Y.repr).1 Y.2
  have _ : Simple (gPow g.1.repr k.1 ⊗ Y.repr.obj) := hsimple_gpow k.1 Y.repr.obj
  let obj : (adjointSubcatProp C).FullSubcategory :=
    ⟨gPow g.1.repr k.1 ⊗ Y.repr.obj,
      (adjointSubcatProp C).prop_tensor (hA_ad _ (prop_gPow hgA k.1))
        (hD_ad _ Y.repr.property)⟩
  have _ : Simple obj := (simple_iff_simple_obj obj).2 inferInstance
  refine ⟨k, Y, ⟨?_⟩⟩
  exact (adjointSubcatProp C).ι.mapIso
    ((SimpleClasses.classOfReprIso S_ad_obj).symm ≪≫
      eqToIso (congrArg SimpleClasses.repr hφeq.symm) ≪≫
      SimpleClasses.classOfReprIso obj)

/-- If `C` is braided nilpotent and `C_ad` splits into `A ⊠ D` with `FPdim(A) = q` prime,
`Nat.Coprime q FPdim(D)`, and `g ∈ A` is an invertible simple of order `q`, then there exists
a simple object `Z : C` fixed by `g` (`g ⊗ Z ≅ Z`). -/
theorem exists_fixed_simple_of_adjoint_split
    (hNil : IsNilpotentFusion C)
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (A D : ObjectProperty C) [IsFusionSubcategory A] [IsFusionSubcategory D]
    (hA_ad : A ≤ adjointSubcatProp C) (hD_ad : D ≤ adjointSubcatProp C)
    {q dD : ℕ} (hq : Nat.Prime q) (hcopD : Nat.Coprime q dD)
    (hA_dim : let _ := fullSubcategoryRigidCategory A
      TauCeti.frobeniusPerronGlobalDim.{0} ℂ A.FullSubcategory = (q : ℝ))
    (hD_dim : let _ := fullSubcategoryRigidCategory D
      TauCeti.frobeniusPerronGlobalDim.{0} ℂ D.FullSubcategory = (dD : ℝ))
    (hCad_dim : let _ := fullSubcategoryRigidCategory (adjointSubcatProp C)
      TauCeti.frobeniusPerronGlobalDim.{0} ℂ (adjointSubcatProp C).FullSubcategory =
        ((q * dD : ℕ) : ℝ))
    (g : InvertibleSimpleClasses.{0} ℂ C) (hord : orderOf g = q) (hgA : A g.1.repr) :
    ∃ Z : SimpleClasses C, Nonempty (g.1.repr ⊗ Z.repr ≅ Z.repr) := by
  classical
  let _ := fullSubcategoryRigidCategory A
  let _ := fullSubcategoryRigidCategory D
  let _ := fullSubcategoryRigidCategory (adjointSubcatProp C)
  let _ : NeZero q := ⟨hq.ne_zero⟩
  let _ : Fact (1 < q) := ⟨hq.one_lt⟩
  -- Step 1: `g ∉ D` (since `A ∩ D = Vec` by coprime dimensions)
  have hg_not_D : ¬ D g.1.repr := by
    intro hgD
    obtain ⟨e1⟩ := coprime_inter_nonempty_iso_unit hpos A D hcopD hA_dim hD_dim hgA hgD
    have heq : g = 1 := Subtype.ext <| by
      rw [invertibleSimpleClasses_one_val ℂ]
      exact (SimpleClasses.eq_iff_nonempty_iso _ _).mpr
        ⟨e1 ≪≫ (SimpleClasses.classOfReprIso (𝟙_ C)).symm⟩
    rw [heq, orderOf_one] at hord
    exact hq.ne_one hord.symm
  -- Step 2: There exists a simple `Z : C` with `¬ D (Z.repr ⊗ Z.reprᘁ)`
  have hexZ : ∃ Z : SimpleClasses C, ¬ D (Z.repr ⊗ Z.reprᘁ) := by
    by_contra hall
    push Not at hall
    have hD_adj : ∀ S : SimpleClasses C, S.IsAdjoint → D S.repr := by
      intro S hS
      induction hS with
      | of_tensor_rightDual X U f hf =>
        have _ : IsSplitMono f := isSplitMono_of_nonzero_from_simple hf
        exact prop_of_isSplitMono f (hall X)
      | of_tensor S₁ S₂ U f _ _ hf ih₁ ih₂ =>
        have _ : IsSplitMono f := isSplitMono_of_nonzero_from_simple hf
        exact prop_of_isSplitMono f (D.prop_tensor ih₁ ih₂)
    have hg_adj : g.1.IsAdjoint := by
      have h1 : adjointSubcatProp C g.1.repr := hA_ad g.1.repr hgA
      rw [adjointSubcatProp_def, simpleSetObjProp_repr_iff] at h1
      exact h1
    exact hg_not_D (hD_adj g.1 hg_adj)
  obtain ⟨Z, hZ_not_D⟩ := hexZ
  -- Step 3: Pick a simple summand `S` of `Z ⊗ Zᘁ` with `¬ D S.repr`
  have hexS : ∃ S : SimpleClasses C, (∃ f : S.repr ⟶ Z.repr ⊗ Z.reprᘁ, f ≠ 0) ∧ ¬ D S.repr := by
    have hD_eq := IsFusionSubcategory.eq_simpleSetObjProp D
    rw [hD_eq, simpleSetObjProp_iff] at hZ_not_D
    push Not at hZ_not_D
    obtain ⟨S, hSm, hSnotD⟩ := hZ_not_D
    rw [← SimpleClasses.classOf_repr S, simpleMultiplicities_apply_classOf_ne_zero_iff] at hSm
    exact ⟨S, hSm, hSnotD⟩
  obtain ⟨S, ⟨fS, hfS⟩, hS_not_D⟩ := hexS
  have hS_ad : adjointSubcatProp C S.repr := by
    rw [adjointSubcatProp_def, simpleSetObjProp_repr_iff]
    exact .of_tensor_rightDual Z S fS hfS
  -- Step 4: Decompose `S ≅ gPow g.1.repr k₀ ⊗ Y₀` with `k₀ ≠ 0`
  obtain ⟨k₀, Y₀, ⟨eSY⟩⟩ := exists_gPow_tensor_iso_of_adjoint_split hpos A D hA_ad hD_ad
    hq hcopD hA_dim hD_dim hCad_dim g hord hgA S.repr hS_ad
  have hk₀_ne : k₀.1 ≠ 0 := fun hk0 ↦ hS_not_D <| by
    have eg0 : gPow g.1.repr k₀.1 ≅ 𝟙_ C := eqToIso (congrArg (gPow g.1.repr) hk0)
    have eS_Y : S.repr ≅ Y₀.repr.obj :=
      eSY ≪≫ tensorIso eg0 (Iso.refl Y₀.repr.obj) ≪≫ λ_ Y₀.repr.obj
    exact D.prop_of_iso eS_Y.symm Y₀.repr.property
  -- Step 5: Subsemigroup descent along the upper central series `D_r` of `D`
  let D_sub (r : ℕ) : ObjectProperty D.FullSubcategory :=
    simpleSetObjProp (upperCentralSeriesSimpleSet D.FullSubcategory r)
  have hD_sub_fus (r : ℕ) : IsFusionSubcategory (D_sub r) :=
    instIsFusionSubcategoryUpperCentralSeries r
  have hdesc : ∀ r : ℕ,
      let _ := hD_sub_fus r
      let _ := fullSubcategoryRigidCategory (D_sub r)
      ∃ a : ZMod q, a ≠ 0 ∧
        ∃ Y : SimpleClasses (D_sub r).FullSubcategory,
          ∃ f : (gPow g.1.repr a.val ⊗ Y.repr.obj.obj) ⊗ Z.repr ⟶ Z.repr, f ≠ 0 := by
    intro r
    induction r with
    | zero =>
      dsimp only
      let _ := hD_sub_fus 0
      let _ := fullSubcategoryRigidCategory (D_sub 0)
      let a₀ : ZMod q := (k₀.1 : ZMod q)
      have ha₀_val : a₀.val = k₀.1 := ZMod.val_natCast_of_lt k₀.2
      have ha₀_ne : a₀ ≠ 0 := fun h0 ↦ hk₀_ne <| by
        rw [← ha₀_val, h0, ZMod.val_zero]
      have hY₀_mem : D_sub 0 Y₀.repr := by
        dsimp only [D_sub]
        rw [upperCentralSeriesSimpleSet_zero]
        intro _ _; trivial
      let Y₀' : (D_sub 0).FullSubcategory := ⟨Y₀.repr, hY₀_mem⟩
      have _ : Simple Y₀' := (simple_iff_simple_obj Y₀').2 Y₀.2
      let Y₀c := SimpleClasses.classOf Y₀'
      have eY₀ : Y₀c.repr.obj.obj ≅ Y₀.repr.obj :=
        D.ι.mapIso ((D_sub 0).ι.mapIso (SimpleClasses.classOfReprIso Y₀'))
      have egY_S : gPow g.1.repr a₀.val ⊗ Y₀c.repr.obj.obj ≅ S.repr :=
        tensorIso (eqToIso (congrArg (gPow g.1.repr) ha₀_val)) eY₀ ≪≫ eSY.symm
      have hf_ZZ : ∃ f : gPow g.1.repr a₀.val ⊗ Y₀c.repr.obj.obj ⟶ Z.repr ⊗ Z.reprᘁ, f ≠ 0 :=
        ⟨egY_S.hom ≫ fS, fun h0 ↦ hfS <| by
          simpa [Category.assoc] using congrArg (egY_S.inv ≫ ·) h0⟩
      obtain ⟨f', hf'⟩ := exists_nonzero_from_simple_iff_exists_nonzero_to_simple.mp
        ((exists_nonzero_hom_tensor_rightDual_iff
          (gPow g.1.repr a₀.val ⊗ Y₀c.repr.obj.obj) Z.repr Z.repr).mp hf_ZZ)
      exact ⟨a₀, ha₀_ne, Y₀c, f', hf'⟩
    | succ r ih =>
      dsimp only
      let _ := hD_sub_fus r
      let _ := hD_sub_fus (r + 1)
      let _ := fullSubcategoryRigidCategory (D_sub r)
      let _ := fullSubcategoryRigidCategory (D_sub (r + 1))
      obtain ⟨a, ha, Y, fY, hfY⟩ := ih
      let P : ZMod q → universalGradingGroup (D_sub r).FullSubcategory → Prop := fun b v ↦
        ∃ W : SimpleClasses (D_sub r).FullSubcategory,
          universalGradingGroup.degree W = v ∧
          ∃ f : (gPow g.1.repr b.val ⊗ W.repr.obj.obj) ⊗ Z.repr ⟶ Z.repr, f ≠ 0
      have hP_mul : ∀ b₁ b₂ v₁ v₂, P b₁ v₁ → P b₂ v₂ → P (b₁ + b₂) (v₁ * v₂) := by
        rintro b₁ b₂ v₁ v₂ ⟨W₁, hv₁, f₁, hf₁⟩ ⟨W₂, hv₂, f₂, hf₂⟩
        have _ : IsSplitEpi f₂ := isSplitEpi_of_nonzero_to_simple hf₂
        let X₁ := gPow g.1.repr b₁.val ⊗ W₁.repr.obj.obj
        let X₂ := gPow g.1.repr b₂.val ⊗ W₂.repr.obj.obj
        have hcomp_ne : (α_ X₁ X₂ Z.repr).hom ≫ (X₁ ◁ f₂) ≫ f₁ ≠ 0 := fun h0 ↦ hf₁ <| by
          have h1 := congrArg (fun u ↦ (X₁ ◁ section_ f₂) ≫ (α_ X₁ X₂ Z.repr).inv ≫ u) h0
          simp only [comp_zero, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
            IsSplitEpi.id, whiskerLeft_id, Category.id_comp] at h1
          exact h1
        obtain ⟨ep12⟩ := gPow_nonempty_iso_pow_repr g (b₁.val + b₂.val)
        obtain ⟨epSum⟩ := gPow_nonempty_iso_pow_repr g (b₁ + b₂).val
        have hpow_eq : g ^ (b₁ + b₂).val = g ^ (b₁.val + b₂.val) := by
          rw [ZMod.val_add]
          have h1 : g ^ ((b₁.val + b₂.val) % orderOf g) = g ^ (b₁.val + b₂.val) :=
            pow_mod_orderOf g (b₁.val + b₂.val)
          rwa [hord] at h1
        let eg_add : gPow g.1.repr (b₁ + b₂).val ≅ gPow g.1.repr b₁.val ⊗ gPow g.1.repr b₂.val :=
          epSum ≪≫ eqToIso (congrArg (fun x : InvertibleSimpleClasses.{0} ℂ C ↦ x.1.repr)
            hpow_eq) ≪≫ ep12.symm ≪≫ (gPowAddIso g.1.repr b₁.val b₂.val).symm
        let eswap : gPow g.1.repr (b₁ + b₂).val ⊗ (W₁.repr.obj.obj ⊗ W₂.repr.obj.obj) ≅
            X₁ ⊗ X₂ :=
          tensorIso eg_add (Iso.refl _) ≪≫
            α_ (gPow g.1.repr b₁.val) (gPow g.1.repr b₂.val) _ ≪≫
            whiskerLeftIso (gPow g.1.repr b₁.val)
              ((α_ (gPow g.1.repr b₂.val) W₁.repr.obj.obj W₂.repr.obj.obj).symm ≪≫
                whiskerRightIso (β_ (gPow g.1.repr b₂.val) W₁.repr.obj.obj) W₂.repr.obj.obj ≪≫
                α_ W₁.repr.obj.obj (gPow g.1.repr b₂.val) W₂.repr.obj.obj) ≪≫
            (α_ (gPow g.1.repr b₁.val) W₁.repr.obj.obj X₂).symm
        let f_tot : (gPow g.1.repr (b₁ + b₂).val ⊗ (W₁.repr.obj.obj ⊗ W₂.repr.obj.obj)) ⊗
            Z.repr ⟶ Z.repr :=
          (eswap.hom ▷ Z.repr) ≫ (α_ X₁ X₂ Z.repr).hom ≫ (X₁ ◁ f₂) ≫ f₁
        have hf_tot : f_tot ≠ 0 := fun h0 ↦ hcomp_ne <| by
          simpa [f_tot, ← comp_whiskerRight_assoc] using congrArg ((eswap.inv ▷ Z.repr) ≫ ·) h0
        obtain ⟨W₃_C, h3, hh3, hcomp3⟩ := exists_simple_to_tensor_middle_of_nonzero f_tot hf_tot
        have _ : IsSplitMono h3 := isSplitMono_of_nonzero_from_simple hh3
        have hW₃_D : D W₃_C.repr := prop_of_isSplitMono h3
          (D.prop_tensor W₁.repr.obj.property W₂.repr.obj.property)
        let W₃_D : D.FullSubcategory := ⟨W₃_C.repr, hW₃_D⟩
        have _ : Simple W₃_D := (simple_iff_simple_obj W₃_D).2 W₃_C.2
        have hW₃_Dr : D_sub r W₃_D := by
          have _ : IsSplitMono (D.homMk h3 : W₃_D ⟶ W₁.repr.obj ⊗ W₂.repr.obj) :=
            IsSplitMono.mk' ⟨D.homMk (retraction h3), ObjectProperty.hom_ext _ (IsSplitMono.id h3)⟩
          exact prop_of_isSplitMono (P := D_sub r) (D.homMk h3)
            ((D_sub r).prop_tensor W₁.repr.property W₂.repr.property)
        let W₃_Dr : (D_sub r).FullSubcategory := ⟨W₃_D, hW₃_Dr⟩
        have _ : Simple W₃_Dr := (simple_iff_simple_obj W₃_Dr).2 inferInstance
        let W₃ := SimpleClasses.classOf W₃_Dr
        let eW₃ : W₃.repr.obj.obj ≅ W₃_C.repr :=
          D.ι.mapIso ((D_sub r).ι.mapIso (SimpleClasses.classOfReprIso W₃_Dr))
        let h3_Dr : W₃.repr ⟶ W₁.repr ⊗ W₂.repr :=
          (D_sub r).homMk (D.homMk (eW₃.hom ≫ h3))
        have hh3_Dr : h3_Dr ≠ 0 := fun h0 ↦ hh3 <| by
          have h1 : eW₃.hom ≫ h3 = 0 := congrArg (fun u ↦ u.hom.hom) h0
          simpa [Category.assoc] using congrArg (eW₃.inv ≫ ·) h1
        have hdeg3 : universalGradingGroup.degree W₃ = v₁ * v₂ := by
          rw [← hv₁, ← hv₂]
          exact universalGradingGroup.degree_mul W₁ W₂ W₃ h3_Dr hh3_Dr
        refine ⟨W₃, hdeg3, ((gPow g.1.repr (b₁ + b₂).val ◁ (eW₃.hom ≫ h3)) ▷ Z.repr) ≫ f_tot,
          fun h0 ↦ hcomp3 ?_⟩
        have h1 := congrArg (((gPow g.1.repr (b₁ + b₂).val ◁ eW₃.inv) ▷ Z.repr) ≫ ·) h0
        rw [comp_zero, ← Category.assoc, ← comp_whiskerRight, ← whiskerLeft_comp,
          Iso.inv_hom_id_assoc] at h1
        exact h1
      let _ := fullSubcategoryPivotalCategory D
      have hposD : ∀ X : D.FullSubcategory,
          TauCeti.leftDim X =
            (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ D.FullSubcategory) := fun X ↦ by
        apply ObjectProperty.hom_ext
        rw [leftDim_fullSubcategory, hpos X.obj, frobeniusPerronDim_fullSubcategory_eq]
        rfl
      have hcard_dvd : Nat.card (universalGradingGroup (D_sub r).FullSubcategory) ∣ dD ^ 2 :=
        card_universalGradingGroup_dvd_fpDim_sq hposD hD_dim (D_sub r)
      have hcop_U : Nat.Coprime q (Nat.card (universalGradingGroup (D_sub r).FullSubcategory)) :=
        (hcopD.pow_right 2).coprime_dvd_right hcard_dvd
      obtain ⟨a', ha', W, hW_deg, fW, hfW⟩ :=
        subsemigroup_pow_snd_eq_one P hP_mul ⟨Y, rfl, fY, hfY⟩ ha hcop_U
      have hW_adj : W.IsAdjoint := (universalGradingGroup.degree_eq_one_iff W).mp hW_deg
      have hW_mem : (simpleClassesFullSubcategoryEquiv (D_sub r) W).1 ∈
          upperCentralSeriesSimpleSet D.FullSubcategory (r + 1) := by
        rw [upperCentralSeriesSimpleSet_succ]
        have h1 := (isAdjoint_fullSubcategory_iff (D_sub r) W).mp hW_adj
        have hset : { T : SimpleClasses D.FullSubcategory | D_sub r T.repr } =
            upperCentralSeriesSimpleSet D.FullSubcategory r :=
          Set.ext fun T ↦ simpleSetObjProp_repr_iff _ T
        rwa [hset] at h1
      have hW_Dr1 : D_sub (r + 1) W.repr.obj := by
        have h1 := (simpleSetObjProp_repr_iff
          (upperCentralSeriesSimpleSet D.FullSubcategory (r + 1)) _).mpr hW_mem
        exact (D_sub (r + 1)).prop_of_iso
          (simpleClassesFullSubcategoryEquivReprIso (D_sub r) W) h1
      let W' : (D_sub (r + 1)).FullSubcategory := ⟨W.repr.obj, hW_Dr1⟩
      have _ : Simple W' := (simple_iff_simple_obj W').2 ((simple_iff_simple_obj W.repr).1 W.2)
      let W'c := SimpleClasses.classOf W'
      let eW' : W'c.repr.obj.obj ≅ W.repr.obj.obj :=
        D.ι.mapIso ((D_sub (r + 1)).ι.mapIso (SimpleClasses.classOfReprIso W'))
      refine ⟨a', ha', W'c, ((gPow g.1.repr a'.val ◁ eW'.hom) ▷ Z.repr) ≫ fW, fun h0 ↦ hfW ?_⟩
      have h1 := congrArg (((gPow g.1.repr a'.val ◁ eW'.inv) ▷ Z.repr) ≫ ·) h0
      rw [comp_zero, ← Category.assoc, ← comp_whiskerRight, ← whiskerLeft_comp, Iso.inv_hom_id,
        whiskerLeft_id, id_whiskerRight, Category.id_comp] at h1
      exact h1
  -- Step 6: Evaluate at `m` where `D_m = Vec`, obtaining `g^a ⊗ Z ≅ Z`, hence `g ⊗ Z ≅ Z`
  obtain ⟨m, hm⟩ := isNilpotentFusion_fullSubcategory D hNil
  let _ := hD_sub_fus m
  let _ := fullSubcategoryRigidCategory (D_sub m)
  obtain ⟨a, ha, Y, fY, hfY⟩ := hdesc m
  have hY_unit : Nonempty (Y.repr.obj.obj ≅ 𝟙_ C) := by
    have hY_mem : (simpleClassesFullSubcategoryEquiv (D_sub m) Y).1 ∈
        upperCentralSeriesSimpleSet D.FullSubcategory m := by
      have h1 := (simpleClassesFullSubcategoryEquiv (D_sub m) Y).2
      exact (simpleSetObjProp_repr_iff _ _).mp h1
    have hY_eq : (simpleClassesFullSubcategoryEquiv (D_sub m) Y).1 =
        SimpleClasses.classOf (𝟙_ D.FullSubcategory) :=
      Set.mem_singleton_iff.mp (hm ▸ hY_mem)
    have e1 := simpleClassesFullSubcategoryEquivReprIso (D_sub m) Y
    have e2 : (simpleClassesFullSubcategoryEquiv (D_sub m) Y).1.repr ≅ 𝟙_ D.FullSubcategory :=
      eqToIso (congrArg SimpleClasses.repr hY_eq) ≪≫
        SimpleClasses.classOfReprIso (𝟙_ D.FullSubcategory)
    exact ⟨D.ι.mapIso (e1.symm ≪≫ e2)⟩
  obtain ⟨eY1⟩ := hY_unit
  let fZ : gPow g.1.repr a.val ⊗ Z.repr ⟶ Z.repr :=
    (((ρ_ (gPow g.1.repr a.val)).inv ≫ gPow g.1.repr a.val ◁ eY1.inv) ▷ Z.repr) ≫ fY
  have hfZ : fZ ≠ 0 := fun h0 ↦ hfY <| by
    have h1 := congrArg (((gPow g.1.repr a.val ◁ eY1.hom ≫ (ρ_ (gPow g.1.repr a.val)).hom) ▷
      Z.repr) ≫ ·) h0
    dsimp only [fZ] at h1
    rw [comp_zero, ← Category.assoc, ← comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc,
      ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, id_whiskerRight, Category.id_comp] at h1
    exact h1
  have _ : Simple (gPow g.1.repr a.val ⊗ Z.repr) := by
    obtain ⟨ep⟩ := gPow_nonempty_iso_pow_repr g a.val
    have _ : Simple ((g ^ a.val).1.repr ⊗ Z.repr) :=
      simple_tensor_invertible_left (g ^ a.val) Z.repr
    exact Simple.of_iso (tensorIso ep (Iso.refl Z.repr))
  have _ : IsSplitMono fZ := isSplitMono_of_nonzero_from_simple hfZ
  have _ : IsIso fZ := (Simple.mono_isIso_iff_nonzero fZ).mpr hfZ
  have ha0 : a.val ≠ 0 := fun h0 ↦ ha (by rw [← ZMod.natCast_zmod_val a, h0, Nat.cast_zero])
  exact ⟨Z, iso_tensor_of_pow_iso_tensor g hq hord Z.repr ha0 a.val_lt ⟨asIso fZ⟩⟩

end FixedSimple

end

end PaperLib.CategoryTheory
