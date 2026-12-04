module

public import PaperLib.Condensed.Solid.SolidMeasureNullSeqDual.NullSequenceShift

import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Sites.Coherent.RegularSheaves
import Mathlib.CategoryTheory.Sites.Coherent.SheafComparison
import Mathlib.Condensed.Discrete.Module
import Mathlib.Condensed.Light.Explicit
import Mathlib.Topology.Category.LightProfinite.Basic
import Mathlib.Topology.Category.LightProfinite.EffectiveEpi

/-!
# Light-Solid Evaluation and Block-Map Approximations

This module provides the sheaf-theoretic and light-solid evaluation machinery underlying the
null-sequence presentation of `∏_ℕ ℤ_disc` in `LightCondAb` under standard Lean axioms:

* **Null-sequence hom representation**: `Condensed.SixFuncSolidMeasures.nullSeqPHomEquiv`
  identifying morphisms `lightNullSeqGenerator ⟶ M` with sections on `ℕ∪{∞}` vanishing at `∞`.
* **Light-solid evaluation**: `Condensed.SixFuncSolidMeasures.evalShift`,
  `Condensed.SixFuncSolidMeasures.evalShift_natural`,
  `Condensed.SixFuncSolidMeasures.evalShift_disjoint_add`,
  `Condensed.SixFuncSolidMeasures.evalShift_compress`, and
  `Condensed.SixFuncSolidMeasures.evalShift_map`.
* **Block-decomposition evaluation**: `Condensed.SixFuncSolidMeasures.blockPsi`,
  `Condensed.SixFuncSolidMeasures.evalBlockD`,
  `Condensed.SixFuncSolidMeasures.evalBlockD_eq_of_le`,
  `Condensed.SixFuncSolidMeasures.evalBlockD_add`, and
  `Condensed.SixFuncSolidMeasures.evalBlockD_cancel`.
* **Sheaf helpers**: `Condensed.SixFuncSolidMeasures.sheaf_map_comp` and closed-cover
  uniqueness `Condensed.SixFuncSolidMeasures.sheaf_eq_of_two_closed_cover`.
-/

public section

universe u v w

open CategoryTheory Limits Opposite Condensed
open PaperLib.Condensed.AbExactness Condensed.SolidStability
open MonoidalCategory LightProfinite OnePoint
open scoped ZeroObject

namespace Condensed.SixFuncSolidMeasures

open Condensed.NuclearLiquidSolid PaperLib.Condensed.Solid

noncomputable section

section SheafHelpers

private def lightProdIso (X Y : LightProfinite.{0}) :
    X ⊗ Y ≅ LightProfinite.of (X × Y) :=
  let fst' : LightProfinite.of (X × Y) ⟶ X := ConcreteCategory.ofHom ⟨Prod.fst, continuous_fst⟩
  let snd' : LightProfinite.of (X × Y) ⟶ Y := ConcreteCategory.ofHom ⟨Prod.snd, continuous_snd⟩
  { hom := ConcreteCategory.ofHom
      ⟨fun z ↦ (CartesianMonoidalCategory.fst X Y z, CartesianMonoidalCategory.snd X Y z),
        (CartesianMonoidalCategory.fst X Y).hom.hom.continuous.prodMk
          (CartesianMonoidalCategory.snd X Y).hom.hom.continuous⟩
    inv := CartesianMonoidalCategory.lift fst' snd'
    hom_inv_id := by
      apply CartesianMonoidalCategory.hom_ext <;> (ext z; simp [fst', snd'])
    inv_hom_id := by
      refine ConcreteCategory.hom_ext _ _ fun z ↦ Prod.ext ?_ ?_
      · exact ConcreteCategory.congr_hom (CartesianMonoidalCategory.lift_fst fst' snd') z
      · exact ConcreteCategory.congr_hom (CartesianMonoidalCategory.lift_snd fst' snd') z }

private def freeTensorIso (X Y : LightProfinite.{0}) :
    (LightCondensed.free ℤ).obj X.toCondensed ⊗ (LightCondensed.free ℤ).obj Y.toCondensed ≅
      (LightCondensed.free ℤ).obj (LightProfinite.of (X × Y)).toCondensed :=
  Functor.Monoidal.μIso (LightCondensed.free ℤ) X.toCondensed Y.toCondensed ≪≫
    (LightCondensed.free ℤ).mapIso (Functor.Monoidal.μIso lightProfiniteToLightCondSet X Y) ≪≫
    (LightCondensed.free ℤ).mapIso (lightProfiniteToLightCondSet.mapIso (lightProdIso X Y))

private lemma tensorLeft_additive (Y : LightCondAb) : (tensorLeft Y).Additive := by
  have : HasFiniteBiproducts LightCondAb := Abelian.hasFiniteBiproducts
  have : PreservesFiniteColimits (tensorLeft Y) := inferInstance
  have : PreservesBinaryBiproducts (tensorLeft Y) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts (tensorLeft Y)
  have : (tensorLeft Y).PreservesZeroMorphisms := ⟨fun A B ↦ by
    have hinit : IsInitial (Y ⊗ (0 : LightCondAb)) :=
      IsInitial.ofUniqueHom
        (fun Z ↦ MonoidalClosed.uncurry (0 : (0 : LightCondAb) ⟶ (ihom Y).obj Z))
        (fun Z m ↦ MonoidalClosed.curry_injective ((Limits.isZero_zero _).eq_of_src _ _))
    have h0B : (tensorLeft Y).map (0 : (0 : LightCondAb) ⟶ B) = 0 := hinit.hom_ext _ _
    rw [show (0 : A ⟶ B) = (0 : A ⟶ (0 : LightCondAb)) ≫ (0 : 0 ⟶ B) by simp,
      Functor.map_comp, h0B, comp_zero]⟩
  exact Functor.additive_of_preservesBinaryBiproducts (tensorLeft Y)

private lemma tensorRight_additive (X : LightCondAb) : (tensorRight X).Additive := by
  have : (tensorLeft X).Additive := tensorLeft_additive X
  exact Functor.additive_of_iso (BraidedCategory.tensorLeftIsoTensorRight X)

private lemma sub_whiskerRight' {A B : LightCondAb} (f g : A ⟶ B) (X : LightCondAb) :
    (f - g) ▷ X = f ▷ X - g ▷ X :=
  have := tensorRight_additive X; (tensorRight X).map_sub

private lemma zero_whiskerRight' {A B : LightCondAb} (X : LightCondAb) :
    (0 : A ⟶ B) ▷ X = 0 :=
  have := tensorRight_additive X; (tensorRight X).map_zero (X := A) (Y := B)

private lemma freeTensorIso_natural_left {X X' Y : LightProfinite.{0}} (f : X ⟶ X') :
    ((LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map f) ▷
      (LightCondensed.free ℤ).obj Y.toCondensed) ≫ (freeTensorIso X' Y).hom =
      (freeTensorIso X Y).hom ≫
        (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map
          (ConcreteCategory.ofHom
            ⟨Prod.map f id, f.hom.hom.continuous.prodMap continuous_id⟩)) := by
  have hprod : f ▷ Y ≫ (lightProdIso X' Y).hom = (lightProdIso X Y).hom ≫
      ConcreteCategory.ofHom ⟨Prod.map f id, f.hom.hom.continuous.prodMap continuous_id⟩ := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦ Prod.ext ?_ ?_
    · change (f ▷ Y ≫ CartesianMonoidalCategory.fst X' Y) z = _
      rw [CartesianMonoidalCategory.whiskerRight_fst]; rfl
    · change (f ▷ Y ≫ CartesianMonoidalCategory.snd X' Y) z = _
      rw [CartesianMonoidalCategory.whiskerRight_snd]; rfl
  dsimp only [freeTensorIso, Iso.trans_hom, Functor.mapIso_hom, Functor.Monoidal.μIso_hom]
  simp only [← Category.assoc]
  rw [Functor.LaxMonoidal.μ_natural_left (F := LightCondensed.free ℤ)]
  simp only [Category.assoc]
  congr 1
  rw [← Functor.map_comp_assoc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  congr 1
  rw [Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc (F := lightProfiniteToLightCondSet),
    ← Functor.map_comp, ← Functor.map_comp, hprod]

private lemma freeLight_zero (T : LightProfinite.{0}) (M : LightCondAb) :
    freeLightCondModAdjunctionHomEquiv T M 0 = 0 := by
  simpa using freeLightCondModAdjunctionHomEquiv_comp_right T
    (0 : (LightCondensed.free ℤ).obj T.toCondensed ⟶ M) (0 : M ⟶ M)

private lemma freeLight_sub (T : LightProfinite.{0}) (M : LightCondAb)
    (u v : (LightCondensed.free ℤ).obj T.toCondensed ⟶ M) :
    freeLightCondModAdjunctionHomEquiv T M (u - v) =
      freeLightCondModAdjunctionHomEquiv T M u - freeLightCondModAdjunctionHomEquiv T M v := by
  have h (w : (LightCondensed.free ℤ).obj T.toCondensed ⟶ M) :
      freeLightCondModAdjunctionHomEquiv T M w =
        w.hom.app ⟨T⟩ (freeLightCondModAdjunctionHomEquiv T _ (𝟙 _)) := by
    simpa [Category.id_comp] using freeLightCondModAdjunctionHomEquiv_comp_right T (𝟙 _) w
  rw [h (u - v), h u, h v]; rfl

/-- Composition of restriction maps on a light condensed abelian group `M`. -/
lemma sheaf_map_comp {X Y Z : LightProfinite.{0}} (M : LightCondAb)
    (f : X ⟶ Y) (g : Y ⟶ Z) (s : M.obj.obj ⟨Z⟩) :
    M.obj.map (f ≫ g).op s = M.obj.map f.op (M.obj.map g.op s) := by
  rw [op_comp, Functor.map_comp]; rfl

/-- Morphism `ℤ ⟶ X` in `ModuleCat ℤ` picking out `a : X` at `1`. -/
def zSpanHom {X : ModuleCat.{0} ℤ} (a : X) : ModuleCat.of ℤ ℤ ⟶ X :=
  ModuleCat.ofHom (X := ModuleCat.of ℤ ℤ) (Y := X) (LinearMap.toSpanSingleton ℤ X a)

/-- Evaluating `zSpanHom a` at `1` recovers `a`. -/
@[simp] lemma zSpanHom_one {X : ModuleCat.{0} ℤ} (a : X) :
    (zSpanHom a).hom (1 : ℤ) = a :=
  X.isModule.one_smul a

/-- Evaluating `zSpanHom a ≫ f` at `1` equals `f.hom a`. -/
lemma zSpanHom_comp_one {X Y : ModuleCat.{0} ℤ} (a : X) (f : X ⟶ Y) :
    (zSpanHom a ≫ f).hom (1 : ℤ) = f.hom a := by
  change f.hom ((zSpanHom a).hom (1 : ℤ)) = f.hom a
  rw [zSpanHom_one]

private lemma sheaf_map_injective_of_surjective {X B : LightProfinite.{0}} (π : X ⟶ B)
    (hπ : Function.Surjective π) (M : LightCondAb) :
    Function.Injective (M.obj.map π.op) := by
  have : EffectiveEpi π := (LightProfinite.effectiveEpi_iff_surjective π).mpr hπ
  have hfork := (LightCondensed.equalizerCondition M π
    (pullback.cone π π) (pullback.isLimit π π)).some
  have hmono : Mono (M.obj.map π.op) := mono_of_isLimit_fork hfork
  exact (ModuleCat.mono_iff_injective (M.obj.map π.op)).mp hmono

private lemma sheaf_eq_of_sum_inl_inr {A B : LightProfinite.{0}} (M : LightCondAb)
    {x y : M.obj.obj ⟨LightProfinite.of (A ⊕ B)⟩}
    (hL : M.obj.map (ConcreteCategory.ofHom (X := A) (Y := LightProfinite.of (A ⊕ B))
        ⟨Sum.inl, continuous_inl⟩).op x =
      M.obj.map (ConcreteCategory.ofHom (X := A) (Y := LightProfinite.of (A ⊕ B))
        ⟨Sum.inl, continuous_inl⟩).op y)
    (hR : M.obj.map (ConcreteCategory.ofHom (X := B) (Y := LightProfinite.of (A ⊕ B))
        ⟨Sum.inr, continuous_inr⟩).op x =
      M.obj.map (ConcreteCategory.ofHom (X := B) (Y := LightProfinite.of (A ⊕ B))
        ⟨Sum.inr, continuous_inr⟩).op y) : x = y := by
  let X : Fin 2 → LightProfinite.{0} := ![A, B]
  let c := CompHausLike.finiteCoproduct.cofan X
  have hcont0 : Continuous (fun a : A ↦ (⟨0, a⟩ : Σ i : Fin 2, X i)) :=
    continuous_sigmaMk (σ := fun i : Fin 2 ↦ (X i : Type)) (i := (0 : Fin 2))
  have hcont1 : Continuous (fun b : B ↦ (⟨1, b⟩ : Σ i : Fin 2, X i)) :=
    continuous_sigmaMk (σ := fun i : Fin 2 ↦ (X i : Type)) (i := (1 : Fin 2))
  let eSum : LightProfinite.of (A ⊕ B) ≅ c.pt :=
    { hom := ConcreteCategory.ofHom
        ⟨Sum.elim (fun a ↦ ⟨0, a⟩) (fun b ↦ ⟨1, b⟩), continuous_sum_dom.mpr ⟨hcont0, hcont1⟩⟩
      inv := ConcreteCategory.ofHom
        ⟨fun p ↦ match p with | ⟨0, a⟩ => Sum.inl a | ⟨1, b⟩ => Sum.inr b,
          continuous_sigma_iff.mpr fun i ↦ by
            fin_cases i
            · exact continuous_inl
            · exact continuous_inr⟩
      hom_inv_id := by ext s; cases s <;> rfl
      inv_hom_id := by ext ⟨i, a⟩; fin_cases i <;> rfl }
  have hlim : IsLimit (M.obj.mapCone (Cofan.op c)) :=
    isLimitOfPreserves M.obj (Cofan.IsColimit.op (CompHausLike.finiteCoproduct.isColimit X))
  let x' : (M.obj.mapCone (Cofan.op c)).pt := M.obj.map eSum.inv.op x
  let y' : (M.obj.mapCone (Cofan.op c)).pt := M.obj.map eSum.inv.op y
  have hlm : zSpanHom x' = zSpanHom y' := hlim.hom_ext fun ⟨i⟩ ↦ by
    refine ModuleCat.hom_ext <| LinearMap.ext_ring ?_
    rw [zSpanHom_comp_one, zSpanHom_comp_one]
    fin_cases i
    · change M.obj.map (c.inj 0).op (M.obj.map eSum.inv.op x) =
        M.obj.map (c.inj 0).op (M.obj.map eSum.inv.op y)
      rw [← sheaf_map_comp, ← sheaf_map_comp]; exact hL
    · change M.obj.map (c.inj 1).op (M.obj.map eSum.inv.op x) =
        M.obj.map (c.inj 1).op (M.obj.map eSum.inv.op y)
      rw [← sheaf_map_comp, ← sheaf_map_comp]; exact hR
  have hEq' : x' = y' := by
    have h1 := LinearMap.congr_fun (congr_arg ModuleCat.Hom.hom hlm) (1 : ℤ)
    rw [zSpanHom_one, zSpanHom_one] at h1; exact h1
  have hback := congrArg (M.obj.map eSum.hom.op) hEq'
  change M.obj.map eSum.hom.op (M.obj.map eSum.inv.op x) =
    M.obj.map eSum.hom.op (M.obj.map eSum.inv.op y) at hback
  rw [← sheaf_map_comp, ← sheaf_map_comp, Iso.hom_inv_id, op_id,
    CategoryTheory.Functor.map_id] at hback
  exact hback

/-- Two sections of a light condensed abelian group `M` on `X` agree if they agree on two closed
subsets covering `X`. -/
lemma sheaf_eq_of_two_closed_cover {X : LightProfinite.{0}} (M : LightCondAb)
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hcov : ∀ x : X, x ∈ A ∨ x ∈ B)
    {x y : M.obj.obj ⟨X⟩}
    (hEqA : ∀ [CompactSpace A],
      M.obj.map (ConcreteCategory.ofHom (X := LightProfinite.of A) (Y := X)
          ⟨Subtype.val, continuous_subtype_val⟩).op x =
        M.obj.map (ConcreteCategory.ofHom (X := LightProfinite.of A) (Y := X)
          ⟨Subtype.val, continuous_subtype_val⟩).op y)
    (hEqB : ∀ [CompactSpace B],
      M.obj.map (ConcreteCategory.ofHom (X := LightProfinite.of B) (Y := X)
          ⟨Subtype.val, continuous_subtype_val⟩).op x =
        M.obj.map (ConcreteCategory.ofHom (X := LightProfinite.of B) (Y := X)
          ⟨Subtype.val, continuous_subtype_val⟩).op y) :
    x = y := by
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA.isCompact
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB.isCompact
  let π : LightProfinite.of (LightProfinite.of A ⊕ LightProfinite.of B) ⟶ X :=
    ConcreteCategory.ofHom
      ⟨Sum.elim Subtype.val Subtype.val,
        continuous_sum_dom.mpr ⟨continuous_subtype_val, continuous_subtype_val⟩⟩
  have hsurj : Function.Surjective π := fun z ↦
    (hcov z).elim (fun hz ↦ ⟨Sum.inl ⟨z, hz⟩, rfl⟩) (fun hz ↦ ⟨Sum.inr ⟨z, hz⟩, rfl⟩)
  refine sheaf_map_injective_of_surjective π hsurj M ?_
  refine sheaf_eq_of_sum_inl_inr (A := LightProfinite.of A) (B := LightProfinite.of B) M ?_ ?_
  · rw [← sheaf_map_comp, ← sheaf_map_comp]; exact hEqA
  · rw [← sheaf_map_comp, ← sheaf_map_comp]; exact hEqB

/-- Morphisms out of `lightNullSeqGenerator` into `M : LightCondAb` correspond bijectively to
sections of `M` over `ℕ∪{∞}` vanishing at `∞`. -/
def nullSeqPHomEquiv (M : LightCondAb) :
    (lightNullSeqGenerator ⟶ M) ≃
      { y : M.obj.obj ⟨ℕ∪{∞}⟩ // M.obj.map natUnionInftyInftyHom.op y = 0 } where
  toFun f :=
    ⟨freeLightCondModAdjunctionHomEquiv (ℕ∪{∞}) M (lightNullSeqGeneratorRetract.r ≫ f), by
      have hl := freeLightCondModAdjunctionHomEquiv_comp_left natUnionInftyInftyHom M
        (lightNullSeqGeneratorRetract.r ≫ f)
      refine hl.symm.trans ?_
      rw [← lightNullSeqInftySection_eq_hom, ← Category.assoc,
        lightNullSeqInftySection_comp_retract_r, zero_comp, freeLight_zero]⟩
  invFun y :=
    lightNullSeqGeneratorRetract.i ≫ (freeLightCondModAdjunctionHomEquiv (ℕ∪{∞}) M).symm y.1
  left_inv f := by
    dsimp only
    rw [Equiv.symm_apply_apply, ← Category.assoc, lightNullSeqGeneratorRetract.retract,
      Category.id_comp]
  right_inv y := by
    apply Subtype.ext; dsimp only
    have hsec : lightNullSeqInftySection ≫
        (freeLightCondModAdjunctionHomEquiv (ℕ∪{∞}) M).symm y.1 = 0 := by
      apply (freeLightCondModAdjunctionHomEquiv _ M).injective
      rw [freeLight_zero]
      have h := freeLightCondModAdjunctionHomEquiv_comp_left natUnionInftyInftyHom M
        ((freeLightCondModAdjunctionHomEquiv (ℕ∪{∞}) M).symm y.1)
      rw [Equiv.apply_symm_apply] at h
      rw [lightNullSeqInftySection_eq_hom]
      exact h.trans y.2
    have h1 : lightNullSeqGeneratorRetract.r ≫ lightNullSeqGeneratorRetract.i ≫
        (freeLightCondModAdjunctionHomEquiv (ℕ∪{∞}) M).symm y.1 =
        (freeLightCondModAdjunctionHomEquiv (ℕ∪{∞}) M).symm y.1 := by
      rw [← Category.assoc, lightNullSeqGeneratorRetract_r_comp_i, Preadditive.sub_comp,
        Category.id_comp, Category.assoc, hsec, comp_zero, sub_zero]
    rw [h1, Equiv.apply_symm_apply]

/-- Definitional formula for `nullSeqPHomEquiv`. -/
lemma nullSeqPHomEquiv_apply (M : LightCondAb) (f : lightNullSeqGenerator ⟶ M) :
    (nullSeqPHomEquiv M f).1 =
      freeLightCondModAdjunctionHomEquiv (ℕ∪{∞}) M (lightNullSeqGeneratorRetract.r ≫ f) := by
  rfl

/-- Naturality of `nullSeqPHomEquiv` under postcomposition in `LightCondAb`. -/
lemma nullSeqPHomEquiv_comp_right {M₁ M₂ : LightCondAb} (f : lightNullSeqGenerator ⟶ M₁)
    (g : M₁ ⟶ M₂) :
    (nullSeqPHomEquiv M₂ (f ≫ g)).1 = g.hom.app ⟨ℕ∪{∞}⟩ (nullSeqPHomEquiv M₁ f).1 := by
  rw [nullSeqPHomEquiv_apply, nullSeqPHomEquiv_apply, ← Category.assoc]
  exact freeLightCondModAdjunctionHomEquiv_comp_right (ℕ∪{∞})
    (lightNullSeqGeneratorRetract.r ≫ f) g

end SheafHelpers

section ShiftEvaluation

/-- A map `OnePoint ℕ × T → OnePoint ℕ` sending `(∞, t)` to `∞` is continuous if each finite
slice `t ↦ ψ (some m, t)` is locally constant and each value `some k` occurs in only finitely many
slices. -/
lemma continuous_of_slice_lc_and_bdd {T : LightProfinite.{0}}
    (ψ : OnePoint ℕ × T → OnePoint ℕ) (hinf : ∀ t : T, ψ ((∞ : OnePoint ℕ), t) = ∞)
    (hlc : ∀ m : ℕ, IsLocallyConstant fun t : T ↦ ψ (OnePoint.some m, t))
    (hbdd : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ t : T, ψ (OnePoint.some m, t) ≠ OnePoint.some k) :
    Continuous ψ := by
  classical
  rw [continuous_def]
  intro U hU
  by_cases hUinf : (∞ : OnePoint ℕ) ∈ U
  · rw [OnePoint.isOpen_iff_of_mem hUinf] at hU
    have hfin : (OnePoint.some ⁻¹' U)ᶜ.Finite := hU.2.finite_of_discrete
    let F : Finset ℕ := hfin.toFinset
    let N : ℕ := F.sup fun k ↦ (hbdd k).choose
    have hsub : (ψ ⁻¹' U)ᶜ =
        ⋃ m ∈ Finset.range N, ({OnePoint.some m} : Set (OnePoint ℕ)) ×ˢ
          {t : T | ψ (OnePoint.some m, t) ∉ U} := by
      ext ⟨x, t⟩
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_iUnion, Finset.mem_range,
        Set.mem_prod, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · intro hnot
        cases x using OnePoint.rec with
        | infty => rw [hinf t] at hnot; exact absurd hUinf hnot
        | coe m =>
          refine ⟨m, ?_, rfl, hnot⟩
          by_contra hlt; push Not at hlt
          cases hval : ψ (OnePoint.some m, t) using OnePoint.rec with
          | infty => rw [hval] at hnot; exact absurd hUinf hnot
          | coe k =>
            have hkF : k ∈ F := hfin.mem_toFinset.mpr (by rwa [hval] at hnot)
            have hle : (hbdd k).choose ≤ N := Finset.le_sup (f := fun k ↦ (hbdd k).choose) hkF
            exact (hbdd k).choose_spec m (le_trans hle hlt) t hval
      · rintro ⟨m, _, rfl, hnot⟩; exact hnot
    have hclosed : IsClosed (ψ ⁻¹' U)ᶜ := by
      rw [hsub]
      refine isClosed_biUnion_finset fun m _ ↦ ?_
      exact isClosed_singleton.prod (isClosed_compl_iff.mpr (hlc m U))
    exact isClosed_compl_iff.mp hclosed
  · rw [isOpen_iff_forall_mem_open]
    rintro ⟨x, t⟩ hxt
    cases x using OnePoint.rec with
    | infty =>
      change ψ ((∞ : OnePoint ℕ), t) ∈ U at hxt
      rw [hinf t] at hxt; exact absurd hxt hUinf
    | coe m =>
      have hopen_m : IsOpen ({OnePoint.some m} : Set (OnePoint ℕ)) :=
        (OnePoint.isOpen_iff_of_notMem (Option.some_ne_none m).symm).mpr (isOpen_discrete _)
      have hopen_t : IsOpen {t' : T | ψ (OnePoint.some m, t') ∈ U} := hlc m U
      refine ⟨{OnePoint.some m} ×ˢ {t' : T | ψ (OnePoint.some m, t') ∈ U}, ?_,
        hopen_m.prod hopen_t, ⟨rfl, hxt⟩⟩
      rintro ⟨x', t'⟩ ⟨hx', ht'⟩
      rw [Set.mem_singleton_iff] at hx'; subst hx'; exact ht'

/-- Inclusion `{∞} × T ↪ (ℕ∪{∞}) × T` in `LightProfinite`. -/
@[expose] def inftyProdMap (T : LightProfinite.{0}) :
    LightProfinite.of (LightProfinite.of PUnit × T) ⟶ LightProfinite.of ((ℕ∪{∞}) × T) :=
  ConcreteCategory.ofHom ⟨fun p ↦ ((∞ : OnePoint ℕ), p.2), continuous_const.prodMk continuous_snd⟩

/-- Shift self-map `((ℕ∪{∞}) × T) ⟶ ((ℕ∪{∞}) × T)` acting on the first factor. -/
@[expose] def shiftProdMap (T : LightProfinite.{0}) :
    LightProfinite.of ((ℕ∪{∞}) × T) ⟶ LightProfinite.of ((ℕ∪{∞}) × T) :=
  ConcreteCategory.ofHom
    ⟨fun p ↦ (natUnionInftyShift p.1, p.2),
      (natUnionInftyShift.hom.hom.continuous.comp continuous_fst).prodMk continuous_snd⟩

/-- Inclusion `T ↪ (ℕ∪{∞}) × T` at index `0`. -/
@[expose] def zeroSliceMap (T : LightProfinite.{0}) :
    T ⟶ LightProfinite.of ((ℕ∪{∞}) × T) :=
  ConcreteCategory.ofHom ⟨fun t ↦ (OnePoint.some 0, t), continuous_const.prodMk continuous_id⟩

private def nullSeqPTensorEquiv (T : LightProfinite.{0}) (M : LightCondAb) :
    (lightNullSeqGenerator ⊗ (LightCondensed.free ℤ).obj T.toCondensed ⟶ M) ≃
      { x : M.obj.obj ⟨LightProfinite.of ((ℕ∪{∞}) × T)⟩ //
        M.obj.map (inftyProdMap T).op x = 0 } where
  toFun f :=
    ⟨freeLightCondModAdjunctionHomEquiv (LightProfinite.of ((ℕ∪{∞}) × T)) M
        ((freeTensorIso (ℕ∪{∞}) T).inv ≫
          (lightNullSeqGeneratorRetract.r ▷ (LightCondensed.free ℤ).obj T.toCondensed) ≫ f), by
      have hl := freeLightCondModAdjunctionHomEquiv_comp_left (inftyProdMap T) M
        ((freeTensorIso (ℕ∪{∞}) T).inv ≫
          (lightNullSeqGeneratorRetract.r ▷ (LightCondensed.free ℤ).obj T.toCondensed) ≫ f)
      refine hl.symm.trans ?_
      have hcomm : (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map (inftyProdMap T)) ≫
            (freeTensorIso (ℕ∪{∞}) T).inv =
          (freeTensorIso (LightProfinite.of PUnit) T).inv ≫
            (lightNullSeqInftySection ▷ (LightCondensed.free ℤ).obj T.toCondensed) := by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, lightNullSeqInftySection_eq_hom]
        exact (freeTensorIso_natural_left natUnionInftyInftyHom).symm
      rw [← Category.assoc, hcomm, Category.assoc, ← comp_whiskerRight_assoc,
        lightNullSeqInftySection_comp_retract_r, zero_whiskerRight', zero_comp, comp_zero,
        freeLight_zero]⟩
  invFun x :=
    (lightNullSeqGeneratorRetract.i ▷ (LightCondensed.free ℤ).obj T.toCondensed) ≫
      (freeTensorIso (ℕ∪{∞}) T).hom ≫
      (freeLightCondModAdjunctionHomEquiv (LightProfinite.of ((ℕ∪{∞}) × T)) M).symm x.1
  left_inv f := by
    dsimp only
    rw [Equiv.symm_apply_apply, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
      lightNullSeqGeneratorRetract.retract, id_whiskerRight, Category.id_comp]
  right_inv x := by
    apply Subtype.ext; dsimp only
    let g := (freeLightCondModAdjunctionHomEquiv (LightProfinite.of ((ℕ∪{∞}) × T)) M).symm x.1
    have hsec : (lightNullSeqInftySection ▷ (LightCondensed.free ℤ).obj T.toCondensed) ≫
        (freeTensorIso (ℕ∪{∞}) T).hom ≫ g = 0 := by
      rw [lightNullSeqInftySection_eq_hom, ← Category.assoc,
        freeTensorIso_natural_left natUnionInftyInftyHom, Category.assoc]
      have hsub : (LightCondensed.free ℤ).map
          (lightProfiniteToLightCondSet.map (inftyProdMap T)) ≫ g = 0 := by
        apply (freeLightCondModAdjunctionHomEquiv _ M).injective
        rw [freeLight_zero]
        have hl := freeLightCondModAdjunctionHomEquiv_comp_left (inftyProdMap T) M g
        refine hl.trans ?_
        dsimp only [g]; rw [Equiv.apply_symm_apply]; exact x.2
      exact (show _ = (LightCondensed.free ℤ).map
        (lightProfiniteToLightCondSet.map (inftyProdMap T)) from rfl) ▸ by
        rw [hsub, comp_zero]
    have h1 : (freeTensorIso (ℕ∪{∞}) T).inv ≫
        (lightNullSeqGeneratorRetract.r ▷ (LightCondensed.free ℤ).obj T.toCondensed) ≫
        (lightNullSeqGeneratorRetract.i ▷ (LightCondensed.free ℤ).obj T.toCondensed) ≫
        (freeTensorIso (ℕ∪{∞}) T).hom ≫ g = g := by
      rw [← comp_whiskerRight_assoc, lightNullSeqGeneratorRetract_r_comp_i, sub_whiskerRight',
        id_whiskerRight, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
        Iso.inv_hom_id_assoc, comp_whiskerRight_assoc, hsec, comp_zero, comp_zero, sub_zero]
    rw [h1]; exact Equiv.apply_symm_apply _ x.1

private lemma nullSeqPTensorEquiv_shift (T : LightProfinite.{0}) (M : LightCondAb)
    (h : lightNullSeqGenerator ⊗ (LightCondensed.free ℤ).obj T.toCondensed ⟶ M) :
    (nullSeqPTensorEquiv T M
      ((oneSubNullSeqShift ▷ (LightCondensed.free ℤ).obj T.toCondensed) ≫ h)).1 =
      (nullSeqPTensorEquiv T M h).1 -
        M.obj.map (shiftProdMap T).op (nullSeqPTensorEquiv T M h).1 := by
  dsimp only [nullSeqPTensorEquiv, Equiv.coe_fn_mk]
  rw [oneSubNullSeqShift_def, sub_whiskerRight', id_whiskerRight,
    Preadditive.sub_comp _ _ h, Category.id_comp,
    Preadditive.comp_sub (lightNullSeqGeneratorRetract.r ▷
      (LightCondensed.free ℤ).obj T.toCondensed),
    Preadditive.comp_sub (freeTensorIso (ℕ∪{∞}) T).inv, freeLight_sub]
  congr 1
  rw [← comp_whiskerRight_assoc, lightNullSeqGeneratorRetract_r_comp_shift,
    comp_whiskerRight_assoc]
  have hnat : (freeTensorIso (ℕ∪{∞}) T).inv ≫
        ((LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map natUnionInftyShift) ▷
          (LightCondensed.free ℤ).obj T.toCondensed) =
      (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map (shiftProdMap T)) ≫
        (freeTensorIso (ℕ∪{∞}) T).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact freeTensorIso_natural_left natUnionInftyShift
  rw [← Category.assoc, ← Category.assoc, hnat, Category.assoc, Category.assoc]
  exact freeLightCondModAdjunctionHomEquiv_comp_left (shiftProdMap T) M _

private lemma shift_lift_unique {T : LightProfinite.{0}} {M : LightCondAb} (hM : IsSolid M)
    {x y : M.obj.obj ⟨LightProfinite.of ((ℕ∪{∞}) × T)⟩}
    (hx : M.obj.map (inftyProdMap T).op x = 0) (hy : M.obj.map (inftyProdMap T).op y = 0)
    (hEq : x - M.obj.map (shiftProdMap T).op x = y - M.obj.map (shiftProdMap T).op y) :
    x = y := by
  let e := nullSeqPTensorEquiv T M
  have hbij := (isSolid_iff_bijective_precomp M).mp hM T
  have h1 : e.symm ⟨x, hx⟩ = e.symm ⟨y, hy⟩ := hbij.1 (e.injective (Subtype.ext (by
    dsimp only
    rw [nullSeqPTensorEquiv_shift, nullSeqPTensorEquiv_shift, e.apply_symm_apply,
      e.apply_symm_apply]
    exact hEq)))
  exact congrArg Subtype.val (e.symm.injective h1)

private lemma shift_lift_exists {T : LightProfinite.{0}} {M : LightCondAb} (hM : IsSolid M)
    (b : M.obj.obj ⟨LightProfinite.of ((ℕ∪{∞}) × T)⟩) (hb : M.obj.map (inftyProdMap T).op b = 0) :
    ∃ s : M.obj.obj ⟨LightProfinite.of ((ℕ∪{∞}) × T)⟩,
      M.obj.map (inftyProdMap T).op s = 0 ∧ s - M.obj.map (shiftProdMap T).op s = b := by
  let e := nullSeqPTensorEquiv T M
  obtain ⟨h, hh⟩ := ((isSolid_iff_bijective_precomp M).mp hM T).2 (e.symm ⟨b, hb⟩)
  dsimp only at hh
  refine ⟨(e h).1, (e h).2, ?_⟩
  rw [← nullSeqPTensorEquiv_shift, hh, e.apply_symm_apply]

private lemma map_psi_vanish_infty {T : LightProfinite.{0}} {M : LightCondAb}
    (f : lightNullSeqGenerator ⟶ M) (ψ : LightProfinite.of ((ℕ∪{∞}) × T) ⟶ (ℕ∪{∞}))
    (hψ : ∀ t : T, ψ ((∞ : OnePoint ℕ), t) = ∞) :
    M.obj.map (inftyProdMap T).op (M.obj.map ψ.op (nullSeqPHomEquiv M f).1) = 0 := by
  rw [← sheaf_map_comp]
  have hcomp : inftyProdMap T ≫ ψ =
      ConcreteCategory.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩ ≫ natUnionInftyInftyHom := by
    ext ⟨⟨⟩, t⟩; exact hψ t
  rw [hcomp, sheaf_map_comp, (nullSeqPHomEquiv M f).2, map_zero]

/-- Evaluates a light-solid section `f : lightNullSeqGenerator ⟶ M` along a continuous family
`ψ : (ℕ∪{∞}) × T ⟶ (ℕ∪{∞})` vanishing at `{∞} × T` by inverting `1 - shift` on `(ℕ∪{∞}) × T`
and restricting to `{0} × T`. -/
def evalShift {M : LightCondAb} (hM : IsSolid M) (f : lightNullSeqGenerator ⟶ M)
    (T : LightProfinite.{0}) (ψ : LightProfinite.of ((ℕ∪{∞}) × T) ⟶ (ℕ∪{∞}))
    (hψ : ∀ t : T, ψ ((∞ : OnePoint ℕ), t) = ∞) : M.obj.obj ⟨T⟩ :=
  M.obj.map (zeroSliceMap T).op
    (shift_lift_exists hM (M.obj.map ψ.op (nullSeqPHomEquiv M f).1)
      (map_psi_vanish_infty f ψ hψ)).choose

/-- Uniqueness characterization of `evalShift` from any solution `s` of `(1 - shift) s = ψ^* f`
vanishing on `{∞} × T`. -/
lemma evalShift_eq_of_sol {M : LightCondAb} (hM : IsSolid M) (f : lightNullSeqGenerator ⟶ M)
    {T : LightProfinite.{0}} (ψ : LightProfinite.of ((ℕ∪{∞}) × T) ⟶ (ℕ∪{∞}))
    (hψ : ∀ t : T, ψ ((∞ : OnePoint ℕ), t) = ∞)
    (s : M.obj.obj ⟨LightProfinite.of ((ℕ∪{∞}) × T)⟩)
    (hs0 : M.obj.map (inftyProdMap T).op s = 0)
    (hs1 : s - M.obj.map (shiftProdMap T).op s = M.obj.map ψ.op (nullSeqPHomEquiv M f).1) :
    evalShift hM f T ψ hψ = M.obj.map (zeroSliceMap T).op s := by
  dsimp only [evalShift]
  have hex := (shift_lift_exists hM (M.obj.map ψ.op (nullSeqPHomEquiv M f).1)
    (map_psi_vanish_infty f ψ hψ)).choose_spec
  congr 1
  exact shift_lift_unique hM hex.1 hs0 (hex.2.trans hs1.symm)

/-- Naturality of `evalShift` with respect to morphisms `u : T' ⟶ T` in `LightProfinite`. -/
lemma evalShift_natural {M : LightCondAb} (hM : IsSolid M) (f : lightNullSeqGenerator ⟶ M)
    {T' T : LightProfinite.{0}} (u : T' ⟶ T)
    (ψ : LightProfinite.of ((ℕ∪{∞}) × T) ⟶ (ℕ∪{∞}))
    (hψ : ∀ t : T, ψ ((∞ : OnePoint ℕ), t) = ∞) :
    M.obj.map u.op (evalShift hM f T ψ hψ) =
      evalShift hM f T'
        (ConcreteCategory.ofHom ⟨Prod.map id u, continuous_id.prodMap u.hom.hom.continuous⟩ ≫ ψ)
        (fun t' ↦ hψ (u t')) := by
  let uProd : LightProfinite.of ((ℕ∪{∞}) × T') ⟶ LightProfinite.of ((ℕ∪{∞}) × T) :=
    ConcreteCategory.ofHom ⟨Prod.map id u, continuous_id.prodMap u.hom.hom.continuous⟩
  let hex := shift_lift_exists hM (M.obj.map ψ.op (nullSeqPHomEquiv M f).1)
    (map_psi_vanish_infty f ψ hψ)
  symm
  refine (evalShift_eq_of_sol hM f (uProd ≫ ψ) (fun t' ↦ hψ (u t'))
    (M.obj.map uProd.op hex.choose) ?_ ?_).trans ?_
  · rw [← sheaf_map_comp]
    have hcomm : inftyProdMap T' ≫ uProd =
        ConcreteCategory.ofHom ⟨Prod.map id u, continuous_id.prodMap u.hom.hom.continuous⟩ ≫
          inftyProdMap T := rfl
    rw [hcomm, sheaf_map_comp, hex.choose_spec.1, map_zero]
  · rw [← sheaf_map_comp]
    have hcomm : shiftProdMap T' ≫ uProd = uProd ≫ shiftProdMap T := rfl
    rw [hcomm, sheaf_map_comp, ← map_sub, hex.choose_spec.2, ← sheaf_map_comp]
  · rw [← sheaf_map_comp]
    have hcomm : zeroSliceMap T' ≫ uProd = u ≫ zeroSliceMap T := rfl
    rw [hcomm, sheaf_map_comp]
    rfl

/-- Additivity of `evalShift` under disjointly supported families `ψ₁, ψ₂` glued into `ψ₁₂`. -/
lemma evalShift_disjoint_add {M : LightCondAb} (hM : IsSolid M) (f : lightNullSeqGenerator ⟶ M)
    {T : LightProfinite.{0}} (ψ₁ ψ₂ ψ₁₂ : LightProfinite.of ((ℕ∪{∞}) × T) ⟶ (ℕ∪{∞}))
    (h₁ : ∀ t : T, ψ₁ ((∞ : OnePoint ℕ), t) = ∞) (h₂ : ∀ t : T, ψ₂ ((∞ : OnePoint ℕ), t) = ∞)
    (h₁₂ : ∀ t : T, ψ₁₂ ((∞ : OnePoint ℕ), t) = ∞)
    (hdisj : ∀ p, ψ₁ p = ∞ ∨ ψ₂ p = ∞)
    (hA : ∀ p, ψ₂ p = ∞ → ψ₁₂ p = ψ₁ p) (hB : ∀ p, ψ₁ p = ∞ → ψ₁₂ p = ψ₂ p) :
    evalShift hM f T ψ₁₂ h₁₂ = evalShift hM f T ψ₁ h₁ + evalShift hM f T ψ₂ h₂ := by
  let y := (nullSeqPHomEquiv M f).1
  have hy0 : M.obj.map natUnionInftyInftyHom.op y = 0 := (nullSeqPHomEquiv M f).2
  have hsum : M.obj.map ψ₁₂.op y = M.obj.map ψ₁.op y + M.obj.map ψ₂.op y := by
    let A : Set (LightProfinite.of ((ℕ∪{∞}) × T)) := ψ₂ ⁻¹' {(∞ : OnePoint ℕ)}
    let B : Set (LightProfinite.of ((ℕ∪{∞}) × T)) := ψ₁ ⁻¹' {(∞ : OnePoint ℕ)}
    have hcA : IsClosed A := isClosed_singleton.preimage ψ₂.hom.hom.continuous
    have hcB : IsClosed B := isClosed_singleton.preimage ψ₁.hom.hom.continuous
    have hcov : ∀ p, p ∈ A ∨ p ∈ B := fun p ↦ (hdisj p).symm
    refine sheaf_eq_of_two_closed_cover M hcA hcB hcov ?_ ?_
    · intro _
      let ιA : LightProfinite.of A ⟶ LightProfinite.of ((ℕ∪{∞}) × T) :=
        ConcreteCategory.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      rw [map_add, ← sheaf_map_comp, ← sheaf_map_comp, ← sheaf_map_comp]
      change M.obj.map (ιA ≫ ψ₁₂).op y = M.obj.map (ιA ≫ ψ₁).op y + M.obj.map (ιA ≫ ψ₂).op y
      have h1 : ιA ≫ ψ₁₂ = ιA ≫ ψ₁ := ConcreteCategory.hom_ext _ _ fun a ↦ hA a.1 a.2
      have h2 : ιA ≫ ψ₂ = ConcreteCategory.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩ ≫
          natUnionInftyInftyHom := ConcreteCategory.hom_ext _ _ fun a ↦ a.2
      have h2' : M.obj.map (ιA ≫ ψ₂).op y = 0 := by rw [h2, sheaf_map_comp, hy0, map_zero]
      rw [h1, h2', add_zero]
    · intro _
      let ιB : LightProfinite.of B ⟶ LightProfinite.of ((ℕ∪{∞}) × T) :=
        ConcreteCategory.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      rw [map_add, ← sheaf_map_comp, ← sheaf_map_comp, ← sheaf_map_comp]
      change M.obj.map (ιB ≫ ψ₁₂).op y = M.obj.map (ιB ≫ ψ₁).op y + M.obj.map (ιB ≫ ψ₂).op y
      have h1 : ιB ≫ ψ₁₂ = ιB ≫ ψ₂ := ConcreteCategory.hom_ext _ _ fun b ↦ hB b.1 b.2
      have h2 : ιB ≫ ψ₁ = ConcreteCategory.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩ ≫
          natUnionInftyInftyHom := ConcreteCategory.hom_ext _ _ fun b ↦ b.2
      have h2' : M.obj.map (ιB ≫ ψ₁).op y = 0 := by rw [h2, sheaf_map_comp, hy0, map_zero]
      rw [h1, h2', zero_add]
  let hex₁ := shift_lift_exists hM (M.obj.map ψ₁.op y) (map_psi_vanish_infty f ψ₁ h₁)
  let hex₂ := shift_lift_exists hM (M.obj.map ψ₂.op y) (map_psi_vanish_infty f ψ₂ h₂)
  rw [evalShift_eq_of_sol hM f ψ₁₂ h₁₂ (hex₁.choose + hex₂.choose)
    (by rw [map_add, hex₁.choose_spec.1, hex₂.choose_spec.1, add_zero])
    (by rw [map_add, add_sub_add_comm, hex₁.choose_spec.2, hex₂.choose_spec.2, hsum]), map_add]
  rfl

/-- Reparameterization invariance of `evalShift` under fiberwise strictly monotone index
embeddings `σ : ℕ → LocallyConstant T ℕ`. -/
lemma evalShift_compress {M : LightCondAb} (hM : IsSolid M) (f : lightNullSeqGenerator ⟶ M)
    {T : LightProfinite.{0}} (ψ ψ' : LightProfinite.of ((ℕ∪{∞}) × T) ⟶ (ℕ∪{∞}))
    (hψ : ∀ t : T, ψ ((∞ : OnePoint ℕ), t) = ∞) (hψ' : ∀ t : T, ψ' ((∞ : OnePoint ℕ), t) = ∞)
    (σ : ℕ → LocallyConstant T ℕ) (hσ_mono : ∀ t : T, StrictMono fun k ↦ σ k t)
    (hψ_out : ∀ m : ℕ, ∀ t : T, (∀ k, σ k t ≠ m) → ψ (OnePoint.some m, t) = ∞)
    (hψ'_eq : ∀ k : ℕ, ∀ t : T, ψ' (OnePoint.some k, t) = ψ (OnePoint.some (σ k t), t)) :
    evalShift hM f T ψ hψ = evalShift hM f T ψ' hψ' := by
  classical
  have hex_ge (m : ℕ) (t : T) : ∃ k : ℕ, m ≤ σ k t := ⟨m, (hσ_mono t).id_le m⟩
  let idx (m : ℕ) (t : T) : ℕ := Nat.find (hex_ge m t)
  have hidx_le (m : ℕ) (t : T) : idx m t ≤ m := Nat.find_min' (hex_ge m t) ((hσ_mono t).id_le m)
  have hidx_spec (m : ℕ) (t : T) : m ≤ σ (idx m t) t := Nat.find_spec (hex_ge m t)
  have hidx_eq_of (m k : ℕ) (t : T) (hk : σ k t = m) : idx m t = k :=
    le_antisymm (Nat.find_min' (hex_ge m t) (le_of_eq hk.symm)) (by
      by_contra hlt; push Not at hlt
      have h1 : σ (idx m t) t < σ k t := hσ_mono t hlt
      have h2 := hidx_spec m t; omega)
  let ρFst : OnePoint ℕ × T → OnePoint ℕ
    | (Option.some m, t) => OnePoint.some (idx m t)
    | (Option.none, _) => ∞
  let ρFun : OnePoint ℕ × T → OnePoint ℕ × T := fun p ↦ (ρFst p, p.2)
  have hρ_fst_lc (m : ℕ) : IsLocallyConstant fun t : T ↦ ρFst (OnePoint.some m, t) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    have hall : ∀ᶠ t' in nhds t, ∀ k ∈ Finset.range (m + 1), σ k t' = σ k t :=
      (Finset.range (m + 1)).eventually_all.mpr fun k _ ↦
        ((IsLocallyConstant.iff_eventually_eq _).mp (σ k).isLocallyConstant) t
    filter_upwards [hall] with t' ht'
    have hidx_eq : idx m t' = idx m t := by
      refine le_antisymm ?_ ?_
      · exact Nat.find_min' (hex_ge m t') (by
          rw [ht' (idx m t) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hidx_le m t)))]
          exact hidx_spec m t)
      · exact Nat.find_min' (hex_ge m t) (by
          rw [← ht' (idx m t') (Finset.mem_range.mpr (Nat.lt_succ_of_le (hidx_le m t')))]
          exact hidx_spec m t')
    exact congrArg OnePoint.some hidx_eq
  have hρ_cont : Continuous ρFun := by
    refine Continuous.prodMk ?_ continuous_snd
    refine continuous_of_slice_lc_and_bdd ρFst (fun _ ↦ rfl) hρ_fst_lc ?_
    intro k
    have hfin : (Set.range (σ k)).Finite := by
      rw [← Set.image_univ]
      exact (isCompact_univ.image_of_continuousOn (σ k).continuous.continuousOn).finite_of_discrete
    refine ⟨hfin.toFinset.sup id + 1, fun m hm t heq ↦ ?_⟩
    have hki : idx m t = k := Option.some.inj heq
    have hmle : m ≤ σ k t := hki ▸ hidx_spec m t
    have hle : σ k t ≤ hfin.toFinset.sup id :=
      Finset.le_sup (f := id) (hfin.mem_toFinset.mpr ⟨t, rfl⟩)
    omega
  let ρ : LightProfinite.of ((ℕ∪{∞}) × T) ⟶ LightProfinite.of ((ℕ∪{∞}) × T) :=
    ConcreteCategory.ofHom ⟨ρFun, hρ_cont⟩
  let y := (nullSeqPHomEquiv M f).1
  have hy0 : M.obj.map natUnionInftyInftyHom.op y = 0 := (nullSeqPHomEquiv M f).2
  let hex' := shift_lift_exists hM (M.obj.map ψ'.op y) (map_psi_vanish_infty f ψ' hψ')
  let s' := hex'.choose
  refine (evalShift_eq_of_sol hM f ψ hψ (M.obj.map ρ.op s') ?_ ?_).trans ?_
  · rw [← sheaf_map_comp]
    have hcomm : inftyProdMap T ≫ ρ = inftyProdMap T := rfl
    rw [hcomm, hex'.choose_spec.1]
  · let C₁ : Set (LightProfinite.of ((ℕ∪{∞}) × T)) :=
      {p | match p with | (Option.some m, t) => ∃ k ≤ m, σ k t = m | (Option.none, _) => True}
    let C₂ : Set (LightProfinite.of ((ℕ∪{∞}) × T)) :=
      {p | match p with | (Option.some m, t) => ∀ k ≤ m, σ k t ≠ m | (Option.none, _) => True}
    have hopen_set (P : ℕ → T → Prop) (hP : ∀ m, IsOpen {t : T | P m t}) :
        IsOpen {p : OnePoint ℕ × T | match p with | (Option.some m, t) => P m t | _ => False} := by
      rw [isOpen_iff_forall_mem_open]
      rintro ⟨x, t⟩ hxt
      cases x using OnePoint.rec with
      | infty => exact hxt.elim
      | coe m =>
        have hm : IsOpen ({OnePoint.some m} : Set (OnePoint ℕ)) :=
          (OnePoint.isOpen_iff_of_notMem (Option.some_ne_none m).symm).mpr (isOpen_discrete _)
        refine ⟨{OnePoint.some m} ×ˢ {t' : T | P m t'}, ?_, hm.prod (hP m), ⟨rfl, hxt⟩⟩
        rintro ⟨x', t'⟩ ⟨hx', ht'⟩
        rw [Set.mem_singleton_iff] at hx'; subst hx'; exact ht'
    have hC₁_closed : IsClosed C₁ := by
      rw [← isOpen_compl_iff]
      convert hopen_set (fun m t ↦ ∀ k ≤ m, σ k t ≠ m) (fun m ↦ ?_) using 1
      · ext ⟨x, t⟩; cases x using OnePoint.rec <;> simp [C₁]
      · have hEq : {t : T | ∀ k ≤ m, σ k t ≠ m} =
            ⋂ k ∈ Finset.range (m + 1), {t : T | σ k t ≠ m} := by
          ext t; simp
        rw [hEq]
        exact isOpen_biInter_finset fun k _ ↦ (σ k).isLocallyConstant {m}ᶜ
    have hC₂_closed : IsClosed C₂ := by
      rw [← isOpen_compl_iff]
      convert hopen_set (fun m t ↦ ∃ k ≤ m, σ k t = m) (fun m ↦ ?_) using 1
      · ext ⟨x, t⟩; cases x using OnePoint.rec <;> simp [C₂]
      · have hEq : {t : T | ∃ k ≤ m, σ k t = m} =
            ⋃ k ∈ Finset.range (m + 1), {t : T | σ k t = m} := by
          ext t; simp
        rw [hEq]
        exact isOpen_biUnion fun k _ ↦ (σ k).isLocallyConstant.isOpen_fiber m
    have hcov : ∀ p, p ∈ C₁ ∨ p ∈ C₂ := by
      rintro ⟨x, t⟩
      cases x using OnePoint.rec with
      | infty => exact Or.inl trivial
      | coe m =>
        by_cases h : ∃ k ≤ m, σ k t = m
        · exact Or.inl h
        · push Not at h; exact Or.inr h
    refine sheaf_eq_of_two_closed_cover M hC₁_closed hC₂_closed hcov ?_ ?_
    · intro _
      let ι₁ : LightProfinite.of C₁ ⟶ LightProfinite.of ((ℕ∪{∞}) × T) :=
        ConcreteCategory.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      rw [map_sub, ← sheaf_map_comp, ← sheaf_map_comp, ← sheaf_map_comp, ← sheaf_map_comp]
      change M.obj.map (ι₁ ≫ ρ).op s' - M.obj.map ((ι₁ ≫ shiftProdMap T) ≫ ρ).op s' =
        M.obj.map (ι₁ ≫ ψ).op y
      have hcomm_sh : (ι₁ ≫ shiftProdMap T) ≫ ρ = (ι₁ ≫ ρ) ≫ shiftProdMap T := by
        refine ConcreteCategory.hom_ext _ _ fun ⟨⟨x, t⟩, hx⟩ ↦ ?_
        cases x using OnePoint.rec with
        | infty =>
          change ρFun (natUnionInftyShift ∞, t) = (natUnionInftyShift (ρFun (∞, t)).1, t)
          rw [natUnionInftyShift_apply]; rfl
        | coe m =>
          obtain ⟨k, _, hk⟩ := hx
          have hi1 : idx m t = k := hidx_eq_of m k t hk
          have hi2 : idx (m + 1) t = k + 1 := by
            have hstep : σ k t < σ (k + 1) t := hσ_mono t (Nat.lt_succ_self k)
            refine le_antisymm (Nat.find_min' (hex_ge (m + 1) t) (by omega)) ?_
            by_contra hlt; push Not at hlt
            have hmono : σ (idx (m + 1) t) t ≤ σ k t :=
              (hσ_mono t).monotone (Nat.lt_succ_iff.mp hlt)
            have := hidx_spec (m + 1) t; omega
          change ρFun (natUnionInftyShift (OnePoint.some m), t) =
            (natUnionInftyShift (OnePoint.some (idx m t)), t)
          rw [natUnionInftyShift_apply, natUnionInftyShift_apply]
          change (OnePoint.some (idx (m + 1) t), t) = (OnePoint.some (idx m t + 1), t)
          rw [hi1, hi2]
      have hcomm_ψ : (ι₁ ≫ ρ) ≫ ψ' = ι₁ ≫ ψ := by
        refine ConcreteCategory.hom_ext _ _ fun ⟨⟨x, t⟩, hx⟩ ↦ ?_
        cases x using OnePoint.rec with
        | infty => exact (hψ' t).trans (hψ t).symm
        | coe m =>
          obtain ⟨k, _, hk⟩ := hx
          change ψ' (OnePoint.some (idx m t), t) = ψ (OnePoint.some m, t)
          rw [hidx_eq_of m k t hk, hψ'_eq k t, hk]
      rw [hcomm_sh, sheaf_map_comp M (ι₁ ≫ ρ) (shiftProdMap T) s', ← map_sub,
        hex'.choose_spec.2, ← sheaf_map_comp, hcomm_ψ]
    · intro _
      let ι₂ : LightProfinite.of C₂ ⟶ LightProfinite.of ((ℕ∪{∞}) × T) :=
        ConcreteCategory.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      rw [map_sub, ← sheaf_map_comp, ← sheaf_map_comp, ← sheaf_map_comp, ← sheaf_map_comp]
      change M.obj.map (ι₂ ≫ ρ).op s' - M.obj.map ((ι₂ ≫ shiftProdMap T) ≫ ρ).op s' =
        M.obj.map (ι₂ ≫ ψ).op y
      have hcomm_sh : (ι₂ ≫ shiftProdMap T) ≫ ρ = ι₂ ≫ ρ := by
        refine ConcreteCategory.hom_ext _ _ fun ⟨⟨x, t⟩, hx⟩ ↦ ?_
        cases x using OnePoint.rec with
        | infty =>
          change ρFun (natUnionInftyShift ∞, t) = ρFun (∞, t)
          rw [natUnionInftyShift_apply]; rfl
        | coe m =>
          have hne : σ (idx m t) t ≠ m := hx (idx m t) (hidx_le m t)
          have hlt : m < σ (idx m t) t := lt_of_le_of_ne (hidx_spec m t) hne.symm
          have hi2 : idx (m + 1) t = idx m t := by
            refine le_antisymm (Nat.find_min' (hex_ge (m + 1) t) hlt) ?_
            refine Nat.find_min' (hex_ge m t) (le_trans (Nat.le_succ m) (hidx_spec (m + 1) t))
          change ρFun (natUnionInftyShift (OnePoint.some m), t) = ρFun (OnePoint.some m, t)
          rw [natUnionInftyShift_apply]
          change (OnePoint.some (idx (m + 1) t), t) = (OnePoint.some (idx m t), t)
          rw [hi2]
      have hψ_inf2 :
          ι₂ ≫ ψ = ConcreteCategory.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩ ≫
            natUnionInftyInftyHom := by
        refine ConcreteCategory.hom_ext _ _ fun ⟨⟨x, t⟩, hx⟩ ↦ ?_
        cases x using OnePoint.rec with
        | infty => exact hψ t
        | coe m =>
          refine hψ_out m t fun k hkm ↦ hx k ?_ hkm
          have hle : k ≤ σ k t := (hσ_mono t).id_le k; omega
      rw [hcomm_sh, sub_self, hψ_inf2, sheaf_map_comp, hy0, map_zero]
  · rw [← sheaf_map_comp]
    have h0 : zeroSliceMap T ≫ ρ = zeroSliceMap T := by
      refine ConcreteCategory.hom_ext _ _ fun t ↦ ?_
      change (OnePoint.some (idx 0 t), t) = (OnePoint.some 0, t)
      rw [Nat.eq_zero_of_le_zero (hidx_le 0 t)]
    rw [h0]; rfl

/-- Naturality of `evalShift` under morphisms `g : M₁ ⟶ M₂` between light-solid objects. -/
lemma evalShift_map {M₁ M₂ : LightCondAb}
    (h₁ : IsSolid M₁) (h₂ : IsSolid M₂)
    (f : lightNullSeqGenerator ⟶ M₁) (g : M₁ ⟶ M₂) {T : LightProfinite.{0}}
    (ψ : LightProfinite.of ((ℕ∪{∞}) × T) ⟶ (ℕ∪{∞}))
    (hψ : ∀ t : T, ψ ((∞ : OnePoint ℕ), t) = ∞) :
    g.hom.app ⟨T⟩ (evalShift h₁ f T ψ hψ) = evalShift h₂ (f ≫ g) T ψ hψ := by
  have hy : (nullSeqPHomEquiv M₂ (f ≫ g)).1 = g.hom.app ⟨ℕ∪{∞}⟩ (nullSeqPHomEquiv M₁ f).1 :=
    nullSeqPHomEquiv_comp_right f g
  let hex := shift_lift_exists h₁ (M₁.obj.map ψ.op (nullSeqPHomEquiv M₁ f).1)
    (map_psi_vanish_infty f ψ hψ)
  let s := hex.choose
  have hs0 : M₂.obj.map (inftyProdMap T).op (g.hom.app _ s) = 0 := by
    rw [← LightCondMod.hom_naturality_apply, hex.choose_spec.1, map_zero]
  have hs1 : g.hom.app _ s - M₂.obj.map (shiftProdMap T).op (g.hom.app _ s) =
      M₂.obj.map ψ.op (nullSeqPHomEquiv M₂ (f ≫ g)).1 := by
    rw [← LightCondMod.hom_naturality_apply, ← map_sub, hex.choose_spec.2, hy,
      ← LightCondMod.hom_naturality_apply]
  symm
  refine (evalShift_eq_of_sol h₂ (f ≫ g) ψ hψ (g.hom.app _ s) hs0 hs1).trans ?_
  rw [← LightCondMod.hom_naturality_apply]; rfl

end ShiftEvaluation

section BlockEvaluation

/-- Prefix sum `∑_{j < k} B j` defining the start index of the `k`-th block. -/
@[expose] def sumPrefix (B : ℕ → ℕ) (k : ℕ) : ℕ := ∑ j ∈ Finset.range k, B j

/-- Definitional unfolding of `sumPrefix`. -/
lemma sumPrefix_def (B : ℕ → ℕ) (k : ℕ) :
    sumPrefix B k = ∑ j ∈ Finset.range k, B j := by rfl

/-- Base case `sumPrefix B 0 = 0`. -/
@[simp] lemma sumPrefix_zero (B : ℕ → ℕ) : sumPrefix B 0 = 0 := Finset.sum_range_zero B

/-- Step formula `sumPrefix B (k + 1) = sumPrefix B k + B k`. -/
@[simp] lemma sumPrefix_succ (B : ℕ → ℕ) (k : ℕ) :
    sumPrefix B (k + 1) = sumPrefix B k + B k := Finset.sum_range_succ B k

private lemma le_sumPrefix {B : ℕ → ℕ} (hB : ∀ j, 1 ≤ B j) : ∀ k : ℕ, k ≤ sumPrefix B k
  | 0 => by simp [sumPrefix_zero]
  | k + 1 => by
    rw [sumPrefix_succ]
    have hk := le_sumPrefix hB k
    have hBk := hB k
    omega

private lemma sumPrefix_mono (B : ℕ → ℕ) {j k : ℕ} (h : j ≤ k) :
    sumPrefix B j ≤ sumPrefix B k :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- Monotone separation across blocks: if `j < k`, then `sumPrefix B j + B j ≤ sumPrefix B k`. -/
lemma sumPrefix_add_le (B : ℕ → ℕ) {j k : ℕ} (h : j < k) :
    sumPrefix B j + B j ≤ sumPrefix B k := by
  rw [← sumPrefix_succ]; exact sumPrefix_mono B h

private lemma exists_lt_sumPrefix_succ {B : ℕ → ℕ} (hB : ∀ j, 1 ≤ B j) (m : ℕ) :
    ∃ k : ℕ, m < sumPrefix B (k + 1) :=
  ⟨m, lt_of_lt_of_le (Nat.lt_succ_self m) (le_sumPrefix hB (m + 1))⟩

/-- Block index of `m : ℕ` for positive block sizes `B : ℕ → ℕ`. -/
def idxBlock (B : ℕ → ℕ) (hB : ∀ j, 1 ≤ B j) (m : ℕ) : ℕ :=
  @Nat.find (fun k ↦ m < sumPrefix B (k + 1)) (Classical.decPred _)
    (exists_lt_sumPrefix_succ hB m)

/-- Bounds locating `m` inside block `idxBlock B hB m`. -/
lemma idxBlock_spec {B : ℕ → ℕ} (hB : ∀ j, 1 ≤ B j) (m : ℕ) :
    sumPrefix B (idxBlock B hB m) ≤ m ∧
      m < sumPrefix B (idxBlock B hB m) + B (idxBlock B hB m) := by
  have hup : m < sumPrefix B (idxBlock B hB m + 1) := by
    change m < sumPrefix B (@Nat.find (fun k ↦ m < sumPrefix B (k + 1)) (Classical.decPred _)
      (exists_lt_sumPrefix_succ hB m) + 1)
    exact @Nat.find_spec (fun k ↦ m < sumPrefix B (k + 1)) (Classical.decPred _)
      (exists_lt_sumPrefix_succ hB m)
  rw [sumPrefix_succ] at hup
  refine ⟨?_, hup⟩
  cases hk : idxBlock B hB m with
  | zero => simp [sumPrefix_zero]
  | succ k' =>
    have hmin := @Nat.find_min (fun k ↦ m < sumPrefix B (k + 1)) (Classical.decPred _)
      (exists_lt_sumPrefix_succ hB m) k' (by
        change k' < idxBlock B hB m
        rw [hk]; exact Nat.lt_succ_self k')
    exact not_lt.mp hmin

/-- Characterization of `idxBlock B hB m = k`. -/
lemma idxBlock_eq_iff {B : ℕ → ℕ} (hB : ∀ j, 1 ≤ B j) (m k : ℕ) :
    idxBlock B hB m = k ↔ sumPrefix B k ≤ m ∧ m < sumPrefix B k + B k := by
  constructor
  · intro h; subst h; exact idxBlock_spec hB m
  · rintro ⟨h1, h2⟩
    have hsp := idxBlock_spec hB m
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := sumPrefix_add_le B hlt; omega
    · have := sumPrefix_add_le B hlt; omega

/-- Pointwise positive part `t ↦ Int.toNat (c t)` of a locally constant `ℤ`-valued function. -/
@[expose] def posPartLC {T : LightProfinite.{0}} (c : LocallyConstant T ℤ) :
    LocallyConstant T ℕ :=
  c.map Int.toNat

/-- Pointwise negative part `t ↦ Int.toNat (-c t)` of a locally constant `ℤ`-valued function. -/
@[expose] def negPartLC {T : LightProfinite.{0}} (c : LocallyConstant T ℤ) :
    LocallyConstant T ℕ :=
  c.map fun z ↦ (-z).toNat

/-- Positive finite upper bound for a locally constant `ℕ`-valued function on a compact space. -/
def lcNatMax {T : LightProfinite.{0}} (c : LocallyConstant T ℕ) : ℕ :=
  have : CompactSpace T := inferInstance
  (isCompact_univ.image_of_continuousOn c.continuous.continuousOn).finite_of_discrete.toFinset.sup
    id + 1

/-- `lcNatMax c` is at least `1`. -/
lemma one_le_lcNatMax {T : LightProfinite.{0}} (c : LocallyConstant T ℕ) :
    1 ≤ lcNatMax c := Nat.le_add_left 1 _

/-- Every value `c t` is bounded above by `lcNatMax c`. -/
lemma le_lcNatMax {T : LightProfinite.{0}} (c : LocallyConstant T ℕ) (t : T) :
    c t ≤ lcNatMax c := by
  have hfin :=
    (isCompact_univ.image_of_continuousOn c.continuous.continuousOn).finite_of_discrete
  have hle : c t ≤ hfin.toFinset.sup id :=
    Finset.le_sup (f := id) (hfin.mem_toFinset.mpr ⟨t, trivial, rfl⟩)
  exact le_trans hle (Nat.le_succ _)

/-- Uniform positive block bound for a sequence `a : ℕ → LocallyConstant T ℤ`. -/
def boundOfZ {T : LightProfinite.{0}} (a : ℕ → LocallyConstant T ℤ) (k : ℕ) : ℕ :=
  max (lcNatMax (posPartLC (a k))) (lcNatMax (negPartLC (a k)))

/-- Every bound `boundOfZ a k` is at least `1`. -/
lemma one_le_boundOfZ {T : LightProfinite.{0}} (a : ℕ → LocallyConstant T ℤ) (k : ℕ) :
    1 ≤ boundOfZ a k :=
  le_trans (one_le_lcNatMax (posPartLC (a k))) (le_max_left _ _)

/-- Positive part is bounded by `boundOfZ`. -/
lemma posPartLC_le_boundOfZ {T : LightProfinite.{0}} (a : ℕ → LocallyConstant T ℤ)
    (k : ℕ) (t : T) : posPartLC (a k) t ≤ boundOfZ a k :=
  le_trans (le_lcNatMax _ t) (le_max_left _ _)

/-- Negative part is bounded by `boundOfZ`. -/
lemma negPartLC_le_boundOfZ {T : LightProfinite.{0}} (a : ℕ → LocallyConstant T ℤ)
    (k : ℕ) (t : T) : negPartLC (a k) t ≤ boundOfZ a k :=
  le_trans (le_lcNatMax _ t) (le_max_right _ _)

private def blockFun {T : LightProfinite.{0}} (d : ℕ → LocallyConstant T ℕ)
    (B : ℕ → ℕ) (hB : ∀ k, 1 ≤ B k) : OnePoint ℕ × T → OnePoint ℕ
  | (Option.some m, t) =>
    let k := idxBlock B hB m
    if m < sumPrefix B k + d k t then OnePoint.some k else ∞
  | (Option.none, _) => ∞

private lemma continuous_blockFun {T : LightProfinite.{0}} (d : ℕ → LocallyConstant T ℕ)
    (B : ℕ → ℕ) (hB : ∀ k, 1 ≤ B k) : Continuous (blockFun d B hB) := by
  refine continuous_of_slice_lc_and_bdd (blockFun d B hB) (fun _ ↦ rfl) (fun m ↦ ?_) ?_
  · let k := idxBlock B hB m
    exact (d k).isLocallyConstant.comp
      (fun n ↦ if m < sumPrefix B k + n then OnePoint.some k else (∞ : OnePoint ℕ))
  · intro k
    refine ⟨sumPrefix B k + B k, fun m hm t heq ↦ ?_⟩
    dsimp only [blockFun] at heq
    split_ifs at heq with hcond
    · have hk : idxBlock B hB m = k := Option.some.inj heq
      have hsp := (idxBlock_spec hB m).2
      rw [hk] at hsp; omega
    · exact absurd heq (Option.some_ne_none _).symm

/-- Continuous family `(ℕ∪{∞}) × T ⟶ (ℕ∪{∞})` encoding `d k t` copies of `some k` inside the
`k`-th block `[sumPrefix B k, sumPrefix B k + B k)`. -/
def blockPsi {T : LightProfinite.{0}} (d : ℕ → LocallyConstant T ℕ)
    (B : ℕ → ℕ) (hB : ∀ k, 1 ≤ B k) : LightProfinite.of ((ℕ∪{∞}) × T) ⟶ (ℕ∪{∞}) :=
  ConcreteCategory.ofHom ⟨blockFun d B hB, continuous_blockFun d B hB⟩

/-- Value of `blockPsi d B hB` on `(OnePoint.some m, t)`. -/
lemma blockPsi_apply_some {T : LightProfinite.{0}} (d : ℕ → LocallyConstant T ℕ)
    (B : ℕ → ℕ) (hB : ∀ k, 1 ≤ B k) (m : ℕ) (t : T) :
    blockPsi d B hB (OnePoint.some m, t) =
      let k := idxBlock B hB m
      if m < sumPrefix B k + d k t then OnePoint.some k else ∞ := by
  rfl

/-- Value of `blockPsi d B hB` on `(∞, t)`. -/
@[simp] lemma blockPsi_apply_infty {T : LightProfinite.{0}} (d : ℕ → LocallyConstant T ℕ)
    (B : ℕ → ℕ) (hB : ∀ k, 1 ≤ B k) (t : T) :
    blockPsi d B hB ((∞ : OnePoint ℕ), t) = ∞ := by
  rfl

/-- Evaluates a light-solid morphism `f : lightNullSeqGenerator ⟶ M` on a nonnegative
locally constant sequence `d : ℕ → LocallyConstant T ℕ` with block sizes `B`. -/
def evalBlockD {M : LightCondAb} (hM : IsSolid M) (f : lightNullSeqGenerator ⟶ M)
    {T : LightProfinite.{0}} (d : ℕ → LocallyConstant T ℕ)
    (B : ℕ → ℕ) (hB : ∀ k, 1 ≤ B k) : M.obj.obj ⟨T⟩ :=
  evalShift hM f T (blockPsi d B hB) (blockPsi_apply_infty d B hB)

/-- Definitional unfolding of `evalBlockD`. -/
lemma evalBlockD_def {M : LightCondAb} (hM : IsSolid M) (f : lightNullSeqGenerator ⟶ M)
    {T : LightProfinite.{0}} (d : ℕ → LocallyConstant T ℕ)
    (B : ℕ → ℕ) (hB : ∀ k, 1 ≤ B k) :
    evalBlockD hM f d B hB =
      evalShift hM f T (blockPsi d B hB) (blockPsi_apply_infty d B hB) := by
  rfl

/-- Constant-index specialization of `evalShift_compress`. -/
lemma evalShift_compress_const {M : LightCondAb} (hM : IsSolid M) (f : lightNullSeqGenerator ⟶ M)
    {T : LightProfinite.{0}} (ψ ψ' : LightProfinite.of ((ℕ∪{∞}) × T) ⟶ (ℕ∪{∞}))
    (hψ : ∀ t : T, ψ ((∞ : OnePoint ℕ), t) = ∞) (hψ' : ∀ t : T, ψ' ((∞ : OnePoint ℕ), t) = ∞)
    (σ : ℕ → ℕ) (hσ_mono : StrictMono σ)
    (hψ_out : ∀ m : ℕ, ∀ t : T, (∀ k, σ k ≠ m) → ψ (OnePoint.some m, t) = ∞)
    (hψ'_eq : ∀ k : ℕ, ∀ t : T, ψ' (OnePoint.some k, t) = ψ (OnePoint.some (σ k), t)) :
    evalShift hM f T ψ hψ = evalShift hM f T ψ' hψ' :=
  evalShift_compress hM f ψ ψ' hψ hψ' (fun k ↦ LocallyConstant.const T (σ k))
    (fun _ ↦ hσ_mono) hψ_out hψ'_eq

private def lcPair {T : Type*} [TopologicalSpace T] {α β : Type*}
    (f : LocallyConstant T α) (g : LocallyConstant T β) : LocallyConstant T (α × β) where
  toFun t := (f t, g t)
  isLocallyConstant := by
    rw [IsLocallyConstant.iff_isOpen_fiber]
    rintro ⟨a, b⟩
    convert (f.isLocallyConstant.isOpen_fiber a).inter (g.isLocallyConstant.isOpen_fiber b) using 1
    ext t; simp [Prod.ext_iff]

/-- Independence of `evalBlockD` from enlarging the block-size sequence `B ≤ B'`. -/
lemma evalBlockD_eq_of_le {M : LightCondAb} (hM : IsSolid M) (f : lightNullSeqGenerator ⟶ M)
    {T : LightProfinite.{0}} (d : ℕ → LocallyConstant T ℕ)
    {B B' : ℕ → ℕ} (hB : ∀ k, 1 ≤ B k) (hB' : ∀ k, 1 ≤ B' k)
    (hle : ∀ k, B k ≤ B' k) (hbd : ∀ k t, d k t ≤ B k) :
    evalBlockD hM f d B hB = evalBlockD hM f d B' hB' := by
  let σ : ℕ → ℕ := fun r ↦
    sumPrefix B' (idxBlock B hB r) + (r - sumPrefix B (idxBlock B hB r))
  have hσ_mono : StrictMono σ := fun r₁ r₂ hlt ↦ by
    set k₁ := idxBlock B hB r₁
    set k₂ := idxBlock B hB r₂
    have h₁ : sumPrefix B k₁ ≤ r₁ ∧ r₁ < sumPrefix B k₁ + B k₁ := idxBlock_spec hB r₁
    have h₂ : sumPrefix B k₂ ≤ r₂ ∧ r₂ < sumPrefix B k₂ + B k₂ := idxBlock_spec hB r₂
    change sumPrefix B' k₁ + (r₁ - sumPrefix B k₁) < sumPrefix B' k₂ + (r₂ - sumPrefix B k₂)
    by_cases hk : k₁ = k₂
    · rw [hk] at h₁ ⊢; omega
    · have hkl : k₁ < k₂ := by
        by_contra hge; push Not at hge
        have hsum := sumPrefix_add_le B (lt_of_le_of_ne hge (Ne.symm hk))
        omega
      have hpr := sumPrefix_add_le B' hkl
      have hle1 := hle k₁
      omega
  have h_out : ∀ m : ℕ, ∀ t : T, (∀ r, σ r ≠ m) →
      blockPsi d B' hB' (OnePoint.some m, t) = ∞ := by
    intro m t hout
    rw [blockPsi_apply_some]; dsimp only
    set k := idxBlock B' hB' m
    have hm : sumPrefix B' k ≤ m ∧ m < sumPrefix B' k + B' k := idxBlock_spec hB' m
    split_ifs with hlt
    · have hdk := hbd k t
      let r := sumPrefix B k + (m - sumPrefix B' k)
      have hr : idxBlock B hB r = k :=
        (idxBlock_eq_iff hB r k).mpr ⟨Nat.le_add_right _ _, by omega⟩
      exact absurd (by
        change sumPrefix B' (idxBlock B hB r) + (r - sumPrefix B (idxBlock B hB r)) = m
        rw [hr]; omega) (hout r)
    · rfl
  have h_eq : ∀ r : ℕ, ∀ t : T,
      blockPsi d B hB (OnePoint.some r, t) =
        blockPsi d B' hB' (OnePoint.some (σ r), t) := by
    intro r t
    rw [blockPsi_apply_some, blockPsi_apply_some]; dsimp only
    set k := idxBlock B hB r
    have hr : sumPrefix B k ≤ r ∧ r < sumPrefix B k + B k := idxBlock_spec hB r
    have hσ_val : σ r = sumPrefix B' k + (r - sumPrefix B k) := rfl
    have hk' : idxBlock B' hB' (σ r) = k :=
      (idxBlock_eq_iff hB' (σ r) k).mpr ⟨hσ_val ▸ Nat.le_add_right _ _, by
        rw [hσ_val]; have := hle k; omega⟩
    rw [hk', hσ_val]
    split_ifs <;> first | rfl | omega
  exact (evalShift_compress_const hM f (blockPsi d B' hB') (blockPsi d B hB)
    (blockPsi_apply_infty d B' hB') (blockPsi_apply_infty d B hB) σ hσ_mono h_out h_eq).symm

/-- `evalBlockD` vanishes on the zero sequence. -/
lemma evalBlockD_zero {M : LightCondAb} (hM : IsSolid M) (f : lightNullSeqGenerator ⟶ M)
    (T : LightProfinite.{0}) :
    evalBlockD hM f (fun _ ↦ (0 : LocallyConstant T ℕ)) (fun _ ↦ 1) (fun _ ↦ le_rfl) = 0 := by
  have hψ : blockPsi (fun _ ↦ (0 : LocallyConstant T ℕ)) (fun _ ↦ 1) (fun _ ↦ le_rfl) =
      ConcreteCategory.ofHom ⟨fun _ ↦ (∞ : OnePoint ℕ), continuous_const⟩ := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ ↦ ?_
    cases x using OnePoint.rec with
    | infty => exact blockPsi_apply_infty _ _ _ t
    | coe m =>
      rw [blockPsi_apply_some]; dsimp only
      have hsp := (idxBlock_spec (fun _ ↦ le_rfl) m).1
      change (if m < sumPrefix (fun _ ↦ 1) (idxBlock (fun _ ↦ 1) _ m) + 0
        then OnePoint.some _ else ∞) = ∞
      split_ifs with hlt
      · omega
      · rfl
  rw [evalBlockD_def, evalShift_eq_of_sol hM f _ (blockPsi_apply_infty _ _ _) 0 (map_zero _) (by
    rw [map_zero, sub_self, hψ]
    have hcomp : (ConcreteCategory.ofHom ⟨fun _ ↦ (∞ : OnePoint ℕ), continuous_const⟩ :
        LightProfinite.of ((ℕ∪{∞}) × T) ⟶ (ℕ∪{∞})) =
        ConcreteCategory.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩ ≫
          natUnionInftyInftyHom := rfl
    rw [hcomp, sheaf_map_comp, (nullSeqPHomEquiv M f).2, map_zero]), map_zero]

/-- Additivity of `evalBlockD` with respect to pointwise sums `d₁ + d₂` inside blocks
`B₁ + B₂`. -/
lemma evalBlockD_add {M : LightCondAb} (hM : IsSolid M) (f : lightNullSeqGenerator ⟶ M)
    {T : LightProfinite.{0}} (d₁ d₂ : ℕ → LocallyConstant T ℕ)
    {B₁ B₂ : ℕ → ℕ} (hB₁ : ∀ k, 1 ≤ B₁ k) (hB₂ : ∀ k, 1 ≤ B₂ k)
    (hbd₁ : ∀ k t, d₁ k t ≤ B₁ k) (hbd₂ : ∀ k t, d₂ k t ≤ B₂ k) :
    evalBlockD hM f (fun k ↦ d₁ k + d₂ k) (fun k ↦ B₁ k + B₂ k)
        (fun k ↦ le_trans (hB₁ k) (Nat.le_add_right _ _)) =
      evalBlockD hM f d₁ B₁ hB₁ + evalBlockD hM f d₂ B₂ hB₂ := by
  let B := fun k ↦ B₁ k + B₂ k
  have hB : ∀ k, 1 ≤ B k := fun k ↦ le_trans (hB₁ k) (Nat.le_add_right _ _)
  let Bbig := fun k ↦ 2 * B k
  have hBbig : ∀ k, 1 ≤ Bbig k := fun k ↦ by
    dsimp only [Bbig, B]; have := hB₁ k; omega
  let mkPsi (P : ℕ → ℕ → T → Prop) [∀ k j, DecidablePred (P k j)]
      (hP : ∀ k j, IsLocallyConstant (fun t : T ↦ decide (P k j t))) :
      LightProfinite.of ((ℕ∪{∞}) × T) ⟶ (ℕ∪{∞}) :=
    let fn : OnePoint ℕ × T → OnePoint ℕ
      | (Option.some m, t) =>
        let k := idxBlock Bbig hBbig m
        if P k (m - sumPrefix Bbig k) t then OnePoint.some k else ∞
      | (Option.none, _) => ∞
    ConcreteCategory.ofHom ⟨fn, continuous_of_slice_lc_and_bdd fn (fun _ ↦ rfl)
      (fun m ↦ by
        set k := idxBlock Bbig hBbig m
        convert (hP k (m - sumPrefix Bbig k)).comp
          (fun b : Bool ↦ if b then OnePoint.some k else (∞ : OnePoint ℕ)) using 1
        ext t
        change (if P k (m - sumPrefix Bbig k) t then OnePoint.some k else ∞) =
          if decide (P k (m - sumPrefix Bbig k) t) then OnePoint.some k else ∞
        simp)
      (fun k ↦ ⟨sumPrefix Bbig k + Bbig k, fun m hm t heq ↦ by
        dsimp only [fn] at heq
        split_ifs at heq with hcond
        · have hk := Option.some.inj heq
          have hsp := (idxBlock_spec hBbig m).2
          rw [hk] at hsp; omega
        · exact absurd heq (Option.some_ne_none _).symm⟩)⟩
  let ψ₁ := mkPsi (fun k j t ↦ j < d₁ k t)
    (fun k j ↦ (d₁ k).isLocallyConstant.comp (fun n ↦ decide (j < n)))
  let ψ₂ := mkPsi (fun k j t ↦ B₁ k ≤ j ∧ j < B₁ k + d₂ k t)
    (fun k j ↦ (d₂ k).isLocallyConstant.comp (fun n ↦ decide (B₁ k ≤ j ∧ j < B₁ k + n)))
  let ψ₁₂ := mkPsi (fun k j t ↦ j < d₁ k t ∨ (B₁ k ≤ j ∧ j < B₁ k + d₂ k t))
    (fun k j ↦ (lcPair (d₁ k) (d₂ k)).isLocallyConstant.comp
      (fun p : ℕ × ℕ ↦ decide (j < p.1 ∨ (B₁ k ≤ j ∧ j < B₁ k + p.2))))
  have hsum : evalShift hM f T ψ₁₂ (fun _ ↦ rfl) =
      evalShift hM f T ψ₁ (fun _ ↦ rfl) + evalShift hM f T ψ₂ (fun _ ↦ rfl) := by
    refine evalShift_disjoint_add hM f ψ₁ ψ₂ ψ₁₂ (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      ?_ ?_ ?_
    · rintro ⟨x, t⟩
      cases x using OnePoint.rec with
      | infty => exact Or.inl rfl
      | coe m =>
        set k := idxBlock Bbig hBbig m
        change (if m - sumPrefix Bbig k < d₁ k t then OnePoint.some k else ∞) = ∞ ∨
          (if B₁ k ≤ m - sumPrefix Bbig k ∧ m - sumPrefix Bbig k < B₁ k + d₂ k t
            then OnePoint.some k else ∞) = ∞
        have := hbd₁ k t
        split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl | omega
    · rintro ⟨x, t⟩ hx
      cases x using OnePoint.rec with
      | infty => rfl
      | coe m =>
        set k := idxBlock Bbig hBbig m
        change (if B₁ k ≤ m - sumPrefix Bbig k ∧ m - sumPrefix Bbig k < B₁ k + d₂ k t
          then OnePoint.some k else ∞) = ∞ at hx
        change (if m - sumPrefix Bbig k < d₁ k t ∨
            (B₁ k ≤ m - sumPrefix Bbig k ∧ m - sumPrefix Bbig k < B₁ k + d₂ k t)
          then OnePoint.some k else ∞) =
          if m - sumPrefix Bbig k < d₁ k t then OnePoint.some k else ∞
        split_ifs at hx ⊢ <;> first | rfl | exact absurd hx (Option.some_ne_none _) | omega
    · rintro ⟨x, t⟩ hx
      cases x using OnePoint.rec with
      | infty => rfl
      | coe m =>
        set k := idxBlock Bbig hBbig m
        change (if m - sumPrefix Bbig k < d₁ k t then OnePoint.some k else ∞) = ∞ at hx
        change (if m - sumPrefix Bbig k < d₁ k t ∨
            (B₁ k ≤ m - sumPrefix Bbig k ∧ m - sumPrefix Bbig k < B₁ k + d₂ k t)
          then OnePoint.some k else ∞) =
          if B₁ k ≤ m - sumPrefix Bbig k ∧ m - sumPrefix Bbig k < B₁ k + d₂ k t
            then OnePoint.some k else ∞
        split_ifs at hx ⊢ <;> first | rfl | exact absurd hx (Option.some_ne_none _) | omega
  have h1 : evalShift hM f T ψ₁ (fun _ ↦ rfl) = evalBlockD hM f d₁ B₁ hB₁ := by
    let σ₁ : ℕ → ℕ := fun r ↦
      sumPrefix Bbig (idxBlock B₁ hB₁ r) + (r - sumPrefix B₁ (idxBlock B₁ hB₁ r))
    refine evalShift_compress_const hM f ψ₁ (blockPsi d₁ B₁ hB₁) (fun _ ↦ rfl)
      (blockPsi_apply_infty d₁ B₁ hB₁) σ₁ ?_ ?_ ?_
    · intro r₁ r₂ hlt
      set k₁ := idxBlock B₁ hB₁ r₁
      set k₂ := idxBlock B₁ hB₁ r₂
      have h₁ : sumPrefix B₁ k₁ ≤ r₁ ∧ r₁ < sumPrefix B₁ k₁ + B₁ k₁ := idxBlock_spec hB₁ r₁
      have h₂ : sumPrefix B₁ k₂ ≤ r₂ ∧ r₂ < sumPrefix B₁ k₂ + B₁ k₂ := idxBlock_spec hB₁ r₂
      change sumPrefix Bbig k₁ + (r₁ - sumPrefix B₁ k₁) <
        sumPrefix Bbig k₂ + (r₂ - sumPrefix B₁ k₂)
      by_cases hk : k₁ = k₂
      · rw [hk] at h₁ ⊢; omega
      · have hkl : k₁ < k₂ := by
          by_contra hge; push Not at hge
          have hsum := sumPrefix_add_le B₁ (lt_of_le_of_ne hge (Ne.symm hk))
          omega
        have hpr := sumPrefix_add_le Bbig hkl
        dsimp only [Bbig, B] at hpr ⊢; omega
    · intro m t hout
      set k := idxBlock Bbig hBbig m
      have hm : sumPrefix Bbig k ≤ m ∧ m < sumPrefix Bbig k + Bbig k := idxBlock_spec hBbig m
      change (if m - sumPrefix Bbig k < d₁ k t then OnePoint.some k else ∞) = ∞
      split_ifs with hlt
      · have hj : m - sumPrefix Bbig k < B₁ k := lt_of_lt_of_le hlt (hbd₁ k t)
        let r := sumPrefix B₁ k + (m - sumPrefix Bbig k)
        have hr : idxBlock B₁ hB₁ r = k :=
          (idxBlock_eq_iff hB₁ r k).mpr ⟨Nat.le_add_right _ _, by omega⟩
        exact absurd (by
          change sumPrefix Bbig (idxBlock B₁ hB₁ r) + (r - sumPrefix B₁ (idxBlock B₁ hB₁ r)) = m
          rw [hr]; omega) (hout r)
      · rfl
    · intro r t
      set k := idxBlock B₁ hB₁ r
      have hr : sumPrefix B₁ k ≤ r ∧ r < sumPrefix B₁ k + B₁ k := idxBlock_spec hB₁ r
      have hσ_val : σ₁ r = sumPrefix Bbig k + (r - sumPrefix B₁ k) := rfl
      have hk' : idxBlock Bbig hBbig (σ₁ r) = k :=
        (idxBlock_eq_iff hBbig (σ₁ r) k).mpr ⟨hσ_val ▸ Nat.le_add_right _ _, by
          rw [hσ_val]; dsimp only [Bbig, B]; omega⟩
      rw [blockPsi_apply_some]; dsimp only
      change (if r < sumPrefix B₁ k + d₁ k t then OnePoint.some k else ∞) =
        (if σ₁ r - sumPrefix Bbig (idxBlock Bbig hBbig (σ₁ r)) <
            d₁ (idxBlock Bbig hBbig (σ₁ r)) t
          then OnePoint.some (idxBlock Bbig hBbig (σ₁ r)) else ∞)
      rw [hk', hσ_val]
      split_ifs <;> first | rfl | omega
  have h2 : evalShift hM f T ψ₂ (fun _ ↦ rfl) = evalBlockD hM f d₂ B₂ hB₂ := by
    let σ₂ : ℕ → ℕ := fun r ↦
      sumPrefix Bbig (idxBlock B₂ hB₂ r) + B₁ (idxBlock B₂ hB₂ r) +
        (r - sumPrefix B₂ (idxBlock B₂ hB₂ r))
    refine evalShift_compress_const hM f ψ₂ (blockPsi d₂ B₂ hB₂) (fun _ ↦ rfl)
      (blockPsi_apply_infty d₂ B₂ hB₂) σ₂ ?_ ?_ ?_
    · intro r₁ r₂ hlt
      set k₁ := idxBlock B₂ hB₂ r₁
      set k₂ := idxBlock B₂ hB₂ r₂
      have h₁ : sumPrefix B₂ k₁ ≤ r₁ ∧ r₁ < sumPrefix B₂ k₁ + B₂ k₁ := idxBlock_spec hB₂ r₁
      have h₂ : sumPrefix B₂ k₂ ≤ r₂ ∧ r₂ < sumPrefix B₂ k₂ + B₂ k₂ := idxBlock_spec hB₂ r₂
      change sumPrefix Bbig k₁ + B₁ k₁ + (r₁ - sumPrefix B₂ k₁) <
        sumPrefix Bbig k₂ + B₁ k₂ + (r₂ - sumPrefix B₂ k₂)
      by_cases hk : k₁ = k₂
      · rw [hk] at h₁ ⊢; omega
      · have hkl : k₁ < k₂ := by
          by_contra hge; push Not at hge
          have hsum := sumPrefix_add_le B₂ (lt_of_le_of_ne hge (Ne.symm hk))
          omega
        have hpr := sumPrefix_add_le Bbig hkl
        dsimp only [Bbig, B] at hpr ⊢; omega
    · intro m t hout
      set k := idxBlock Bbig hBbig m
      have hm : sumPrefix Bbig k ≤ m ∧ m < sumPrefix Bbig k + Bbig k := idxBlock_spec hBbig m
      change (if B₁ k ≤ m - sumPrefix Bbig k ∧ m - sumPrefix Bbig k < B₁ k + d₂ k t
        then OnePoint.some k else ∞) = ∞
      split_ifs with hlt
      · have hj : m - sumPrefix Bbig k - B₁ k < B₂ k := by have := hbd₂ k t; omega
        let r := sumPrefix B₂ k + (m - sumPrefix Bbig k - B₁ k)
        have hr : idxBlock B₂ hB₂ r = k :=
          (idxBlock_eq_iff hB₂ r k).mpr ⟨Nat.le_add_right _ _, by omega⟩
        exact absurd (by
          change sumPrefix Bbig (idxBlock B₂ hB₂ r) + B₁ (idxBlock B₂ hB₂ r) +
            (r - sumPrefix B₂ (idxBlock B₂ hB₂ r)) = m
          rw [hr]; omega) (hout r)
      · rfl
    · intro r t
      set k := idxBlock B₂ hB₂ r
      have hr : sumPrefix B₂ k ≤ r ∧ r < sumPrefix B₂ k + B₂ k := idxBlock_spec hB₂ r
      have hσ_val : σ₂ r = sumPrefix Bbig k + B₁ k + (r - sumPrefix B₂ k) := rfl
      have hk' : idxBlock Bbig hBbig (σ₂ r) = k :=
        (idxBlock_eq_iff hBbig (σ₂ r) k).mpr ⟨by rw [hσ_val]; omega, by
          rw [hσ_val]; dsimp only [Bbig, B]; omega⟩
      rw [blockPsi_apply_some]; dsimp only
      change (if r < sumPrefix B₂ k + d₂ k t then OnePoint.some k else ∞) =
        (if B₁ (idxBlock Bbig hBbig (σ₂ r)) ≤
              σ₂ r - sumPrefix Bbig (idxBlock Bbig hBbig (σ₂ r)) ∧
            σ₂ r - sumPrefix Bbig (idxBlock Bbig hBbig (σ₂ r)) <
              B₁ (idxBlock Bbig hBbig (σ₂ r)) + d₂ (idxBlock Bbig hBbig (σ₂ r)) t
          then OnePoint.some (idxBlock Bbig hBbig (σ₂ r)) else ∞)
      rw [hk', hσ_val]
      split_ifs <;> first | rfl | omega
  have h12 : evalShift hM f T ψ₁₂ (fun _ ↦ rfl) =
      evalBlockD hM f (fun k ↦ d₁ k + d₂ k) B hB := by
    let off (k j a b : ℕ) : ℕ :=
      if j < a then j else if j < a + b then B₁ k + (j - a) else B k + j
    let σ₁₂ : ℕ → LocallyConstant T ℕ := fun r ↦
      let k := idxBlock B hB r
      let j := r - sumPrefix B k
      (lcPair (d₁ k) (d₂ k)).map fun p ↦ sumPrefix Bbig k + off k j p.1 p.2
    have hσ_eq (r : ℕ) (t : T) :
        σ₁₂ r t = sumPrefix Bbig (idxBlock B hB r) +
          off (idxBlock B hB r) (r - sumPrefix B (idxBlock B hB r))
            (d₁ (idxBlock B hB r) t) (d₂ (idxBlock B hB r) t) := rfl
    refine evalShift_compress hM f ψ₁₂ (blockPsi (fun k ↦ d₁ k + d₂ k) B hB)
      (fun _ ↦ rfl) (blockPsi_apply_infty _ _ _) σ₁₂ ?_ ?_ ?_
    · intro t r₁ r₂ hlt
      dsimp only
      rw [hσ_eq r₁ t, hσ_eq r₂ t]
      set k₁ := idxBlock B hB r₁
      set k₂ := idxBlock B hB r₂
      have hr₁ : sumPrefix B k₁ ≤ r₁ ∧ r₁ < sumPrefix B k₁ + B k₁ := idxBlock_spec hB r₁
      have hr₂ : sumPrefix B k₂ ≤ r₂ ∧ r₂ < sumPrefix B k₂ + B k₂ := idxBlock_spec hB r₂
      by_cases hk : k₁ = k₂
      · rw [← hk]
        have h1d := hbd₁ k₁ t; have h2d := hbd₂ k₁ t
        have hBk : B k₁ = B₁ k₁ + B₂ k₁ := rfl
        dsimp only [off]; split_ifs <;> omega
      · have hkl : k₁ < k₂ := by
          by_contra hge; push Not at hge
          have := sumPrefix_add_le B (lt_of_le_of_ne hge (Ne.symm hk)); omega
        have hpr := sumPrefix_add_le Bbig hkl
        have h1d := hbd₁ k₁ t; have h2d := hbd₂ k₁ t
        have hBbig_k : Bbig k₁ = 2 * (B₁ k₁ + B₂ k₁) := rfl
        have hBk : B k₁ = B₁ k₁ + B₂ k₁ := rfl
        dsimp only [off]
        dsimp only [Bbig] at hpr ⊢
        split_ifs <;> omega
    · intro m t hout
      set k := idxBlock Bbig hBbig m
      have hm : sumPrefix Bbig k ≤ m ∧ m < sumPrefix Bbig k + Bbig k := idxBlock_spec hBbig m
      change (if m - sumPrefix Bbig k < d₁ k t ∨
          (B₁ k ≤ m - sumPrefix Bbig k ∧ m - sumPrefix Bbig k < B₁ k + d₂ k t)
        then OnePoint.some k else ∞) = ∞
      split_ifs with hlt
      · rcases hlt with hlt1 | ⟨hle1, hlt2⟩
        · have hj : m - sumPrefix Bbig k < B k := by
            have := hbd₁ k t; dsimp only [B]; omega
          let r := sumPrefix B k + (m - sumPrefix Bbig k)
          have hr : idxBlock B hB r = k :=
            (idxBlock_eq_iff hB r k).mpr ⟨Nat.le_add_right _ _, by omega⟩
          refine absurd ?_ (hout r)
          rw [hσ_eq r t, hr]; dsimp only [off]; split_ifs <;> omega
        · have hj : d₁ k t + (m - sumPrefix Bbig k - B₁ k) < B k := by
            have := hbd₁ k t; have := hbd₂ k t; dsimp only [B]; omega
          let r := sumPrefix B k + (d₁ k t + (m - sumPrefix Bbig k - B₁ k))
          have hr : idxBlock B hB r = k :=
            (idxBlock_eq_iff hB r k).mpr ⟨Nat.le_add_right _ _, by omega⟩
          refine absurd ?_ (hout r)
          rw [hσ_eq r t, hr]; dsimp only [off]; split_ifs <;> omega
      · rfl
    · intro r t
      set k := idxBlock B hB r
      have hr : sumPrefix B k ≤ r ∧ r < sumPrefix B k + B k := idxBlock_spec hB r
      have h1d := hbd₁ k t; have h2d := hbd₂ k t
      have hBk : B k = B₁ k + B₂ k := rfl
      have hσr : σ₁₂ r t = sumPrefix Bbig k + off k (r - sumPrefix B k) (d₁ k t) (d₂ k t) :=
        hσ_eq r t
      have hoff_lt : off k (r - sumPrefix B k) (d₁ k t) (d₂ k t) < Bbig k := by
        have hBbig_k : Bbig k = 2 * B k := rfl
        dsimp only [off]; split_ifs <;> omega
      have hk' : idxBlock Bbig hBbig (σ₁₂ r t) = k :=
        (idxBlock_eq_iff hBbig (σ₁₂ r t) k).mpr ⟨by rw [hσr]; exact Nat.le_add_right _ _, by
          rw [hσr]; exact Nat.add_lt_add_left hoff_lt _⟩
      rw [blockPsi_apply_some]; dsimp only
      change (if r < sumPrefix B k + (d₁ k t + d₂ k t) then OnePoint.some k else ∞) =
        (if σ₁₂ r t - sumPrefix Bbig (idxBlock Bbig hBbig (σ₁₂ r t)) <
              d₁ (idxBlock Bbig hBbig (σ₁₂ r t)) t ∨
            (B₁ (idxBlock Bbig hBbig (σ₁₂ r t)) ≤
                σ₁₂ r t - sumPrefix Bbig (idxBlock Bbig hBbig (σ₁₂ r t)) ∧
              σ₁₂ r t - sumPrefix Bbig (idxBlock Bbig hBbig (σ₁₂ r t)) <
                B₁ (idxBlock Bbig hBbig (σ₁₂ r t)) + d₂ (idxBlock Bbig hBbig (σ₁₂ r t)) t)
          then OnePoint.some (idxBlock Bbig hBbig (σ₁₂ r t)) else ∞)
      rw [hk', hσr, Nat.add_sub_cancel_left]
      dsimp only [off]
      split_ifs <;> first | rfl | omega
  rw [← h12, hsum, h1, h2]

/-- Cancellation invariance of differences of `evalBlockD` values. -/
lemma evalBlockD_cancel {M : LightCondAb} (hM : IsSolid M) (f : lightNullSeqGenerator ⟶ M)
    {T : LightProfinite.{0}} (p₁ p₂ q₁ q₂ : ℕ → LocallyConstant T ℕ)
    {Bp₁ Bp₂ Bq₁ Bq₂ : ℕ → ℕ}
    (hp₁ : ∀ k, 1 ≤ Bp₁ k) (hp₂ : ∀ k, 1 ≤ Bp₂ k)
    (hq₁ : ∀ k, 1 ≤ Bq₁ k) (hq₂ : ∀ k, 1 ≤ Bq₂ k)
    (hbp₁ : ∀ k t, p₁ k t ≤ Bp₁ k) (hbp₂ : ∀ k t, p₂ k t ≤ Bp₂ k)
    (hbq₁ : ∀ k t, q₁ k t ≤ Bq₁ k) (hbq₂ : ∀ k t, q₂ k t ≤ Bq₂ k)
    (heq : ∀ k t, p₁ k t + q₂ k t = p₂ k t + q₁ k t) :
    evalBlockD hM f p₁ Bp₁ hp₁ - evalBlockD hM f q₁ Bq₁ hq₁ =
      evalBlockD hM f p₂ Bp₂ hp₂ - evalBlockD hM f q₂ Bq₂ hq₂ := by
  let B₁ := fun k ↦ Bp₁ k + Bq₂ k
  let B₂ := fun k ↦ Bp₂ k + Bq₁ k
  let B := fun k ↦ max (B₁ k) (B₂ k)
  have hB₁ : ∀ k, 1 ≤ B₁ k := fun k ↦ le_trans (hp₁ k) (Nat.le_add_right _ _)
  have hB₂ : ∀ k, 1 ≤ B₂ k := fun k ↦ le_trans (hp₂ k) (Nat.le_add_right _ _)
  have hB : ∀ k, 1 ≤ B k := fun k ↦ le_trans (hB₁ k) (le_max_left _ _)
  have hsumEq : (fun k ↦ p₁ k + q₂ k) = (fun k ↦ p₂ k + q₁ k) :=
    funext fun k ↦ LocallyConstant.ext fun t ↦ heq k t
  have hadd1 := evalBlockD_add hM f p₁ q₂ hp₁ hq₂ hbp₁ hbq₂
  have hadd2 := evalBlockD_add hM f p₂ q₁ hp₂ hq₁ hbp₂ hbq₁
  have hle1 := evalBlockD_eq_of_le hM f (fun k ↦ p₁ k + q₂ k) hB₁ hB
    (fun k ↦ le_max_left _ _) (fun k t ↦ Nat.add_le_add (hbp₁ k t) (hbq₂ k t))
  have hle2 := evalBlockD_eq_of_le hM f (fun k ↦ p₂ k + q₁ k) hB₂ hB
    (fun k ↦ le_max_right _ _) (fun k t ↦ Nat.add_le_add (hbp₂ k t) (hbq₁ k t))
  have hcomb : evalBlockD hM f p₁ Bp₁ hp₁ + evalBlockD hM f q₂ Bq₂ hq₂ =
      evalBlockD hM f p₂ Bp₂ hp₂ + evalBlockD hM f q₁ Bq₁ hq₁ := by
    rw [← hadd1, hle1, hsumEq, ← hle2, hadd2]
  exact sub_eq_sub_iff_add_eq_add.mpr hcomb

end BlockEvaluation

end

end Condensed.SixFuncSolidMeasures
