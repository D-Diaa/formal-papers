module

public import PaperLib.RepresentationTheory.TauTilting.BongartzBound

import PaperLib.RepresentationTheory.Tilting.TorsionPair.SmaloDuality

/-!
# Support $\tau$-Tilting Pairs, Rank Bounds, and Maximization

This module develops classical tilting modules, $\tau$-tilting modules, $\tau$-rigid pairs, and
support $\tau$-tilting pairs over finite-dimensional algebras in `ModuleCat`: biproduct
`Module.Finite` / `Module.Projective` instances, Hom and Auslander–Reiten translate biproduct and
retract calculus, summand disjointness and basicity, the rank bound `|T| + |P| ≤ s(Λ)` via descent
modulo `Module.traceIdeal Λ P`, and Ringel / Adachi–Iyama–Reiten maximization.

## Main declarations

* `ModuleCat.instModuleFiniteBiprod`, `ModuleCat.instModuleFiniteBiproduct`,
  `ModuleCat.instModuleProjectiveBiproduct`: finiteness and projectivity instances on biproducts.
* `ModuleCat.subsingleton_hom_biprod_left`, `ModuleCat.subsingleton_hom_biprod_right`,
  `ModuleCat.subsingleton_hom_biproduct_left`, `ModuleCat.subsingleton_hom_biproduct_right`,
  `ModuleCat.isExtOneSplit_biprod_iff`, `ModuleCat.isExtOneSplit_biproduct_iff`,
  `ModuleCat.subsingleton_hom_arTranslate_biprod_right`,
  `ModuleCat.subsingleton_hom_arTranslate_biproduct_right`,
  `ModuleCat.subsingleton_hom_arTranslate_of_retract`, `ModuleCat.isTauRigid_of_retract`,
  `ModuleCat.isTauRigid_of_iso`, `ModuleCat.isTauRigid_biprod_iff`,
  `ModuleCat.isTauRigid_biproduct_iff`, `ModuleCat.isTauRigid_biproduct_iff_pairwise`,
  `ModuleCat.isTauRigid_of_isPartialTilting`: Hom and Auslander–Reiten translate calculus.
* `ModuleCat.IsClassicalTilting`, `ModuleCat.IsTauTilting`, `ModuleCat.IsTauRigidPair`,
  `ModuleCat.isTauRigidPair_iff_of_projective`, `ModuleCat.IsSupportTauTiltingPair`,
  `ModuleCat.IsBasicSupportTauTiltingPair`, `ModuleCat.IsSupportTauTilting`,
  `ModuleCat.isSupportTauTiltingPair_iff_add_eq`,
  `ModuleCat.IsBasicSupportTauTiltingPair.isBasicModule_biprod`,
  `ModuleCat.isTauTilting_iff_isSupportTauTiltingPair_zero`,
  `ModuleCat.isBasicSupportTauTiltingPair_biproduct_of_indecomposable_iff`,
  `ModuleCat.exists_isBasicSupportTauTiltingPair_additiveClosure_eq`: predicates and basicity API.
* `ModuleCat.indecSummandCount_add_le_of_isTauRigidPair`,
  `ModuleCat.indecSummandCount_biprod_le_of_isTauRigidPair`,
  `ModuleCat.additiveClosure_of_indecSummandCount_biprod_le`,
  `ModuleCat.mem_additiveClosure_of_isClassicalTilting_of_isPartialTilting_biprod`,
  `ModuleCat.isClassicalTilting_iff_forall_mem_additiveClosure`,
  `ModuleCat.mem_additiveClosure_of_isTauTilting_of_isTauRigid_biprod`,
  `ModuleCat.mem_additiveClosure_of_isSupportTauTiltingPair_of_isTauRigidPair_biprod`:
  rank bound, saturation, maximization, and regular/rational witnesses.
-/

@[expose] public section

namespace ModuleCat

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.ObjectProperty
  TauCeti PaperLib.ModuleCat
open scoped ModuleCat ModuleCat.Algebra ZeroObject

universe u

/-! ### 1. Module Finiteness and Projectivity Instances on Biproducts -/

section BiproductInstances
/-- A binary biproduct of finitely generated modules in `ModuleCat.{u} Λ` is finitely generated. -/
scoped instance instModuleFiniteBiprod {Λ : Type u} [Ring Λ]
    (M N : ModuleCat.{u} Λ) [Module.Finite Λ M] [Module.Finite Λ N] :
    Module.Finite Λ ↥(M ⊞ N) :=
  Module.Finite.equiv (biprodIsoProd M N).toLinearEquiv.symm

/-- A finite biproduct of finitely generated modules in `ModuleCat.{u} Λ` is finitely generated. -/
scoped instance instModuleFiniteBiproduct {Λ : Type u} [Ring Λ]
    {ι : Type*} [Finite ι] (X : ι → ModuleCat.{u} Λ) [∀ i, Module.Finite Λ (X i)] :
    Module.Finite Λ ↥(biproduct X) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  exact Module.Finite.equiv (biproductLinearEquivPi X).symm

/-- A biproduct of projective modules in `ModuleCat.{u} Λ` is projective. -/
scoped instance instModuleProjectiveBiproduct {Λ : Type u} [Ring Λ]
    {ι : Type*} (X : ι → ModuleCat.{u} Λ) [HasBiproduct X] [∀ i, Module.Projective Λ (X i)] :
    Module.Projective Λ ↥(biproduct X) := by
  have hP : ∀ i, Projective (X i) :=
    fun i ↦ ModuleCat.projective_of_categoryTheory_projective (X i)
  have : Projective (biproduct X) := ⟨fun {_ _} u e _ ↦ by
    choose g hg using fun i ↦ (hP i).factors (biproduct.ι X i ≫ u) e
    exact ⟨biproduct.desc g, biproduct.hom_ext' _ _ fun i ↦ by
      rw [← Category.assoc, biproduct.ι_desc, hg i]⟩⟩
  exact ModuleCat.projective_of_module_projective (biproduct X)
end BiproductInstances

/-! ### 2. Hom and Auslander–Reiten Translate Biproduct & Retract Calculus -/
section HomCalculus
variable {Λ : Type u} [Ring Λ]

private def isoOfLinearEquiv {X Y : ModuleCat.{u} Λ} (e : ↥X ≃ₗ[Λ] ↥Y) : X ≅ Y :=
  { hom := ModuleCat.ofHom e.toLinearMap, inv := ModuleCat.ofHom e.symm.toLinearMap,
    hom_inv_id := ModuleCat.hom_ext (LinearMap.ext e.symm_apply_apply),
    inv_hom_id := ModuleCat.hom_ext (LinearMap.ext e.apply_symm_apply) }

private noncomputable def biprodZeroRightIso (M : ModuleCat.{u} Λ) :
    M ≅ M ⊞ (0 : ModuleCat.{u} Λ) :=
  { hom := biprod.inl, inv := biprod.fst, hom_inv_id := biprod.inl_fst,
    inv_hom_id := by apply biprod.hom_ext <;> [simp; exact (isZero_zero _).eq_of_tgt _ _] }

private lemma moduleFinite_of_retract {N M : ModuleCat.{u} Λ} [Module.Finite Λ M]
    (r : Retract N M) : Module.Finite Λ N :=
  Module.Finite.of_surjective r.r.hom fun x ↦
    ⟨r.i.hom x, DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp r.retract) x⟩

private lemma moduleProjective_of_retract {N M : ModuleCat.{u} Λ} [Module.Projective Λ M]
    (r : Retract N M) : Module.Projective Λ N :=
  Module.Projective.of_split r.i.hom r.r.hom (ModuleCat.hom_ext_iff.mp r.retract)

private lemma subsingleton_hom_of_retract {A' A B' B : ModuleCat.{u} Λ}
    (rA : Retract A' A) (rB : Retract B' B) (h : Subsingleton (A ⟶ B)) :
    Subsingleton (A' ⟶ B') := ⟨fun f g ↦ by
  have hEq : rA.r ≫ f ≫ rB.i = rA.r ≫ g ≫ rB.i := h.elim _ _
  calc f = (rA.i ≫ rA.r) ≫ f ≫ (rB.i ≫ rB.r) := by rw [rA.retract, rB.retract]; simp
    _ = rA.i ≫ (rA.r ≫ f ≫ rB.i) ≫ rB.r := by simp [Category.assoc]
    _ = rA.i ≫ (rA.r ≫ g ≫ rB.i) ≫ rB.r := by rw [hEq]
    _ = (rA.i ≫ rA.r) ≫ g ≫ (rB.i ≫ rB.r) := by simp [Category.assoc]
    _ = g := by rw [rA.retract, rB.retract]; simp⟩

/-- Morphisms out of `A ⊞ B` vanish iff morphisms out of `A` and out of `B` both vanish. -/
@[simp] theorem subsingleton_hom_biprod_left (A B Z : ModuleCat.{u} Λ) :
    Subsingleton (A ⊞ B ⟶ Z) ↔ Subsingleton (A ⟶ Z) ∧ Subsingleton (B ⟶ Z) :=
  ⟨fun h ↦
    ⟨subsingleton_hom_of_retract ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩ (Retract.refl Z) h,
     subsingleton_hom_of_retract ⟨biprod.inr, biprod.snd, biprod.inr_snd⟩ (Retract.refl Z) h⟩,
   fun ⟨hA, hB⟩ ↦ ⟨fun f g ↦ biprod.hom_ext' f g (hA.elim _ _) (hB.elim _ _)⟩⟩

/-- Morphisms into `A ⊞ B` vanish iff morphisms into `A` and into `B` both vanish. -/
@[simp] theorem subsingleton_hom_biprod_right (Z A B : ModuleCat.{u} Λ) :
    Subsingleton (Z ⟶ A ⊞ B) ↔ Subsingleton (Z ⟶ A) ∧ Subsingleton (Z ⟶ B) :=
  ⟨fun h ↦
    ⟨subsingleton_hom_of_retract (Retract.refl Z) ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩ h,
     subsingleton_hom_of_retract (Retract.refl Z) ⟨biprod.inr, biprod.snd, biprod.inr_snd⟩ h⟩,
   fun ⟨hA, hB⟩ ↦ ⟨fun f g ↦ biprod.hom_ext f g (hA.elim _ _) (hB.elim _ _)⟩⟩

/-- Morphisms out of `biproduct X` vanish iff morphisms out of every `X i` vanish. -/
@[simp] theorem subsingleton_hom_biproduct_left {ι : Type*} (X : ι → ModuleCat.{u} Λ)
    [HasBiproduct X] (Z : ModuleCat.{u} Λ) :
    Subsingleton (biproduct X ⟶ Z) ↔ ∀ i, Subsingleton (X i ⟶ Z) :=
  ⟨fun h i ↦ subsingleton_hom_of_retract
    ⟨biproduct.ι X i, biproduct.π X i, biproduct.ι_π_self X i⟩ (Retract.refl Z) h,
   fun h ↦ ⟨fun f g ↦ biproduct.hom_ext' f g fun i ↦ (h i).elim _ _⟩⟩

/-- Morphisms into `biproduct X` vanish iff morphisms into every `X i` vanish. -/
@[simp] theorem subsingleton_hom_biproduct_right {ι : Type*} (Z : ModuleCat.{u} Λ)
    (X : ι → ModuleCat.{u} Λ) [HasBiproduct X] :
    Subsingleton (Z ⟶ biproduct X) ↔ ∀ i, Subsingleton (Z ⟶ X i) :=
  ⟨fun h i ↦ subsingleton_hom_of_retract (Retract.refl Z)
    ⟨biproduct.ι X i, biproduct.π X i, biproduct.ι_π_self X i⟩ h,
   fun h ↦ ⟨fun f g ↦ biproduct.hom_ext f g fun i ↦ (h i).elim _ _⟩⟩

/-- `IsExtOneSplit` splits across a binary biproduct in its first variable. -/
theorem isExtOneSplit_biprod_iff (A B Y : ModuleCat.{u} Λ) :
    IsExtOneSplit (A ⊞ B) Y ↔ IsExtOneSplit A Y ∧ IsExtOneSplit B Y := by
  refine ⟨fun h ↦ ⟨isExtOneSplit_of_retract biprod.inl biprod.fst biprod.inl_fst h,
      isExtOneSplit_of_retract biprod.inr biprod.snd biprod.inr_snd h⟩, fun ⟨hA, hB⟩ ↦ ?_⟩
  let F : Bool → ModuleCat.{u} Λ := fun b ↦ cond b A B
  let e : biproduct F ≅ A ⊞ B :=
    { hom := biprod.lift (biproduct.π F true) (biproduct.π F false)
      inv := biprod.desc (biproduct.ι F true) (biproduct.ι F false)
      hom_inv_id := by apply biproduct.hom_ext'; rintro (_ | _) <;> simp [F]
      inv_hom_id := by apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [F] <;> rfl }
  exact isExtOneSplit_of_iso e (Iso.refl Y) (isExtOneSplit_biproduct F Y fun
    | true => hA | false => hB)

/-- `IsExtOneSplit` splits across a finite biproduct in its first variable. -/
theorem isExtOneSplit_biproduct_iff {ι : Type*} [Finite ι] (X : ι → ModuleCat.{u} Λ)
    (Y : ModuleCat.{u} Λ) : IsExtOneSplit (biproduct X) Y ↔ ∀ i, IsExtOneSplit (X i) Y := by
  refine ⟨fun h i ↦ isExtOneSplit_of_retract (biproduct.ι X i) (biproduct.π X i)
    (biproduct.ι_π_self X i) h, fun h ↦ ?_⟩
  let _ : Fintype ι := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let hiso : biproduct X ≅ biproduct (fun k ↦ X (e.symm k)) :=
    isoOfLinearEquiv ((biproductLinearEquivPi X).trans
      ((LinearEquiv.piCongrLeft Λ (fun j ↦ ↥(X j)) e.symm).symm.trans
        (biproductLinearEquivPi (fun k ↦ X (e.symm k))).symm))
  exact isExtOneSplit_of_iso hiso.symm (Iso.refl Y)
    (isExtOneSplit_biproduct (fun k ↦ X (e.symm k)) Y fun k ↦ h (e.symm k))
end HomCalculus

section TauRigidCalculus

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]

/-- Morphisms into `arTranslate k (A ⊞ B)` vanish iff morphisms into `arTranslate k A` and
`arTranslate k B` both vanish. -/
@[simp] theorem subsingleton_hom_arTranslate_biprod_right (A B C : ModuleCat.{u} Λ)
    [Module.Finite Λ A] [Module.Finite Λ B] [Module.Finite Λ C] :
    Subsingleton (C ⟶ arTranslate k (A ⊞ B)) ↔
      Subsingleton (C ⟶ arTranslate k A) ∧ Subsingleton (C ⟶ arTranslate k B) := by
  have : FiniteDimensional k A := Module.Finite.trans Λ A
  have : FiniteDimensional k B := Module.Finite.trans Λ B
  have : FiniteDimensional k C := Module.Finite.trans Λ C
  have : FiniteDimensional k ↥(A ⊞ B) := Module.Finite.trans Λ ↥(A ⊞ B)
  refine (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) (A ⊞ B) C).trans ?_
  exact ⟨fun h ↦
    ⟨(subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) A C).mpr
      fun Y hY ↦ ((isExtOneSplit_biprod_iff A B Y).mp (h Y hY)).1,
     (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) B C).mpr
      fun Y hY ↦ ((isExtOneSplit_biprod_iff A B Y).mp (h Y hY)).2⟩,
    fun ⟨hA, hB⟩ Y hY ↦ (isExtOneSplit_biprod_iff A B Y).mpr
      ⟨(subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) A C).mp hA Y hY,
       (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) B C).mp hB Y hY⟩⟩

/-- Morphisms into `arTranslate k (biproduct X)` vanish iff morphisms into `arTranslate k (X i)`
vanish for every `i`. -/
@[simp] theorem subsingleton_hom_arTranslate_biproduct_right {ι : Type*} [Finite ι]
    (X : ι → ModuleCat.{u} Λ) [∀ i, Module.Finite Λ (X i)]
    (C : ModuleCat.{u} Λ) [Module.Finite Λ C] :
    Subsingleton (C ⟶ arTranslate k (biproduct X)) ↔
      ∀ i, Subsingleton (C ⟶ arTranslate k (X i)) := by
  have : ∀ i, FiniteDimensional k (X i) := fun i ↦ Module.Finite.trans Λ (X i)
  have : FiniteDimensional k C := Module.Finite.trans Λ C
  have : FiniteDimensional k ↥(biproduct X) := Module.Finite.trans Λ ↥(biproduct X)
  refine (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) (biproduct X) C).trans ?_
  exact ⟨fun h i ↦ (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) (X i) C).mpr
      fun Y hY ↦ (isExtOneSplit_biproduct_iff X Y).mp (h Y hY) i,
    fun h Y hY ↦ (isExtOneSplit_biproduct_iff X Y).mpr fun i ↦
      (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) (X i) C).mp (h i) Y hY⟩

/-- Vanishing of `Hom_Λ(C, τ A)` descends to retracts in both variables. -/
theorem subsingleton_hom_arTranslate_of_retract {C' C A' A : ModuleCat.{u} Λ}
    [Module.Finite Λ C'] [Module.Finite Λ A'] [Module.Finite Λ A]
    (rC : Retract C' C) (rA : Retract A' A) (h : Subsingleton (C ⟶ arTranslate k A)) :
    Subsingleton (C' ⟶ arTranslate k A') := by
  have : FiniteDimensional k C' := Module.Finite.trans Λ C'
  have : FiniteDimensional k A' := Module.Finite.trans Λ A'
  have : FiniteDimensional k A := Module.Finite.trans Λ A
  have hC' := (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) A C').mp
    (subsingleton_hom_of_retract rC (Retract.refl _) h)
  exact (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) A' C').mpr
    fun Y hY ↦ isExtOneSplit_of_retract rA.i rA.r rA.retract (hC' Y hY)

/-- Any retract of a $\tau$-rigid module is $\tau$-rigid. -/
theorem isTauRigid_of_retract {N M : ModuleCat.{u} Λ} [Module.Finite Λ N] [Module.Finite Λ M]
    (r : Retract N M) (hM : IsTauRigid k M) : IsTauRigid k N := by
  rw [isTauRigid_iff] at hM ⊢; exact subsingleton_hom_arTranslate_of_retract r r hM

/-- $\tau$-rigidity is invariant under isomorphism. -/
theorem isTauRigid_of_iso {M N : ModuleCat.{u} Λ} [Module.Finite Λ M] [Module.Finite Λ N]
    (e : M ≅ N) (hM : IsTauRigid k M) : IsTauRigid k N :=
  isTauRigid_of_retract e.symm.retract hM

/-- A binary biproduct `A ⊞ B` is $\tau$-rigid iff `A` and `B` are $\tau$-rigid and
`Hom_Λ(A, τ B) = 0 = Hom_Λ(B, τ A)`. -/
theorem isTauRigid_biprod_iff (A B : ModuleCat.{u} Λ) [Module.Finite Λ A] [Module.Finite Λ B] :
    IsTauRigid k (A ⊞ B) ↔ IsTauRigid k A ∧ IsTauRigid k B ∧
      Subsingleton (A ⟶ arTranslate k B) ∧ Subsingleton (B ⟶ arTranslate k A) := by
  simp only [isTauRigid_iff, subsingleton_hom_biprod_left,
    subsingleton_hom_arTranslate_biprod_right]
  tauto

/-- A finite biproduct `biproduct X` is $\tau$-rigid iff `Hom_Λ(X i, τ (X j)) = 0` for all
`i, j`. -/
theorem isTauRigid_biproduct_iff {ι : Type*} [Finite ι] (X : ι → ModuleCat.{u} Λ)
    [∀ i, Module.Finite Λ (X i)] :
    IsTauRigid k (biproduct X) ↔ ∀ i j, Subsingleton (X i ⟶ arTranslate k (X j)) := by
  rw [isTauRigid_iff, subsingleton_hom_biproduct_left]
  simp_rw [subsingleton_hom_arTranslate_biproduct_right]

/-- Pairwise criterion for $\tau$-rigidity of a finite biproduct: `biproduct X` is $\tau$-rigid
iff each `X i` is $\tau$-rigid and `X i ⊞ X j` is $\tau$-rigid for all `i ≠ j`. -/
theorem isTauRigid_biproduct_iff_pairwise {ι : Type*} [Finite ι] (X : ι → ModuleCat.{u} Λ)
    [∀ i, Module.Finite Λ (X i)] :
    IsTauRigid k (biproduct X) ↔
      (∀ i, IsTauRigid k (X i)) ∧ Pairwise fun i j ↦ IsTauRigid k (X i ⊞ X j) := by
  rw [isTauRigid_biproduct_iff]
  refine ⟨fun h ↦ ⟨fun i ↦ (isTauRigid_iff k (X i)).mpr (h i i), fun i j _ ↦
      (isTauRigid_biprod_iff (X i) (X j)).mpr
        ⟨(isTauRigid_iff k _).mpr (h i i), (isTauRigid_iff k _).mpr (h j j), h i j, h j i⟩⟩,
    fun ⟨hdiag, hpair⟩ i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; exact (isTauRigid_iff k (X i)).mp (hdiag i)
  · exact ((isTauRigid_biprod_iff (X i) (X j)).mp (hpair hij)).2.2.1

/-- Every finitely generated partial `1`-tilting module over `Λ` is $\tau$-rigid. -/
theorem isTauRigid_of_isPartialTilting (T : ModuleCat.{u} Λ) [Module.Finite Λ T]
    (hT : IsPartialTilting T 1) : IsTauRigid k T := by
  have : FiniteDimensional k T := Module.Finite.trans Λ T
  let _ := CategoryTheory.HasExt.standard (ModuleCat.{u} Λ)
  obtain ⟨_, hTT⟩ := (isPartialTilting_one_iff.{u + 1}).mp hT
  rw [isTauRigid_iff]
  refine (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) T T).mpr ?_
  rintro Y ⟨⟨r, p, _⟩, _⟩
  refine (isExtOneSplit_iff_forall_ext_eq_zero T Y).mpr fun e ↦ ?_
  let S := ShortComplex.kernelSequence p
  have hS := TauCeti.kernelSequence_shortExact p
  have hTr : TauCeti.additiveClosure T S.X₂ :=
    TauCeti.additiveClosure_iff.mpr ⟨r, ⟨Retract.refl _⟩⟩
  obtain ⟨x₁, rfl⟩ := Ext.covariant_sequence_exact₃ T hS e rfl
    ((e.comp hS.extClass rfl).eq_zero_of_hasProjectiveDimensionLT 2 le_rfl)
  rw [ext_eq_zero_of_additiveClosure hTT (TauCeti.additiveClosure_self T) hTr x₁, Ext.zero_comp]
  rfl

end TauRigidCalculus

/-! ### 3. Tilting, $\tau$-Tilting, and Support $\tau$-Tilting Pairs -/

section SummandDisjointness

private lemma retract_of_pos_indecomposableMultiplicity {Λ : Type u} [Ring Λ]
    {M Z : ModuleCat.{u} Λ} [IsNoetherian Λ M] [IsArtinian Λ M]
    (hZ : Indecomposable Z) (hpos : 0 < TauCeti.indecomposableMultiplicity Λ M Z) :
    Nonempty (Retract Z M) := by
  classical
  obtain ⟨U, _, _, hUind, hUnoniso, hUret, _, _, _, hUadd⟩ := exists_dedup_indecomposables_card M
  have hcnt : indecSummandCount M ≠ 0 := fun h0 ↦ by
    have : IsEmpty (Fin (indecSummandCount M)) := h0 ▸ Fin.isEmpty
    have : Subsingleton ↥(biproduct U) := (biproductIsoPi U).toLinearEquiv.toEquiv.subsingleton
    obtain ⟨m, ⟨r⟩⟩ := TauCeti.additiveClosure_iff.mp (hUadd ▸ TauCeti.additiveClosure_self M)
    have : Subsingleton ↥(⨁ fun _ : Fin m ↦ biproduct U) :=
      (biproductIsoPi _).toLinearEquiv.toEquiv.subsingleton
    have : Subsingleton M := ⟨fun a b ↦ by
      have hri : ∀ x, r.r.hom (r.i.hom x) = x :=
        fun x ↦ DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp r.retract) x
      rw [← hri a, Subsingleton.elim (r.i.hom a) (r.i.hom b), hri b]⟩
    rw [TauCeti.indecomposableMultiplicity_eq_zero_of_subsingleton] at hpos
    exact Nat.lt_irrefl 0 hpos
  have : Finite (summandIsoClassSet M) :=
    Nat.finite_of_card_ne_zero (indecSummandCount_def M ▸ hcnt)
  let _ := Fintype.ofFinite (summandIsoClassSet M)
  let f : Fin (indecSummandCount M) → summandIsoClassSet M := fun i ↦
    ⟨Quotient.mk _ (U i), (mk_mem_summandIsoClassSet_iff M (U i)).mpr
      ⟨hUind i, pos_indecomposableMultiplicity_of_mem_additiveClosure (hUind i)
        ((TauCeti.additiveClosure M).prop_of_retract (hUret i).some
          (TauCeti.additiveClosure_self M))⟩⟩
  have hfinj : Function.Injective f := fun i j hij ↦ by
    by_contra hne; exact hUnoniso hne (Quotient.exact (congrArg Subtype.val hij))
  have hfbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hfinj, by rw [Fintype.card_fin, indecSummandCount_def, Nat.card_eq_fintype_card]⟩
  obtain ⟨i, hi⟩ := hfbij.2 ⟨Quotient.mk _ Z, (mk_mem_summandIsoClassSet_iff M Z).mpr ⟨hZ, hpos⟩⟩
  obtain ⟨e⟩ := Quotient.exact (congrArg Subtype.val hi)
  exact ⟨(Retract.mk e.inv e.hom e.inv_hom_id).trans (hUret i).some⟩

/-- If `Hom_Λ(P, T) = 0` between finite-length modules `P` and `T`, then `T` and `P` share no
indecomposable direct summands up to isomorphism. -/
theorem disjoint_summandIsoClassSet_of_subsingleton_hom {Λ : Type u} [Ring Λ]
    {T P : ModuleCat.{u} Λ} [IsNoetherian Λ T] [IsArtinian Λ T]
    [IsNoetherian Λ P] [IsArtinian Λ P] (hHom : Subsingleton (P ⟶ T)) :
    Disjoint (summandIsoClassSet T) (summandIsoClassSet P) := by
  rw [Set.disjoint_left]; intro C hCT hCP
  obtain ⟨Z, hZ, hposT, rfl⟩ := (mem_summandIsoClassSet_iff T C).mp hCT
  obtain ⟨-, hposP⟩ := (mk_mem_summandIsoClassSet_iff P Z).mp hCP
  obtain ⟨rT⟩ := retract_of_pos_indecomposableMultiplicity hZ hposT
  obtain ⟨rP⟩ := retract_of_pos_indecomposableMultiplicity hZ hposP
  have hzero : rP.r ≫ rT.i = 0 := hHom.elim _ _
  have hid : 𝟙 Z = 0 := calc
    𝟙 Z = (rP.i ≫ rP.r) ≫ (rT.i ≫ rT.r) := by rw [rP.retract, rT.retract, Category.comp_id]
    _ = rP.i ≫ (rP.r ≫ rT.i) ≫ rT.r := by simp [Category.assoc]
    _ = 0 := by rw [hzero, zero_comp, comp_zero]
  exact hZ.1 ((IsZero.iff_id_eq_zero Z).mpr hid)

/-- If `Hom_Λ(P, T) = 0` between finite-length modules `P` and `T`, then
`indecSummandCount (T ⊞ P) = indecSummandCount T + indecSummandCount P`. -/
theorem indecSummandCount_biprod_eq_add_of_subsingleton_hom {Λ : Type u} [Ring Λ]
    {T P : ModuleCat.{u} Λ} [IsNoetherian Λ T] [IsArtinian Λ T]
    [IsNoetherian Λ P] [IsArtinian Λ P] (hHom : Subsingleton (P ⟶ T)) :
    indecSummandCount (T ⊞ P) = indecSummandCount T + indecSummandCount P :=
  indecSummandCount_biprod_eq_add_of_disjoint T P
    (disjoint_summandIsoClassSet_of_subsingleton_hom hHom)

end SummandDisjointness

section Definitions

variable (k : Type u) {Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]

/-- A finitely generated `Λ`-module `T` is **classical tilting** if `IsPartialTilting T 1` and
`indecSummandCount T = simpleIsoClassCount Λ`. -/
def IsClassicalTilting (T : ModuleCat.{u} Λ) [Module.Finite Λ T] : Prop :=
  let : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  IsPartialTilting T 1 ∧ indecSummandCount T = simpleIsoClassCount Λ

theorem isClassicalTilting_def (T : ModuleCat.{u} Λ) [Module.Finite Λ T] :
    IsClassicalTilting k T = (let : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
      IsPartialTilting T 1 ∧ indecSummandCount T = simpleIsoClassCount Λ) := rfl

@[simp, grind =] theorem isClassicalTilting_iff (T : ModuleCat.{u} Λ) [Module.Finite Λ T] :
    IsClassicalTilting k T ↔ (let : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
      IsPartialTilting T 1 ∧ indecSummandCount T = simpleIsoClassCount Λ) := Iff.rfl

/-- A finitely generated `Λ`-module `T` is **$\tau$-tilting** if `IsTauRigid k T` and
`indecSummandCount T = simpleIsoClassCount Λ`. -/
def IsTauTilting (T : ModuleCat.{u} Λ) [Module.Finite Λ T] : Prop :=
  let : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  IsTauRigid k T ∧ indecSummandCount T = simpleIsoClassCount Λ

theorem isTauTilting_def (T : ModuleCat.{u} Λ) [Module.Finite Λ T] :
    IsTauTilting k T = (let : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
      IsTauRigid k T ∧ indecSummandCount T = simpleIsoClassCount Λ) := rfl

@[simp, grind =] theorem isTauTilting_iff (T : ModuleCat.{u} Λ) [Module.Finite Λ T] :
    IsTauTilting k T ↔ (let : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
      IsTauRigid k T ∧ indecSummandCount T = simpleIsoClassCount Λ) := Iff.rfl

/-- A pair `(T, P)` with `T ∈ mod(Λ)` is a **$\tau$-rigid pair** if `IsTauRigid k T`, `P` is a
finitely generated projective `Λ`-module, and `Hom_Λ(P, T) = 0`. -/
def IsTauRigidPair (T P : ModuleCat.{u} Λ) [Module.Finite Λ T] : Prop :=
  IsTauRigid k T ∧ Module.Finite Λ P ∧ Module.Projective Λ P ∧ Subsingleton (P ⟶ T)

theorem isTauRigidPair_def (T P : ModuleCat.{u} Λ) [Module.Finite Λ T] :
    IsTauRigidPair k T P =
      (IsTauRigid k T ∧ Module.Finite Λ P ∧ Module.Projective Λ P ∧ Subsingleton (P ⟶ T)) := rfl

@[simp, grind =] theorem isTauRigidPair_iff (T P : ModuleCat.{u} Λ) [Module.Finite Λ T] :
    IsTauRigidPair k T P ↔
      IsTauRigid k T ∧ Module.Finite Λ P ∧ Module.Projective Λ P ∧ Subsingleton (P ⟶ T) := Iff.rfl

/-- A pair `(T, P)` in `mod(Λ) × mod(Λ)` is a **support $\tau$-tilting pair** if it is a
$\tau$-rigid pair and `indecSummandCount (T ⊞ P) = simpleIsoClassCount Λ`. -/
def IsSupportTauTiltingPair (T P : ModuleCat.{u} Λ)
    [Module.Finite Λ T] [Module.Finite Λ P] : Prop :=
  let : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  IsTauRigidPair k T P ∧ indecSummandCount (T ⊞ P) = simpleIsoClassCount Λ

theorem isSupportTauTiltingPair_def (T P : ModuleCat.{u} Λ)
    [Module.Finite Λ T] [Module.Finite Λ P] :
    IsSupportTauTiltingPair k T P = (let : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
      IsTauRigidPair k T P ∧ indecSummandCount (T ⊞ P) = simpleIsoClassCount Λ) := rfl

@[simp, grind =] theorem isSupportTauTiltingPair_iff (T P : ModuleCat.{u} Λ)
    [Module.Finite Λ T] [Module.Finite Λ P] :
    IsSupportTauTiltingPair k T P ↔ (let : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
      IsTauRigidPair k T P ∧ indecSummandCount (T ⊞ P) = simpleIsoClassCount Λ) := Iff.rfl

/-- A support $\tau$-tilting pair `(T, P)` is **basic** if both `T` and `P` are basic modules. -/
def IsBasicSupportTauTiltingPair (T P : ModuleCat.{u} Λ)
    [Module.Finite Λ T] [Module.Finite Λ P] : Prop :=
  let : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  IsSupportTauTiltingPair k T P ∧ IsBasicModule T ∧ IsBasicModule P

theorem isBasicSupportTauTiltingPair_def (T P : ModuleCat.{u} Λ)
    [Module.Finite Λ T] [Module.Finite Λ P] :
    IsBasicSupportTauTiltingPair k T P = (let : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
      IsSupportTauTiltingPair k T P ∧ IsBasicModule T ∧ IsBasicModule P) := rfl

@[simp, grind =] theorem isBasicSupportTauTiltingPair_iff (T P : ModuleCat.{u} Λ)
    [Module.Finite Λ T] [Module.Finite Λ P] :
    IsBasicSupportTauTiltingPair k T P ↔ (let : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
      IsSupportTauTiltingPair k T P ∧ IsBasicModule T ∧ IsBasicModule P) := Iff.rfl

/-- A finitely generated `Λ`-module `T` is **support $\tau$-tilting** if `(T, P)` is a support
$\tau$-tilting pair for some finitely generated projective `Λ`-module `P`. -/
def IsSupportTauTilting (T : ModuleCat.{u} Λ) [Module.Finite Λ T] : Prop :=
  ∃ (P : ModuleCat.{u} Λ) (_ : Module.Finite Λ P), IsSupportTauTiltingPair k T P

theorem isSupportTauTilting_def (T : ModuleCat.{u} Λ) [Module.Finite Λ T] :
    IsSupportTauTilting k T =
      ∃ (P : ModuleCat.{u} Λ) (_ : Module.Finite Λ P), IsSupportTauTiltingPair k T P := rfl

@[simp, grind =] theorem isSupportTauTilting_iff (T : ModuleCat.{u} Λ) [Module.Finite Λ T] :
    IsSupportTauTilting k T ↔
      ∃ (P : ModuleCat.{u} Λ) (_ : Module.Finite Λ P), IsSupportTauTiltingPair k T P := Iff.rfl
end Definitions

section StructuralProperties
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]

/-- When `P` is finitely generated projective, `IsTauRigidPair k T P` reduces to
`IsTauRigid k T ∧ Subsingleton (P ⟶ T)`. -/
theorem isTauRigidPair_iff_of_projective (T P : ModuleCat.{u} Λ)
    [Module.Finite Λ T] [Module.Finite Λ P] [Module.Projective Λ P] :
    IsTauRigidPair k T P ↔ IsTauRigid k T ∧ Subsingleton (P ⟶ T) :=
  ⟨fun h ↦ ⟨h.1, h.2.2.2⟩, fun ⟨hT, hHom⟩ ↦ ⟨hT, inferInstance, inferInstance, hHom⟩⟩

/-- Classical tilting modules coincide with partial `1`-tilting modules that coresolve all
finitely generated projectives in length `1`. -/
theorem isClassicalTilting_iff_coresolved (T : ModuleCat.{u} Λ) [Module.Finite Λ T] :
    IsClassicalTilting k T ↔ IsPartialTilting T 1 ∧
      TauCeti.finiteProjectiveModules Λ ≤ isCoresolvedOneBy (TauCeti.additiveClosure T) := by
  have : FiniteDimensional k T := Module.Finite.trans Λ T
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  rw [isClassicalTilting_iff]; dsimp only
  exact and_congr_right fun hT ↦
    (coresolved_iff_indecSummandCount_eq_of_isPartialTilting (k := k) T hT).symm

/-- Every classical tilting module is $\tau$-tilting. -/
theorem IsClassicalTilting.isTauTilting {T : ModuleCat.{u} Λ} [Module.Finite Λ T]
    (h : IsClassicalTilting k T) : IsTauTilting k T := ⟨isTauRigid_of_isPartialTilting T h.1, h.2⟩

/-- Classical tilting is invariant under isomorphism. -/
theorem isClassicalTilting_of_iso {T T' : ModuleCat.{u} Λ} [Module.Finite Λ T]
    [Module.Finite Λ T'] (e : T ≅ T') (h : IsClassicalTilting k T) : IsClassicalTilting k T' := by
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  exact ⟨(isPartialTilting_iff_of_iso e).mp h.1, (indecSummandCount_eq_of_iso e).symm.trans h.2⟩

/-- $\tau$-tilting is invariant under isomorphism. -/
theorem isTauTilting_of_iso {T T' : ModuleCat.{u} Λ} [Module.Finite Λ T] [Module.Finite Λ T']
    (e : T ≅ T') (h : IsTauTilting k T) : IsTauTilting k T' := by
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  exact ⟨isTauRigid_of_iso e h.1, (indecSummandCount_eq_of_iso e).symm.trans h.2⟩

/-- For any $\tau$-rigid pair `(T, P)`, `T` and `P` share no indecomposable direct summands up to
isomorphism. -/
theorem disjoint_summandIsoClassSet_of_isTauRigidPair {T P : ModuleCat.{u} Λ}
    [Module.Finite Λ T] [Module.Finite Λ P] (h : IsTauRigidPair k T P) :
    let : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
    Disjoint (summandIsoClassSet T) (summandIsoClassSet P) := by
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  exact disjoint_summandIsoClassSet_of_subsingleton_hom h.2.2.2

/-- For any $\tau$-rigid pair `(T, P)`, `indecSummandCount (T ⊞ P)` equals
`indecSummandCount T + indecSummandCount P`. -/
theorem indecSummandCount_biprod_eq_add_of_isTauRigidPair {T P : ModuleCat.{u} Λ}
    [Module.Finite Λ T] [Module.Finite Λ P] (h : IsTauRigidPair k T P) :
    let : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
    indecSummandCount (T ⊞ P) = indecSummandCount T + indecSummandCount P := by
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  exact indecSummandCount_biprod_eq_add_of_subsingleton_hom h.2.2.2

/-- Equivalence between `|T ⊞ P| = s(Λ)` and `|T| + |P| = s(Λ)` for support $\tau$-tilting
pairs. -/
theorem isSupportTauTiltingPair_iff_add_eq (T P : ModuleCat.{u} Λ)
    [Module.Finite Λ T] [Module.Finite Λ P] :
    IsSupportTauTiltingPair k T P ↔
      (let : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
       IsTauRigidPair k T P ∧
         indecSummandCount T + indecSummandCount P = simpleIsoClassCount Λ) := by
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  rw [isSupportTauTiltingPair_iff]; dsimp only
  refine and_congr_right fun hTP ↦ ?_
  have hadd := indecSummandCount_biprod_eq_add_of_isTauRigidPair hTP
  dsimp only at hadd; rw [hadd]

/-- For a basic support $\tau$-tilting pair `(T, P)`, `T ⊞ P` is also basic. -/
theorem IsBasicSupportTauTiltingPair.isBasicModule_biprod {T P : ModuleCat.{u} Λ}
    [Module.Finite Λ T] [Module.Finite Λ P] (h : IsBasicSupportTauTiltingPair k T P) :
    let : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
    IsBasicModule (T ⊞ P) := by
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  exact (isBasicModule_biprod_iff T P).mpr
    ⟨h.2.1, h.2.2, disjoint_summandIsoClassSet_of_isTauRigidPair h.1.1⟩

/-- A support $\tau$-tilting pair `(T, P)` is basic iff `T ⊞ P` is basic. -/
theorem isBasicSupportTauTiltingPair_iff_biprod (T P : ModuleCat.{u} Λ)
    [Module.Finite Λ T] [Module.Finite Λ P] :
    IsBasicSupportTauTiltingPair k T P ↔ (let : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
      IsSupportTauTiltingPair k T P ∧ IsBasicModule (T ⊞ P)) := by
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  refine ⟨fun h ↦ ⟨h.1, h.isBasicModule_biprod⟩, fun ⟨hTP, hB⟩ ↦ ?_⟩
  obtain ⟨hBT, hBP, -⟩ := (isBasicModule_biprod_iff T P).mp hB
  exact ⟨hTP, hBT, hBP⟩

/-- Componentwise retracts preserve $\tau$-rigid pairs. -/
theorem isTauRigidPair_of_retract {T' T P' P : ModuleCat.{u} Λ}
    [Module.Finite Λ T'] [Module.Finite Λ T]
    (rT : Retract T' T) (rP : Retract P' P) (h : IsTauRigidPair k T P) :
    IsTauRigidPair k T' P' :=
  have := h.2.1; have := h.2.2.1
  ⟨isTauRigid_of_retract rT h.1, moduleFinite_of_retract rP, moduleProjective_of_retract rP,
    subsingleton_hom_of_retract rP rT h.2.2.2⟩

/-- Isomorphisms in both components preserve $\tau$-rigid pairs. -/
theorem isTauRigidPair_of_iso {T T' P P' : ModuleCat.{u} Λ}
    [Module.Finite Λ T] [Module.Finite Λ T']
    (eT : T ≅ T') (eP : P ≅ P') (h : IsTauRigidPair k T P) : IsTauRigidPair k T' P' :=
  isTauRigidPair_of_retract eT.symm.retract eP.symm.retract h

/-- Isomorphisms in both components preserve support $\tau$-tilting pairs. -/
theorem isSupportTauTiltingPair_of_iso {T T' P P' : ModuleCat.{u} Λ}
    [Module.Finite Λ T] [Module.Finite Λ T'] [Module.Finite Λ P] [Module.Finite Λ P']
    (eT : T ≅ T') (eP : P ≅ P') (h : IsSupportTauTiltingPair k T P) :
    IsSupportTauTiltingPair k T' P' := by
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  exact ⟨isTauRigidPair_of_iso eT eP h.1,
    (indecSummandCount_eq_of_iso (biprod.mapIso eT eP)).symm.trans h.2⟩

/-- Isomorphisms in both components preserve basic support $\tau$-tilting pairs. -/
theorem isBasicSupportTauTiltingPair_of_iso {T T' P P' : ModuleCat.{u} Λ}
    [Module.Finite Λ T] [Module.Finite Λ T'] [Module.Finite Λ P] [Module.Finite Λ P']
    (eT : T ≅ T') (eP : P ≅ P') (h : IsBasicSupportTauTiltingPair k T P) :
    IsBasicSupportTauTiltingPair k T' P' := by
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  exact ⟨isSupportTauTiltingPair_of_iso eT eP h.1,
    isBasicModule_of_iso eT h.2.1, isBasicModule_of_iso eP h.2.2⟩

/-- A module `T` is $\tau$-tilting iff `(T, 0)` is a support $\tau$-tilting pair. -/
theorem isTauTilting_iff_isSupportTauTiltingPair_zero (T : ModuleCat.{u} Λ) [Module.Finite Λ T] :
    IsTauTilting k T ↔ IsSupportTauTiltingPair k T (0 : ModuleCat.{u} Λ) := by
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  have hsub : Subsingleton ((0 : ModuleCat.{u} Λ) ⟶ T) :=
    ⟨fun f g ↦ (isZero_zero _).eq_of_src f g⟩
  rw [isSupportTauTiltingPair_iff_add_eq, isTauTilting_iff]; dsimp only
  rw [isTauRigidPair_iff_of_projective,
    indecSummandCount_zero (0 : ModuleCat.{u} Λ) (isZero_zero _), add_zero]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hsub⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Every support $\tau$-tilting pair `(T, P)` witnesses `IsSupportTauTilting k T`. -/
theorem IsSupportTauTiltingPair.isSupportTauTilting {T P : ModuleCat.{u} Λ}
    [Module.Finite Λ T] [Module.Finite Λ P]
    (h : IsSupportTauTiltingPair k T P) : IsSupportTauTilting k T := ⟨P, inferInstance, h⟩

/-- Every $\tau$-tilting module is a support $\tau$-tilting module. -/
theorem IsTauTilting.isSupportTauTilting {T : ModuleCat.{u} Λ} [Module.Finite Λ T]
    (h : IsTauTilting k T) : IsSupportTauTilting k T :=
  ((isTauTilting_iff_isSupportTauTiltingPair_zero T).mp h).isSupportTauTilting

/-- Criterion for `IsBasicSupportTauTiltingPair` on finite biproducts of pairwise non-isomorphic
indecomposable modules. -/
theorem isBasicSupportTauTiltingPair_biproduct_of_indecomposable_iff
    {ι κ : Type*} [Finite ι] [Finite κ] (X : ι → ModuleCat.{u} Λ) (Y : κ → ModuleCat.{u} Λ)
    [∀ i, Module.Finite Λ (X i)] [∀ j, Module.Finite Λ (Y j)] [∀ j, Module.Projective Λ (Y j)]
    (hXind : ∀ i, Indecomposable (X i)) (hXnoniso : Pairwise fun i₁ i₂ ↦ ¬ Nonempty (X i₁ ≅ X i₂))
    (hYind : ∀ j, Indecomposable (Y j))
    (hYnoniso : Pairwise fun j₁ j₂ ↦ ¬ Nonempty (Y j₁ ≅ Y j₂)) :
    IsBasicSupportTauTiltingPair k (biproduct X) (biproduct Y) ↔
      (let : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
       IsTauRigid k (biproduct X) ∧ (∀ j i, Subsingleton (Y j ⟶ X i)) ∧
         Nat.card ι + Nat.card κ = simpleIsoClassCount Λ) := by
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  rw [isBasicSupportTauTiltingPair_iff]; dsimp only
  rw [isSupportTauTiltingPair_iff_add_eq]; dsimp only
  rw [isTauRigidPair_iff_of_projective, subsingleton_hom_biproduct_left]
  simp_rw [subsingleton_hom_biproduct_right]
  rw [indecSummandCount_eq_card_of_biproduct X hXind hXnoniso,
    indecSummandCount_eq_card_of_biproduct Y hYind hYnoniso]
  have hBX := (isBasicModule_biproduct_of_indecomposable_iff X hXind).mpr hXnoniso
  have hBY := (isBasicModule_biproduct_of_indecomposable_iff Y hYind).mpr hYnoniso
  tauto

/-- Every support $\tau$-tilting pair `(T, P)` admits a basic deduplication `(T₀, P₀)` with
equal componentwise additive closures. -/
theorem exists_isBasicSupportTauTiltingPair_additiveClosure_eq {T P : ModuleCat.{u} Λ}
    [Module.Finite Λ T] [Module.Finite Λ P] (h : IsSupportTauTiltingPair k T P) :
    ∃ (T₀ P₀ : ModuleCat.{u} Λ) (_ : Module.Finite Λ T₀)
      (_ : Module.Finite Λ P₀) (_ : Module.Projective Λ P₀),
      IsBasicSupportTauTiltingPair k T₀ P₀ ∧
        TauCeti.additiveClosure T₀ = TauCeti.additiveClosure T ∧
        TauCeti.additiveClosure P₀ = TauCeti.additiveClosure P := by
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  obtain ⟨hTP, hsum⟩ := (isSupportTauTiltingPair_iff_add_eq T P).mp h
  have : Module.Projective Λ P := hTP.2.2.1
  obtain ⟨U, _, _, _, _, hUret, _, hUB, hUcnt, hUadd⟩ := exists_dedup_indecomposables_card T
  obtain ⟨V, _, _, _, _, hVret, _, hVB, hVcnt, hVadd⟩ := exists_dedup_indecomposables_card P
  have : ∀ i, Module.Finite Λ (U i) := fun i ↦ moduleFinite_of_retract (hUret i).some
  have : ∀ j, Module.Finite Λ (V j) := fun j ↦ moduleFinite_of_retract (hVret j).some
  have : ∀ j, Module.Projective Λ (V j) := fun j ↦ moduleProjective_of_retract (hVret j).some
  have hT₀ : IsTauRigid k (biproduct U) := (isTauRigid_biproduct_iff U).mpr fun i₁ i₂ ↦
    subsingleton_hom_arTranslate_of_retract (hUret i₁).some (hUret i₂).some
      ((isTauRigid_iff k T).mp hTP.1)
  have hHom₀ : Subsingleton (biproduct V ⟶ biproduct U) := by
    rw [subsingleton_hom_biproduct_left]; intro j; rw [subsingleton_hom_biproduct_right]
    exact fun i ↦ subsingleton_hom_of_retract (hVret j).some (hUret i).some hTP.2.2.2
  exact ⟨biproduct U, biproduct V, inferInstance, inferInstance, inferInstance,
    ⟨(isSupportTauTiltingPair_iff_add_eq _ _).mpr
      ⟨⟨hT₀, inferInstance, inferInstance, hHom₀⟩, by rw [hUcnt, hVcnt, hsum]⟩,
      hUB, hVB⟩, hUadd, hVadd⟩
end StructuralProperties

/-! ### 4. Rank Bound for $\tau$-Rigid Pairs -/
section RankBound
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]

/-- **Rank bound for $\tau$-rigid pairs**: every $\tau$-rigid pair `(T, P)` in
`mod(Λ) × proj(Λ)` satisfies `indecSummandCount T + indecSummandCount P ≤ simpleIsoClassCount Λ`. -/
theorem indecSummandCount_add_le_of_isTauRigidPair {T P : ModuleCat.{u} Λ}
    [Module.Finite Λ T] [Module.Finite Λ P] (hTP : IsTauRigidPair k T P) :
    let : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
    indecSummandCount T + indecSummandCount P ≤ simpleIsoClassCount Λ := by
  dsimp only
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  have : Module.Projective Λ P := hTP.2.2.1
  have : FiniteDimensional k T := Module.Finite.trans Λ T
  have hTor : Module.IsTorsionBySet Λ T (Module.traceIdeal Λ P : Set Λ) :=
    (subsingleton_hom_iff_isTorsionBySet_traceIdeal P T).mp hTP.2.2.2
  have : FiniteDimensional k (Λ ⧸ Module.traceIdeal Λ P) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ k (Module.traceIdeal Λ P)).toLinearMap
      Ideal.Quotient.mk_surjective
  have : IsArtinianRing (Λ ⧸ Module.traceIdeal Λ P) :=
    IsArtinianRing.of_finite k (Λ ⧸ Module.traceIdeal Λ P)
  have : FiniteDimensional k (quotModule (Module.traceIdeal Λ P) T hTor) :=
    finiteDimensional_quotModule (Module.traceIdeal Λ P) T hTor
  have : Module.Finite (Λ ⧸ Module.traceIdeal Λ P)
      (quotModule (Module.traceIdeal Λ P) T hTor) :=
    Module.Finite.of_restrictScalars_finite k _ _
  have hTB_rigid := isTauRigid_quotModule (k := k) (Module.traceIdeal Λ P) T hTor hTP.1
  have hTB_cnt := indecSummandCount_quotModule (k := k) (Module.traceIdeal Λ P) T hTor
  have hTB_le := indecSummandCount_le_simpleIsoClassCount_of_isTauRigid (k := k) _ hTB_rigid
  dsimp only at hTB_cnt hTB_le
  have hdrop := simpleIsoClassCount_quotient_traceIdeal_add_le P
  omega

/-- Biproduct form of the rank bound for $\tau$-rigid pairs:
`indecSummandCount (T ⊞ P) ≤ simpleIsoClassCount Λ`. -/
theorem indecSummandCount_biprod_le_of_isTauRigidPair {T P : ModuleCat.{u} Λ}
    [Module.Finite Λ T] [Module.Finite Λ P] (hTP : IsTauRigidPair k T P) :
    let : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
    indecSummandCount (T ⊞ P) ≤ simpleIsoClassCount Λ := by
  dsimp only
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  have hadd := indecSummandCount_biprod_eq_add_of_isTauRigidPair hTP
  dsimp only at hadd; rw [hadd]
  exact indecSummandCount_add_le_of_isTauRigidPair hTP
end RankBound

/-! ### 5. Saturation Lemma and Ringel / Adachi–Iyama–Reiten Maximization -/
section Maximization
/-- **Summand-count saturation**: if `M` and `X` are finite-length modules with
`indecSummandCount (M ⊞ X) ≤ indecSummandCount M`, then `X` lies in `TauCeti.additiveClosure M`. -/
theorem additiveClosure_of_indecSummandCount_biprod_le {Λ : Type u} [Ring Λ]
    {M X : ModuleCat.{u} Λ} [IsNoetherian Λ M] [IsArtinian Λ M]
    [IsNoetherian Λ X] [IsArtinian Λ X] (hle : indecSummandCount (M ⊞ X) ≤ indecSummandCount M) :
    TauCeti.additiveClosure M X := by
  classical
  have heq : indecSummandCount (M ⊞ X) = indecSummandCount M :=
    le_antisymm hle (indecSummandCount_le_of_retract ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩)
  obtain ⟨U, _, _, hUind, hUnoniso, hUret, _, _, _, _⟩ := exists_dedup_indecomposables_card M
  obtain ⟨W, _, _, _, _, _, hWex, _, _, hWadd⟩ := exists_dedup_indecomposables_card (M ⊞ X)
  choose f hf using fun i ↦ hWex (U i)
    ((hUret i).some.trans ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩) (hUind i)
  have hfinj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    exact hUnoniso hne ⟨(hf i).some ≪≫ eqToIso (congrArg W hij) ≪≫ (hf j).some.symm⟩
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp [heq]⟩
  have hbW : TauCeti.additiveClosure M (biproduct W) :=
    (TauCeti.additiveClosure M).prop_of_isLimit (biproduct.isLimit W) fun ⟨l⟩ ↦ by
      obtain ⟨i, rfl⟩ := hfbij.2 l
      exact (TauCeti.additiveClosure M).prop_of_iso (hf i).some
        ((TauCeti.additiveClosure M).prop_of_retract (hUret i).some
          (TauCeti.additiveClosure_self M))
  have hMX_le : TauCeti.additiveClosure (M ⊞ X) ≤ TauCeti.additiveClosure M := by
    rw [← hWadd]; exact TauCeti.additiveClosure_le_iff.mpr hbW
  exact hMX_le X ((TauCeti.additiveClosure (M ⊞ X)).prop_of_retract
    ⟨biprod.inr, biprod.snd, biprod.inr_snd⟩ (TauCeti.additiveClosure_self (M ⊞ X)))

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]

/-- **Ringel maximization for classical tilting modules**: if `T` is classical tilting and
`T ⊞ X` is partial `1`-tilting, then `X ∈ TauCeti.additiveClosure T`. -/
theorem mem_additiveClosure_of_isClassicalTilting_of_isPartialTilting_biprod
    {T X : ModuleCat.{u} Λ} [Module.Finite Λ T] [Module.Finite Λ X]
    (hT : IsClassicalTilting k T) (hTX : IsPartialTilting (T ⊞ X) 1) :
    TauCeti.additiveClosure T X := by
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  have : FiniteDimensional k ↥(T ⊞ X) := Module.Finite.trans Λ ↥(T ⊞ X)
  have hle := indecSummandCount_le_simpleIsoClassCount_of_isPartialTilting (k := k) (T ⊞ X) hTX
  have hcnt := hT.2; dsimp only at hle hcnt; rw [← hcnt] at hle
  exact additiveClosure_of_indecSummandCount_biprod_le hle

/-- **Maximization characterization of classical tilting modules**: a finitely generated partial
`1`-tilting module `T` is classical tilting iff every finitely generated `X` with
`IsPartialTilting (T ⊞ X) 1` belongs to `TauCeti.additiveClosure T`. -/
theorem isClassicalTilting_iff_forall_mem_additiveClosure {T : ModuleCat.{u} Λ}
    [Module.Finite Λ T] (hT : IsPartialTilting T 1) :
    IsClassicalTilting k T ↔ ∀ (X : ModuleCat.{u} Λ) [Module.Finite Λ X],
      IsPartialTilting (T ⊞ X) 1 → TauCeti.additiveClosure T X := by
  refine ⟨fun hTil X _ hTX ↦
      mem_additiveClosure_of_isClassicalTilting_of_isPartialTilting_biprod hTil hTX,
    fun hmax ↦ ?_⟩
  have : FiniteDimensional k T := Module.Finite.trans Λ T
  obtain ⟨E, hEfin, hTE, hCov⟩ := exists_bongartz_completion (k := k) T hT
  have : Module.Finite Λ E := Module.Finite.of_restrictScalars_finite k Λ E
  have hTE_le : TauCeti.additiveClosure (T ⊞ E) ≤ TauCeti.additiveClosure T :=
    TauCeti.additiveClosure_le_iff.mpr
      (TauCeti.additiveClosure_biprod (TauCeti.additiveClosure_self T) (hmax E hTE))
  exact (isClassicalTilting_iff_coresolved T).mpr ⟨hT, hCov.trans (isCoresolvedOneBy_mono hTE_le)⟩

/-- **Adachi–Iyama–Reiten maximization for $\tau$-tilting modules**: if `T` is $\tau$-tilting and
`T ⊞ X` is $\tau$-rigid, then `X ∈ TauCeti.additiveClosure T`. -/
theorem mem_additiveClosure_of_isTauTilting_of_isTauRigid_biprod
    {T X : ModuleCat.{u} Λ} [Module.Finite Λ T] [Module.Finite Λ X]
    (hT : IsTauTilting k T) (hTX : IsTauRigid k (T ⊞ X)) : TauCeti.additiveClosure T X := by
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  have : FiniteDimensional k ↥(T ⊞ X) := Module.Finite.trans Λ ↥(T ⊞ X)
  have hle := indecSummandCount_le_simpleIsoClassCount_of_isTauRigid (k := k) (T ⊞ X) hTX
  have hcnt := hT.2; dsimp only at hle hcnt; rw [← hcnt] at hle
  exact additiveClosure_of_indecSummandCount_biprod_le hle

/-- **Adachi–Iyama–Reiten maximization for support $\tau$-tilting pairs**: if `(T, P)` is a
support $\tau$-tilting pair and `(T ⊞ X, P ⊞ Q)` is a $\tau$-rigid pair, then
`X ∈ TauCeti.additiveClosure T` and `Q ∈ TauCeti.additiveClosure P`. -/
theorem mem_additiveClosure_of_isSupportTauTiltingPair_of_isTauRigidPair_biprod
    {T X P Q : ModuleCat.{u} Λ}
    [Module.Finite Λ T] [Module.Finite Λ X] [Module.Finite Λ P] [Module.Finite Λ Q]
    (hTP : IsSupportTauTiltingPair k T P) (hTXPQ : IsTauRigidPair k (T ⊞ X) (P ⊞ Q)) :
    TauCeti.additiveClosure T X ∧ TauCeti.additiveClosure P Q := by
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  obtain ⟨-, hsum⟩ := (isSupportTauTiltingPair_iff_add_eq T P).mp hTP
  have hle := indecSummandCount_add_le_of_isTauRigidPair hTXPQ; dsimp only at hsum hle
  have hT_le : indecSummandCount T ≤ indecSummandCount (T ⊞ X) :=
    indecSummandCount_le_of_retract ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩
  have hP_le : indecSummandCount P ≤ indecSummandCount (P ⊞ Q) :=
    indecSummandCount_le_of_retract ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩
  exact ⟨additiveClosure_of_indecSummandCount_biprod_le (by omega),
    additiveClosure_of_indecSummandCount_biprod_le (by omega)⟩

/-- Left-component maximization for support $\tau$-tilting pairs (`Q = 0`). -/
theorem mem_additiveClosure_left_of_isSupportTauTiltingPair
    {T X P : ModuleCat.{u} Λ} [Module.Finite Λ T] [Module.Finite Λ X] [Module.Finite Λ P]
    (hTP : IsSupportTauTiltingPair k T P) (hTXP : IsTauRigidPair k (T ⊞ X) P) :
    TauCeti.additiveClosure T X :=
  (mem_additiveClosure_of_isSupportTauTiltingPair_of_isTauRigidPair_biprod hTP
    (isTauRigidPair_of_iso (Iso.refl (T ⊞ X)) (biprodZeroRightIso P) hTXP)).1

/-- Right-component maximization for support $\tau$-tilting pairs (`X = 0`). -/
theorem mem_additiveClosure_right_of_isSupportTauTiltingPair
    {T P Q : ModuleCat.{u} Λ} [Module.Finite Λ T] [Module.Finite Λ P] [Module.Finite Λ Q]
    (hTP : IsSupportTauTiltingPair k T P) (hTPQ : IsTauRigidPair k T (P ⊞ Q)) :
    TauCeti.additiveClosure P Q :=
  (mem_additiveClosure_of_isSupportTauTiltingPair_of_isTauRigidPair_biprod hTP
    (isTauRigidPair_of_iso (biprodZeroRightIso T) (Iso.refl (P ⊞ Q)) hTPQ)).2
end Maximization

/-! ### 6. Regular-Module Identities and Non-Vacuity Witnesses -/

section Witnesses

/-- Over any left Artinian ring `Λ`, the regular module satisfies
`indecSummandCount (ModuleCat.of Λ Λ) = simpleIsoClassCount Λ`. -/
theorem indecSummandCount_self (Λ : Type u) [Ring Λ] [IsArtinianRing Λ] :
    indecSummandCount (ModuleCat.of Λ Λ) = simpleIsoClassCount Λ := by
  classical
  obtain ⟨P, hPind, hPnoniso, hPexh⟩ := exists_exhaustive_indecomp_proj_family Λ
  obtain ⟨U, _, _, hUind, hUnoniso, hUret, hUex, _, _, _⟩ :=
    exists_dedup_indecomposables_card (ModuleCat.of Λ Λ)
  have hle1 : simpleIsoClassCount Λ ≤ indecSummandCount (ModuleCat.of Λ Λ) := by
    choose f hf using fun i ↦ hUex (P i).obj
      (retract_of_indecomposable_mem_additiveClosure
        ((indecomposable_iff_isIndecomposableModule _).mpr (hPind i))
        (finiteProjectiveModules_le_additiveClosure_self (P i).obj (P i).property)).some
      ((indecomposable_iff_isIndecomposableModule _).mpr (hPind i))
    have hfinj : Function.Injective f := fun i₁ i₂ heq ↦ by
      by_contra hne
      exact (hPnoniso hne).false
        (((hf i₁).some ≪≫ eqToIso (congrArg U heq) ≪≫ (hf i₂).some.symm).toLinearEquiv)
    simpa using Fintype.card_le_of_injective f hfinj
  have hle2 : indecSummandCount (ModuleCat.of Λ Λ) ≤ simpleIsoClassCount Λ := by
    have hUfp : ∀ j, (TauCeti.finiteProjectiveModules Λ) (U j) := fun j ↦
      TauCeti.finiteProjectiveModules_iff.mpr
        ⟨moduleFinite_of_retract (hUret j).some, moduleProjective_of_retract (hUret j).some⟩
    choose g hg using fun j ↦ (TauCeti.isExhaustiveIndecomposableProjectiveFamily_iff P).mp hPexh
      ⟨U j, hUfp j⟩ ((indecomposable_iff_isIndecomposableModule _).mp (hUind j))
    have hginj : Function.Injective g := fun j₁ j₂ heq ↦ by
      by_contra hne
      exact hUnoniso hne ⟨isoOfLinearEquiv
        (((hg j₁).some.trans (eqToIso (congrArg (fun k ↦ (P k).obj) heq)).toLinearEquiv).trans
          (hg j₂).some.symm)⟩
    simpa using Fintype.card_le_of_injective g hginj
  exact le_antisymm hle2 hle1

/-- Every field `k` has a single isomorphism class of simple modules (`simpleIsoClassCount = 1`). -/
theorem simpleIsoClassCount_field (k : Type u) [Field k] : simpleIsoClassCount k = 1 := by
  refine simpleIsoClassCount_eq_of_exhaustive (fun _ : Fin 1 ↦ ModuleCat.of k k)
    (fun _ ↦ inferInstance) (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim) fun M hM ↦ ?_
  have : Nontrivial M := IsSimpleModule.nontrivial k M
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  let f : k →ₗ[k] M := LinearMap.toSpanSingleton k M m
  have hinj : Function.Injective f := fun a b hab ↦ by
    have : (a - b) • m = 0 := by simpa [f, sub_smul, sub_eq_zero] using hab
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hm)
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top]
    rcases eq_bot_or_eq_top (LinearMap.range f) with hbot | htop
    · exact (hm (by simpa [f] using LinearMap.congr_fun (LinearMap.range_eq_bot.mp hbot) 1)).elim
    · exact htop
  exact ⟨0, ⟨(LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).symm.toModuleIso⟩⟩

section AlgebraWitnesses
variable (k : Type u) (Λ : Type u) [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]

/-- Over any finite-dimensional `k`-algebra `Λ`, `ModuleCat.of Λ Λ` is classical tilting. -/
theorem isClassicalTilting_self : IsClassicalTilting k (ModuleCat.of Λ Λ) := by
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  have hproj : Projective (ModuleCat.of Λ Λ) :=
    ModuleCat.projective_of_categoryTheory_projective _
  have h0 : IsPartialTilting (ModuleCat.of Λ Λ) 0 :=
    ⟨(projective_iff_hasProjectiveDimensionLE_zero _).mp hproj, IsSelfOrthogonal.of_projective _⟩
  exact ⟨h0.mono (Nat.zero_le 1), indecSummandCount_self Λ⟩

/-- Over any finite-dimensional `k`-algebra `Λ`, `ModuleCat.of Λ Λ` is $\tau$-tilting. -/
theorem isTauTilting_self : IsTauTilting k (ModuleCat.of Λ Λ) :=
  (isClassicalTilting_self k Λ).isTauTilting

/-- Over any finite-dimensional `k`-algebra `Λ`, `(ModuleCat.of Λ Λ, 0)` is support
$\tau$-tilting. -/
theorem isSupportTauTiltingPair_self_zero :
    IsSupportTauTiltingPair k (ModuleCat.of Λ Λ) (0 : ModuleCat.{u} Λ) :=
  (isTauTilting_iff_isSupportTauTiltingPair_zero (ModuleCat.of Λ Λ)).mp (isTauTilting_self k Λ)

/-- Over any finite-dimensional `k`-algebra `Λ`, `(0, ModuleCat.of Λ Λ)` is support
$\tau$-tilting. -/
theorem isSupportTauTiltingPair_zero_self :
    IsSupportTauTiltingPair k (0 : ModuleCat.{u} Λ) (ModuleCat.of Λ Λ) := by
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  have : FiniteDimensional k ↥(0 : ModuleCat.{u} Λ) :=
    Module.Finite.trans Λ ↥(0 : ModuleCat.{u} Λ)
  rw [isSupportTauTiltingPair_iff_add_eq]; dsimp only
  refine ⟨(isTauRigidPair_iff_of_projective _ _).mpr
    ⟨isTauRigid_of_projective (k := k) (0 : ModuleCat.{u} Λ),
     ⟨fun f g ↦ (isZero_zero _).eq_of_tgt f g⟩⟩, ?_⟩
  rw [indecSummandCount_zero (0 : ModuleCat.{u} Λ) (isZero_zero _), zero_add,
    indecSummandCount_self Λ]
end AlgebraWitnesses

private lemma isBasicModule_field_self (k : Type u) [Field k] :
    IsBasicModule (ModuleCat.of k k) := by
  refine isBasicModule_of_indecomposable ((indecomposable_iff_isIndecomposableModule _).mpr ?_)
  rw [isIndecomposableModule_iff_nontrivial_and_forall_isCompl]
  refine ⟨inferInstance, fun P Q hPQ ↦ ?_⟩
  rcases eq_bot_or_eq_top P with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (eq_bot_iff.mpr (by simpa using hPQ.disjoint.le_bot))

/-- Positive witness: `(ModuleCat.of ℚ ℚ, 0)` is a basic support $\tau$-tilting pair over `ℚ`. -/
theorem isBasicSupportTauTiltingPair_rat_self_zero :
    IsBasicSupportTauTiltingPair ℚ (ModuleCat.of ℚ ℚ) (0 : ModuleCat.{0} ℚ) :=
  ⟨isSupportTauTiltingPair_self_zero ℚ ℚ, isBasicModule_field_self ℚ,
    isBasicModule_zero _ (isZero_zero _)⟩

/-- Positive witness: `(0, ModuleCat.of ℚ ℚ)` is a basic support $\tau$-tilting pair over `ℚ`. -/
theorem isBasicSupportTauTiltingPair_rat_zero_self :
    IsBasicSupportTauTiltingPair ℚ (0 : ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ) :=
  ⟨isSupportTauTiltingPair_zero_self ℚ ℚ, isBasicModule_zero _ (isZero_zero _),
    isBasicModule_field_self ℚ⟩

/-- `(0, 0)` is a $\tau$-rigid pair over `ℚ`. -/
theorem isTauRigidPair_rat_zero_zero :
    IsTauRigidPair ℚ (0 : ModuleCat.{0} ℚ) (0 : ModuleCat.{0} ℚ) :=
  have : FiniteDimensional ℚ ↥(0 : ModuleCat.{0} ℚ) :=
    Module.Finite.trans ℚ ↥(0 : ModuleCat.{0} ℚ)
  (isTauRigidPair_iff_of_projective _ _).mpr
    ⟨isTauRigid_of_projective (k := ℚ) (0 : ModuleCat.{0} ℚ),
     ⟨fun f g ↦ (isZero_zero _).eq_of_tgt f g⟩⟩

/-- Negative witness: `(0, 0)` is not a support $\tau$-tilting pair over `ℚ`. -/
theorem not_isSupportTauTiltingPair_rat_zero_zero :
    ¬ IsSupportTauTiltingPair ℚ (0 : ModuleCat.{0} ℚ) (0 : ModuleCat.{0} ℚ) := by
  rw [isSupportTauTiltingPair_iff_add_eq]; dsimp only
  rintro ⟨-, hcnt⟩
  rw [indecSummandCount_zero _ (isZero_zero _), simpleIsoClassCount_field ℚ] at hcnt
  omega
end Witnesses
end ModuleCat
