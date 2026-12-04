module

public import PaperLib.CategoryTheory.ModularTensorExtension.EnvelopeRibbon
public import PaperLib.CategoryTheory.ModularTensorExtension.ModularCategory
public import TauCeti.CategoryTheory.Monoidal.Braided.Ribbon

/-!
# Balanced and Ribbon Structures and Monoidal Functor Lifts on `Mat_`

Building on the `R`-linear monoidal, braided, pivotal, and spherical matrix-envelope instances in
`PaperLib.CategoryTheory.ModularTensorExtension.EnvelopeRibbon`, this module provides:

1. Entrywise trace and Hopf-link evaluation on embedded singletons (`Mat_.trace_embedding_map_apply`
   and `Mat_.hopfLink_embedding_apply`).
2. Diagonal balanced twist and ribbon instances on `Mat_ C` (`Mat_.instBalancedCategory` and
   `Mat_.instRibbonCategory`).
3. Strong monoidal (`Mat_.liftMonoidal`) and braided (`Mat_.liftBraided`) lifts of additive
   functors along `Mat_.lift : (C ⥤ E) → (Mat_ C ⥤ E)`.

## Main declarations

* `CategoryTheory.Mat_.braiding_hom_apply_swap`: swap-diagonal entry of `(β_ M N).hom`.
* `CategoryTheory.Mat_.trace_embedding_map_apply`, `CategoryTheory.Mat_.hopfLink_embedding_apply`:
  singleton trace and Hopf-link preservation under `Mat_.embedding`.
* `CategoryTheory.Mat_.matTwistApp`, `CategoryTheory.Mat_.instBalancedCategory`,
  `CategoryTheory.Mat_.instRibbonCategory`: diagonal balanced twist and ribbon structure on
  `Mat_ C`.
* `CategoryTheory.Mat_.liftCoreMonoidal`, `CategoryTheory.Mat_.liftMonoidal`,
  `CategoryTheory.Mat_.liftBraided`: strong monoidal and braided lifts of additive functors along
  `Mat_.lift`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.BraidedCategory CategoryTheory.ExactPairing

namespace CategoryTheory.Mat_

universe v₁ v₃ u₁ u₃

section BraidingAndSingletonHopfLink

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [MonoidalCategory C]
variable [MonoidalPreadditive C] [BraidedCategory C]

private lemma matBraiding_hom_apply_ne (M N : Mat_ C) {p : M.ι × N.ι} {q : N.ι × M.ι}
    (h : p.swap ≠ q) : (β_ M N).hom p q = 0 := by
  have he := isoOfEquiv_hom_apply (M := M ⊗ N) (N := N ⊗ M) (Equiv.prodComm M.ι N.ι)
    (fun r ↦ β_ (M.X r.1) (N.X r.2)) p q
  rw [show (β_ M N).hom p q = _ from he]
  simp [h]

/-- Swap-diagonal entry `(p, (p.2, p.1))` of the monomial braiding `(β_ M N).hom` on `Mat_ C`. -/
@[simp]
theorem braiding_hom_apply_swap (M N : Mat_ C) (p : M.ι × N.ι) :
    (β_ M N).hom p (p.2, p.1) = (β_ (M.X p.1) (N.X p.2)).hom :=
  isoOfEquiv_hom_apply_self (M := M ⊗ N) (N := N ⊗ M) (Equiv.prodComm M.ι N.ι) _ p

end BraidingAndSingletonHopfLink

section SingletonTraceAndHopfLink

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [MonoidalCategory C]
variable [MonoidalPreadditive C] [RigidCategory C]

/-- The trace of an embedded endomorphism `(embedding C).map f` in `Mat_ C` has entry `trace f`. -/
@[simp]
theorem trace_embedding_map_apply [TauCeti.PivotalCategory C] [TauCeti.SphericalCategory C]
    {X : C} (f : X ⟶ X) (u v : (𝟙_ (Mat_ C)).ι) :
    TauCeti.trace ((embedding C).map f) u v = TauCeti.trace f := by
  rw [TauCeti.trace_eq_leftTrace, leftTrace_apply, Fintype.sum_unique]
  exact (TauCeti.trace_eq_leftTrace f).symm

/-- The Hopf link of two embedded objects `(embedding C).obj X` and `(embedding C).obj Y` in
`Mat_ C` has entry `hopfLink X Y`. -/
@[simp]
theorem hopfLink_embedding_apply [BraidedCategory C] [TauCeti.PivotalCategory C]
    [TauCeti.SphericalCategory C] (X Y : C) (u v : (𝟙_ (Mat_ C)).ι) :
    hopfLink ((embedding C).obj X) ((embedding C).obj Y) u v = hopfLink X Y := by
  rw [hopfLink_def, hopfLink_def, TauCeti.trace_eq_leftTrace, leftTrace_apply,
    TauCeti.trace_eq_leftTrace]
  change ∑ p : ((embedding C).obj X).ι × ((embedding C).obj Y).ι,
      TauCeti.leftTrace
        (((β_ ((embedding C).obj X) ((embedding C).obj Y)).hom ≫
          (β_ ((embedding C).obj Y) ((embedding C).obj X)).hom) p p) = _
  rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique]
  rw [braiding_hom_comp_apply, braiding_hom_apply_swap]
  rfl

end SingletonTraceAndHopfLink

section BalancedRibbonMat

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [MonoidalCategory C]
variable [BraidedCategory C]

/-- Diagonal twist isomorphism on `Mat_ C`: `i ↦ twist.app (M.X i)`. -/
def matTwistApp [TauCeti.BalancedCategory C] (M : Mat_ C) : M ≅ M :=
  isoOfEquiv (M := M) (N := M) (Equiv.refl M.ι) fun i ↦ TauCeti.BalancedCategory.twist.app (M.X i)

private lemma matTwistApp_hom_apply_self [TauCeti.BalancedCategory C] (M : Mat_ C) (i : M.ι) :
    (matTwistApp M).hom i i = TauCeti.BalancedCategory.twist.hom.app (M.X i) :=
  isoOfEquiv_hom_apply_self (M := M) (N := M) (Equiv.refl M.ι)
    (fun a ↦ (TauCeti.BalancedCategory.twist.app (M.X a) : M.X a ≅ M.X a)) i

private lemma matTwistApp_hom_apply_ne [TauCeti.BalancedCategory C] (M : Mat_ C)
    {i j : M.ι} (h : i ≠ j) : (matTwistApp M).hom i j = 0 := by
  have he := isoOfEquiv_hom_apply (M := M) (N := M) (Equiv.refl M.ι)
    (fun a ↦ (TauCeti.BalancedCategory.twist.app (M.X a) : M.X a ≅ M.X a)) i j
  rw [show (matTwistApp M).hom i j = _ from he]
  simp [h]

private lemma matTwistApp_hom_comp_apply [TauCeti.BalancedCategory C] (M : Mat_ C)
    {Q : Mat_ C} (g : M ⟶ Q) (i : M.ι) (k : Q.ι) :
    ((matTwistApp M).hom ≫ g) i k = TauCeti.BalancedCategory.twist.hom.app (M.X i) ≫ g i k :=
  isoOfEquiv_hom_comp_apply (M := M) (N := M) _ _ g i k

variable [MonoidalPreadditive C]

/-- The matrix envelope `Mat_ C` of a balanced preadditive monoidal category is balanced. -/
instance instBalancedCategory [TauCeti.BalancedCategory C] :
    TauCeti.BalancedCategory (Mat_ C) where
  twist := NatIso.ofComponents matTwistApp fun {M N} f ↦ by
    change f ≫ (matTwistApp N).hom = (matTwistApp M).hom ≫ f
    ext i j
    rw [matTwistApp_hom_comp_apply, comp_apply, Finset.sum_eq_single j]
    · rw [matTwistApp_hom_apply_self]
      exact TauCeti.BalancedCategory.twist.hom.naturality (f i j)
    · intro k _ hk; simp [matTwistApp_hom_apply_ne _ hk]
    · simp
  twist_tensor M N := by
    ext ⟨i, j⟩ ⟨k, l⟩
    change (matTwistApp (M ⊗ N)).hom (i, j) (k, l) =
      (((matTwistApp M).hom ⊗ₘ (matTwistApp N).hom) ≫ (β_ M N).hom ≫ (β_ N M).hom) (i, j) (k, l)
    rw [comp_apply]
    simp only [tensorObj_ι, tensorObj_X, tensorHom_apply, braiding_hom_comp_apply]
    by_cases h : (i, j) = (k, l)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single (i, j)]
      · rw [matTwistApp_hom_apply_self, matTwistApp_hom_apply_self, matTwistApp_hom_apply_self,
          braiding_hom_apply_swap]
        exact TauCeti.BalancedCategory.twist_tensor (M.X i) (N.X j)
      · rintro ⟨a, b⟩ _ hab
        have hne : i ≠ a ∨ j ≠ b := by
          by_contra hc; push Not at hc; exact hab (Prod.ext hc.1.symm hc.2.symm)
        rcases hne with hi | hj
        · rw [matTwistApp_hom_apply_ne M hi, MonoidalPreadditive.zero_tensor, zero_comp]
        · rw [matTwistApp_hom_apply_ne N hj, MonoidalPreadditive.tensor_zero, zero_comp]
      · simp
    · rw [Finset.sum_eq_zero]
      · exact matTwistApp_hom_apply_ne (M ⊗ N) h
      · rintro ⟨a, b⟩ _
        by_cases hab : (i, j) = (a, b)
        · rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
          change _ ≫ (β_ (M.X i) (N.X j)).hom ≫ (β_ N M).hom (j, i) (k, l) = 0
          rw [matBraiding_hom_apply_ne N M (p := (j, i)) (q := (k, l)) h, comp_zero, comp_zero]
        · have hne : i ≠ a ∨ j ≠ b := by
            by_contra hc; push Not at hc; exact hab (Prod.ext hc.1 hc.2)
          rcases hne with hi | hj
          · rw [matTwistApp_hom_apply_ne M hi, MonoidalPreadditive.zero_tensor, zero_comp]
          · rw [matTwistApp_hom_apply_ne N hj, MonoidalPreadditive.tensor_zero, zero_comp]

/-- The matrix envelope `Mat_ C` of a ribbon preadditive monoidal category is ribbon. -/
instance instRibbonCategory [RigidCategory C] [TauCeti.BalancedCategory C]
    [TauCeti.RibbonCategory C] : TauCeti.RibbonCategory (Mat_ C) where
  twist_rightDual M := by
    change (matTwistApp Mᘁ).hom = ((matTwistApp M).hom)ᘁ
    ext i j
    rw [rightAdjointMate_apply]
    by_cases h : i = j
    · subst h
      rw [matTwistApp_hom_apply_self, matTwistApp_hom_apply_self]
      exact TauCeti.RibbonCategory.twist_rightDual (M.X i)
    · rw [matTwistApp_hom_apply_ne Mᘁ h, matTwistApp_hom_apply_ne M (Ne.symm h)]
      exact (ExactPairing.rightHom_ext (X := M.X j) (Y := (M.X j)ᘁ) (by
        rw [CategoryTheory.rightAdjointMate_comp_evaluation]; simp)).symm

end BalancedRibbonMat

section LiftMonoidal

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]
variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [HasFiniteBiproducts E]
  [MonoidalCategory E] [MonoidalPreadditive E]

private lemma biproduct_tensor_hom_ext {ι κ : Type} [Finite ι] [Finite κ]
    {f : ι → E} {g : κ → E} {Z : E} {u v : (⨁ f) ⊗ (⨁ g) ⟶ Z}
    (h : ∀ i j, (biproduct.ι f i ⊗ₘ biproduct.ι g j) ≫ u =
      (biproduct.ι f i ⊗ₘ biproduct.ι g j) ≫ v) : u = v := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  have htot : 𝟙 ((⨁ f) ⊗ (⨁ g)) =
      ∑ p : ι × κ, (biproduct.π f p.1 ⊗ₘ biproduct.π g p.2) ≫
        (biproduct.ι f p.1 ⊗ₘ biproduct.ι g p.2) := by
    rw [Fintype.sum_prod_type]
    have hsum1 : ∑ i : ι, (∑ j : κ, (biproduct.π f i ⊗ₘ biproduct.π g j) ≫
        (biproduct.ι f i ⊗ₘ biproduct.ι g j)) =
        ∑ i : ι, (biproduct.π f i ≫ biproduct.ι f i) ⊗ₘ 𝟙 (⨁ g) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [tensorHom_comp_tensorHom, ← tensor_sum, biproduct.total]
    rw [hsum1, ← sum_tensor, biproduct.total, id_tensorHom_id]
  calc u = (∑ p : ι × κ, (biproduct.π f p.1 ⊗ₘ biproduct.π g p.2) ≫
        (biproduct.ι f p.1 ⊗ₘ biproduct.ι g p.2)) ≫ u := by
        rw [← htot, Category.id_comp]
    _ = ∑ p : ι × κ, (biproduct.π f p.1 ⊗ₘ biproduct.π g p.2) ≫
        ((biproduct.ι f p.1 ⊗ₘ biproduct.ι g p.2) ≫ u) := by
        simp only [Preadditive.sum_comp, Category.assoc]
    _ = ∑ p : ι × κ, (biproduct.π f p.1 ⊗ₘ biproduct.π g p.2) ≫
        ((biproduct.ι f p.1 ⊗ₘ biproduct.ι g p.2) ≫ v) := by
        refine Finset.sum_congr rfl fun p _ ↦ congrArg _ (h p.1 p.2)
    _ = (∑ p : ι × κ, (biproduct.π f p.1 ⊗ₘ biproduct.π g p.2) ≫
        (biproduct.ι f p.1 ⊗ₘ biproduct.ι g p.2)) ≫ v := by
        simp only [Preadditive.sum_comp, Category.assoc]
    _ = v := by rw [← htot, Category.id_comp]

private lemma biproduct_tensor_hom_ext_triple {ι κ τ : Type} [Finite ι] [Finite κ] [Finite τ]
    {f : ι → E} {g : κ → E} {h : τ → E} {Z : E} {u v : ((⨁ f) ⊗ (⨁ g)) ⊗ (⨁ h) ⟶ Z}
    (hyp : ∀ i j k, ((biproduct.ι f i ⊗ₘ biproduct.ι g j) ⊗ₘ biproduct.ι h k) ≫ u =
      ((biproduct.ι f i ⊗ₘ biproduct.ι g j) ⊗ₘ biproduct.ι h k) ≫ v) : u = v := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  let _ := Fintype.ofFinite τ
  have htot : 𝟙 (((⨁ f) ⊗ (⨁ g)) ⊗ (⨁ h)) =
      ∑ i : ι, ∑ j : κ, ∑ k : τ, ((biproduct.π f i ⊗ₘ biproduct.π g j) ⊗ₘ biproduct.π h k) ≫
        ((biproduct.ι f i ⊗ₘ biproduct.ι g j) ⊗ₘ biproduct.ι h k) := by
    have hs1 : ∀ i j, ∑ k : τ, ((biproduct.π f i ⊗ₘ biproduct.π g j) ⊗ₘ biproduct.π h k) ≫
        ((biproduct.ι f i ⊗ₘ biproduct.ι g j) ⊗ₘ biproduct.ι h k) =
        ((biproduct.π f i ≫ biproduct.ι f i) ⊗ₘ (biproduct.π g j ≫ biproduct.ι g j)) ⊗ₘ
          𝟙 (⨁ h) := fun i j ↦ by
      simp_rw [tensorHom_comp_tensorHom, ← tensor_sum, biproduct.total]
    simp_rw [hs1, ← sum_tensor, ← tensor_sum, biproduct.total, ← sum_tensor,
      biproduct.total, id_tensorHom_id]
  calc u = (∑ i : ι, ∑ j : κ, ∑ k : τ, ((biproduct.π f i ⊗ₘ biproduct.π g j) ⊗ₘ
        biproduct.π h k) ≫ ((biproduct.ι f i ⊗ₘ biproduct.ι g j) ⊗ₘ biproduct.ι h k)) ≫ u := by
        rw [← htot, Category.id_comp]
    _ = ∑ i : ι, ∑ j : κ, ∑ k : τ, ((biproduct.π f i ⊗ₘ biproduct.π g j) ⊗ₘ biproduct.π h k) ≫
        (((biproduct.ι f i ⊗ₘ biproduct.ι g j) ⊗ₘ biproduct.ι h k) ≫ u) := by
        simp only [Preadditive.sum_comp, Category.assoc]
    _ = ∑ i : ι, ∑ j : κ, ∑ k : τ, ((biproduct.π f i ⊗ₘ biproduct.π g j) ⊗ₘ biproduct.π h k) ≫
        (((biproduct.ι f i ⊗ₘ biproduct.ι g j) ⊗ₘ biproduct.ι h k) ≫ v) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ congrArg _ (hyp i j k)
    _ = (∑ i : ι, ∑ j : κ, ∑ k : τ, ((biproduct.π f i ⊗ₘ biproduct.π g j) ⊗ₘ
          biproduct.π h k) ≫ ((biproduct.ι f i ⊗ₘ biproduct.ι g j) ⊗ₘ biproduct.ι h k)) ≫ v := by
        simp only [Preadditive.sum_comp, Category.assoc]
    _ = v := by rw [← htot, Category.id_comp]

omit [Preadditive C] [MonoidalPreadditive C] in
private lemma lift_tensor_ι_desc {M N : Mat_ C} (F : C ⥤ E)
    {Z : E} (g : ∀ p : M.ι × N.ι, F.obj (M.X p.1 ⊗ N.X p.2) ⟶ Z)
    (hμ : ∀ p : M.ι × N.ι, F.obj (M.X p.1) ⊗ F.obj (N.X p.2) ⟶ F.obj (M.X p.1 ⊗ N.X p.2))
    (i : M.ι) (j : N.ι) :
    (biproduct.ι (fun a ↦ F.obj (M.X a)) i ⊗ₘ biproduct.ι (fun b ↦ F.obj (N.X b)) j) ≫
      (biproduct.lift fun p : M.ι × N.ι ↦
        (biproduct.π (fun a ↦ F.obj (M.X a)) p.1 ⊗ₘ biproduct.π (fun b ↦ F.obj (N.X b)) p.2) ≫
          hμ p) ≫
      biproduct.desc g = hμ (i, j) ≫ g (i, j) := by
  rw [biproduct.lift_desc, Preadditive.comp_sum, Finset.sum_eq_single (i, j)]
  · rw [← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom, biproduct.ι_π_self,
      biproduct.ι_π_self, id_tensorHom_id, Category.id_comp]
  · rintro ⟨a, b⟩ _ hab
    have hne : i ≠ a ∨ j ≠ b := by
      by_contra hc; push Not at hc; exact hab (Prod.ext hc.1.symm hc.2.symm)
    rw [← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom]
    rcases hne with hi | hj
    · rw [biproduct.ι_π_ne _ hi, MonoidalPreadditive.zero_tensor, zero_comp, zero_comp]
    · rw [biproduct.ι_π_ne _ hj, MonoidalPreadditive.tensor_zero, zero_comp, zero_comp]
  · simp

/-- Strong monoidal structure data on `Mat_.lift F : Mat_ C ⥤ E` for a strong monoidal additive
functor `F : C ⥤ E` into a preadditive monoidal category `E` with finite biproducts. -/
def liftCoreMonoidal (F : C ⥤ E) [F.Additive] [F.Monoidal] : (lift F).CoreMonoidal where
  εIso := Functor.Monoidal.εIso F ≪≫ (biproductUniqueIso fun _ : PUnit ↦ F.obj (𝟙_ C)).symm
  μIso M N :=
    { hom := biproduct.lift fun p : M.ι × N.ι ↦
        (biproduct.π (fun a ↦ F.obj (M.X a)) p.1 ⊗ₘ biproduct.π (fun b ↦ F.obj (N.X b)) p.2) ≫
          Functor.LaxMonoidal.μ F (M.X p.1) (N.X p.2)
      inv := biproduct.desc fun p : M.ι × N.ι ↦
        Functor.OplaxMonoidal.δ F (M.X p.1) (N.X p.2) ≫
          (biproduct.ι (fun a ↦ F.obj (M.X a)) p.1 ⊗ₘ biproduct.ι (fun b ↦ F.obj (N.X b)) p.2)
      hom_inv_id := by
        change (biproduct.lift fun p : M.ι × N.ι ↦
            (biproduct.π (fun a ↦ F.obj (M.X a)) p.1 ⊗ₘ biproduct.π (fun b ↦ F.obj (N.X b)) p.2) ≫
              Functor.LaxMonoidal.μ F (M.X p.1) (N.X p.2)) ≫
          biproduct.desc (fun p : M.ι × N.ι ↦
            Functor.OplaxMonoidal.δ F (M.X p.1) (N.X p.2) ≫
              (biproduct.ι (fun a ↦ F.obj (M.X a)) p.1 ⊗ₘ
                biproduct.ι (fun b ↦ F.obj (N.X b)) p.2)) =
          𝟙 ((⨁ fun a ↦ F.obj (M.X a)) ⊗ (⨁ fun b ↦ F.obj (N.X b)))
        refine biproduct_tensor_hom_ext fun i j ↦ ?_
        rw [Category.comp_id, ← Category.assoc, Category.assoc (biproduct.ι _ i ⊗ₘ _)]
        have hL := lift_tensor_ι_desc (M := M) (N := N) F
          (fun p ↦ Functor.OplaxMonoidal.δ F (M.X p.1) (N.X p.2) ≫
            (biproduct.ι (fun a ↦ F.obj (M.X a)) p.1 ⊗ₘ
              biproduct.ι (fun b ↦ F.obj (N.X b)) p.2))
          (fun p ↦ Functor.LaxMonoidal.μ F (M.X p.1) (N.X p.2)) i j
        rw [hL, Functor.Monoidal.μ_δ_assoc]
      inv_hom_id := by
        change biproduct.desc (fun p : M.ι × N.ι ↦
            Functor.OplaxMonoidal.δ F (M.X p.1) (N.X p.2) ≫
              (biproduct.ι (fun a ↦ F.obj (M.X a)) p.1 ⊗ₘ
                biproduct.ι (fun b ↦ F.obj (N.X b)) p.2)) ≫
          (biproduct.lift fun p : M.ι × N.ι ↦
            (biproduct.π (fun a ↦ F.obj (M.X a)) p.1 ⊗ₘ biproduct.π (fun b ↦ F.obj (N.X b)) p.2) ≫
              Functor.LaxMonoidal.μ F (M.X p.1) (N.X p.2)) =
          𝟙 (⨁ fun p : M.ι × N.ι ↦ F.obj (M.X p.1 ⊗ N.X p.2))
        ext ⟨i, j⟩ ⟨k, l⟩
        simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π,
          tensorHom_comp_tensorHom_assoc, Category.id_comp]
        by_cases hik : i = k
        · by_cases hjl : j = l
          · subst hik hjl
            simp [Functor.Monoidal.δ_μ]
          · have hne : (i, j) ≠ (k, l) := fun h ↦ hjl (Prod.mk.inj h).2
            rw [biproduct.ι_π_ne _ (Ne.symm hjl), MonoidalPreadditive.tensor_zero, zero_comp,
              comp_zero, biproduct.ι_π_ne _ hne.symm]
        · have hne : (i, j) ≠ (k, l) := fun h ↦ hik (Prod.mk.inj h).1
          rw [biproduct.ι_π_ne _ (Ne.symm hik), MonoidalPreadditive.zero_tensor, zero_comp,
            comp_zero, biproduct.ι_π_ne _ hne.symm] }
  μIso_hom_natural_left {M₁ M₂} f N := by
    change (biproduct.matrix (fun a b ↦ F.map (f a b)) ▷ (⨁ fun b ↦ F.obj (N.X b))) ≫
        (biproduct.lift fun p : M₂.ι × N.ι ↦
          (biproduct.π (fun a ↦ F.obj (M₂.X a)) p.1 ⊗ₘ
            biproduct.π (fun b ↦ F.obj (N.X b)) p.2) ≫
            Functor.LaxMonoidal.μ F (M₂.X p.1) (N.X p.2)) =
      (biproduct.lift fun p : M₁.ι × N.ι ↦
          (biproduct.π (fun a ↦ F.obj (M₁.X a)) p.1 ⊗ₘ
            biproduct.π (fun b ↦ F.obj (N.X b)) p.2) ≫
            Functor.LaxMonoidal.μ F (M₁.X p.1) (N.X p.2)) ≫
        biproduct.matrix (fun p q ↦ F.map ((f ▷ N) p q))
    refine biproduct_tensor_hom_ext fun i j ↦ ?_
    apply biproduct.hom_ext
    rintro ⟨k, l⟩
    rw [Category.assoc, Category.assoc, Category.assoc, biproduct.lift_π]
    have hL : (biproduct.ι (fun a ↦ F.obj (M₁.X a)) i ⊗ₘ biproduct.ι (fun b ↦ F.obj (N.X b)) j) ≫
        ((biproduct.matrix fun a b ↦ F.map (f a b)) ▷ (⨁ fun b ↦ F.obj (N.X b))) ≫
        ((biproduct.π (fun a ↦ F.obj (M₂.X a)) k ⊗ₘ biproduct.π (fun b ↦ F.obj (N.X b)) l) ≫
          Functor.LaxMonoidal.μ F (M₂.X k) (N.X l)) =
        (F.map (f i k) ⊗ₘ (biproduct.ι (fun b ↦ F.obj (N.X b)) j ≫
          biproduct.π (fun b ↦ F.obj (N.X b)) l)) ≫ Functor.LaxMonoidal.μ F (M₂.X k) (N.X l) := by
      rw [← tensorHom_id, ← Category.assoc, tensorHom_comp_tensorHom,
        ← Category.assoc _ (biproduct.π _ _ ⊗ₘ _) _, tensorHom_comp_tensorHom,
        Category.comp_id, biproduct.ι_matrix, biproduct.lift_π]
    have hR : (biproduct.ι (fun a ↦ F.obj (M₁.X a)) i ⊗ₘ biproduct.ι (fun b ↦ F.obj (N.X b)) j) ≫
        (biproduct.lift fun p : M₁.ι × N.ι ↦
          (biproduct.π (fun a ↦ F.obj (M₁.X a)) p.1 ⊗ₘ
            biproduct.π (fun b ↦ F.obj (N.X b)) p.2) ≫
            Functor.LaxMonoidal.μ F (M₁.X p.1) (N.X p.2)) ≫
        (biproduct.matrix fun p q ↦ F.map ((f ▷ N) p q)) ≫
        biproduct.π (fun p : M₂.ι × N.ι ↦ F.obj (M₂.X p.1 ⊗ N.X p.2)) (k, l) =
        Functor.LaxMonoidal.μ F (M₁.X i) (N.X j) ≫ F.map ((f ▷ N) (i, j) (k, l)) := by
      have hm : (biproduct.matrix fun p q ↦ F.map ((f ▷ N) p q)) ≫
          biproduct.π (fun p : M₂.ι × N.ι ↦ F.obj (M₂.X p.1 ⊗ N.X p.2)) (k, l) =
          biproduct.desc (fun p : M₁.ι × N.ι ↦ F.map ((f ▷ N) p (k, l))) :=
        biproduct.matrix_π _ (k, l)
      exact (congrArg ((biproduct.ι _ i ⊗ₘ biproduct.ι _ j) ≫ biproduct.lift _ ≫ ·) hm).trans
        (lift_tensor_ι_desc (M := M₁) (N := N) F (fun p ↦ F.map ((f ▷ N) p (k, l)))
          (fun p ↦ Functor.LaxMonoidal.μ F (M₁.X p.1) (N.X p.2)) i j)
    simp only [Category.assoc] at hL hR ⊢
    rw [hL, hR]
    simp only [whiskerRight_apply]
    by_cases hjl : j = l
    · subst hjl
      simp only [id_apply_self, biproduct.ι_π_self, tensorHom_id,
        ← Functor.LaxMonoidal.μ_natural_left]
    · simp only [id_apply_of_ne _ _ _ hjl, biproduct.ι_π_ne _ hjl,
        MonoidalPreadditive.tensor_zero, zero_comp, Functor.map_zero, comp_zero]
  μIso_hom_natural_right {N₁ N₂} M f := by
    change ((⨁ fun a ↦ F.obj (M.X a)) ◁ biproduct.matrix (fun a b ↦ F.map (f a b))) ≫
        (biproduct.lift fun p : M.ι × N₂.ι ↦
          (biproduct.π (fun a ↦ F.obj (M.X a)) p.1 ⊗ₘ
            biproduct.π (fun b ↦ F.obj (N₂.X b)) p.2) ≫
            Functor.LaxMonoidal.μ F (M.X p.1) (N₂.X p.2)) =
      (biproduct.lift fun p : M.ι × N₁.ι ↦
          (biproduct.π (fun a ↦ F.obj (M.X a)) p.1 ⊗ₘ
            biproduct.π (fun b ↦ F.obj (N₁.X b)) p.2) ≫
            Functor.LaxMonoidal.μ F (M.X p.1) (N₁.X p.2)) ≫
        biproduct.matrix (fun p q ↦ F.map ((M ◁ f) p q))
    refine biproduct_tensor_hom_ext fun i j ↦ ?_
    apply biproduct.hom_ext
    rintro ⟨k, l⟩
    rw [Category.assoc, Category.assoc, Category.assoc, biproduct.lift_π]
    have hL : (biproduct.ι (fun a ↦ F.obj (M.X a)) i ⊗ₘ biproduct.ι (fun b ↦ F.obj (N₁.X b)) j) ≫
        ((⨁ fun a ↦ F.obj (M.X a)) ◁ biproduct.matrix fun a b ↦ F.map (f a b)) ≫
        ((biproduct.π (fun a ↦ F.obj (M.X a)) k ⊗ₘ biproduct.π (fun b ↦ F.obj (N₂.X b)) l) ≫
          Functor.LaxMonoidal.μ F (M.X k) (N₂.X l)) =
        ((biproduct.ι (fun a ↦ F.obj (M.X a)) i ≫ biproduct.π (fun a ↦ F.obj (M.X a)) k) ⊗ₘ
          F.map (f j l)) ≫ Functor.LaxMonoidal.μ F (M.X k) (N₂.X l) := by
      rw [← id_tensorHom, ← Category.assoc, tensorHom_comp_tensorHom,
        ← Category.assoc _ (biproduct.π _ _ ⊗ₘ _) _, tensorHom_comp_tensorHom,
        Category.comp_id, biproduct.ι_matrix, biproduct.lift_π]
    have hR : (biproduct.ι (fun a ↦ F.obj (M.X a)) i ⊗ₘ biproduct.ι (fun b ↦ F.obj (N₁.X b)) j) ≫
        (biproduct.lift fun p : M.ι × N₁.ι ↦
          (biproduct.π (fun a ↦ F.obj (M.X a)) p.1 ⊗ₘ
            biproduct.π (fun b ↦ F.obj (N₁.X b)) p.2) ≫
            Functor.LaxMonoidal.μ F (M.X p.1) (N₁.X p.2)) ≫
        (biproduct.matrix fun p q ↦ F.map ((M ◁ f) p q)) ≫
        biproduct.π (fun p : M.ι × N₂.ι ↦ F.obj (M.X p.1 ⊗ N₂.X p.2)) (k, l) =
        Functor.LaxMonoidal.μ F (M.X i) (N₁.X j) ≫ F.map ((M ◁ f) (i, j) (k, l)) := by
      have hm : (biproduct.matrix fun p q ↦ F.map ((M ◁ f) p q)) ≫
          biproduct.π (fun p : M.ι × N₂.ι ↦ F.obj (M.X p.1 ⊗ N₂.X p.2)) (k, l) =
          biproduct.desc (fun p : M.ι × N₁.ι ↦ F.map ((M ◁ f) p (k, l))) :=
        biproduct.matrix_π _ (k, l)
      exact (congrArg ((biproduct.ι _ i ⊗ₘ biproduct.ι _ j) ≫ biproduct.lift _ ≫ ·) hm).trans
        (lift_tensor_ι_desc (M := M) (N := N₁) F (fun p ↦ F.map ((M ◁ f) p (k, l)))
          (fun p ↦ Functor.LaxMonoidal.μ F (M.X p.1) (N₁.X p.2)) i j)
    simp only [Category.assoc] at hL hR ⊢
    rw [hL, hR]
    simp only [whiskerLeft_apply]
    by_cases hik : i = k
    · subst hik
      simp only [id_apply_self, biproduct.ι_π_self, id_tensorHom,
        ← Functor.LaxMonoidal.μ_natural_right]
    · simp only [id_apply_of_ne _ _ _ hik, biproduct.ι_π_ne _ hik,
        MonoidalPreadditive.zero_tensor, zero_comp, Functor.map_zero, comp_zero]
  associativity M N P := by
    classical
    change ((biproduct.lift fun p : M.ι × N.ι ↦
            (biproduct.π (fun a ↦ F.obj (M.X a)) p.1 ⊗ₘ
              biproduct.π (fun b ↦ F.obj (N.X b)) p.2) ≫
              Functor.LaxMonoidal.μ F (M.X p.1) (N.X p.2)) ▷
          (⨁ fun c ↦ F.obj (P.X c))) ≫
        (biproduct.lift fun r : (M.ι × N.ι) × P.ι ↦
          (biproduct.π (fun p : M.ι × N.ι ↦ F.obj (M.X p.1 ⊗ N.X p.2)) r.1 ⊗ₘ
            biproduct.π (fun c ↦ F.obj (P.X c)) r.2) ≫
            Functor.LaxMonoidal.μ F (M.X r.1.1 ⊗ N.X r.1.2) (P.X r.2)) ≫
        biproduct.matrix (fun r s ↦ F.map ((α_ M N P).hom r s)) =
      (α_ (⨁ fun a ↦ F.obj (M.X a)) (⨁ fun b ↦ F.obj (N.X b))
          (⨁ fun c ↦ F.obj (P.X c))).hom ≫
        ((⨁ fun a ↦ F.obj (M.X a)) ◁
          biproduct.lift fun q : N.ι × P.ι ↦
            (biproduct.π (fun b ↦ F.obj (N.X b)) q.1 ⊗ₘ
              biproduct.π (fun c ↦ F.obj (P.X c)) q.2) ≫
              Functor.LaxMonoidal.μ F (N.X q.1) (P.X q.2)) ≫
        (biproduct.lift fun s : M.ι × (N.ι × P.ι) ↦
          (biproduct.π (fun a ↦ F.obj (M.X a)) s.1 ⊗ₘ
            biproduct.π (fun q : N.ι × P.ι ↦ F.obj (N.X q.1 ⊗ P.X q.2)) s.2) ≫
            Functor.LaxMonoidal.μ F (M.X s.1) (N.X s.2.1 ⊗ P.X s.2.2))
    refine biproduct_tensor_hom_ext_triple fun i j k ↦ ?_
    apply biproduct.hom_ext
    rintro ⟨i', ⟨j', k'⟩⟩
    have hL : ((biproduct.ι (fun a ↦ F.obj (M.X a)) i ⊗ₘ biproduct.ι (fun b ↦ F.obj (N.X b)) j) ⊗ₘ
          biproduct.ι (fun c ↦ F.obj (P.X c)) k) ≫
        (((biproduct.lift fun p : M.ι × N.ι ↦
            (biproduct.π (fun a ↦ F.obj (M.X a)) p.1 ⊗ₘ
              biproduct.π (fun b ↦ F.obj (N.X b)) p.2) ≫
              Functor.LaxMonoidal.μ F (M.X p.1) (N.X p.2)) ▷
          (⨁ fun c ↦ F.obj (P.X c))) ≫
        (biproduct.lift fun r : (M.ι × N.ι) × P.ι ↦
          (biproduct.π (fun p : M.ι × N.ι ↦ F.obj (M.X p.1 ⊗ N.X p.2)) r.1 ⊗ₘ
            biproduct.π (fun c ↦ F.obj (P.X c)) r.2) ≫
            Functor.LaxMonoidal.μ F (M.X r.1.1 ⊗ N.X r.1.2) (P.X r.2)) ≫
        biproduct.matrix (fun r s ↦ F.map ((α_ M N P).hom r s))) ≫
        biproduct.π (fun s : M.ι × (N.ι × P.ι) ↦ F.obj ((M ⊗ N ⊗ P).X s)) (i', (j', k')) =
        ((Functor.LaxMonoidal.μ F (M.X i) (N.X j) ▷ F.obj (P.X k)) ≫
          Functor.LaxMonoidal.μ F (M.X i ⊗ N.X j) (P.X k) ≫
          F.map ((α_ M N P).hom ((i, j), k) (i', (j', k')))) := by
      have hsub : (biproduct.ι (fun a ↦ F.obj (M.X a)) i ⊗ₘ biproduct.ι (fun b ↦ F.obj (N.X b)) j) ≫
          (biproduct.lift fun p : M.ι × N.ι ↦
            (biproduct.π (fun a ↦ F.obj (M.X a)) p.1 ⊗ₘ
              biproduct.π (fun b ↦ F.obj (N.X b)) p.2) ≫
              Functor.LaxMonoidal.μ F (M.X p.1) (N.X p.2)) =
          Functor.LaxMonoidal.μ F (M.X i) (N.X j) ≫
            biproduct.ι (fun p : M.ι × N.ι ↦ F.obj (M.X p.1 ⊗ N.X p.2)) (i, j) := by
        apply biproduct.hom_ext
        rintro ⟨a, b⟩
        rw [Category.assoc, biproduct.lift_π, ← Category.assoc, tensorHom_comp_tensorHom]
        by_cases hia : i = a
        · by_cases hjb : j = b
          · subst hia hjb; simp
          · have hne : (i, j) ≠ (a, b) := fun h ↦ hjb (Prod.mk.inj h).2
            rw [biproduct.ι_π_ne _ hjb, MonoidalPreadditive.tensor_zero, zero_comp,
              Category.assoc]
            have h0 : biproduct.ι (fun p : M.ι × N.ι ↦ F.obj (M.X p.1 ⊗ N.X p.2)) (i, j) ≫
                biproduct.π (fun p : M.ι × N.ι ↦ F.obj (M.X p.1 ⊗ N.X p.2)) (a, b) = 0 :=
              biproduct.ι_π_ne _ hne
            rw [h0, comp_zero]
        · have hne : (i, j) ≠ (a, b) := fun h ↦ hia (Prod.mk.inj h).1
          rw [biproduct.ι_π_ne _ hia, MonoidalPreadditive.zero_tensor, zero_comp,
            Category.assoc]
          have h0 : biproduct.ι (fun p : M.ι × N.ι ↦ F.obj (M.X p.1 ⊗ N.X p.2)) (i, j) ≫
              biproduct.π (fun p : M.ι × N.ι ↦ F.obj (M.X p.1 ⊗ N.X p.2)) (a, b) = 0 :=
            biproduct.ι_π_ne _ hne
          rw [h0, comp_zero]
      have hmα : (biproduct.matrix fun r s ↦ F.map ((α_ M N P).hom r s)) ≫
          biproduct.π (fun s : M.ι × (N.ι × P.ι) ↦ F.obj ((M ⊗ N ⊗ P).X s)) (i', (j', k')) =
          biproduct.desc (fun r : (M.ι × N.ι) × P.ι ↦
            F.map ((α_ M N P).hom r (i', (j', k')))) :=
        biproduct.matrix_π _ (i', (j', k'))
      simp only [Category.assoc]
      calc ((biproduct.ι (fun a ↦ F.obj (M.X a)) i ⊗ₘ biproduct.ι (fun b ↦ F.obj (N.X b)) j) ⊗ₘ
            biproduct.ι (fun c ↦ F.obj (P.X c)) k) ≫
            (biproduct.lift fun p : M.ι × N.ι ↦
              (biproduct.π (fun a ↦ F.obj (M.X a)) p.1 ⊗ₘ
                biproduct.π (fun b ↦ F.obj (N.X b)) p.2) ≫
                Functor.LaxMonoidal.μ F (M.X p.1) (N.X p.2)) ▷ (⨁ fun c ↦ F.obj (P.X c)) ≫
            (biproduct.lift fun r : (M.ι × N.ι) × P.ι ↦
              (biproduct.π (fun p : M.ι × N.ι ↦ F.obj (M.X p.1 ⊗ N.X p.2)) r.1 ⊗ₘ
                biproduct.π (fun c ↦ F.obj (P.X c)) r.2) ≫
                Functor.LaxMonoidal.μ F (M.X r.1.1 ⊗ N.X r.1.2) (P.X r.2)) ≫
            (biproduct.matrix fun r s ↦ F.map ((α_ M N P).hom r s)) ≫
            biproduct.π (fun s : M.ι × (N.ι × P.ι) ↦ F.obj ((M ⊗ N ⊗ P).X s)) (i', (j', k'))
          = ((Functor.LaxMonoidal.μ F (M.X i) (N.X j) ≫
              biproduct.ι (fun p : M.ι × N.ι ↦ F.obj (M.X p.1 ⊗ N.X p.2)) (i, j)) ⊗ₘ
              biproduct.ι (fun c ↦ F.obj (P.X c)) k) ≫
            (biproduct.lift fun r : (M.ι × N.ι) × P.ι ↦
              (biproduct.π (fun p : M.ι × N.ι ↦ F.obj (M.X p.1 ⊗ N.X p.2)) r.1 ⊗ₘ
                biproduct.π (fun c ↦ F.obj (P.X c)) r.2) ≫
                Functor.LaxMonoidal.μ F (M.X r.1.1 ⊗ N.X r.1.2) (P.X r.2)) ≫
            biproduct.desc (fun r : (M.ι × N.ι) × P.ι ↦
              F.map ((α_ M N P).hom r (i', (j', k')))) := by
            rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, hsub, Category.comp_id]
            exact congrArg (_ ≫ biproduct.lift _ ≫ ·) hmα
        _ = (Functor.LaxMonoidal.μ F (M.X i) (N.X j) ▷ F.obj (P.X k)) ≫
            ((biproduct.ι (fun p : M.ι × N.ι ↦ F.obj (M.X p.1 ⊗ N.X p.2)) (i, j) ⊗ₘ
              biproduct.ι (fun c ↦ F.obj (P.X c)) k) ≫
            (biproduct.lift fun r : (M.ι × N.ι) × P.ι ↦
              (biproduct.π (fun p : M.ι × N.ι ↦ F.obj (M.X p.1 ⊗ N.X p.2)) r.1 ⊗ₘ
                biproduct.π (fun c ↦ F.obj (P.X c)) r.2) ≫
                Functor.LaxMonoidal.μ F (M.X r.1.1 ⊗ N.X r.1.2) (P.X r.2)) ≫
            biproduct.desc (fun r : (M.ι × N.ι) × P.ι ↦
              F.map ((α_ M N P).hom r (i', (j', k'))))) := by
            rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]
        _ = _ :=
            congrArg (Functor.LaxMonoidal.μ F (M.X i) (N.X j) ▷ F.obj (P.X k) ≫ ·)
              (lift_tensor_ι_desc (M := ⟨M.ι × N.ι, fun p ↦ M.X p.1 ⊗ N.X p.2⟩) (N := P) F
                (fun r ↦ F.map ((α_ M N P).hom r (i', (j', k'))))
                (fun r ↦ Functor.LaxMonoidal.μ F (M.X r.1.1 ⊗ N.X r.1.2) (P.X r.2)) (i, j) k)
    simp only [Category.assoc] at hL ⊢
    refine hL.trans ?_
    symm
    rw [associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc]
    have h1 : (biproduct.ι (fun b ↦ F.obj (N.X b)) j ⊗ₘ biproduct.ι (fun c ↦ F.obj (P.X c)) k) ≫
        (biproduct.lift fun q : N.ι × P.ι ↦
          (biproduct.π (fun b ↦ F.obj (N.X b)) q.1 ⊗ₘ
            biproduct.π (fun c ↦ F.obj (P.X c)) q.2) ≫
            Functor.LaxMonoidal.μ F (N.X q.1) (P.X q.2)) ≫
        biproduct.π (fun q : N.ι × P.ι ↦ F.obj (N.X q.1 ⊗ P.X q.2)) (j', k') =
        if h : j = j' ∧ k = k' then
          eqToHom (by rcases h with ⟨rfl, rfl⟩; rfl) ≫
            Functor.LaxMonoidal.μ F (N.X j') (P.X k')
        else 0 := by
      rw [biproduct.lift_π, ← Category.assoc, tensorHom_comp_tensorHom]
      by_cases hjj : j = j'
      · by_cases hkk : k = k'
        · subst hjj hkk; simp
        · have hnot : ¬(j = j' ∧ k = k') := fun ⟨_, h⟩ ↦ hkk h
          rw [dite_eq_right_of_eq_false (eq_false hnot), biproduct.ι_π_ne _ hkk,
            MonoidalPreadditive.tensor_zero, zero_comp]
      · have hnot : ¬(j = j' ∧ k = k') := fun ⟨h, _⟩ ↦ hjj h
        rw [dite_eq_right_of_eq_false (eq_false hnot), biproduct.ι_π_ne _ hjj,
          MonoidalPreadditive.zero_tensor, zero_comp]
    have hπs : (biproduct.lift fun s : M.ι × (N.ι × P.ι) ↦
          (biproduct.π (fun a ↦ F.obj (M.X a)) s.1 ⊗ₘ
            biproduct.π (fun q : N.ι × P.ι ↦ F.obj (N.X q.1 ⊗ P.X q.2)) s.2) ≫
            Functor.LaxMonoidal.μ F (M.X s.1) (N.X s.2.1 ⊗ P.X s.2.2)) ≫
        biproduct.π (fun s : M.ι × (N.ι × P.ι) ↦ F.obj ((M ⊗ N ⊗ P).X s)) (i', (j', k')) =
        (biproduct.π (fun a ↦ F.obj (M.X a)) i' ⊗ₘ
          biproduct.π (fun q : N.ι × P.ι ↦ F.obj (N.X q.1 ⊗ P.X q.2)) (j', k')) ≫
          Functor.LaxMonoidal.μ F (M.X i') (N.X j' ⊗ P.X k') :=
      biproduct.lift_π _ (i', (j', k'))
    refine (congrArg ((α_ _ _ _).hom ≫ _ ≫ ·) hπs).trans ?_
    rw [tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.assoc, h1]
    by_cases hii : i = i'
    · subst hii
      rw [biproduct.ι_π_self]
      by_cases hjk : j = j' ∧ k = k'
      · rcases hjk with ⟨rfl, rfl⟩
        rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl⟩), eqToHom_refl, Category.id_comp,
          id_tensorHom, ← Functor.LaxMonoidal.associativity]
        have hα : (α_ M N P).hom ((i, j), k) (i, (j, k)) =
            (α_ (M.X i) (N.X j) (P.X k)).hom :=
          isoOfEquiv_hom_apply_self (M := (M ⊗ N) ⊗ P) (N := M ⊗ N ⊗ P)
            (Equiv.prodAssoc M.ι N.ι P.ι) (fun r ↦ α_ (M.X r.1.1) (N.X r.1.2) (P.X r.2))
            ((i, j), k)
        rw [hα]
      · rw [dite_eq_right_of_eq_false (eq_false hjk), MonoidalPreadditive.tensor_zero,
          zero_comp, comp_zero]
        have hne : (i, (j, k)) ≠ (i, (j', k')) := fun h ↦ hjk (Prod.mk.inj (Prod.mk.inj h).2)
        have h0 : (α_ M N P).hom ((i, j), k) (i, (j', k')) = 0 := by
          have he := isoOfEquiv_hom_apply (M := (M ⊗ N) ⊗ P) (N := M ⊗ N ⊗ P)
            (Equiv.prodAssoc M.ι N.ι P.ι) (fun r ↦ α_ (M.X r.1.1) (N.X r.1.2) (P.X r.2))
            ((i, j), k) (i, (j', k'))
          rw [show (α_ M N P).hom ((i, j), k) (i, (j', k')) = _ from he]
          simp [hne]
        rw [h0, Functor.map_zero, comp_zero, comp_zero]
    · rw [biproduct.ι_π_ne _ hii, MonoidalPreadditive.zero_tensor, zero_comp, comp_zero]
      have hne : (i, (j, k)) ≠ (i', (j', k')) := fun h ↦ hii (Prod.mk.inj h).1
      have h0 : (α_ M N P).hom ((i, j), k) (i', (j', k')) = 0 := by
        have he := isoOfEquiv_hom_apply (M := (M ⊗ N) ⊗ P) (N := M ⊗ N ⊗ P)
          (Equiv.prodAssoc M.ι N.ι P.ι) (fun r ↦ α_ (M.X r.1.1) (N.X r.1.2) (P.X r.2))
          ((i, j), k) (i', (j', k'))
        rw [show (α_ M N P).hom ((i, j), k) (i', (j', k')) = _ from he]
        simp [hne]
      rw [h0, Functor.map_zero, comp_zero, comp_zero]
  left_unitality M := by
    change (λ_ (⨁ fun a ↦ F.obj (M.X a))).hom =
      ((Functor.Monoidal.εIso F ≪≫ (biproductUniqueIso fun _ : PUnit ↦ F.obj (𝟙_ C)).symm).hom ▷
          (⨁ fun a ↦ F.obj (M.X a))) ≫
        (biproduct.lift fun p : PUnit × M.ι ↦
          (biproduct.π (fun _ : PUnit ↦ F.obj (𝟙_ C)) p.1 ⊗ₘ
            biproduct.π (fun b ↦ F.obj (M.X b)) p.2) ≫
            Functor.LaxMonoidal.μ F (𝟙_ C) (M.X p.2)) ≫
        biproduct.matrix (fun (p : (𝟙_ (Mat_ C) ⊗ M).ι) (q : M.ι) ↦ F.map ((λ_ M).hom p q))
    refine (cancel_epi (leftDistributor (𝟙_ E) (fun a ↦ F.obj (M.X a))).inv).mp ?_
    apply biproduct.hom_ext'
    intro i
    rw [biproduct_ι_comp_leftDistributor_inv_assoc,
      biproduct_ι_comp_leftDistributor_inv_assoc]
    rw [← id_tensorHom, id_tensorHom, leftUnitor_naturality]
    apply biproduct.hom_ext
    intro k
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      biproduct.matrix_π, biproduct.lift_desc, Preadditive.comp_sum]
    have hsum : ∀ p : PUnit × M.ι,
        (𝟙 (𝟙_ E) ⊗ₘ biproduct.ι (fun j ↦ F.obj (M.X j)) i) ≫
        ((Functor.Monoidal.εIso F ≪≫ (biproductUniqueIso fun _ : PUnit ↦ F.obj (𝟙_ C)).symm).hom ▷
          (⨁ fun a ↦ F.obj (M.X a))) ≫
        ((biproduct.π (fun _ : PUnit ↦ F.obj (𝟙_ C)) p.1 ⊗ₘ
            biproduct.π (fun b ↦ F.obj (M.X b)) p.2) ≫
          Functor.LaxMonoidal.μ F (𝟙_ C) (M.X p.2)) ≫
        F.map ((λ_ M).hom p k) =
        ((Functor.LaxMonoidal.ε F ⊗ₘ (biproduct.ι (fun j ↦ F.obj (M.X j)) i ≫
          biproduct.π (fun b ↦ F.obj (M.X b)) p.2)) ≫
          Functor.LaxMonoidal.μ F (𝟙_ C) (M.X p.2)) ≫ F.map ((λ_ M).hom p k) := fun p ↦ by
      rw [← tensorHom_id]
      calc (𝟙 (𝟙_ E) ⊗ₘ biproduct.ι (fun j ↦ F.obj (M.X j)) i) ≫
            ((Functor.Monoidal.εIso F ≪≫
              (biproductUniqueIso fun _ : PUnit ↦ F.obj (𝟙_ C)).symm).hom ⊗ₘ
                𝟙 (⨁ fun a ↦ F.obj (M.X a))) ≫
            ((biproduct.π (fun _ : PUnit ↦ F.obj (𝟙_ C)) p.1 ⊗ₘ
                biproduct.π (fun b ↦ F.obj (M.X b)) p.2) ≫
              Functor.LaxMonoidal.μ F (𝟙_ C) (M.X p.2)) ≫
            F.map ((λ_ M).hom p k)
          = (((Functor.Monoidal.εIso F ≪≫
              (biproductUniqueIso fun _ : PUnit ↦ F.obj (𝟙_ C)).symm).hom ≫
                biproduct.π (fun _ : PUnit ↦ F.obj (𝟙_ C)) p.1) ⊗ₘ
              (biproduct.ι (fun j ↦ F.obj (M.X j)) i ≫
                biproduct.π (fun b ↦ F.obj (M.X b)) p.2)) ≫
              Functor.LaxMonoidal.μ F (𝟙_ C) (M.X p.2) ≫ F.map ((λ_ M).hom p k) := by
            rw [← Category.assoc _ (_ ⊗ₘ _) _, tensorHom_comp_tensorHom,
              Category.id_comp, Category.comp_id, Category.assoc,
              ← Category.assoc (_ ⊗ₘ _) (biproduct.π _ _ ⊗ₘ _) _,
              tensorHom_comp_tensorHom]
        _ = _ := by
            have hp : p.1 = PUnit.unit := by cases p.1; rfl
            rw [hp, Iso.trans_hom, Iso.symm_hom, Category.assoc]
            have hinv' : (biproductUniqueIso (fun _ : PUnit ↦ F.obj (𝟙_ C))).inv ≫
                biproduct.π (fun _ : PUnit ↦ F.obj (𝟙_ C)) PUnit.unit = 𝟙 (F.obj (𝟙_ C)) := by
              rw [biproductUniqueIso_inv]
              exact biproduct.lift_π _ PUnit.unit
            rw [hinv', Category.comp_id, ← Category.assoc]
            rfl
    have hsum' : ∑ p : PUnit × M.ι,
        (𝟙_ E ◁ biproduct.ι (fun j ↦ F.obj (M.X j)) i) ≫
        ((Functor.Monoidal.εIso F ≪≫ (biproductUniqueIso fun _ : PUnit ↦ F.obj (𝟙_ C)).symm).hom ▷
          (⨁ fun a ↦ F.obj (M.X a))) ≫
        ((biproduct.π (fun _ : PUnit ↦ F.obj (𝟙_ C)) p.1 ⊗ₘ
            biproduct.π (fun b ↦ F.obj (M.X b)) p.2) ≫
          Functor.LaxMonoidal.μ F (𝟙_ C) (M.X p.2)) ≫
        F.map ((λ_ M).hom p k) =
        ∑ p : PUnit × M.ι,
          ((Functor.LaxMonoidal.ε F ⊗ₘ (biproduct.ι (fun j ↦ F.obj (M.X j)) i ≫
            biproduct.π (fun b ↦ F.obj (M.X b)) p.2)) ≫
            Functor.LaxMonoidal.μ F (𝟙_ C) (M.X p.2)) ≫ F.map ((λ_ M).hom p k) :=
      Finset.sum_congr rfl fun p _ ↦ by rw [← id_tensorHom]; exact hsum p
    rw [Preadditive.comp_sum]
    refine Eq.trans ?_ hsum'.symm
    by_cases hik : i = k
    · subst hik
      rw [biproduct.ι_π_self, Finset.sum_eq_single (PUnit.unit, i)]
      · simp only [biproduct.ι_π_self]
        have hlu : (λ_ M).hom (PUnit.unit, i) i = (λ_ (M.X i)).hom :=
          isoOfEquiv_hom_apply_self (M := 𝟙_ (Mat_ C) ⊗ M) (N := M) (Equiv.punitProd M.ι)
            (fun r ↦ λ_ (M.X r.2)) (PUnit.unit, i)
        rw [hlu, tensorHom_id, Category.assoc, ← Functor.LaxMonoidal.left_unitality]
        simp
      · rintro ⟨⟨⟩, j⟩ _ hj
        have hji : j ≠ i := fun h ↦ hj (by rw [h])
        have h0 : (λ_ M).hom (PUnit.unit, j) i = 0 := by
          have he := isoOfEquiv_hom_apply (M := 𝟙_ (Mat_ C) ⊗ M) (N := M) (Equiv.punitProd M.ι)
            (fun r ↦ λ_ (M.X r.2)) (PUnit.unit, j) i
          rw [show (λ_ M).hom (PUnit.unit, j) i = _ from he]
          simp [hji]
        rw [h0, Functor.map_zero, comp_zero]
      · simp
    · rw [biproduct.ι_π_ne _ hik, comp_zero, Finset.sum_eq_zero]
      rintro ⟨⟨⟩, j⟩ _
      by_cases hij : i = j
      · subst hij
        have h0 : (λ_ M).hom (PUnit.unit, i) k = 0 := by
          have he := isoOfEquiv_hom_apply (M := 𝟙_ (Mat_ C) ⊗ M) (N := M) (Equiv.punitProd M.ι)
            (fun r ↦ λ_ (M.X r.2)) (PUnit.unit, i) k
          rw [show (λ_ M).hom (PUnit.unit, i) k = _ from he]
          simp [hik]
        rw [h0, Functor.map_zero, comp_zero]
      · rw [biproduct.ι_π_ne _ hij, MonoidalPreadditive.tensor_zero, zero_comp, zero_comp]
  right_unitality M := by
    change (ρ_ (⨁ fun a ↦ F.obj (M.X a))).hom =
      ((⨁ fun a ↦ F.obj (M.X a)) ◁
          (Functor.Monoidal.εIso F ≪≫ (biproductUniqueIso fun _ : PUnit ↦ F.obj (𝟙_ C)).symm).hom) ≫
        (biproduct.lift fun p : M.ι × PUnit ↦
          (biproduct.π (fun a ↦ F.obj (M.X a)) p.1 ⊗ₘ
            biproduct.π (fun _ : PUnit ↦ F.obj (𝟙_ C)) p.2) ≫
            Functor.LaxMonoidal.μ F (M.X p.1) (𝟙_ C)) ≫
        biproduct.matrix (fun (p : (M ⊗ 𝟙_ (Mat_ C)).ι) (q : M.ι) ↦ F.map ((ρ_ M).hom p q))
    refine (cancel_epi (rightDistributor (fun a ↦ F.obj (M.X a)) (𝟙_ E)).inv).mp ?_
    apply biproduct.hom_ext'
    intro i
    rw [biproduct_ι_comp_rightDistributor_inv_assoc,
      biproduct_ι_comp_rightDistributor_inv_assoc]
    rw [← tensorHom_id, tensorHom_id, rightUnitor_naturality]
    apply biproduct.hom_ext
    intro k
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      biproduct.matrix_π, biproduct.lift_desc, Preadditive.comp_sum]
    have hsum : ∀ p : M.ι × PUnit,
        (biproduct.ι (fun j ↦ F.obj (M.X j)) i ⊗ₘ 𝟙 (𝟙_ E)) ≫
        ((⨁ fun a ↦ F.obj (M.X a)) ◁
          (Functor.Monoidal.εIso F ≪≫ (biproductUniqueIso fun _ : PUnit ↦ F.obj (𝟙_ C)).symm).hom) ≫
        ((biproduct.π (fun a ↦ F.obj (M.X a)) p.1 ⊗ₘ
            biproduct.π (fun _ : PUnit ↦ F.obj (𝟙_ C)) p.2) ≫
          Functor.LaxMonoidal.μ F (M.X p.1) (𝟙_ C)) ≫
        F.map ((ρ_ M).hom p k) =
        (((biproduct.ι (fun j ↦ F.obj (M.X j)) i ≫
          biproduct.π (fun a ↦ F.obj (M.X a)) p.1) ⊗ₘ Functor.LaxMonoidal.ε F) ≫
          Functor.LaxMonoidal.μ F (M.X p.1) (𝟙_ C)) ≫ F.map ((ρ_ M).hom p k) := fun p ↦ by
      rw [← id_tensorHom]
      calc (biproduct.ι (fun j ↦ F.obj (M.X j)) i ⊗ₘ 𝟙 (𝟙_ E)) ≫
            (𝟙 (⨁ fun a ↦ F.obj (M.X a)) ⊗ₘ
              (Functor.Monoidal.εIso F ≪≫
                (biproductUniqueIso fun _ : PUnit ↦ F.obj (𝟙_ C)).symm).hom) ≫
            ((biproduct.π (fun a ↦ F.obj (M.X a)) p.1 ⊗ₘ
                biproduct.π (fun _ : PUnit ↦ F.obj (𝟙_ C)) p.2) ≫
              Functor.LaxMonoidal.μ F (M.X p.1) (𝟙_ C)) ≫
            F.map ((ρ_ M).hom p k)
          = ((biproduct.ι (fun j ↦ F.obj (M.X j)) i ≫
              biproduct.π (fun a ↦ F.obj (M.X a)) p.1) ⊗ₘ
              ((Functor.Monoidal.εIso F ≪≫
                (biproductUniqueIso fun _ : PUnit ↦ F.obj (𝟙_ C)).symm).hom ≫
                biproduct.π (fun _ : PUnit ↦ F.obj (𝟙_ C)) p.2)) ≫
              Functor.LaxMonoidal.μ F (M.X p.1) (𝟙_ C) ≫ F.map ((ρ_ M).hom p k) := by
            rw [← Category.assoc _ (_ ⊗ₘ _) _, tensorHom_comp_tensorHom,
              Category.comp_id, Category.id_comp, Category.assoc,
              ← Category.assoc (_ ⊗ₘ _) (biproduct.π _ _ ⊗ₘ _) _,
              tensorHom_comp_tensorHom]
        _ = _ := by
            have hp : p.2 = PUnit.unit := by cases p.2; rfl
            rw [hp, Iso.trans_hom, Iso.symm_hom, Category.assoc]
            have hinv' : (biproductUniqueIso (fun _ : PUnit ↦ F.obj (𝟙_ C))).inv ≫
                biproduct.π (fun _ : PUnit ↦ F.obj (𝟙_ C)) PUnit.unit = 𝟙 (F.obj (𝟙_ C)) := by
              rw [biproductUniqueIso_inv]
              exact biproduct.lift_π _ PUnit.unit
            rw [hinv', Category.comp_id, ← Category.assoc]
            rfl
    have hsum' : ∑ p : M.ι × PUnit,
        (biproduct.ι (fun j ↦ F.obj (M.X j)) i ▷ 𝟙_ E) ≫
        ((⨁ fun a ↦ F.obj (M.X a)) ◁
          (Functor.Monoidal.εIso F ≪≫ (biproductUniqueIso fun _ : PUnit ↦ F.obj (𝟙_ C)).symm).hom) ≫
        ((biproduct.π (fun a ↦ F.obj (M.X a)) p.1 ⊗ₘ
            biproduct.π (fun _ : PUnit ↦ F.obj (𝟙_ C)) p.2) ≫
          Functor.LaxMonoidal.μ F (M.X p.1) (𝟙_ C)) ≫
        F.map ((ρ_ M).hom p k) =
        ∑ p : M.ι × PUnit,
          (((biproduct.ι (fun j ↦ F.obj (M.X j)) i ≫
            biproduct.π (fun a ↦ F.obj (M.X a)) p.1) ⊗ₘ Functor.LaxMonoidal.ε F) ≫
            Functor.LaxMonoidal.μ F (M.X p.1) (𝟙_ C)) ≫ F.map ((ρ_ M).hom p k) :=
      Finset.sum_congr rfl fun p _ ↦ by rw [← tensorHom_id]; exact hsum p
    rw [Preadditive.comp_sum]
    refine Eq.trans ?_ hsum'.symm
    by_cases hik : i = k
    · subst hik
      rw [biproduct.ι_π_self, Finset.sum_eq_single (i, PUnit.unit)]
      · simp only [biproduct.ι_π_self]
        have hρ : (ρ_ M).hom (i, PUnit.unit) i = (ρ_ (M.X i)).hom :=
          isoOfEquiv_hom_apply_self (M := M ⊗ 𝟙_ (Mat_ C)) (N := M) (Equiv.prodPUnit M.ι)
            (fun r ↦ ρ_ (M.X r.1)) (i, PUnit.unit)
        rw [hρ, id_tensorHom, Category.assoc, ← Functor.LaxMonoidal.right_unitality]
        simp
      · rintro ⟨j, ⟨⟩⟩ _ hj
        have hji : j ≠ i := fun h ↦ hj (by rw [h])
        have h0 : (ρ_ M).hom (j, PUnit.unit) i = 0 := by
          have he := isoOfEquiv_hom_apply (M := M ⊗ 𝟙_ (Mat_ C)) (N := M) (Equiv.prodPUnit M.ι)
            (fun r ↦ ρ_ (M.X r.1)) (j, PUnit.unit) i
          rw [show (ρ_ M).hom (j, PUnit.unit) i = _ from he]
          simp [hji]
        rw [h0, Functor.map_zero, comp_zero]
      · simp
    · rw [biproduct.ι_π_ne _ hik, comp_zero, Finset.sum_eq_zero]
      rintro ⟨j, ⟨⟩⟩ _
      by_cases hij : i = j
      · subst hij
        have h0 : (ρ_ M).hom (i, PUnit.unit) k = 0 := by
          have he := isoOfEquiv_hom_apply (M := M ⊗ 𝟙_ (Mat_ C)) (N := M) (Equiv.prodPUnit M.ι)
            (fun r ↦ ρ_ (M.X r.1)) (i, PUnit.unit) k
          rw [show (ρ_ M).hom (i, PUnit.unit) k = _ from he]
          simp [hik]
        rw [h0, Functor.map_zero, comp_zero]
      · rw [biproduct.ι_π_ne _ hij, MonoidalPreadditive.zero_tensor, zero_comp, zero_comp]

/-- Strong monoidal structure on `Mat_.lift F : Mat_ C ⥤ E`. -/
instance liftMonoidal (F : C ⥤ E) [F.Additive] [F.Monoidal] : (lift F).Monoidal :=
  (liftCoreMonoidal F).toMonoidal

/-- Braided strong monoidal structure on `Mat_.lift F : Mat_ C ⥤ E` when `C` and `E` are braided
and `F : C ⥤ E` is braided. -/
instance liftBraided [BraidedCategory C] [BraidedCategory E]
    (F : C ⥤ E) [F.Additive] [F.Braided] : (lift F).Braided where
  braided M N := by
    change (biproduct.lift fun p : M.ι × N.ι ↦
        (biproduct.π (fun a ↦ F.obj (M.X a)) p.1 ⊗ₘ
          biproduct.π (fun b ↦ F.obj (N.X b)) p.2) ≫
          Functor.LaxMonoidal.μ F (M.X p.1) (N.X p.2)) ≫
      biproduct.matrix (fun (p : (M ⊗ N).ι) (q : (N ⊗ M).ι) ↦ F.map ((β_ M N).hom p q)) =
      (β_ (⨁ fun a ↦ F.obj (M.X a)) (⨁ fun b ↦ F.obj (N.X b))).hom ≫
      biproduct.lift fun q : N.ι × M.ι ↦
        (biproduct.π (fun b ↦ F.obj (N.X b)) q.1 ⊗ₘ
          biproduct.π (fun a ↦ F.obj (M.X a)) q.2) ≫
          Functor.LaxMonoidal.μ F (N.X q.1) (M.X q.2)
    refine biproduct_tensor_hom_ext fun i j ↦ ?_
    apply biproduct.hom_ext
    rintro ⟨j', i'⟩
    rw [Category.assoc, Category.assoc, biproduct.matrix_π,
      ← Category.assoc _ (biproduct.lift _) (biproduct.desc _),
      ← Category.assoc (biproduct.ι _ i ⊗ₘ biproduct.ι _ j) _ _]
    have hL := lift_tensor_ι_desc (M := M) (N := N) F
      (fun p ↦ F.map ((β_ M N).hom p (j', i')))
      (fun p ↦ Functor.LaxMonoidal.μ F (M.X p.1) (N.X p.2)) i j
    rw [Category.assoc (biproduct.ι _ i ⊗ₘ biproduct.ι _ j), hL]
    have hR : (biproduct.ι (fun a ↦ F.obj (M.X a)) i ⊗ₘ biproduct.ι (fun b ↦ F.obj (N.X b)) j) ≫
        (β_ (⨁ fun a ↦ F.obj (M.X a)) (⨁ fun b ↦ F.obj (N.X b))).hom ≫
        (biproduct.lift fun q : N.ι × M.ι ↦
          (biproduct.π (fun b ↦ F.obj (N.X b)) q.1 ⊗ₘ
            biproduct.π (fun a ↦ F.obj (M.X a)) q.2) ≫
            Functor.LaxMonoidal.μ F (N.X q.1) (M.X q.2)) ≫
        biproduct.π (fun q : N.ι × M.ι ↦ F.obj ((N ⊗ M).X q)) (j', i') =
        (β_ (F.obj (M.X i)) (F.obj (N.X j))).hom ≫
        ((biproduct.ι (fun b ↦ F.obj (N.X b)) j ≫ biproduct.π (fun b ↦ F.obj (N.X b)) j') ⊗ₘ
          (biproduct.ι (fun a ↦ F.obj (M.X a)) i ≫ biproduct.π (fun a ↦ F.obj (M.X a)) i')) ≫
        Functor.LaxMonoidal.μ F (N.X j') (M.X i') := by
      rw [braiding_naturality_assoc]
      have hπ : (biproduct.lift fun q : N.ι × M.ι ↦
          (biproduct.π (fun b ↦ F.obj (N.X b)) q.1 ⊗ₘ
            biproduct.π (fun a ↦ F.obj (M.X a)) q.2) ≫
            Functor.LaxMonoidal.μ F (N.X q.1) (M.X q.2)) ≫
          biproduct.π (fun q : N.ι × M.ι ↦ F.obj ((N ⊗ M).X q)) (j', i') =
          (biproduct.π (fun b ↦ F.obj (N.X b)) j' ⊗ₘ
            biproduct.π (fun a ↦ F.obj (M.X a)) i') ≫
            Functor.LaxMonoidal.μ F (N.X j') (M.X i') :=
        biproduct.lift_π _ (j', i')
      rw [hπ, ← Category.assoc (biproduct.ι _ j ⊗ₘ _) (biproduct.π _ j' ⊗ₘ _) _,
        tensorHom_comp_tensorHom]
    simp only [Category.assoc]
    refine Eq.trans ?_ hR.symm
    by_cases hjj : j = j'
    · by_cases hii : i = i'
      · subst hjj hii
        rw [biproduct.ι_π_self, biproduct.ι_π_self, id_tensorHom_id, Category.id_comp,
          braiding_hom_apply_swap, Functor.LaxBraided.braided]
      · have h0 : (β_ M N).hom (i, j) (j', i') = 0 :=
          matBraiding_hom_apply_ne M N (p := (i, j)) (q := (j', i')) (by simp [hii])
        rw [h0, biproduct.ι_π_ne _ hii, MonoidalPreadditive.tensor_zero, zero_comp, comp_zero,
          Functor.map_zero, comp_zero]
    · have h0 : (β_ M N).hom (i, j) (j', i') = 0 :=
        matBraiding_hom_apply_ne M N (p := (i, j)) (q := (j', i')) (by simp [hjj])
      rw [h0, biproduct.ι_π_ne _ hjj, MonoidalPreadditive.zero_tensor, zero_comp, comp_zero,
        Functor.map_zero, comp_zero]

end LiftMonoidal

end CategoryTheory.Mat_
