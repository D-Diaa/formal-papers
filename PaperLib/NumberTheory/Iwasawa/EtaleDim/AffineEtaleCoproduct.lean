/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.EtaleDim.GenericPointPush
public import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Preadditive.Injective.Resolution
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.LocallyBijective
import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Exact
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Injective
import TauCeti.CategoryTheory.Sites.SheafCohomology.Equivalence
import TauCeti.CategoryTheory.Sites.SheafCohomology.FreeYoneda
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal

/-!
# Commutation of Affine Étale Cohomology with Infinite Coproducts
Étale sheaf cohomology on any affine scheme `Spec R` commutes with arbitrary small coproducts:
$$H^p_{\mathrm{\acute{e}t}}(\mathrm{Spec}\,R, \bigoplus_{i \in \iota} F_i)
  \;\simeq\; \bigoplus_{i \in \iota} H^p_{\mathrm{\acute{e}t}}(\mathrm{Spec}\,R, F_i)$$
(Artin--Grothendieck--Verdier, SGA 4, Tome 2, LNM 270, 1972, Exp. VI §5 & Exp. VII §§3–5;
Milne, *Étale Cohomology*, Remark III.3.6(d)).
On `(Spec R).AffineEtale`, every covering sieve has a finite subcover, so pointwise direct sums of
sheaves remain sheaves, direct sums of injectives are Čech-acyclic on finite covers, Čech-acyclic
sheaves are cohomologically acyclic, and direct sums of injective resolutions compute
`H^p(Spec R, ∐ F)` via `AffineEtale.sheafEquiv`.
-/
public section
noncomputable section
namespace PaperLib.NumberTheory.Iwasawa.EtaleDim.AffineEtaleCoproduct
open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory CategoryTheory.Limits Opposite
open PaperLib.NumberTheory.Iwasawa.DedekindEtalePic
open PaperLib.NumberTheory.Iwasawa.EtaleDim.FieldEtaleGalois
open PaperLib.NumberTheory.Iwasawa.EtaleDim.GenericPointPush
open TauCeti.CategoryTheory
universe u
/-! ### Affine Étale Quasicompactness and Direct-Sum Sheaves -/
section AffineEtaleCoproduct
private def mkZHom {A : AddCommGrpCat.{u}} (a : A) : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ A :=
  AddCommGrpCat.ofHom ({ toFun := fun n ↦ n.down • a, map_zero' := by simp
                         map_add' := fun _ _ ↦ by simp [add_zsmul] } : ULift.{u} ℤ →+ A)

private lemma mkZHom_one {A : AddCommGrpCat.{u}} (a : A) : (mkZHom a).hom ⟨1⟩ = a := one_zsmul a

private lemma addCommGrpPiExt {α : Type u} {f : α → AddCommGrpCat.{u}} [HasProduct f]
    {x y : (∏ᶜ f : AddCommGrpCat.{u})} (h : ∀ a, (Pi.π f a).hom x = (Pi.π f a).hom y) : x = y := by
  have heq : mkZHom x = mkZHom y := Pi.hom_ext _ _ fun a ↦ AddCommGrpCat.hom_ext
    (AddMonoidHom.ext fun n ↦ by
      change (Pi.π f a).hom (n.down • x) = (Pi.π f a).hom (n.down • y)
      rw [map_zsmul, map_zsmul, h a])
  exact (mkZHom_one x).symm.trans ((ConcreteCategory.congr_hom heq ⟨1⟩).trans (mkZHom_one y))

private lemma overMkIdTerminal_from_left {C : Type*} [Category* C] {U : C} (X : Over U) :
    ((Over.mkIdTerminal (X := U)).from X).left = X.hom :=
  (Category.comp_id _).symm.trans (Over.w ((Over.mkIdTerminal (X := U)).from X))

private lemma addCommGrp_finset_sum_apply {α : Type*} {A B : AddCommGrpCat.{u}}
    (s : Finset α) (f : α → (A ⟶ B)) (x : A) : (∑ j ∈ s, f j).hom x = ∑ j ∈ s, (f j).hom x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, AddCommGrpCat.hom_add,
      AddMonoidHom.add_apply, ih]

private lemma directSum_finset_sum_apply {ι α : Type*} {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] (s : Finset α) (f : α → DirectSum ι M) (i : ι) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DFinsupp.add_apply, ih]

private lemma subsingleton_H'_succ_of_injective {C : Type*} [Category.{u} C]
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf J AddCommGrpCat.{u})] (E : Sheaf J AddCommGrpCat.{u}) [Injective E]
    (n : ℕ) (U : C) : Subsingleton (E.H' (n + 1) U) :=
  (E.H'AddEquivExt (n + 1) U).toEquiv.subsingleton_congr.mpr
    (Abelian.Ext.subsingleton_of_injective _ _ _)

private lemma sheaf_app_mono {C : Type*} [Category.{u} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{u}] {F G : Sheaf J AddCommGrpCat.{u}} (f : F ⟶ G) [Mono f]
    (U : Cᵒᵖ) : Mono (f.hom.app U) :=
  (NatTrans.mono_iff_mono_app f.hom).mp
    (inferInstanceAs (Mono ((sheafToPresheaf J AddCommGrpCat.{u}).map f))) U

private lemma epi_isLocallySurjective_ab {C : Type*} [Category.{u} C]
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {F G : Sheaf J AddCommGrpCat.{u}} (f : F ⟶ G) [Epi f] :
    Presheaf.IsLocallySurjective J f.hom := by
  refine ⟨fun {U} k ↦ ?_⟩
  let Q := cokernel f.hom; let π := cokernel.π f.hom
  let sh := presheafToSheaf J AddCommGrpCat.{u}
  let ε := (sheafificationAdjunction J AddCommGrpCat.{u}).counit
  have hEpiSh : Epi (sh.map f.hom) := by
    have _ : Epi (sh.map f.hom ≫ ε.app G) :=
      (ε.naturality f : sh.map f.hom ≫ ε.app G = _) ▸ inferInstance
    rw [← (by rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id] :
      (sh.map f.hom ≫ ε.app G) ≫ inv (ε.app G) = sh.map f.hom)]; exact epi_comp _ _
  have hQ0 : IsZero (sh.obj Q) := (Limits.isZero_zero _).of_iso
    ((PreservesCokernel.iso sh f.hom).trans (cokernel.ofEpi (sh.map f.hom)))
  have hQ0U : IsZero ((sh.obj Q).obj.obj (op U)) := (sheafToPresheaf J AddCommGrpCat.{u} ⋙
    (CategoryTheory.evaluation _ _).obj (op U)).map_isZero hQ0
  have hEq : ((CategoryTheory.toSheafify J Q).app (op U)).hom ((π.app (op U)).hom k) =
      ((CategoryTheory.toSheafify J Q).app (op U)).hom 0 := by
    rw [map_zero]; exact (AddCommGrpCat.isZero_iff_subsingleton.mp hQ0U).elim _ _
  refine GrothendieckTopology.superset_covering J (fun V h hh ↦ ?_)
    (Presheaf.equalizerSieve_mem J (CategoryTheory.toSheafify J Q) ((π.app (op U)).hom k) 0 hEq)
  have hzero : (π.app (op V)).hom ((G.obj.map h.op).hom k) = 0 := by
    have hnat := ConcreteCategory.congr_hom (π.naturality h.op) k
    change (π.app (op V)).hom ((G.obj.map h.op).hom k) =
      (Q.map h.op).hom ((π.app (op U)).hom k) at hnat
    exact hnat.trans (hh.trans (map_zero _))
  have hex := (ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk f.hom π
    (cokernel.condition f.hom)) (cokernelIsCokernel f.hom)).map
    ((CategoryTheory.evaluation _ _).obj (op V))
  rw [ShortComplex.ab_exact_iff_function_exact] at hex; exact (hex _).mp hzero

private lemma exists_finite_subcover_affineEtale {R : Type u} [CommRing R]
    (U : (specScheme R).AffineEtale) (S : Sieve U)
    (hS : S ∈ AffineEtale.topology (specScheme R) U) :
    ∃ (m : ℕ) (W : ULift.{u} (Fin m) → Over U), (∀ r, S (W r).hom) ∧
      Sieve.ofArrows (fun r ↦ (W r).left) (fun r ↦ (W r).hom) ∈
        AffineEtale.topology (specScheme R) U := by
  classical
  let sp := AffineEtale.Spec (specScheme R)
  have hpush : Sieve.functorPushforward sp S ∈ (specScheme R).smallEtaleTopology (sp.obj U) :=
    (Functor.IsDenseSubsite.functorPushforward_mem_iff (G := sp)
      (J := AffineEtale.topology (specScheme R)) (K := (specScheme R).smallEtaleTopology)).mpr hS
  let idx := { p : Σ V : (specScheme R).AffineEtale, V ⟶ U // S p.2 }
  have hopen (q : idx) : IsOpen (Set.range (sp.map q.1.2).left) := by
    have _ : Etale (sp.map q.1.2).left := Etale.of_comp (sp.map q.1.2).left (sp.obj U).hom
    have _ : UniversallyOpen (sp.map q.1.2).left := UniversallyOpen.of_flat _
    exact (sp.map q.1.2).left.isOpenMap.isOpen_range
  have hcov : (Set.univ : Set (Spec U.left.unop)) ⊆ ⋃ q : idx, Set.range (sp.map q.1.2).left := by
    intro x _
    obtain ⟨_, _, y, ⟨Z, g, h, hSg, rfl⟩, rfl⟩ := (mem_smallEtaleTopology_iff _).mp hpush x
    exact Set.mem_iUnion.mpr ⟨⟨⟨Z, g⟩, hSg⟩, h.left y, rfl⟩
  obtain ⟨t, ht⟩ := (isCompact_univ :
    IsCompact (Set.univ : Set (Spec U.left.unop))).elim_finite_subcover _ hopen hcov
  let e := t.equivFin
  refine ⟨t.card, fun r ↦ Over.mk (e.symm r.down).1.1.2, fun r ↦ (e.symm r.down).1.2, ?_⟩
  rw [← Functor.IsDenseSubsite.functorPushforward_mem_iff
    (G := sp) (J := AffineEtale.topology (specScheme R)) (K := (specScheme R).smallEtaleTopology)]
  have hle : Sieve.ofArrows (fun r : ULift.{u} (Fin t.card) ↦ sp.obj (e.symm r.down).1.1.1)
      (fun r ↦ sp.map (e.symm r.down).1.1.2) ≤ Sieve.functorPushforward sp
        (Sieve.ofArrows (fun r : ULift.{u} (Fin t.card) ↦ (e.symm r.down).1.1.1)
          (fun r ↦ (e.symm r.down).1.1.2)) := by
    rintro W' f' ⟨_, h, _, ⟨r⟩, rfl⟩
    exact ⟨(e.symm r.down).1.1.1, (e.symm r.down).1.1.2, h, Sieve.ofArrows_mk _ _ r, rfl⟩
  refine GrothendieckTopology.superset_covering _ hle ?_
  rw [ofArrows_mem_smallEtaleTopology_iff, Set.eq_univ_iff_forall]; intro x
  obtain ⟨q, hqt, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  refine Set.mem_iUnion.mpr ⟨ULift.up (e ⟨q, hqt⟩), ?_⟩
  change x ∈ Set.range (sp.map (e.symm (e ⟨q, hqt⟩)).1.1.2).left; rw [e.symm_apply_apply]; exact hx

private def directSumPresheaf {C : Type*} [Category* C] {ι : Type u} [DecidableEq ι]
    (P : ι → Cᵒᵖ ⥤ AddCommGrpCat.{u}) : Cᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (DirectSum ι fun i ↦ (P i).obj U)
  map f := AddCommGrpCat.ofHom (DirectSum.map fun i ↦ ((P i).map f).hom)
  map_id U := AddCommGrpCat.hom_ext (DirectSum.addHom_ext fun i x ↦ by
    change DirectSum.map _ (DirectSum.of (fun j ↦ (P j).obj U) i x) =
      DirectSum.of (fun j ↦ (P j).obj U) i x
    rw [DirectSum.map_of, (P i).map_id]; rfl)
  map_comp _ _ := AddCommGrpCat.hom_ext (DirectSum.addHom_ext fun i x ↦ by
    change DirectSum.map _ (DirectSum.of (fun j ↦ (P j).obj _) i x) =
      DirectSum.map _ (DirectSum.map _ (DirectSum.of (fun j ↦ (P j).obj _) i x))
    rw [DirectSum.map_of, DirectSum.map_of, DirectSum.map_of, (P i).map_comp]; rfl)

private def directSumPresheafIn {C : Type*} [Category* C] {ι : Type u} [DecidableEq ι]
    (P : ι → Cᵒᵖ ⥤ AddCommGrpCat.{u}) (i : ι) : P i ⟶ directSumPresheaf P where
  app U := AddCommGrpCat.ofHom (DirectSum.of (fun j ↦ (P j).obj U) i)
  naturality _ _ f := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ by
    change DirectSum.of (fun j ↦ (P j).obj _) i (((P i).map f).hom x) =
      DirectSum.map _ (DirectSum.of (fun j ↦ (P j).obj _) i x)
    rw [DirectSum.map_of])

private lemma directSumPresheaf_isSheaf {R : Type u} [CommRing R] {ι : Type u} [DecidableEq ι]
    (G : ι → Sheaf (AffineEtale.topology (specScheme R)) AddCommGrpCat.{u}) :
    Presheaf.IsSheaf (AffineEtale.topology (specScheme R))
      (directSumPresheaf fun i ↦ (G i).obj) := by
  let J := AffineEtale.topology (specScheme R)
  let P := directSumPresheaf fun i ↦ (G i).obj
  have hsep : ∀ {U} {S : Sieve U}, S ∈ J U → ∀ x y : DirectSum ι (fun i ↦ (G i).obj.obj (op U)),
      (∀ ⦃V⦄ (h : V ⟶ U), S h → (P.map h.op).hom x = (P.map h.op).hom y) → x = y := by
    intro U S hS x y hxy; refine DirectSum.ext fun i ↦ ?_
    have heq : mkZHom (x i) = mkZHom (y i) :=
      (((G i).property (AddCommGrpCat.of (ULift.{u} ℤ))) S hS).isSeparatedFor.ext fun _ h hSh ↦
        AddCommGrpCat.hom_ext (AddMonoidHom.ext fun n ↦ by
          have hi := congrArg (fun z : DirectSum ι _ ↦ z i) (hxy h hSh)
          change ((G i).obj.map h.op).hom (n.down • x i) = ((G i).obj.map h.op).hom (n.down • y i)
          rw [map_zsmul, map_zsmul]; exact congrArg (n.down • ·) hi)
    exact (mkZHom_one _).symm.trans ((ConcreteCategory.congr_hom heq ⟨1⟩).trans (mkZHom_one _))
  have hamalg : ∀ {U} {S : Sieve U}, S ∈ J U →
      ∀ (s : ∀ ⦃V⦄ (h : V ⟶ U), S h → DirectSum ι (fun i ↦ (G i).obj.obj (op V))),
        (∀ ⦃V W⦄ (h : V ⟶ U) (g : W ⟶ V) (hS : S h),
          (P.map g.op).hom (s h hS) = s (g ≫ h) (S.downward_closed hS g)) →
        ∃ x : DirectSum ι (fun i ↦ (G i).obj.obj (op U)),
          ∀ ⦃V⦄ (h : V ⟶ U) (hS : S h), (P.map h.op).hom x = s h hS := by
    intro U S hS s hs
    have hex : ∀ i : ι, ∃ x : (G i).obj.obj (op U),
        ∀ ⦃V⦄ (h : V ⟶ U) (hSh : S h), ((G i).obj.map h.op).hom x = s h hSh i := fun i ↦ by
      obtain ⟨φ, hφ, _⟩ := ((G i).property (AddCommGrpCat.of (ULift.{u} ℤ))) S hS
        (fun _ h hSh ↦ mkZHom (s h hSh i))
        ((Presieve.compatible_iff_sieveCompatible _).mpr fun _ _ h g hSh ↦
          AddCommGrpCat.hom_ext (AddMonoidHom.ext fun n ↦ by
            have hi := congrArg (fun z : DirectSum ι _ ↦ z i) (hs h g hSh)
            change n.down • s (g ≫ h) _ i = ((G i).obj.map g.op).hom (n.down • s h hSh i)
            rw [map_zsmul]; exact congrArg (n.down • ·) hi.symm))
      exact ⟨φ.hom ⟨1⟩, fun _ h hSh ↦ (ConcreteCategory.congr_hom (hφ h hSh) ⟨1⟩).trans
        (mkZHom_one _)⟩
    choose x hx using hex
    obtain ⟨m, W, hWS, hWcov⟩ := exists_finite_subcover_affineEtale U S hS
    classical
    let K : Finset ι := Finset.univ.biUnion fun r : ULift.{u} (Fin m) ↦
      (s (W r).hom (hWS r)).support
    have hx0 : ∀ i ∉ K, x i = 0 := fun i hi ↦ by
      have heq : mkZHom (x i) = mkZHom (0 : (G i).obj.obj (op U)) :=
        (((G i).property (AddCommGrpCat.of (ULift.{u} ℤ))) _ hWcov).isSeparatedFor.ext
          fun _ _ hW ↦ by
            rcases hW with ⟨_, g, _, ⟨r⟩, rfl⟩
            have hr0 : s (W r).hom (hWS r) i = 0 := Classical.byContradiction fun hne ↦
              hi (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, DFinsupp.mem_support_iff.mpr hne⟩)
            exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun n ↦ by
              change ((G i).obj.map (g ≫ (W r).hom).op).hom (n.down • x i) =
                ((G i).obj.map (g ≫ (W r).hom).op).hom (n.down • 0)
              rw [map_zsmul, map_zsmul, op_comp, (G i).obj.map_comp, ConcreteCategory.comp_apply,
                hx i (W r).hom (hWS r), hr0, map_zero, map_zero])
      exact (mkZHom_one _).symm.trans ((ConcreteCategory.congr_hom heq ⟨1⟩).trans (mkZHom_one _))
    let xSum : DirectSum ι (fun j ↦ (G j).obj.obj (op U)) := ∑ i ∈ K, DirectSum.of _ i (x i)
    refine ⟨xSum, fun _ h hSh ↦ DirectSum.ext fun i ↦ ?_⟩
    have hxSum : xSum i = x i := by
      dsimp only [xSum]; rw [directSum_finset_sum_apply]
      by_cases hiK : i ∈ K
      · rw [Finset.sum_eq_single i (fun j _ hj ↦ DirectSum.of_eq_of_ne j i _ hj.symm)
          (fun h ↦ (h hiK).elim), DirectSum.of_eq_same]
      · rw [Finset.sum_eq_zero (fun j hj ↦ DirectSum.of_eq_of_ne j i _ (fun h ↦ hiK (h.symm ▸ hj))),
          hx0 i hiK]
    change ((G i).obj.map h.op).hom (xSum i) = s h hSh i; rw [hxSum, hx i h hSh]
  intro E U S hS s hs
  have hs' := (Presieve.compatible_iff_sieveCompatible s).mp hs
  have he : ∀ e : E, ∃ x : DirectSum ι (fun i ↦ (G i).obj.obj (op U)),
      ∀ ⦃V⦄ (h : V ⟶ U) (hSh : S h), (P.map h.op).hom x = (s h hSh).hom e := fun e ↦
    hamalg hS (fun _ h hSh ↦ (s h hSh).hom e) fun _ _ h g hSh ↦
      (ConcreteCategory.congr_hom (hs' h g hSh) e).symm
  choose f hf using he
  refine ⟨AddCommGrpCat.ofHom
    ({ toFun := f
       map_zero' := hsep hS (f 0) 0 fun _ h hSh ↦
         (hf 0 h hSh).trans ((map_zero (s h hSh).hom).trans (map_zero (P.map h.op).hom).symm)
       map_add' := fun a b ↦ hsep hS (f (a + b)) (f a + f b) fun _ h hSh ↦
         (hf (a + b) h hSh).trans ((map_add (s h hSh).hom a b).trans
           ((map_add (P.map h.op).hom (f a) (f b)).trans
             (congrArg₂ (· + ·) (hf a h hSh) (hf b h hSh))).symm) } :
      E →+ DirectSum ι (fun i ↦ (G i).obj.obj (op U))),
    fun _ h hSh ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun e ↦ hf e h hSh),
    fun g hg ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun e ↦ hsep hS (g.hom e) (f e)
      fun _ h hSh ↦ (ConcreteCategory.congr_hom (hg h hSh) e).trans (hf e h hSh).symm)⟩

private def directSumSheaf {R : Type u} [CommRing R] {ι : Type u} [DecidableEq ι]
    (G : ι → Sheaf (AffineEtale.topology (specScheme R)) AddCommGrpCat.{u}) :
    Sheaf (AffineEtale.topology (specScheme R)) AddCommGrpCat.{u} :=
  ⟨directSumPresheaf fun i ↦ (G i).obj, directSumPresheaf_isSheaf G⟩

private def directSumSheafIn {R : Type u} [CommRing R] {ι : Type u} [DecidableEq ι]
    (G : ι → Sheaf (AffineEtale.topology (specScheme R)) AddCommGrpCat.{u}) (i : ι) :
    G i ⟶ directSumSheaf G :=
  ⟨directSumPresheafIn (fun j ↦ (G j).obj) i⟩

private def directSumSheafMap {R : Type u} [CommRing R] {ι : Type u} [DecidableEq ι]
    {A B : ι → Sheaf (AffineEtale.topology (specScheme R)) AddCommGrpCat.{u}}
    (f : ∀ i, A i ⟶ B i) : directSumSheaf A ⟶ directSumSheaf B :=
  ⟨{ app := fun U ↦ AddCommGrpCat.ofHom (DirectSum.map fun i ↦ ((f i).hom.app U).hom)
     naturality := fun U V m ↦ AddCommGrpCat.hom_ext (DirectSum.addHom_ext fun i x ↦ by
       change DirectSum.map _ (DirectSum.map _ (DirectSum.of (fun j ↦ (A j).obj.obj U) i x)) =
         DirectSum.map _ (DirectSum.map _ (DirectSum.of (fun j ↦ (A j).obj.obj U) i x))
       rw [DirectSum.map_of, DirectSum.map_of, DirectSum.map_of, DirectSum.map_of]
       exact congrArg (DirectSum.of (fun j ↦ (B j).obj.obj V) i)
         (ConcreteCategory.congr_hom ((f i).hom.naturality m) x)) }⟩

private lemma directSumSheafMap_comp_zero {R : Type u} [CommRing R] {ι : Type u} [DecidableEq ι]
    {A B C : ι → Sheaf (AffineEtale.topology (specScheme R)) AddCommGrpCat.{u}}
    (f : ∀ i, A i ⟶ B i) (g : ∀ i, B i ⟶ C i) (hfg : ∀ i, f i ≫ g i = 0) :
    directSumSheafMap f ≫ directSumSheafMap g = 0 :=
  Sheaf.hom_ext (NatTrans.ext (funext fun U ↦ AddCommGrpCat.hom_ext
    (DirectSum.addHom_ext fun i x ↦ by
      change DirectSum.map _ (DirectSum.map _ (DirectSum.of (fun j ↦ (A j).obj.obj U) i x)) = 0
      rw [DirectSum.map_of, DirectSum.map_of]
      have h0 : ((g i).hom.app U).hom (((f i).hom.app U).hom x) = 0 :=
        ConcreteCategory.congr_hom (congrArg (fun φ : A i ⟶ C i ↦ φ.hom.app U) (hfg i)) x
      change DirectSum.of (fun j ↦ (C j).obj.obj U) i _ = 0; rw [h0, map_zero])))

private def directSumSheafIsColimit {R : Type u} [CommRing R] {ι : Type u} [DecidableEq ι]
    (G : ι → Sheaf (AffineEtale.topology (specScheme R)) AddCommGrpCat.{u}) :
    IsColimit (Cofan.mk (directSumSheaf G) (directSumSheafIn G)) :=
  Cofan.IsColimit.mk (Cofan.mk (directSumSheaf G) (directSumSheafIn G))
    (fun c ↦ ⟨{
      app := fun U ↦ AddCommGrpCat.ofHom (DirectSum.toAddMonoid fun i ↦ ((c.inj i).hom.app U).hom)
      naturality := fun U V f ↦ AddCommGrpCat.hom_ext (DirectSum.addHom_ext fun i x ↦ by
        change DirectSum.toAddMonoid (fun j ↦ ((c.inj j).hom.app V).hom)
            (DirectSum.map (fun j ↦ ((G j).obj.map f).hom)
              (DirectSum.of (fun j ↦ (G j).obj.obj U) i x)) =
          (c.pt.obj.map f).hom (DirectSum.toAddMonoid (fun j ↦ ((c.inj j).hom.app U).hom)
            (DirectSum.of (fun j ↦ (G j).obj.obj U) i x))
        rw [DirectSum.map_of, DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of]
        exact ConcreteCategory.congr_hom ((c.inj i).hom.naturality f) x) }⟩)
    (fun c i ↦ Sheaf.hom_ext (NatTrans.ext (funext fun U ↦ AddCommGrpCat.hom_ext
      (AddMonoidHom.ext fun x ↦ DirectSum.toAddMonoid_of (fun j ↦ ((c.inj j).hom.app U).hom)
        i x))))
    (fun c m hm ↦ Sheaf.hom_ext (NatTrans.ext (funext fun U ↦ AddCommGrpCat.hom_ext
      (DirectSum.addHom_ext fun i x ↦ by
        change (m.hom.app U).hom (DirectSum.of (fun j ↦ (G j).obj.obj U) i x) =
          DirectSum.toAddMonoid (fun j ↦ ((c.inj j).hom.app U).hom)
            (DirectSum.of (fun j ↦ (G j).obj.obj U) i x)
        rw [DirectSum.toAddMonoid_of, ← hm i]; rfl))))

private def overRes {C : Type*} [Category.{u} C] (U : C) :
    (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ ((Over U)ᵒᵖ ⥤ AddCommGrpCat.{u}) :=
  (Functor.whiskeringLeft _ _ _).obj (Over.forget U).op

private instance overRes_preservesZeroMorphisms {C : Type*} [Category.{u} C] (U : C) :
    (overRes U).PreservesZeroMorphisms where map_zero _ _ := rfl

private def overExt {C : Type*} [Category.{u} C] (U : C) [∀ V : C, DecidableEq (V ⟶ U)] :
    ((Over U)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ (Cᵒᵖ ⥤ AddCommGrpCat.{u}) where
  obj Q :=
    { obj := fun V ↦ AddCommGrpCat.of (DirectSum (V.unop ⟶ U) fun h ↦ Q.obj (op (Over.mk h)))
      map := fun f ↦ AddCommGrpCat.ofHom (DirectSum.toAddMonoid fun h ↦
        (DirectSum.of (fun k : _ ⟶ U ↦ Q.obj (op (Over.mk k))) (f.unop ≫ h)).comp
          (Q.map (Over.homMk f.unop rfl : Over.mk (f.unop ≫ h) ⟶ Over.mk h).op).hom)
      map_id := fun V ↦ AddCommGrpCat.hom_ext (DirectSum.addHom_ext fun h x ↦ by
        change DirectSum.toAddMonoid _
            (DirectSum.of (fun k : V.unop ⟶ U ↦ Q.obj (op (Over.mk k))) h x) =
          DirectSum.of (fun k : V.unop ⟶ U ↦ Q.obj (op (Over.mk k))) h x
        rw [DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply]
        have : ∀ {k : V.unop ⟶ U} (hk : k = h),
            DirectSum.of (fun m : V.unop ⟶ U ↦ Q.obj (op (Over.mk m))) k
              ((Q.map (Over.homMk (𝟙 V.unop) (by dsimp; rw [Category.id_comp, hk]) :
                Over.mk k ⟶ Over.mk h).op).hom x) =
            DirectSum.of (fun m : V.unop ⟶ U ↦ Q.obj (op (Over.mk m))) h x := by
          rintro k rfl
          have hid : (Over.homMk (𝟙 V.unop) (Category.id_comp k) : Over.mk k ⟶ Over.mk k) =
              𝟙 (Over.mk k) := Over.OverMorphism.ext rfl
          rw [hid, op_id, Q.map_id]; rfl
        exact this (Category.id_comp h))
      map_comp := fun {V₁ V₂ V₃} f g ↦ AddCommGrpCat.hom_ext (DirectSum.addHom_ext fun h x ↦ by
        simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, AddCommGrpCat.hom_ofHom,
          DirectSum.toAddMonoid_of]
        have hcomp : ∀ {k : V₃.unop ⟶ U} (hk : k = g.unop ≫ f.unop ≫ h),
            DirectSum.of (fun m : V₃.unop ⟶ U ↦ Q.obj (op (Over.mk m))) k
              ((Q.map (Over.homMk (g.unop ≫ f.unop) (by dsimp; rw [Category.assoc, hk]) :
                Over.mk k ⟶ Over.mk h).op).hom x) =
            DirectSum.of (fun m : V₃.unop ⟶ U ↦ Q.obj (op (Over.mk m))) (g.unop ≫ f.unop ≫ h)
              ((Q.map (Over.homMk g.unop rfl :
                Over.mk (g.unop ≫ f.unop ≫ h) ⟶ Over.mk (f.unop ≫ h)).op).hom
                ((Q.map (Over.homMk f.unop rfl : Over.mk (f.unop ≫ h) ⟶ Over.mk h).op).hom x)) := by
          rintro k rfl
          have hfac : (Over.homMk (g.unop ≫ f.unop) (Category.assoc g.unop f.unop h) :
              Over.mk (g.unop ≫ f.unop ≫ h) ⟶ Over.mk h) =
              (Over.homMk g.unop rfl : Over.mk (g.unop ≫ f.unop ≫ h) ⟶ Over.mk (f.unop ≫ h)) ≫
              (Over.homMk f.unop rfl : Over.mk (f.unop ≫ h) ⟶ Over.mk h) :=
            Over.OverMorphism.ext rfl
          rw [hfac, op_comp, Q.map_comp]; rfl
        exact hcomp (Category.assoc g.unop f.unop h)) }
  map {Q₁ Q₂} α :=
    { app := fun V ↦ AddCommGrpCat.ofHom (DirectSum.map fun h ↦ (α.app (op (Over.mk h))).hom)
      naturality := fun _ W f ↦ AddCommGrpCat.hom_ext (DirectSum.addHom_ext fun h x ↦ by
        simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, AddCommGrpCat.hom_ofHom,
          DirectSum.toAddMonoid_of, DirectSum.map_of]
        exact congrArg (DirectSum.of (fun k : W.unop ⟶ U ↦ Q₂.obj (op (Over.mk k))) (f.unop ≫ h))
          (ConcreteCategory.congr_hom (α.naturality _) x)) }
  map_id _ := NatTrans.ext (funext fun _ ↦ AddCommGrpCat.hom_ext (DirectSum.addHom_ext fun _ _ ↦ by
    simp only [AddCommGrpCat.hom_ofHom, DirectSum.map_of]; rfl))
  map_comp {Q₁ _ _} _ _ := NatTrans.ext (funext fun V ↦ AddCommGrpCat.hom_ext
    (DirectSum.addHom_ext fun h x ↦ by
      change DirectSum.map _ (DirectSum.of (fun k : V.unop ⟶ U ↦ Q₁.obj (op (Over.mk k))) h x) =
        DirectSum.map _ (DirectSum.map _
          (DirectSum.of (fun k : V.unop ⟶ U ↦ Q₁.obj (op (Over.mk k))) h x))
      rw [DirectSum.map_of, DirectSum.map_of, DirectSum.map_of]; rfl))

private lemma injective_overRes {C : Type*} [Category.{u} C] (U : C)
    (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) [Injective P] : Injective ((overRes U).obj P) := by
  classical
  have hadj : overExt U ⊣ overRes U := Adjunction.mkOfHomEquiv
    { homEquiv := fun Q R ↦
        { toFun := fun φ ↦
            { app := fun X ↦ AddCommGrpCat.ofHom (DirectSum.of (fun h : X.unop.left ⟶ U ↦
                Q.obj (op (Over.mk h))) X.unop.hom) ≫ φ.app (op X.unop.left)
              naturality := fun X Y f ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ by
                have hnat := ConcreteCategory.congr_hom (φ.naturality f.unop.left.op)
                  (DirectSum.of (fun h : X.unop.left ⟶ U ↦ Q.obj (op (Over.mk h))) X.unop.hom x)
                have hstep : ∀ {k : Y.unop.left ⟶ U} (hk : k = f.unop.left ≫ X.unop.hom),
                    (((overExt U).obj Q).map f.unop.left.op).hom (DirectSum.of
                      (fun h : X.unop.left ⟶ U ↦ Q.obj (op (Over.mk h))) X.unop.hom x) =
                    DirectSum.of (fun h : Y.unop.left ⟶ U ↦ Q.obj (op (Over.mk h))) k
                      ((Q.map (Over.homMk f.unop.left hk.symm :
                        Over.mk k ⟶ Over.mk X.unop.hom).op).hom x) := by
                  rintro k rfl
                  exact DirectSum.toAddMonoid_of (fun m : X.unop.left ⟶ U ↦ (DirectSum.of
                    (fun l : Y.unop.left ⟶ U ↦ Q.obj (op (Over.mk l))) (f.unop.left ≫ m)).comp
                    (Q.map (Over.homMk f.unop.left rfl :
                      Over.mk (f.unop.left ≫ m) ⟶ Over.mk m).op).hom) X.unop.hom x
                have hfeq : (Over.homMk f.unop.left (Over.w f.unop).symm.symm :
                    Over.mk Y.unop.hom ⟶ Over.mk X.unop.hom) = f.unop := Over.OverMorphism.ext rfl
                have hnat' : (R.map f.unop.left.op).hom ((φ.app (op X.unop.left)).hom
                    (DirectSum.of (fun h : X.unop.left ⟶ U ↦ Q.obj (op (Over.mk h))) X.unop.hom x))
                    = (φ.app (op Y.unop.left)).hom ((((overExt U).obj Q).map f.unop.left.op).hom
                      (DirectSum.of (fun h : X.unop.left ⟶ U ↦ Q.obj (op (Over.mk h)))
                        X.unop.hom x)) := hnat.symm
                change (φ.app (op Y.unop.left)).hom (DirectSum.of (fun h : Y.unop.left ⟶ U ↦
                  Q.obj (op (Over.mk h))) Y.unop.hom ((Q.map f).hom x)) =
                  (R.map f.unop.left.op).hom ((φ.app (op X.unop.left)).hom (DirectSum.of
                    (fun h : X.unop.left ⟶ U ↦ Q.obj (op (Over.mk h))) X.unop.hom x))
                rw [hnat', hstep (Over.w f.unop).symm, hfeq]; rfl) }
          invFun := fun ψ ↦
            { app := fun _ ↦ AddCommGrpCat.ofHom (DirectSum.toAddMonoid fun h ↦
                (ψ.app (op (Over.mk h))).hom)
              naturality := fun V W f ↦ AddCommGrpCat.hom_ext (DirectSum.addHom_ext fun h x ↦ by
                have ha := DirectSum.toAddMonoid_of (fun k : V.unop ⟶ U ↦
                  (DirectSum.of (fun m : W.unop ⟶ U ↦ Q.obj (op (Over.mk m))) (f.unop ≫ k)).comp
                    (Q.map (Over.homMk f.unop rfl : Over.mk (f.unop ≫ k) ⟶ Over.mk k).op).hom) h x
                let φW : ∀ k : W.unop ⟶ U, Q.obj (op (Over.mk k)) →+ R.obj W :=
                  fun k ↦ (ψ.app (op (Over.mk k))).hom
                let φV : ∀ k : V.unop ⟶ U, Q.obj (op (Over.mk k)) →+ R.obj V :=
                  fun k ↦ (ψ.app (op (Over.mk k))).hom
                have hb := DirectSum.toAddMonoid_of φW (f.unop ≫ h)
                  ((Q.map (Over.homMk f.unop rfl : Over.mk (f.unop ≫ h) ⟶ Over.mk h).op).hom x)
                have h2 := DirectSum.toAddMonoid_of φV h x
                exact ((congrArg _ ha).trans hb).trans
                  ((ConcreteCategory.congr_hom (ψ.naturality (Over.homMk f.unop rfl :
                    Over.mk (f.unop ≫ h) ⟶ Over.mk h).op) x).trans
                    (congrArg (R.map f).hom h2.symm))) }
          left_inv := fun φ ↦ NatTrans.ext (funext fun V ↦ AddCommGrpCat.hom_ext
            (DirectSum.addHom_ext fun h x ↦ DirectSum.toAddMonoid_of (fun k : V.unop ⟶ U ↦
              (AddCommGrpCat.ofHom (DirectSum.of (fun m : V.unop ⟶ U ↦ Q.obj (op (Over.mk m))) k)
                ≫ φ.app (op V.unop)).hom) h x))
          right_inv := fun ψ ↦ NatTrans.ext (funext fun X ↦ by
            rcases X with ⟨⟨L, ⟨⟨⟩⟩, f⟩⟩
            let φ : ∀ k : L ⟶ U, (Q.obj (op (Over.mk k)) : Type u) →+ (R.obj (op L) : Type u) :=
              fun k ↦ (ψ.app (op (Over.mk k))).hom
            exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦
              DirectSum.toAddMonoid_of φ f x)) }
      homEquiv_naturality_left_symm := fun {Q₁ Q₂ R} f g ↦ NatTrans.ext (funext fun V ↦
        AddCommGrpCat.hom_ext (DirectSum.addHom_ext fun h x ↦ by
          have ha := DirectSum.map_of (fun k : V.unop ⟶ U ↦ (f.app (op (Over.mk k))).hom) h x
          let φ₂ : ∀ k : V.unop ⟶ U, (Q₂.obj (op (Over.mk k)) : Type u) →+ (R.obj V : Type u) :=
            fun k ↦ (g.app (op (Over.mk k))).hom
          let φ₁ : ∀ k : V.unop ⟶ U, (Q₁.obj (op (Over.mk k)) : Type u) →+ (R.obj V : Type u) :=
            fun k ↦ ((f ≫ g).app (op (Over.mk k))).hom
          have hb := DirectSum.toAddMonoid_of φ₂ h ((f.app (op (Over.mk h))).hom x)
          have hc := DirectSum.toAddMonoid_of φ₁ h x
          exact (congrArg _ ha).trans (hb.trans hc.symm)))
      homEquiv_naturality_right := fun _ _ ↦ NatTrans.ext (funext fun _ ↦
        AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl)) }
  have _ : (overExt U).PreservesMonomorphisms := ⟨fun {_ _} f _ ↦
    (NatTrans.mono_iff_mono_app _).mpr fun V ↦ (AddCommGrpCat.mono_iff_injective _).mpr
      fun _ _ hab ↦ DirectSum.ext fun h ↦ (AddCommGrpCat.mono_iff_injective _).mp
        ((NatTrans.mono_iff_mono_app f).mp inferInstance (op (Over.mk h)))
        (congrArg (fun z : DirectSum (V.unop ⟶ U) _ ↦ z h) hab)⟩
  exact hadj.map_injective P inferInstance

private abbrev cechPi {C : Type*} [Category.{u} C] {J : Type u} (W : J → C)
    (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) [HasFiniteProducts C]
    (n : ℕ) (a : Fin (n + 1) → J) :
    ((cechComplexFunctor W).obj P).X n ⟶
      P.obj (op ((unop ((Functor.rightOp (FormalCoproduct.mk J W).cech).obj ⟨n⟩)).obj a)) :=
  Pi.π (fun b : Fin (n + 1) → J ↦
    P.obj (op ((unop ((Functor.rightOp (FormalCoproduct.mk J W).cech).obj ⟨n⟩)).obj b))) a

private def CechAcyclic {R : Type u} [CommRing R]
    (F : Sheaf (AffineEtale.topology (specScheme R)) AddCommGrpCat.{u}) : Prop :=
  ∀ (U : (specScheme R).AffineEtale) (m : ℕ) (W : ULift.{u} (Fin m) → Over U)
    (_hW : Sieve.ofArrows (fun r ↦ (W r).left) (fun r ↦ (W r).hom) ∈
      AffineEtale.topology (specScheme R) U)
    [HasFiniteProducts (Over U)]
    [∀ n (a : Fin (n + 1) → ULift.{u} (Fin m)), HasProduct fun j ↦ W (a j)]
    [∀ n, HasProduct fun a : Fin (n + 1) → ULift.{u} (Fin m) ↦
      ((overRes U).obj F.obj).obj (op (∏ᶜ fun j ↦ W (a j)))],
    QuasiIso (cechAugmentation W (Over.mkIdTerminal (X := U)) ((overRes U).obj F.obj))

private lemma quasiIsoAt_zero_of_sheaf {R : Type u} [CommRing R]
    (F : Sheaf (AffineEtale.topology (specScheme R)) AddCommGrpCat.{u})
    (U : (specScheme R).AffineEtale) (m : ℕ) (W : ULift.{u} (Fin m) → Over U)
    (hW : Sieve.ofArrows (fun r ↦ (W r).left) (fun r ↦ (W r).hom) ∈
      AffineEtale.topology (specScheme R) U) :
    ∀ E : AddCommGrpCat.{u}ᵒᵖ,
      (Presieve.ofArrows W fun r ↦ (Over.mkIdTerminal (X := U)).from (W r)).IsSheafFor
        ((overRes U).obj F.obj ⋙ coyoneda.obj E) := by
  rintro ⟨E⟩ s hs
  have hS := F.property E (Sieve.ofArrows (fun r ↦ (W r).left) (fun r ↦ (W r).hom)) hW
  rw [← Presieve.isSheafFor_iff_generate] at hS
  have hhr {V : (specScheme R).AffineEtale} {f : V ⟶ U}
      (hf : Presieve.ofArrows (fun r ↦ (W r).left) (fun r ↦ (W r).hom) f) :
      ∃ r : ULift.{u} (Fin m), W r = Over.mk f := by rcases hf with ⟨r⟩; exact ⟨r, rfl⟩
  let fam : Presieve.FamilyOfElements (F.obj ⋙ coyoneda.obj (op E))
      (Presieve.ofArrows (fun r ↦ (W r).left) (fun r ↦ (W r).hom)) := fun _ _ hf ↦
    let r := Classical.choose (hhr hf)
    s ((Over.mkIdTerminal (X := U)).from (W r)) ⟨r⟩ ≫
      F.obj.map (eqToHom (congrArg (fun X : Over U ↦ op X.left) (Classical.choose_spec (hhr hf))))
  have hmap : ∀ {X Y : Over U} (hXY : X = Y), F.obj.map (eqToHom hXY.symm : Y ⟶ X).left.op =
      F.obj.map (eqToHom (congrArg (fun Z : Over U ↦ op Z.left) hXY)) := by rintro _ _ rfl; simp
  have hfam (r : ULift.{u} (Fin m)) : fam (W r).hom ⟨r⟩ =
      s ((Over.mkIdTerminal (X := U)).from (W r)) ⟨r⟩ := by
    dsimp only [fam]
    have hEq := Classical.choose_spec (hhr (Presieve.ofArrows.mk r))
    set r' := Classical.choose (hhr (Presieve.ofArrows.mk r))
    have hc := hs (eqToHom hEq.symm : W r ⟶ W r') (𝟙 (W r)) ⟨r'⟩ ⟨r⟩
      (Over.OverMorphism.ext (by simp))
    have hc' : s ((Over.mkIdTerminal (X := U)).from (W r')) ⟨r'⟩ ≫
        F.obj.map (eqToHom hEq.symm : W r ⟶ W r').left.op =
        s ((Over.mkIdTerminal (X := U)).from (W r)) ⟨r⟩ := by
      have h1 : s ((Over.mkIdTerminal (X := U)).from (W r')) ⟨r'⟩ ≫
          F.obj.map (eqToHom hEq.symm : W r ⟶ W r').left.op =
          s ((Over.mkIdTerminal (X := U)).from (W r)) ⟨r⟩ ≫ F.obj.map (𝟙 (op (W r).left)) := hc
      exact h1.trans ((congrArg (s ((Over.mkIdTerminal (X := U)).from (W r)) ⟨r⟩ ≫ ·)
        (F.obj.map_id (op (W r).left))).trans (Category.comp_id _))
    exact (congrArg (s ((Over.mkIdTerminal (X := U)).from (W r')) ⟨r'⟩ ≫ ·) (hmap hEq).symm).trans
      hc'
  obtain ⟨t, ht, huniq⟩ := hS fam (fun _ _ _ g₁ g₂ _ _ hf₁ hf₂ hcomm ↦ by
    rcases hf₁ with ⟨r₁⟩; rcases hf₂ with ⟨r₂⟩; rw [hfam r₁, hfam r₂]
    let Z' : Over U := Over.mk (g₁ ≫ (W r₁).hom)
    exact hs (Over.homMk g₁ rfl : Z' ⟶ W r₁)
      (Over.homMk g₂ hcomm.symm : Z' ⟶ W r₂) ⟨r₁⟩ ⟨r₂⟩ (Over.OverMorphism.ext (by simp)))
  refine ⟨t, fun _ _ hf ↦ by
    rcases hf with ⟨r⟩
    change t ≫ F.obj.map ((Over.mkIdTerminal (X := U)).from (W r)).left.op = _
    rw [overMkIdTerminal_from_left]; exact (ht _ ⟨r⟩).trans (hfam r),
    fun t' ht' ↦ huniq t' fun _ _ hf ↦ ?_⟩
  rcases hf with ⟨r⟩
  have h1 : t' ≫ F.obj.map ((Over.mkIdTerminal (X := U)).from (W r)).left.op = _ :=
    ht' ((Over.mkIdTerminal (X := U)).from (W r)) ⟨r⟩
  rw [overMkIdTerminal_from_left] at h1; exact h1.trans (hfam r).symm

private lemma cechAcyclic_of_injective {R : Type u} [CommRing R]
    (I : Sheaf (AffineEtale.topology (specScheme R)) AddCommGrpCat.{u}) [Injective I] :
    CechAcyclic I := by
  intro U m W hW _ _ _
  have _ : Injective I.obj :=
    (sheafificationAdjunction (AffineEtale.topology (specScheme R)) AddCommGrpCat.{u}).map_injective
      I inferInstance
  have _ : Injective ((overRes U).obj I.obj) := injective_overRes U I.obj
  exact (quasiIso_cechAugmentation_iff W (Over.mkIdTerminal (X := U)) ((overRes U).obj I.obj)).mpr
    ⟨quasiIsoAt_zero_of_sheaf I U m W hW,
      fun n ↦ exactAt_cechComplexFunctor_obj_of_injective W ((overRes U).obj I.obj) n⟩

private lemma cechAcyclic_directSumSheaf {R : Type u} [CommRing R] {ι : Type u} [DecidableEq ι]
    (I : ι → Sheaf (AffineEtale.topology (specScheme R)) AddCommGrpCat.{u})
    [∀ i, Injective (I i)] : CechAcyclic (directSumSheaf I) := by
  classical
  intro U m W hW _ _ _
  let D := (overRes U).obj (directSumSheaf I).obj
  let CD := (cechComplexFunctor W).obj D
  let πD := cechPi W D
  let πI (i : ι) := cechPi W ((overRes U).obj (I i).obj)
  refine (quasiIso_cechAugmentation_iff W (Over.mkIdTerminal (X := U)) D).mpr
    ⟨quasiIsoAt_zero_of_sheaf _ U m W hW, fun n ↦ ?_⟩
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp),
    ShortComplex.ab_exact_iff_function_exact]
  intro c
  refine ⟨fun hc ↦ ?_, fun ⟨b, hb⟩ ↦ by
    rw [← hb]; exact ConcreteCategory.congr_hom (CD.d_comp_d n (n + 1) (n + 2)) b⟩
  let d0 := CD.d n (n + 1)
  let K : Finset ι := Finset.univ.biUnion fun a : Fin (n + 2) → ULift.{u} (Fin m) ↦
    ((πD (n + 1) a).hom c).support
  have hcoord : ∀ i ∈ K, ∃ b : ((cechComplexFunctor W).obj ((overRes U).obj (I i).obj)).X n,
      (((cechComplexFunctor W).obj ((overRes U).obj (I i).obj)).d n (n + 1)).hom b =
        (Pi.lift (fun a : Fin (n + 2) → ULift.{u} (Fin m) ↦
          πD (n + 1) a ≫ AddCommGrpCat.ofHom (DirectSum.component ℤ ι _ i).toAddMonoidHom) :
          _ ⟶ ((cechComplexFunctor W).obj ((overRes U).obj (I i).obj)).X (n + 1)).hom c := by
    intro i _
    have _ : Injective (I i).obj := (sheafificationAdjunction (AffineEtale.topology (specScheme R))
      AddCommGrpCat.{u}).map_injective (I i) inferInstance
    have _ : Injective ((overRes U).obj (I i).obj) := injective_overRes U (I i).obj
    have hex := exactAt_cechComplexFunctor_obj_of_injective W ((overRes U).obj (I i).obj) n
    rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp),
      ShortComplex.ab_exact_iff_function_exact] at hex
    let proj : D ⟶ (overRes U).obj (I i).obj :=
      { app := fun _ ↦ AddCommGrpCat.ofHom (DirectSum.component ℤ ι _ i).toAddMonoidHom
        naturality := fun X _ f ↦ AddCommGrpCat.hom_ext (DirectSum.addHom_ext fun j x ↦ by
          change (DirectSum.map (fun k ↦ ((I k).obj.map f.unop.left.op).hom)
              (DirectSum.of (fun k ↦ (I k).obj.obj (op X.unop.left)) j x)) i =
            ((I i).obj.map f.unop.left.op).hom
              ((DirectSum.of (fun k ↦ (I k).obj.obj (op X.unop.left)) j x) i)
          rw [DirectSum.map_of]
          by_cases hji : j = i
          · subst hji; rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
          · rw [DirectSum.of_eq_of_ne j i _ (Ne.symm hji),
              DirectSum.of_eq_of_ne j i _ (Ne.symm hji), map_zero]) }
    let ci := (((cechComplexFunctor W).map proj).f (n + 1)).hom c
    have hci : (((cechComplexFunctor W).obj ((overRes U).obj (I i).obj)).d (n + 1) (n + 2)).hom
        ci = 0 := by
      change (CD.d (n + 1) (n + 2)).hom c = 0 at hc
      dsimp only [ci]
      rw [← ConcreteCategory.comp_apply, ((cechComplexFunctor W).map proj).comm (n + 1) (n + 2),
        ConcreteCategory.comp_apply, hc, map_zero]
    obtain ⟨b, hb⟩ := (hex ci).mp hci
    refine ⟨b, hb.trans (ConcreteCategory.congr_hom (by
      apply Pi.hom_ext; intro a
      refine (cechComplexFunctor_map_f_π W _ proj (n + 1) a).trans ?_
      exact (Pi.lift_comp_π (fun b : Fin (n + 2) → ULift.{u} (Fin m) ↦
        πD (n + 1) b ≫ AddCommGrpCat.ofHom (DirectSum.component ℤ ι _ i).toAddMonoidHom) a).symm)
      c)⟩
  choose b hb using hcoord
  let bTot : CD.X n := (Pi.lift fun a : Fin (n + 1) → ULift.{u} (Fin m) ↦
    mkZHom (∑ i : K, DirectSum.of _ i.1 ((πI i.1 n a).hom (b i.1 i.2))) :
    AddCommGrpCat.of (ULift.{u} ℤ) ⟶ _).hom ⟨1⟩
  refine ⟨bTot, ?_⟩
  have hpi (a : Fin (n + 2) → ULift.{u} (Fin m)) :
      (πD (n + 1) a).hom (d0.hom bTot) = (πD (n + 1) a).hom c := by
    let cA : DirectSum ι fun k ↦ (I k).obj.obj _ := (πD (n + 1) a).hom c
    let dA : DirectSum ι fun k ↦ (I k).obj.obj _ := (πD (n + 1) a).hom (d0.hom bTot)
    let bJ (j : Fin (n + 2)) : DirectSum ι fun k ↦ (I k).obj.obj _ :=
      (πD n (a ∘ j.succAbove)).hom bTot
    change dA = cA; refine DirectSum.ext fun i ↦ ?_
    have hd := ConcreteCategory.congr_hom (cechComplexFunctor_obj_d_comp_π W D n a) bTot
    have hd_i := ConcreteCategory.congr_hom
      (cechComplexFunctor_obj_d_comp_π W ((overRes U).obj (I i).obj) n a)
    have hbt_eq (j : Fin (n + 2)) : bJ j = ∑ t : K, DirectSum.of _ t.1
        ((πI t.1 n (a ∘ j.succAbove)).hom (b t.1 t.2)) := by
      have hlp : (Pi.lift (fun a' : Fin (n + 1) → ULift.{u} (Fin m) ↦
          mkZHom (∑ t : K, DirectSum.of _ t.1 ((πI t.1 n a').hom (b t.1 t.2)))) ≫
          πD n (a ∘ j.succAbove)) = mkZHom _ := Pi.lift_comp_π _ _
      exact (ConcreteCategory.congr_hom hlp ⟨1⟩).trans (mkZHom_one _)
    have hdAi : dA i = ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
        (((I i).obj.map (Pi.lift fun x : Fin (n + 1) ↦
          Pi.π (fun k : Fin (n + 2) ↦ W (a k)) (j.succAbove x)).left.op).hom (bJ j i)) := by
      have h1 : dA = (∑ m_1 : Fin (n + 2), (-1 : ℤ) ^ (m_1 : ℕ) •
          (πD n (a ∘ m_1.succAbove) ≫ D.map (Pi.lift fun x : Fin (n + 1) ↦
            Pi.π (fun k : Fin (n + 2) ↦ W (a k)) (m_1.succAbove x)).op)).hom bTot := hd
      rw [h1, addCommGrp_finset_sum_apply]
      refine (directSum_finset_sum_apply Finset.univ (fun m_1 : Fin (n + 2) ↦
        (((-1 : ℤ) ^ (m_1 : ℕ) • (πD n (a ∘ m_1.succAbove) ≫ D.map (Pi.lift fun x : Fin (n + 1) ↦
          Pi.π (fun k : Fin (n + 2) ↦ W (a k)) (m_1.succAbove x)).op)).hom bTot :
          DirectSum ι fun k ↦ (I k).obj.obj _)) i).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [AddCommGrpCat.hom_zsmul, AddMonoidHom.smul_apply]
      exact DFinsupp.smul_apply ((-1 : ℤ) ^ (j : ℕ))
        (((πD n (a ∘ j.succAbove) ≫ D.map (Pi.lift fun x : Fin (n + 1) ↦
          Pi.π (fun k : Fin (n + 2) ↦ W (a k)) (j.succAbove x)).op).hom bTot :
          DirectSum ι fun k ↦ (I k).obj.obj _)) i
    by_cases hiK : i ∈ K
    · have hbi := congrArg (πI i (n + 1) a).hom (hb i hiK)
      have hlp_i : (Pi.lift (fun b : Fin (n + 2) → ULift.{u} (Fin m) ↦
          πD (n + 1) b ≫ AddCommGrpCat.ofHom (DirectSum.component ℤ ι _ i).toAddMonoidHom) ≫
          πI i (n + 1) a) =
          πD (n + 1) a ≫ AddCommGrpCat.ofHom (DirectSum.component ℤ ι _ i).toAddMonoidHom :=
        Pi.lift_comp_π _ _
      have hbi' : (πI i (n + 1) a).hom ((((cechComplexFunctor W).obj
          ((overRes U).obj (I i).obj)).d n (n + 1)).hom (b i hiK)) = cA i :=
        hbi.trans (ConcreteCategory.congr_hom hlp_i c)
      have h2 : (πI i (n + 1) a).hom ((((cechComplexFunctor W).obj
          ((overRes U).obj (I i).obj)).d n (n + 1)).hom (b i hiK)) =
          (∑ m_1 : Fin (n + 2), (-1 : ℤ) ^ (m_1 : ℕ) •
            (πI i n (a ∘ m_1.succAbove) ≫ ((overRes U).obj (I i).obj).map (Pi.lift fun x :
              Fin (n + 1) ↦ Pi.π (fun k : Fin (n + 2) ↦ W (a k)) (m_1.succAbove x)).op)).hom
              (b i hiK) :=
        hd_i (b i hiK)
      rw [hdAi, ← hbi', h2, addCommGrp_finset_sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [AddCommGrpCat.hom_zsmul, AddMonoidHom.smul_apply]
      refine congrArg _ (congrArg _ ?_)
      rw [hbt_eq j, directSum_finset_sum_apply, Finset.sum_eq_single ⟨i, hiK⟩ (fun t _ ht ↦
        DirectSum.of_eq_of_ne t.1 i _ (fun h ↦ ht (Subtype.ext h.symm)))
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      exact DirectSum.of_eq_same i _
    · have hc0 : cA i = 0 := Classical.byContradiction fun hne ↦ hiK (Finset.mem_biUnion.mpr
        ⟨a, Finset.mem_univ a, DFinsupp.mem_support_iff.mpr hne⟩)
      rw [hdAi, hc0]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hb0 : bJ j i = 0 := by
        rw [hbt_eq j, directSum_finset_sum_apply]
        exact Finset.sum_eq_zero fun t _ ↦
          DirectSum.of_eq_of_ne t.1 i _ (fun h ↦ hiK (h.symm ▸ t.2))
      rw [hb0]; exact (congrArg ((-1 : ℤ) ^ (j : ℕ) • ·) (map_zero _)).trans (smul_zero _)
  exact addCommGrpPiExt hpi

private lemma subsingleton_H'_one_of_cechAcyclic {R : Type u} [CommRing R]
    (F : Sheaf (AffineEtale.topology (specScheme R)) AddCommGrpCat.{u}) (hF : CechAcyclic F)
    (U : (specScheme R).AffineEtale) : Subsingleton (F.H' 1 U) := by
  classical
  let J := AffineEtale.topology (specScheme R)
  let ιE : F ⟶ Injective.under F := Injective.ι F
  let S : ShortComplex (Sheaf J AddCommGrpCat.{u}) :=
    ShortComplex.mk ιE (cokernel.π ιE) (cokernel.condition ιE)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel ιE)) inferInstance inferInstance
  refine Sheaf.H'.subsingleton_X₁_one hS U (fun k ↦ ?_)
    (subsingleton_H'_succ_of_injective J (Injective.under F) 0 U)
  have _ : Epi S.g := hS.epi_g
  have _ : Presheaf.IsLocallySurjective J S.g.hom := epi_isLocallySurjective_ab J S.g
  let idx := { p : Σ V : (specScheme R).AffineEtale, V ⟶ U //
    ∃ e : S.X₂.obj.obj (op p.1), (S.g.hom.app (op p.1)).hom e = (S.X₃.obj.map p.2.op).hom k }
  have hcov : Sieve.ofArrows (fun p : idx ↦ p.1.1) (fun p : idx ↦ p.1.2) ∈ J U :=
    GrothendieckTopology.superset_covering J (fun V h hh ↦ by
      rcases hh with ⟨e, he⟩
      exact ⟨V, 𝟙 V, h, Presieve.ofArrows.mk (⟨⟨V, h⟩, ⟨e, he⟩⟩ : idx), Category.id_comp h⟩)
      (Presheaf.imageSieve_mem J S.g.hom k)
  obtain ⟨m, W, hWS, hWcov⟩ := exists_finite_subcover_affineEtale U _ hcov
  have hlift : ∀ r : ULift.{u} (Fin m), ∃ e : S.X₂.obj.obj (op (W r).left),
      (S.g.hom.app (op (W r).left)).hom e = (S.X₃.obj.map (W r).hom.op).hom k := fun r ↦ by
    rcases hWS r with ⟨_, g, _, ⟨p⟩, hcomp⟩; obtain ⟨eZ, heZ⟩ := p.2
    refine ⟨(S.X₂.obj.map g.op).hom eZ, ?_⟩
    have hnat := ConcreteCategory.congr_hom (S.g.hom.naturality g.op) eZ
    change (S.g.hom.app (op (W r).left)).hom ((S.X₂.obj.map g.op).hom eZ) =
      (S.X₃.obj.map g.op).hom ((S.g.hom.app (op p.1.1)).hom eZ) at hnat
    rw [hnat, heZ, ← ConcreteCategory.comp_apply, ← S.X₃.obj.map_comp, ← op_comp, hcomp]
  choose e he using hlift
  have _ : HasBinaryProducts (Over U) :=
    CategoryTheory.Over.ConstructProducts.over_binaryProduct_of_pullback
  have _ : HasTerminal (Over U) := CategoryTheory.Over.over_hasTerminal U
  have _ : HasFiniteProducts (Over U) := hasFiniteProducts_of_has_binary_and_terminal
  let PF := (overRes U).obj F.obj; let P₂ := (overRes U).obj S.X₂.obj
  let P₃ := (overRes U).obj S.X₃.obj
  let CF := (cechComplexFunctor W).obj PF; let C₂ := (cechComplexFunctor W).obj P₂
  let C₃ := (cechComplexFunctor W).obj P₃
  let πF := cechPi W PF; let π₂ := cechPi W P₂; let π₃ := cechPi W P₃
  let mf := (cechComplexFunctor W).map ((overRes U).map S.f.hom)
  let mg := (cechComplexFunctor W).map ((overRes U).map S.g.hom)
  let aug₃ := cechAugmentation W (Over.mkIdTerminal (X := U)) P₃
  let e0 : C₂.X 0 := (Pi.lift fun a : Fin 1 → ULift.{u} (Fin m) ↦
    mkZHom ((S.X₂.obj.map (Pi.π (fun j : Fin 1 ↦ W (a j)) 0).left.op).hom (e (a 0))) :
    AddCommGrpCat.of (ULift.{u} ℤ) ⟶ _).hom ⟨1⟩
  let q2 := (C₂.d 0 1).hom e0
  have hg0 : (mg.f 0).hom e0 = (aug₃.f 0).hom k := by
    refine addCommGrpPiExt fun a ↦ ?_
    have hL := ConcreteCategory.congr_hom
      (cechComplexFunctor_map_f_π W P₂ ((overRes U).map S.g.hom) 0 a) e0
    have hR := ConcreteCategory.congr_hom
      (cechAugmentation_f_zero_comp_π W (Over.mkIdTerminal (X := U)) P₃ a) k
    change (π₃ 0 a).hom ((mg.f 0).hom e0) = (S.g.hom.app _).hom ((π₂ 0 a).hom e0) at hL
    change (π₃ 0 a).hom ((aug₃.f 0).hom k) = _ at hR
    have he0a : (π₂ 0 a).hom e0 =
        (S.X₂.obj.map (Pi.π (fun j : Fin 1 ↦ W (a j)) 0).left.op).hom (e (a 0)) := by
      have hlp : (Pi.lift (fun b : Fin 1 → ULift.{u} (Fin m) ↦
          mkZHom ((S.X₂.obj.map (Pi.π (fun j : Fin 1 ↦ W (b j)) 0).left.op).hom (e (b 0)))) ≫
          π₂ 0 a) = mkZHom _ := Pi.lift_comp_π _ _
      exact (ConcreteCategory.congr_hom hlp ⟨1⟩).trans (mkZHom_one _)
    have hnat := ConcreteCategory.congr_hom
      (S.g.hom.naturality (Pi.π (fun j : Fin 1 ↦ W (a j)) 0).left.op) (e (a 0))
    change (S.g.hom.app _).hom ((S.X₂.obj.map _).hom (e (a 0))) =
      (S.X₃.obj.map _).hom ((S.g.hom.app _).hom (e (a 0))) at hnat
    have hcomp := ConcreteCategory.congr_hom (S.X₃.obj.map_comp (W (a 0)).hom.op
      (Pi.π (fun j : Fin 1 ↦ W (a j)) 0).left.op) k
    rw [← op_comp, Over.w (Pi.π (fun j : Fin 1 ↦ W (a j)) 0)] at hcomp
    have hfin : (S.X₃.obj.map (∏ᶜ fun j : Fin 1 ↦ W (a j)).hom.op).hom k =
        (S.X₃.obj.map ((Over.mkIdTerminal (X := U)).from
          (∏ᶜ fun j : Fin 1 ↦ W (a j))).left.op).hom k := by rw [overMkIdTerminal_from_left]
    exact hL.trans ((congrArg _ he0a).trans (hnat.trans ((congrArg _ (he (a 0))).trans
      (hcomp.symm.trans (hfin.trans hR.symm)))))
  have hq2_zero : (mg.f 1).hom q2 = 0 := by
    have hcomm := ConcreteCategory.congr_hom (mg.comm 0 1) e0
    simp only [ConcreteCategory.comp_apply] at hcomm; rw [← hcomm, hg0]
    have haug := ConcreteCategory.congr_hom (aug₃.comm 0 1) k
    have hd0 : ((CochainComplex.single₀ AddCommGrpCat.{u}).obj
        (P₃.obj (op (Over.mk (𝟙 U))))).d 0 1 = 0 := rfl
    change (C₃.d 0 1).hom ((aug₃.f 0).hom k) =
      (aug₃.f 1).hom ((((CochainComplex.single₀ AddCommGrpCat.{u}).obj _).d 0 1).hom k) at haug
    rw [haug, hd0, AddCommGrpCat.hom_zero]; exact map_zero _
  have hker_ex : ∀ a : Fin 2 → ULift.{u} (Fin m),
      ∃ q : F.obj.obj (op (∏ᶜ fun j : Fin 2 ↦ W (a j)).left),
        (S.f.hom.app (op (∏ᶜ fun j : Fin 2 ↦ W (a j)).left)).hom q = (π₂ 1 a).hom q2 := fun a ↦ by
    have hex0 := hS.exact.map_of_mono_of_preservesKernel
      (sheafToPresheaf J AddCommGrpCat.{u} ⋙ (CategoryTheory.evaluation _ _).obj
        (op (∏ᶜ fun j : Fin 2 ↦ W (a j)).left)) inferInstance inferInstance
    rw [ShortComplex.ab_exact_iff_function_exact] at hex0
    refine (hex0 _).mp ?_
    have hpi := ConcreteCategory.congr_hom
      (cechComplexFunctor_map_f_π W P₂ ((overRes U).map S.g.hom) 1 a) q2
    change (π₃ 1 a).hom ((mg.f 1).hom q2) = (S.g.hom.app _).hom ((π₂ 1 a).hom q2) at hpi
    exact hpi.symm.trans ((congrArg (π₃ 1 a).hom hq2_zero).trans (map_zero _))
  choose qF hqF using hker_ex
  let q1 : CF.X 1 := (Pi.lift fun a : Fin 2 → ULift.{u} (Fin m) ↦ mkZHom (qF a) :
    AddCommGrpCat.of (ULift.{u} ℤ) ⟶ _).hom ⟨1⟩
  have hq1_map : (mf.f 1).hom q1 = q2 := addCommGrpPiExt fun a ↦ by
    have hpi := ConcreteCategory.congr_hom
      (cechComplexFunctor_map_f_π W PF ((overRes U).map S.f.hom) 1 a) q1
    change (π₂ 1 a).hom ((mf.f 1).hom q1) = (S.f.hom.app _).hom ((πF 1 a).hom q1) at hpi
    have hq1a : (πF 1 a).hom q1 = qF a := by
      have hlp : (Pi.lift (fun b : Fin 2 → ULift.{u} (Fin m) ↦ mkZHom (qF b)) ≫ πF 1 a) =
          mkZHom (qF a) := Pi.lift_comp_π _ _
      exact (ConcreteCategory.congr_hom hlp ⟨1⟩).trans (mkZHom_one _)
    exact hpi.trans ((congrArg _ hq1a).trans (hqF a))
  have hq1_cocyc : (CF.d 1 2).hom q1 = 0 := by
    have hmono : Function.Injective (mf.f 2).hom := fun x y hxy ↦ addCommGrpPiExt fun a ↦ by
      have h1 := ConcreteCategory.congr_hom
        (cechComplexFunctor_map_f_π W PF ((overRes U).map S.f.hom) 2 a) x
      have h2 := ConcreteCategory.congr_hom
        (cechComplexFunctor_map_f_π W PF ((overRes U).map S.f.hom) 2 a) y
      change (π₂ 2 a).hom ((mf.f 2).hom x) = (S.f.hom.app _).hom ((πF 2 a).hom x) at h1
      change (π₂ 2 a).hom ((mf.f 2).hom y) = (S.f.hom.app _).hom ((πF 2 a).hom y) at h2
      have hmi := (AddCommGrpCat.mono_iff_injective _).mp
        (sheaf_app_mono J S.f (op (∏ᶜ fun j : Fin 3 ↦ W (a j)).left))
      exact hmi (h1.symm.trans ((congrArg (π₂ 2 a).hom hxy).trans h2))
    apply hmono
    rw [map_zero, ← ConcreteCategory.comp_apply, ← mf.comm 1 2, ConcreteCategory.comp_apply,
      hq1_map]
    exact ConcreteCategory.congr_hom (C₂.d_comp_d 0 1 2) e0
  have hex1 := ((quasiIso_cechAugmentation_iff W (Over.mkIdTerminal (X := U)) PF).mp
    (hF U m W hWcov)).2 0
  rw [HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp),
    ShortComplex.ab_exact_iff_function_exact] at hex1
  obtain ⟨b, hb⟩ := (hex1 q1).mp hq1_cocyc
  change (CF.d 0 1).hom b = q1 at hb
  let e0' := e0 - (mf.f 0).hom b
  have hd0' : (C₂.d 0 1).hom e0' = 0 := by
    have hcomm := ConcreteCategory.congr_hom (mf.comm 0 1) b
    change (C₂.d 0 1).hom ((mf.f 0).hom b) = (mf.f 1).hom ((CF.d 0 1).hom b) at hcomm
    rw [map_sub, hcomm, hb, hq1_map, sub_self]
  let sec (r : ULift.{u} (Fin m)) : S.X₂.obj.obj (op (W r).left) :=
    (S.X₂.obj.map (Pi.lift (fun _ : Fin 1 ↦ 𝟙 (W r)) : W r ⟶ ∏ᶜ fun _ : Fin 1 ↦ W r).left.op).hom
      ((π₂ 0 (fun _ : Fin 1 ↦ r)).hom e0')
  have hsh2 := S.X₂.property (AddCommGrpCat.of (ULift.{u} ℤ))
    (Sieve.ofArrows (fun r ↦ (W r).left) (fun r ↦ (W r).hom)) hWcov
  rw [← Presieve.isSheafFor_iff_generate] at hsh2
  obtain ⟨φU, hφU, _⟩ := hsh2
    (fun V f hf ↦ by
      have hexr : ∃ r, W r = Over.mk f := by rcases hf with ⟨r⟩; exact ⟨r, rfl⟩
      exact mkZHom (cast (congrArg (fun X : Over U ↦ (S.X₂.obj.obj (op X.left) : Type u))
        (Classical.choose_spec hexr)) (sec (Classical.choose hexr))))
    (fun V₁ V₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm ↦ by
      rcases hf₁ with ⟨r₁⟩; rcases hf₂ with ⟨r₂⟩
      have hex1 : ∃ r, W r = Over.mk (W r₁).hom := ⟨r₁, rfl⟩
      have hex2 : ∃ r, W r = Over.mk (W r₂).hom := ⟨r₂, rfl⟩
      have hr1 := Classical.choose_spec hex1; have hr2 := Classical.choose_spec hex2
      set r₁' := Classical.choose hex1; set r₂' := Classical.choose hex2
      let Z' : Over U := Over.mk (g₁ ≫ (W r₁).hom)
      let p1 : Z' ⟶ W r₁' := Over.homMk g₁ rfl ≫ eqToHom hr1.symm
      let p2 : Z' ⟶ W r₂' := Over.homMk g₂ hcomm.symm ≫ eqToHom hr2.symm
      let a2 : Fin 2 → ULift.{u} (Fin m) := fun j ↦ match j with | 0 => r₁' | 1 => r₂'
      let prod2 := ∏ᶜ fun j : Fin 2 ↦ W (a2 j)
      let p12 : ∀ j : Fin 2, Z' ⟶ W (a2 j) := fun j ↦ match j with | 0 => p1 | 1 => p2
      let liftZ : Z' ⟶ prod2 := Pi.lift p12
      have hd_a2 := ConcreteCategory.congr_hom (cechComplexFunctor_obj_d_comp_π W P₂ 0 a2) e0'
      change (π₂ 1 a2).hom ((C₂.d 0 1).hom e0') = _ at hd_a2
      rw [hd0', map_zero] at hd_a2
      have hd_a2' : (0 : S.X₂.obj.obj (op prod2.left)) = (∑ j : Fin 2, (-1 : ℤ) ^ (j : ℕ) •
          (π₂ 0 (a2 ∘ j.succAbove) ≫ P₂.map (Pi.lift fun x : Fin 1 ↦
            Pi.π (fun k : Fin 2 ↦ W (a2 k)) (j.succAbove x)).op)).hom e0' := hd_a2
      rw [addCommGrp_finset_sum_apply] at hd_a2'
      simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one,
        neg_one_zsmul, AddCommGrpCat.hom_neg, AddMonoidHom.neg_apply, AddCommGrpCat.hom_comp,
        AddMonoidHom.comp_apply] at hd_a2'
      have hcompZ := congrArg (S.X₂.obj.map liftZ.left.op).hom (add_neg_eq_zero.mp hd_a2'.symm)
      have hside : ∀ (b : Fin 1 → ULift.{u} (Fin m)) (q : prod2 ⟶ ∏ᶜ fun j : Fin 1 ↦ W (b j))
          (r' : ULift.{u} (Fin m)) (V : (specScheme R).AffineEtale) (f : V ⟶ U) (g : Z ⟶ V)
          (hr' : W r' = Over.mk f) (p : Z' ⟶ W r') (_ : p.left = g ≫ (eqToHom hr'.symm).left)
          (hEq : b = fun _ : Fin 1 ↦ r')
          (_ : liftZ ≫ q = p ≫ Pi.lift (fun _ : Fin 1 ↦ 𝟙 (W r')) ≫
            eqToHom (congrArg (fun c : Fin 1 → ULift.{u} (Fin m) ↦
              ∏ᶜ fun j : Fin 1 ↦ W (c j)) hEq.symm)),
          (S.X₂.obj.map liftZ.left.op).hom ((P₂.map q.op).hom ((π₂ 0 b).hom e0')) =
            (S.X₂.obj.map g.op).hom (cast (congrArg (fun X : Over U ↦
              (S.X₂.obj.obj (op X.left) : Type u)) hr') (sec r')) := by
        intro b q r' V f g hr' p hp hEq hfac; subst hEq
        have hcomp : (S.X₂.obj.map liftZ.left.op).hom
            ((P₂.map q.op).hom ((π₂ 0 (fun _ ↦ r')).hom e0')) =
            (S.X₂.obj.map (liftZ ≫ q).left.op).hom ((π₂ 0 (fun _ ↦ r')).hom e0') := by
          have h1 := ConcreteCategory.congr_hom (S.X₂.obj.map_comp q.left.op liftZ.left.op)
            ((π₂ 0 (fun _ ↦ r')).hom e0')
          rw [← op_comp] at h1; exact h1.symm
        rw [hcomp, hfac]; simp only [eqToHom_refl, Category.comp_id]
        have hcast : ∀ {X : Over U} (hX : X = Over.mk f) (p₀ : Z' ⟶ X)
            (_ : p₀.left = g ≫ (eqToHom hX.symm).left) (x : S.X₂.obj.obj (op X.left)),
            (S.X₂.obj.map p₀.left.op).hom x = (S.X₂.obj.map g.op).hom
              (cast (congrArg (fun Y : Over U ↦ (S.X₂.obj.obj (op Y.left) : Type u)) hX) x) := by
          rintro X rfl p₀ hpl x; simp [hpl]
        rw [Over.comp_left, op_comp, CategoryTheory.Functor.map_comp, AddCommGrpCat.hom_comp]
        exact hcast hr' p hp (sec r')
      have hfac_aux : ∀ (idx : Fin 2) (r' : ULift.{u} (Fin m)) (p : Z' ⟶ W r')
          (hEq : a2 ∘ Fin.succAbove idx = fun _ : Fin 1 ↦ r')
          (_ : liftZ ≫ Pi.π (fun k : Fin 2 ↦ W (a2 k)) (Fin.succAbove idx 0) =
            p ≫ eqToHom (congrArg W (congrFun hEq 0).symm)),
          liftZ ≫ (Pi.lift fun j : Fin 1 ↦ Pi.π (fun k : Fin 2 ↦ W (a2 k)) (Fin.succAbove idx j)) =
            p ≫ Pi.lift (fun _ : Fin 1 ↦ 𝟙 (W r')) ≫ eqToHom (congrArg
              (fun b : Fin 1 → ULift.{u} (Fin m) ↦ ∏ᶜ fun j : Fin 1 ↦ W (b j)) hEq.symm) := by
        intro idx r' p hEq hp0; apply Pi.hom_ext; intro j; fin_cases j
        have h1 : ∀ {b₂ : Fin 1 → ULift.{u} (Fin m)} (hb : (fun _ : Fin 1 ↦ r') = b₂),
            (Pi.lift fun _ : Fin 1 ↦ 𝟙 (W r')) ≫ eqToHom (congrArg
              (fun b : Fin 1 → ULift.{u} (Fin m) ↦ ∏ᶜ fun j : Fin 1 ↦ W (b j)) hb) ≫
              Pi.π (fun j : Fin 1 ↦ W (b₂ j)) 0 = eqToHom (congrArg W (congrFun hb 0)) := by
          rintro _ rfl; simp
        change liftZ ≫ (Pi.lift fun j : Fin 1 ↦ Pi.π (fun k : Fin 2 ↦ W (a2 k))
            (Fin.succAbove idx j)) ≫ Pi.π (fun j : Fin 1 ↦ W (a2 (Fin.succAbove idx j))) 0 =
          (p ≫ Pi.lift (fun _ : Fin 1 ↦ 𝟙 (W r')) ≫ eqToHom _) ≫
            Pi.π (fun j : Fin 1 ↦ W (a2 (Fin.succAbove idx j))) 0
        rw [Pi.lift_comp_π, Category.assoc, Category.assoc]
        exact hp0.trans (congrArg (p ≫ ·) (h1 hEq.symm).symm)
      have hEq0 : a2 ∘ Fin.succAbove 0 = fun _ : Fin 1 ↦ r₂' := by ext j; fin_cases j; rfl
      have hEq1 : a2 ∘ Fin.succAbove 1 = fun _ : Fin 1 ↦ r₁' := by ext j; fin_cases j; rfl
      have hleft := hside (a2 ∘ Fin.succAbove 0) _ r₂' (W r₂).left (W r₂).hom g₂ hr2 p2 rfl hEq0
        (hfac_aux 0 r₂' p2 hEq0 (by
          change liftZ ≫ Pi.π (fun k : Fin 2 ↦ W (a2 k)) 1 = p2 ≫ 𝟙 _
          exact (Pi.lift_comp_π p12 1).trans (Category.comp_id p2).symm))
      have hright := hside (a2 ∘ Fin.succAbove 1) _ r₁' (W r₁).left (W r₁).hom g₁ hr1 p1 rfl hEq1
        (hfac_aux 1 r₁' p1 hEq1 (by
          change liftZ ≫ Pi.π (fun k : Fin 2 ↦ W (a2 k)) 0 = p1 ≫ 𝟙 _
          exact (Pi.lift_comp_π p12 0).trans (Category.comp_id p1).symm))
      have hcompZ' := hleft.symm.trans (hcompZ.trans hright)
      exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun n ↦ by
        change (S.X₂.obj.map g₁.op).hom (n.down • _) = (S.X₂.obj.map g₂.op).hom (n.down • _)
        rw [map_zsmul, map_zsmul, hcompZ'.symm]))
  let eU : S.X₂.obj.obj (op U) := φU.hom ⟨1⟩
  refine ⟨eU, ?_⟩
  have hsh3 := S.X₃.property (AddCommGrpCat.of (ULift.{u} ℤ))
    (Sieve.ofArrows (fun r ↦ (W r).left) (fun r ↦ (W r).hom)) hWcov
  rw [← Presieve.isSheafFor_iff_generate] at hsh3
  have heq3 : mkZHom ((S.g.hom.app (op U)).hom eU) = mkZHom k :=
    hsh3.isSeparatedFor.ext fun V f hf ↦ by
      rcases hf with ⟨r⟩
      have hφr := (ConcreteCategory.congr_hom (hφU (W r).hom ⟨r⟩) ⟨1⟩).trans (mkZHom_one _)
      have hexr : ∃ s, W s = Over.mk (W r).hom := ⟨r, rfl⟩
      have hrr := Classical.choose_spec hexr; set r' := Classical.choose hexr
      have hgeU : (S.X₃.obj.map (W r).hom.op).hom ((S.g.hom.app (op U)).hom eU) =
          (S.X₃.obj.map (W r).hom.op).hom k := by
        have hnat := ConcreteCategory.congr_hom (S.g.hom.naturality (W r).hom.op) eU
        change (S.g.hom.app (op (W r).left)).hom ((S.X₂.obj.map (W r).hom.op).hom eU) =
          (S.X₃.obj.map (W r).hom.op).hom ((S.g.hom.app (op U)).hom eU) at hnat
        change (S.X₂.obj.map (W r).hom.op).hom eU = cast (congrArg (fun X : Over U ↦
          (S.X₂.obj.obj (op X.left) : Type u)) hrr) (sec r') at hφr
        rw [← hnat, hφr]
        have hg0' : (mg.f 0).hom e0' = (aug₃.f 0).hom k := by
          have hfg0 : (mg.f 0).hom ((mf.f 0).hom b) = 0 := by
            rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f,
              ← (cechComplexFunctor W).map_comp, ← (overRes U).map_comp]
            have hzero : S.f.hom ≫ S.g.hom = 0 := congrArg (fun φ : S.X₁ ⟶ S.X₃ ↦ φ.hom) S.zero
            rw [hzero, (overRes U).map_zero, (cechComplexFunctor W).map_zero]; rfl
          rw [map_sub, hfg0, sub_zero]; exact hg0
        have hpi := ConcreteCategory.congr_hom (cechComplexFunctor_map_f_π W P₂
          ((overRes U).map S.g.hom) 0 (fun _ : Fin 1 ↦ r')) e0'
        have hR := ConcreteCategory.congr_hom (cechAugmentation_f_zero_comp_π W
          (Over.mkIdTerminal (X := U)) P₃ (fun _ : Fin 1 ↦ r')) k
        change (π₃ 0 (fun _ : Fin 1 ↦ r')).hom ((mg.f 0).hom e0') =
          (S.g.hom.app _).hom ((π₂ 0 (fun _ : Fin 1 ↦ r')).hom e0') at hpi
        change (π₃ 0 (fun _ : Fin 1 ↦ r')).hom ((aug₃.f 0).hom k) = _ at hR
        have hg_pi : (S.g.hom.app _).hom ((π₂ 0 (fun _ : Fin 1 ↦ r')).hom e0') =
            (S.X₃.obj.map ((Over.mkIdTerminal (X := U)).from
              (∏ᶜ fun _ : Fin 1 ↦ W r')).left.op).hom k :=
          hpi.symm.trans ((congrArg (π₃ 0 (fun _ : Fin 1 ↦ r')).hom hg0').trans hR)
        have hgr' : (S.g.hom.app (op (W r').left)).hom (sec r') =
            (S.X₃.obj.map (W r').hom.op).hom k := by
          have hnat2 := ConcreteCategory.congr_hom (S.g.hom.naturality (Pi.lift (fun _ : Fin 1 ↦
            𝟙 (W r')) : W r' ⟶ ∏ᶜ fun _ : Fin 1 ↦ W r').left.op)
            ((π₂ 0 (fun _ : Fin 1 ↦ r')).hom e0')
          change (S.g.hom.app (op (W r').left)).hom (sec r') = (S.X₃.obj.map _).hom
            ((S.g.hom.app _).hom ((π₂ 0 (fun _ : Fin 1 ↦ r')).hom e0')) at hnat2
          have hcomp := ConcreteCategory.congr_hom (S.X₃.obj.map_comp
            ((Over.mkIdTerminal (X := U)).from (∏ᶜ fun _ : Fin 1 ↦ W r')).left.op
            (Pi.lift (fun _ : Fin 1 ↦ 𝟙 (W r')) : W r' ⟶ ∏ᶜ fun _ : Fin 1 ↦ W r').left.op) k
          rw [← op_comp] at hcomp
          have hlw : (Pi.lift (fun _ : Fin 1 ↦ 𝟙 (W r')) :
              W r' ⟶ ∏ᶜ fun _ : Fin 1 ↦ W r').left ≫
              ((Over.mkIdTerminal (X := U)).from (∏ᶜ fun _ : Fin 1 ↦ W r')).left = (W r').hom := by
            rw [overMkIdTerminal_from_left]; exact Over.w (Pi.lift fun _ : Fin 1 ↦ 𝟙 (W r'))
          exact (hnat2.trans (congrArg _ hg_pi)).trans
            (hcomp.symm.trans (congrArg (fun m ↦ (S.X₃.obj.map m.op).hom k) hlw))
        have hcast : ∀ (X : Over U) (sX : S.X₂.obj.obj (op X.left)) (hX : X = Over.mk (W r).hom),
            (S.g.hom.app (op X.left)).hom sX = (S.X₃.obj.map X.hom.op).hom k →
            (S.g.hom.app (op (W r).left)).hom (cast (congrArg (fun Y : Over U ↦
              (S.X₂.obj.obj (op Y.left) : Type u)) hX) sX) = (S.X₃.obj.map (W r).hom.op).hom k :=
          fun _ _ hX h ↦ by subst hX; exact h
        exact hcast (W r') (sec r') hrr hgr'
      exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun n ↦ by
        change (S.X₃.obj.map (W r).hom.op).hom (n.down • _) =
          (S.X₃.obj.map (W r).hom.op).hom (n.down • k)
        rw [map_zsmul, map_zsmul, hgeU])
  exact (mkZHom_one _).symm.trans ((ConcreteCategory.congr_hom heq3 ⟨1⟩).trans (mkZHom_one _))

private lemma subsingleton_H'_succ_of_cechAcyclic {R : Type u} [CommRing R] :
    ∀ (p : ℕ) (F : Sheaf (AffineEtale.topology (specScheme R)) AddCommGrpCat.{u}),
      CechAcyclic F → ∀ U : (specScheme R).AffineEtale, Subsingleton (F.H' (p + 1) U)
  | 0, F, hF, U => subsingleton_H'_one_of_cechAcyclic F hF U
  | p + 1, F, hF, U => by
    let J := AffineEtale.topology (specScheme R); let ιE : F ⟶ Injective.under F := Injective.ι F
    let S : ShortComplex (Sheaf J AddCommGrpCat.{u}) :=
      ShortComplex.mk ιE (cokernel.π ιE) (cokernel.condition ιE)
    have hS : S.ShortExact := ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel ιE)) inferInstance inferInstance
    have hK_acyc : CechAcyclic S.X₃ := fun V m W hW _ _ _ ↦ by
      have hSE (X : (specScheme R).AffineEtale) : (S.map (sheafToPresheaf J AddCommGrpCat.{u} ⋙
          (CategoryTheory.evaluation _ _).obj (op X))).ShortExact :=
        Sheaf.H'.shortExact_map_sheafSections hS X (subsingleton_H'_one_of_cechAcyclic F hF X)
      exact quasiIso_cechAugmentation_X₃_of_shortExact W (Over.mkIdTerminal (X := V))
        (S.map (sheafToPresheaf J AddCommGrpCat.{u} ⋙ overRes V))
        (hSE V) (fun n a ↦ hSE (∏ᶜ fun j : Fin (n + 1) ↦ W (a j)).left)
        (hF V m W hW) (cechAcyclic_of_injective (Injective.under F) V m W hW)
    exact Sheaf.H'.subsingleton_X₁ hS U (p + 1)
      (subsingleton_H'_succ_of_cechAcyclic p S.X₃ hK_acyc U)
      (subsingleton_H'_succ_of_injective J (Injective.under F) (p + 1) U)

private lemma directSumSheaf_exact {R : Type u} [CommRing R] {ι : Type u} [DecidableEq ι]
    {A B C : ι → Sheaf (AffineEtale.topology (specScheme R)) AddCommGrpCat.{u}}
    (f : ∀ i, A i ⟶ B i) (g : ∀ i, B i ⟶ C i) (hfg : ∀ i, f i ≫ g i = 0)
    (hex : ∀ i, (ShortComplex.mk (f i) (g i) (hfg i)).Exact) :
    (ShortComplex.mk (directSumSheafMap f) (directSumSheafMap g)
      (directSumSheafMap_comp_zero f g hfg)).Exact := by
  let J := AffineEtale.topology (specScheme R)
  let sc := ShortComplex.mk (directSumSheafMap f) (directSumSheafMap g)
    (directSumSheafMap_comp_zero f g hfg)
  have hLoc : Presheaf.IsLocallySurjective J (kernel.lift sc.g sc.f sc.zero).hom := by
    refine ⟨fun {U} x ↦ ?_⟩; classical
    let b : DirectSum ι (fun i ↦ (B i).obj.obj (op U)) := ((kernel.ι sc.g).hom.app (op U)).hom x
    have hb0 : (sc.g.hom.app (op U)).hom b = 0 := ConcreteCategory.congr_hom
      (congrArg (fun φ : kernel sc.g ⟶ sc.X₃ ↦ φ.hom.app (op U)) (kernel.condition sc.g)) x
    have hbi : ∀ i ∈ b.support, ∃ S : Sieve U, S ∈ J U ∧
        ∀ ⦃V⦄ (h : V ⟶ U), S h → ∃ a : (A i).obj.obj (op V),
          ((f i).hom.app (op V)).hom a = ((B i).obj.map h.op).hom (b i) := fun i _ ↦ by
      have _ : Epi (kernel.lift (g i) (f i) (hfg i)) :=
        (ShortComplex.exact_iff_epi_kernel_lift _).mp (hex i)
      have _ : Presheaf.IsLocallySurjective J (kernel.lift (g i) (f i) (hfg i)).hom :=
        epi_isLocallySurjective_ab J (kernel.lift (g i) (f i) (hfg i))
      have hbi0 : ((g i).hom.app (op U)).hom (b i) = 0 :=
        congrArg (fun z : DirectSum ι _ ↦ z i) hb0
      let evU := sheafToPresheaf J AddCommGrpCat.{u} ⋙ (CategoryTheory.evaluation _ _).obj (op U)
      let eKer := PreservesKernel.iso evU (g i)
      let fk := kernel.lift ((g i).hom.app (op U)) (mkZHom (b i))
        (AddCommGrpCat.hom_ext (AddMonoidHom.ext fun n ↦ by
          change ((g i).hom.app (op U)).hom (n.down • b i) = 0
          rw [map_zsmul, hbi0, smul_zero]))
      let xi : (kernel (g i)).obj.obj (op U) := (fk ≫ eKer.inv).hom ⟨1⟩
      have hxi : ((kernel.ι (g i)).hom.app (op U)).hom xi = b i := by
        have hfac : fk ≫ eKer.inv ≫ evU.map (kernel.ι (g i)) = mkZHom (b i) := by
          rw [PreservesKernel.iso_inv_ι]
          exact kernel.lift_ι ((g i).hom.app (op U)) (mkZHom (b i)) _
        exact (ConcreteCategory.congr_hom (Category.assoc fk eKer.inv _ ▸ hfac) ⟨1⟩).trans
          (mkZHom_one _)
      refine ⟨_, Presheaf.imageSieve_mem J (kernel.lift (g i) (f i) (hfg i)).hom xi,
        fun V h ⟨a, ha⟩ ↦ ⟨a, ?_⟩⟩
      have hfac := ConcreteCategory.congr_hom
        (congrArg (fun φ : A i ⟶ B i ↦ φ.hom.app (op V)) (kernel.lift_ι (g i) (f i) (hfg i))) a
      change ((kernel.ι (g i)).hom.app (op V)).hom (((kernel.lift (g i) (f i) (hfg i)).hom.app
        (op V)).hom a) = ((f i).hom.app (op V)).hom a at hfac
      rw [← hfac, ha]
      have hnat := ConcreteCategory.congr_hom ((kernel.ι (g i)).hom.naturality h.op) xi
      change ((kernel.ι (g i)).hom.app (op V)).hom (((kernel (g i)).obj.map h.op).hom xi) =
        ((B i).obj.map h.op).hom (((kernel.ι (g i)).hom.app (op U)).hom xi) at hnat
      exact hnat.trans (congrArg _ hxi)
    choose Si hSi hSi_lift using hbi
    have hInter : ∃ S : Sieve U, S ∈ J U ∧ ∀ i (hi : i ∈ b.support), S ≤ Si i hi := by
      have haux : ∀ (s : Finset ι) (hs : ∀ i ∈ s, i ∈ b.support),
          ∃ S : Sieve U, S ∈ J U ∧ ∀ i (hi : i ∈ s), S ≤ Si i (hs i hi) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => intro _; exact ⟨⊤, J.top_mem U, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
        | @insert j s _ ih =>
          intro hsub
          obtain ⟨S₁, hS₁, hle₁⟩ := ih (fun i hi ↦ hsub i (Finset.mem_insert_of_mem hi))
          refine ⟨S₁ ⊓ Si j (hsub j (Finset.mem_insert_self j s)),
            J.intersection_covering hS₁ (hSi j _), fun i hi ↦ ?_⟩
          rcases Finset.mem_insert.mp hi with rfl | his
          · exact inf_le_right
          · exact inf_le_left.trans (hle₁ i his)
      exact haux b.support fun _ h ↦ h
    obtain ⟨S, hS, hSle⟩ := hInter
    refine GrothendieckTopology.superset_covering J (fun V h hSh ↦ ?_) hS
    choose a ha using fun i : b.support ↦ hSi_lift i.1 i.2 h (hSle i.1 i.2 h hSh)
    let aTot : DirectSum ι (fun i ↦ (A i).obj.obj (op V)) :=
      ∑ i : b.support, DirectSum.of _ i.1 (a i)
    refine ⟨aTot, (AddCommGrpCat.mono_iff_injective _).mp
      (sheaf_app_mono J (kernel.ι sc.g) (op V)) ?_⟩
    have hfac := ConcreteCategory.congr_hom
      (congrArg (fun φ : sc.X₁ ⟶ sc.X₂ ↦ φ.hom.app (op V)) (kernel.lift_ι sc.g sc.f sc.zero)) aTot
    change ((kernel.ι sc.g).hom.app (op V)).hom
      (((kernel.lift sc.g sc.f sc.zero).hom.app (op V)).hom aTot) = (sc.f.hom.app (op V)).hom aTot
      at hfac
    have hnat := ConcreteCategory.congr_hom ((kernel.ι sc.g).hom.naturality h.op) x
    change ((kernel.ι sc.g).hom.app (op V)).hom (((kernel sc.g).obj.map h.op).hom x) =
      ((directSumSheaf B).obj.map h.op).hom b at hnat
    change ((kernel.ι sc.g).hom.app (op V)).hom
        (((kernel.lift sc.g sc.f sc.zero).hom.app (op V)).hom aTot) =
      ((kernel.ι sc.g).hom.app (op V)).hom (((kernel sc.g).obj.map h.op).hom x)
    rw [hfac, hnat]; refine DirectSum.ext fun i ↦ ?_
    change ((f i).hom.app (op V)).hom (aTot i) = ((B i).obj.map h.op).hom (b i)
    by_cases hi : i ∈ b.support
    · have hai : aTot i = a ⟨i, hi⟩ := by
        dsimp only [aTot]; rw [directSum_finset_sum_apply, Finset.sum_eq_single ⟨i, hi⟩
          (fun t _ ht ↦ DirectSum.of_eq_of_ne t.1 i _ (fun h ↦ ht (Subtype.ext h.symm)))
          (fun h ↦ (h (Finset.mem_univ _)).elim), DirectSum.of_eq_same]
      rw [hai]; exact ha ⟨i, hi⟩
    · have hb0i : b i = 0 := Classical.byContradiction fun hne ↦
        hi (DFinsupp.mem_support_iff.mpr hne)
      have hai : aTot i = 0 := by
        dsimp only [aTot]; rw [directSum_finset_sum_apply]
        exact Finset.sum_eq_zero fun t _ ↦ DirectSum.of_eq_of_ne t.1 i _ (fun h ↦ hi (h.symm ▸ t.2))
      rw [hai, hb0i, map_zero, map_zero]
  have _ : Sheaf.IsLocallySurjective (kernel.lift sc.g sc.f sc.zero) :=
    (Sheaf.isLocallySurjective_sheafToPresheaf_map_iff _).mp hLoc
  have _ : Epi (kernel.lift sc.g sc.f sc.zero) := inferInstance
  exact (ShortComplex.exact_iff_epi_kernel_lift sc).mpr inferInstance

private def affineEtaleTerminal (R : Type u) [CommRing R] : (specScheme R).AffineEtale :=
  AffineEtale.mk (R := CommRingCat.of R) (𝟙 (specScheme R))

private def isTerminalAffineEtaleTerminal (R : Type u) [CommRing R] :
    IsTerminal (affineEtaleTerminal R) :=
  IsTerminal.ofUniqueHom
    (fun U ↦ MorphismProperty.CostructuredArrow.homMk (Scheme.Spec.preimage U.hom) True.intro
      ((Category.comp_id _).trans (Scheme.Spec.map_preimage U.hom)))
    (fun U f ↦ MorphismProperty.CostructuredArrow.Hom.ext (Scheme.Spec.map_injective
      ((Category.comp_id _).symm.trans
        ((f.w : Scheme.Spec.map f.left ≫ 𝟙 (specScheme R) = U.hom).trans
          (Scheme.Spec.map_preimage U.hom).symm))))

private def affineEtaleCohomologyEquiv {R : Type u} [CommRing R] (E : EtSh R) (p : ℕ) :
    Sheaf.H E p ≃+
      Sheaf.H ((AffineEtale.sheafEquiv (specScheme R) AddCommGrpCat.{u}).inverse.obj E) p :=
  let X := specScheme R; let J := AffineEtale.topology X
  let eqv := AffineEtale.sheafEquiv X AddCommGrpCat.{u}
  let eConst : eqv.functor.obj ((constantSheaf J AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ))) ≅ constInt R :=
    (((constantSheafAdj J AddCommGrpCat.{u} (isTerminalAffineEtaleTerminal R)).comp
      eqv.toAdjunction).leftAdjointUniq
        (constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u} (isTerminalEtaleId X))).app
      (AddCommGrpCat.of (ULift.{u} ℤ))
  let _ : eqv.inverse.Additive := { map_add := rfl }
  let _ : eqv.functor.Additive :=
    { map_add := fun {A _} f g ↦ eqv.inverse.map_injective <| by
        have h := eqv.unitIso.hom.naturality (f + g)
        have h1 := eqv.unitIso.hom.naturality f; have h2 := eqv.unitIso.hom.naturality g
        apply (cancel_epi (eqv.unitIso.hom.app A)).mp
        simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map] at h h1 h2
        rw [← h, Preadditive.add_comp, h1, h2, ← Preadditive.comp_add, ← eqv.inverse.map_add] }
  let ePre : Abelian.Ext (constInt R) E p ≃+ Abelian.Ext (eqv.functor.obj
      ((constantSheaf J AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)))) E p :=
    { toFun := fun x ↦ (Abelian.Ext.mk₀ eConst.hom).comp x (zero_add p)
      invFun := fun y ↦ (Abelian.Ext.mk₀ eConst.inv).comp y (zero_add p)
      left_inv := fun x ↦ by
        dsimp only; rw [← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add p) (zero_add p),
          Abelian.Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Abelian.Ext.mk₀_id_comp]
      right_inv := fun y ↦ by
        dsimp only; rw [← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add p) (zero_add p),
          Abelian.Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Abelian.Ext.mk₀_id_comp]
      map_add' := fun _ _ ↦ Abelian.Ext.comp_add _ _ _ (zero_add p) }
  ePre.trans (eqv.toAdjunction.extEquiv (n := p))

private lemma directSumSheaf_H'_bijective {R : Type u} [CommRing R] {ι : Type u} [DecidableEq ι]
    (G : ι → Sheaf (AffineEtale.topology (specScheme R)) AddCommGrpCat.{u}) (p : ℕ) :
    Function.Bijective (DirectSum.toAddMonoid fun i ↦
      (((Sheaf.cohomologyPresheafFunctor (AffineEtale.topology (specScheme R)) p).map
        (directSumSheafIn G i)).app (op (affineEtaleTerminal R))).hom) := by
  let X := specScheme R; let J := AffineEtale.topology X
  let I : ∀ i, InjectiveResolution (G i) := fun i ↦ InjectiveResolution.of (G i)
  let K : CochainComplex (Sheaf J AddCommGrpCat.{u}) ℕ :=
    CochainComplex.of (fun n ↦ directSumSheaf fun i ↦ (I i).cocomplex.X n)
      (fun n ↦ directSumSheafMap fun i ↦ (I i).cocomplex.d n (n + 1))
      (fun n ↦ directSumSheafMap_comp_zero _ _ fun i ↦ (I i).cocomplex.d_comp_d n (n + 1) (n + 2))
  have hKd (n : ℕ) : K.d n (n + 1) = directSumSheafMap fun i ↦ (I i).cocomplex.d n (n + 1) := by
    dsimp only [K]; exact CochainComplex.of_d _ _ n
  let ιK : directSumSheaf G ⟶ K.X 0 := directSumSheafMap fun i ↦ (I i).ι.f 0
  have hMonoιK : Mono ιK := (sheafToPresheaf J AddCommGrpCat.{u}).mono_of_mono_map
    ((NatTrans.mono_iff_mono_app _).mpr fun U ↦ (AddCommGrpCat.mono_iff_injective _).mpr
      fun a b hab ↦ DirectSum.ext fun i ↦ (AddCommGrpCat.mono_iff_injective _).mp
        (sheaf_app_mono J ((I i).ι.f 0) U) (congrArg (fun z : DirectSum ι _ ↦ z i) hab))
  have hιK : ιK ≫ K.d 0 1 = 0 := by
    rw [hKd 0]; exact directSumSheafMap_comp_zero _ _ fun i ↦ (I i).ι_f_zero_comp_complex_d
  have hιK' : (ShortComplex.mk ιK (K.d 0 1) hιK).Exact := ShortComplex.exact_of_iso
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [ιK]) (by simp [hKd 0]) :
      ShortComplex.mk (directSumSheafMap fun i ↦ (I i).ι.f 0)
        (directSumSheafMap fun i ↦ (I i).cocomplex.d 0 1) _ ≅ ShortComplex.mk ιK (K.d 0 1) hιK)
    (directSumSheaf_exact (fun i ↦ (I i).ι.f 0) (fun i ↦ (I i).cocomplex.d 0 1)
      (fun i ↦ (I i).ι_f_zero_comp_complex_d)
      (fun i ↦ ShortComplex.exact_of_f_is_kernel _ (I i).isLimitKernelFork))
  have hK : ∀ n, K.ExactAt (n + 1) := fun n ↦ (K.exactAt_iff' n (n + 1) (n + 2) (by simp)
    (by simp)).mpr (ShortComplex.exact_of_iso (ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
      (Iso.refl _) (by simp [hKd n]) (by simp [hKd (n + 1)]) :
        ShortComplex.mk (directSumSheafMap fun i ↦ (I i).cocomplex.d n (n + 1))
          (directSumSheafMap fun i ↦ (I i).cocomplex.d (n + 1) (n + 2)) _ ≅
        K.sc' n (n + 1) (n + 2))
      (directSumSheaf_exact (fun i ↦ (I i).cocomplex.d n (n + 1))
        (fun i ↦ (I i).cocomplex.d (n + 1) (n + 2))
        (fun i ↦ (I i).cocomplex.d_comp_d n (n + 1) (n + 2))
        (fun i ↦ ((I i).cocomplex.exactAt_iff' n (n + 1) (n + 2) (by simp) (by simp)).mp
          ((I i).cocomplex_exactAt_succ n))))
  let T : X.AffineEtale := affineEtaleTerminal R
  have hKT : ∀ j k, Subsingleton ((K.X j).H' (k + 1) T) := fun j k ↦
    subsingleton_H'_succ_of_cechAcyclic k (K.X j) (cechAcyclic_directSumSheaf _) T
  let φ : DirectSum ι (fun i ↦ (G i).H' p T) →+ (directSumSheaf G).H' p T :=
    DirectSum.toAddMonoid fun i ↦ (((Sheaf.cohomologyPresheafFunctor J p).map
      (directSumSheafIn G i)).app (op T)).hom
  let chainIn (i : ι) : (I i).cocomplex ⟶ K :=
    { f := fun n ↦ directSumSheafIn (fun j ↦ (I j).cocomplex.X n) i
      comm' := fun n m hnm ↦ by
        subst hnm; rw [hKd n]
        exact Sheaf.hom_ext (NatTrans.ext (funext fun U ↦ AddCommGrpCat.hom_ext
          (AddMonoidHom.ext fun x ↦ DirectSum.map_of
            (fun j ↦ (((I j).cocomplex.d n (n + 1)).hom.app U).hom) i x))) }
  have hchainIn_ι (i : ι) : (I i).ι.f 0 ≫ (chainIn i).f 0 = directSumSheafIn G i ≫ ιK :=
    Sheaf.hom_ext (NatTrans.ext (funext fun U ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦
      (DirectSum.map_of (fun j ↦ (((I j).ι.f 0).hom.app U).hom) i x).symm)))
  have hKd_app (n : ℕ) (z : (K.X n).obj.obj (op T)) : ((K.d n (n + 1)).hom.app (op T)).hom z =
      DirectSum.map (fun j ↦ (((I j).cocomplex.d n (n + 1)).hom.app (op T)).hom) z :=
    ConcreteCategory.congr_hom
      (congrArg (fun ψ : K.X n ⟶ K.X (n + 1) ↦ ψ.hom.app (op T)) (hKd n)) z
  let dp : ∀ j : ι, ((I j).cocomplex.X p).obj.obj (op T) →+
      ((I j).cocomplex.X (p + 1)).obj.obj (op T) :=
    fun j ↦ (((I j).cocomplex.d p (p + 1)).hom.app (op T)).hom
  have hφ_res (i : ι) (s : ((I i).cocomplex.X p).obj.obj (op T)) (hs : dp i s = 0) :
      φ (DirectSum.of _ i (Sheaf.H'.resolutionClass ((I i).ι.f 0) (I i).ι_f_zero_comp_complex_d
        (ShortComplex.exact_of_f_is_kernel _ (I i).isLimitKernelFork)
        (I i).cocomplex_exactAt_succ T s hs)) = Sheaf.H'.resolutionClass ιK hιK hιK' hK T
        (DirectSum.of (fun j ↦ ((I j).cocomplex.X p).obj.obj (op T)) i s)
        ((hKd_app p _).trans ((DirectSum.map_of dp i s).trans
          ((congrArg _ hs).trans (map_zero _)))) :=
    (DirectSum.toAddMonoid_of (fun j : ι ↦ (((Sheaf.cohomologyPresheafFunctor J p).map
      (directSumSheafIn G j)).app (op T)).hom) i _).trans
      (Sheaf.H'.cohomologyPresheafFunctor_map_app_resolutionClass ((I i).ι.f 0)
        (I i).ι_f_zero_comp_complex_d (ShortComplex.exact_of_f_is_kernel _ (I i).isLimitKernelFork)
        (I i).cocomplex_exactAt_succ T ιK hιK hιK' hK (hchainIn_ι i) s hs)
  have hresSum : ∀ (t : Finset ι) (u : ∀ i, ((I i).cocomplex.X p).obj.obj (op T))
      (hu : ∀ i, dp i (u i) = 0),
      ∑ i ∈ t, Sheaf.H'.resolutionClass ιK hιK hιK' hK T
          (DirectSum.of (fun j ↦ ((I j).cocomplex.X p).obj.obj (op T)) i (u i))
          ((hKd_app p _).trans ((DirectSum.map_of dp i (u i)).trans
            ((congrArg _ (hu i)).trans (map_zero _)))) =
        Sheaf.H'.resolutionClass ιK hιK hιK' hK T
          (∑ i ∈ t, DirectSum.of (fun j ↦ ((I j).cocomplex.X p).obj.obj (op T)) i (u i))
          ((hKd_app p _).trans ((map_sum _ _ _).trans (Finset.sum_eq_zero fun i _ ↦
            (DirectSum.map_of dp i (u i)).trans ((congrArg _ (hu i)).trans (map_zero _))))) := by
    intro t u hu
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact (Sheaf.H'.resolutionClass_zero ιK hιK hιK' hK T).symm
    | @insert j t hjt ih =>
      rw [Finset.sum_insert hjt, ih]
      have hadd := Sheaf.H'.resolutionClass_add ιK hιK hιK' hK T
        (DirectSum.of (fun k ↦ ((I k).cocomplex.X p).obj.obj (op T)) j (u j))
        (∑ i ∈ t, DirectSum.of (fun k ↦ ((I k).cocomplex.X p).obj.obj (op T)) i (u i))
        ((hKd_app p _).trans ((DirectSum.map_of dp j (u j)).trans
          ((congrArg _ (hu j)).trans (map_zero _))))
        ((hKd_app p _).trans ((map_sum _ _ _).trans (Finset.sum_eq_zero fun i _ ↦
          (DirectSum.map_of dp i (u i)).trans ((congrArg _ (hu i)).trans (map_zero _)))))
      have hins : DirectSum.of (fun k ↦ ((I k).cocomplex.X p).obj.obj (op T)) j (u j) +
          ∑ i ∈ t, DirectSum.of (fun k ↦ ((I k).cocomplex.X p).obj.obj (op T)) i (u i) =
          ∑ i ∈ insert j t, DirectSum.of (fun k ↦ ((I k).cocomplex.X p).obj.obj (op T)) i (u i) :=
        by rw [Finset.sum_insert hjt]
      exact hadd.symm.trans (by congr 1)
  refine ⟨(injective_iff_map_eq_zero φ).mpr fun y hy ↦ ?_, fun x ↦ ?_⟩
  · let _ : ∀ i (z : (G i).H' p T), Decidable (z ≠ 0) := fun _ _ ↦ Classical.dec _
    choose s hs hsy using fun i : ι ↦ Sheaf.H'.resolutionClass_surjective ((I i).ι.f 0)
      (I i).ι_f_zero_comp_complex_d (ShortComplex.exact_of_f_is_kernel _ (I i).isLimitKernelFork)
      (I i).cocomplex_exactAt_succ T
      (fun j k ↦ subsingleton_H'_succ_of_injective J ((I i).cocomplex.X j) k T) (y i)
    let sTot : DirectSum ι (fun i ↦ ((I i).cocomplex.X p).obj.obj (op T)) :=
      ∑ i ∈ y.support, DirectSum.of _ i (s i)
    have hsTot : ((K.d p (p + 1)).hom.app (op T)).hom sTot = 0 :=
      (hKd_app p sTot).trans ((map_sum _ _ _).trans (Finset.sum_eq_zero fun i _ ↦
        (DirectSum.map_of dp i (s i)).trans ((congrArg _ (hs i)).trans (map_zero _))))
    have hcls : Sheaf.H'.resolutionClass ιK hιK hιK' hK T sTot hsTot = 0 := by
      rw [← hy, ← DirectSum.sum_support_of y, map_sum]
      exact (Finset.sum_congr rfl fun i _ ↦ by rw [← hsy i, hφ_res i (s i) (hs i)]).trans
        (hresSum y.support s hs) |>.symm
    refine DirectSum.ext fun i ↦ ?_
    by_cases hi : i ∈ y.support
    · have hsTot_i : sTot i = s i := by
        dsimp only [sTot]; rw [directSum_finset_sum_apply, Finset.sum_eq_single i (fun j _ hj ↦
          DirectSum.of_eq_of_ne (β := fun k ↦ ((I k).cocomplex.X p).obj.obj (op T)) j i _ hj.symm)
          (fun h ↦ (h hi).elim), DirectSum.of_eq_same]
      cases p with
      | zero =>
        have h0 := (Sheaf.H'.resolutionClass_zero_eq_zero_iff ιK hιK hιK' hK T sTot hsTot).mp hcls
        rw [← hsy i]
        exact (Sheaf.H'.resolutionClass_zero_eq_zero_iff _ _ _ _ T (s i) (hs i)).mpr
          (by rw [← hsTot_i, h0]; rfl)
      | succ q =>
        obtain ⟨tRaw, ht⟩ := (Sheaf.H'.resolutionClass_succ_eq_zero_iff ιK hιK hιK' hK T hKT
          sTot hsTot).mp hcls
        let t : DirectSum ι (fun i ↦ ((I i).cocomplex.X q).obj.obj (op T)) := tRaw
        rw [← hsy i]
        exact (Sheaf.H'.resolutionClass_succ_eq_zero_iff _ _ _ _ T
          (fun j k ↦ subsingleton_H'_succ_of_injective J ((I i).cocomplex.X j) k T) (s i)
          (hs i)).mpr ⟨t i, (congrArg (fun z : DirectSum ι _ ↦ z i)
            ((hKd_app q t).symm.trans ht)).trans hsTot_i⟩
    · exact Classical.byContradiction fun hne ↦ hi (DFinsupp.mem_support_iff.mpr hne)
  · let _ : ∀ i (z : ((I i).cocomplex.X p).obj.obj (op T)), Decidable (z ≠ 0) :=
      fun _ _ ↦ Classical.dec _
    obtain ⟨sRaw, hs, rfl⟩ := Sheaf.H'.resolutionClass_surjective ιK hιK hιK' hK T hKT x
    let s : DirectSum ι (fun i ↦ ((I i).cocomplex.X p).obj.obj (op T)) := sRaw
    have hsi (i : ι) : dp i (s i) = 0 :=
      congrArg (fun z : DirectSum ι _ ↦ z i) ((hKd_app p s).symm.trans hs)
    refine ⟨∑ i ∈ s.support, DirectSum.of _ i (Sheaf.H'.resolutionClass ((I i).ι.f 0)
      (I i).ι_f_zero_comp_complex_d (ShortComplex.exact_of_f_is_kernel _ (I i).isLimitKernelFork)
      (I i).cocomplex_exactAt_succ T (s i) (hsi i)), ?_⟩
    rw [map_sum]
    calc ∑ i ∈ s.support, φ (DirectSum.of _ i _)
        = ∑ i ∈ s.support, Sheaf.H'.resolutionClass ιK hιK hιK' hK T
            (DirectSum.of _ i (s i)) _ := Finset.sum_congr rfl fun i _ ↦ hφ_res i (s i) (hsi i)
      _ = Sheaf.H'.resolutionClass ιK hιK hιK' hK T
            (∑ i ∈ s.support, DirectSum.of _ i (s i)) _ := hresSum s.support (fun i ↦ s i) hsi
      _ = Sheaf.H'.resolutionClass ιK hιK hιK' hK T s hs := by
          congr 1; exact DirectSum.sum_support_of s

private def affineEtaleCoproductIso {R : Type u} [CommRing R] {ι : Type u} [DecidableEq ι]
    (F : ι → EtSh R) [HasCoproduct F] :
    (AffineEtale.sheafEquiv (specScheme R) AddCommGrpCat.{u}).inverse.obj (∐ F) ≅
      directSumSheaf fun i ↦
        (AffineEtale.sheafEquiv (specScheme R) AddCommGrpCat.{u}).inverse.obj (F i) :=
  let eqv := AffineEtale.sheafEquiv (specScheme R) AddCommGrpCat.{u}
  let G := fun i ↦ eqv.inverse.obj (F i); let eAdj := eqv.symm.toAdjunction
  let cF : Cofan G := Cofan.mk (eqv.inverse.obj (∐ F)) fun i ↦ eqv.inverse.map (Sigma.ι F i)
  have hcF : IsColimit cF := Cofan.IsColimit.mk cF
    (fun s ↦ (eAdj.homEquiv (∐ F) s.pt).symm
      (Sigma.desc fun i ↦ eAdj.homEquiv (F i) s.pt (s.inj i)))
    (fun s i ↦ (eAdj.homEquiv_naturality_left_symm (Sigma.ι F i) _).symm.trans
      ((congrArg (eAdj.homEquiv (F i) s.pt).symm (colimit.ι_desc (Cofan.mk (eqv.functor.obj s.pt)
        (fun j ↦ eAdj.homEquiv (F j) s.pt (s.inj j))) (Discrete.mk i))).trans
        ((eAdj.homEquiv (F i) s.pt).symm_apply_apply (s.inj i))))
    (fun s m hm ↦ (eAdj.homEquiv (∐ F) s.pt).injective <| (Sigma.hom_ext _ _ fun i ↦
      (eAdj.homEquiv_naturality_left (Sigma.ι F i) m).symm.trans
        ((congrArg (eAdj.homEquiv (F i) s.pt) (hm i)).trans (colimit.ι_desc
          (Cofan.mk (eqv.functor.obj s.pt) (fun j ↦ eAdj.homEquiv (F j) s.pt (s.inj j)))
          (Discrete.mk i)).symm)).trans ((eAdj.homEquiv (∐ F) s.pt).apply_symm_apply _).symm)
  IsColimit.coconePointUniqueUpToIso hcF (directSumSheafIsColimit G)

/-- **Affine étale cohomology commutes with arbitrary coproducts**: for any commutative ring `R`,
any index type `ι : Type u`, any family `F : ι → EtSh R`, and every degree `p ≥ 0`,
`H^p(Spec R, ∐ F) ≃+ ⨁ i, H^p(Spec R, F i)`. -/
theorem exists_coproduct_cohomologyAddEquiv {R : Type u} [CommRing R] {ι : Type u}
    (F : ι → EtSh R) [HasCoproduct F] (p : ℕ) :
    Nonempty (Sheaf.H (∐ F) p ≃+ DirectSum ι (fun i ↦ Sheaf.H (F i) p)) := by
  classical
  let eqv := AffineEtale.sheafEquiv (specScheme R) AddCommGrpCat.{u}
  let G := fun i ↦ eqv.inverse.obj (F i)
  let eDS : (directSumSheaf G).H' p (affineEtaleTerminal R) ≃+
      DirectSum ι (fun i ↦ (G i).H' p (affineEtaleTerminal R)) :=
    (AddEquiv.ofBijective _ (directSumSheaf_H'_bijective G p)).symm
  let eH (H : Sheaf (AffineEtale.topology (specScheme R)) AddCommGrpCat.{u}) :
      H.H' p (affineEtaleTerminal R) ≃+ Sheaf.H H p :=
    (H.cohomologyPresheafObjIsoH p (isTerminalAffineEtaleTerminal R)).addCommGroupIsoToAddEquiv
  let eCop := affineEtaleCoproductIso F
  let e1 : Sheaf.H (∐ F) p ≃+ Sheaf.H (directSumSheaf G) p :=
    (affineEtaleCohomologyEquiv (∐ F) p).trans
      { toFun := Sheaf.H.map eCop.hom p, invFun := Sheaf.H.map eCop.inv p
        left_inv := fun x ↦ by rw [← Sheaf.H.map_comp_apply, Iso.hom_inv_id, Sheaf.H.map_id_apply]
        right_inv := fun y ↦ by rw [← Sheaf.H.map_comp_apply, Iso.inv_hom_id, Sheaf.H.map_id_apply]
        map_add' := map_add _ }
  let eMap (i : ι) : (G i).H' p (affineEtaleTerminal R) ≃+ Sheaf.H (F i) p :=
    (eH (G i)).trans (affineEtaleCohomologyEquiv (F i) p).symm
  let eDir : DirectSum ι (fun i ↦ (G i).H' p (affineEtaleTerminal R)) ≃+
      DirectSum ι (fun i ↦ Sheaf.H (F i) p) :=
    { toFun := DirectSum.map fun i ↦ (eMap i).toAddMonoidHom
      invFun := DirectSum.map fun i ↦ (eMap i).symm.toAddMonoidHom
      left_inv := fun x ↦ DirectSum.ext fun i ↦ (eMap i).symm_apply_apply (x i)
      right_inv := fun y ↦ DirectSum.ext fun i ↦ (eMap i).apply_symm_apply (y i)
      map_add' := map_add _ }
  exact ⟨e1.trans ((eH (directSumSheaf G)).symm.trans (eDS.trans eDir))⟩

/-- Canonical comparison homomorphism `⨁ i, H^p(Spec R, F i) →+ H^p(Spec R, ∐ F)` induced by
the coproduct injections `Sigma.ι F i : F i ⟶ ∐ F`. -/
@[expose] def etaleCoproductCohomologyHom {R : Type u} [CommRing R] {ι : Type u} [DecidableEq ι]
    (F : ι → EtSh R) [HasCoproduct F] (p : ℕ) :
    DirectSum ι (fun i ↦ Sheaf.H (F i) p) →+ Sheaf.H (∐ F) p :=
  DirectSum.toAddMonoid fun i ↦ Sheaf.H.map (Sigma.ι F i) p

/-- Evaluation of `etaleCoproductCohomologyHom` on a single summand `DirectSum.of`. -/
@[simp] lemma etaleCoproductCohomologyHom_of {R : Type u} [CommRing R] {ι : Type u} [DecidableEq ι]
    (F : ι → EtSh R) [HasCoproduct F] (p : ℕ) (i : ι) (x : Sheaf.H (F i) p) :
    etaleCoproductCohomologyHom F p (DirectSum.of (fun j ↦ Sheaf.H (F j) p) i x) =
      Sheaf.H.map (Sigma.ι F i) p x :=
  DirectSum.toAddMonoid_of (fun j ↦ Sheaf.H.map (Sigma.ι F j) p) i x

/-- If `H^p(Spec R, F i) = 0` for every `i`, then `H^p(Spec R, ∐ F) = 0`. -/
theorem subsingleton_H_coproduct_of_forall {R : Type u} [CommRing R] {ι : Type u}
    (F : ι → EtSh R) [HasCoproduct F] (p : ℕ) (hF : ∀ i, Subsingleton (Sheaf.H (F i) p)) :
    Subsingleton (Sheaf.H (∐ F) p) := by
  obtain ⟨e⟩ := exists_coproduct_cohomologyAddEquiv F p
  have _ : Subsingleton (DirectSum ι fun i ↦ Sheaf.H (F i) p) :=
    ⟨fun a b ↦ DirectSum.ext fun i ↦ (hF i).elim _ _⟩
  exact e.injective.subsingleton
end AffineEtaleCoproduct

end PaperLib.NumberTheory.Iwasawa.EtaleDim.AffineEtaleCoproduct
