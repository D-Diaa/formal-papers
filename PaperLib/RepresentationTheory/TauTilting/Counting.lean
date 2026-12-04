module

public import PaperLib.LinearAlgebra.Projective.TraceIdeal
public import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Basic
public import TauCeti.RepresentationTheory.GrothendieckGroup.Artinian
public import TauCeti.RepresentationTheory.GrothendieckGroup.ProjectiveBasis

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Category.ModuleCat.KrullSchmidt
import TauCeti.Algebra.Module.ProjectiveCover.Existence
import TauCeti.RingTheory.Artinian.FiniteLength

/-!
# Simple-Class Counting, Projective Trace Ideals, and Basic Modules

This module develops representation-theoretic counting infrastructure over
left Artinian rings and general finite-length modules in `ModuleCat`:

1. **Simple isomorphism-class count (`ModuleCat.simpleIsoClassCount`)**: over any left Artinian
   ring `Λ`, the well-defined finite number of isomorphism classes of simple left `Λ`-modules,
   existence of an exhaustive pairwise non-isomorphic family of simples
   (`ModuleCat.exists_exhaustive_simple_family_card`) and of indecomposable finitely generated
   projective covers (`ModuleCat.exists_exhaustive_indecomp_proj_family`), and monotonicity under
   two-sided ring quotients (`ModuleCat.simpleIsoClassCount_quotient_le`).
2. **Trace ideal annihilation (`ModuleCat.subsingleton_hom_iff_isTorsionBySet_traceIdeal`)**:
   the exact Hom-vanishing equivalence
   `Subsingleton (P ⟶ M) ↔ Module.IsTorsionBySet Λ M (Module.traceIdeal Λ P : Set Λ)`
   for projective modules, via `Module.traceIdeal` from
   `PaperLib.LinearAlgebra.Projective.TraceIdeal`.
3. **Indecomposable summand count and basic modules (`ModuleCat.summandIsoClassSet`,
   `ModuleCat.indecSummandCount`, `ModuleCat.IsBasicModule`)**: isomorphism invariance, retract
   and biproduct laws, deduplication into a basic biproduct with equal `TauCeti.additiveClosure`
   (`ModuleCat.exists_dedup_indecomposables_card`), and positive Krull–Schmidt multiplicity and
   retract extraction for indecomposables in `TauCeti.additiveClosure`
   (`ModuleCat.pos_indecomposableMultiplicity_of_mem_additiveClosure`).
4. **Simple-count drop under quotienting by a trace ideal
   (`ModuleCat.simpleIsoClassCount_quotient_traceIdeal_add_le`)**: for any finitely generated
   projective module `P` over a left Artinian ring `Λ`,
   `simpleIsoClassCount (Λ ⧸ Module.traceIdeal Λ P) + indecSummandCount P ≤ simpleIsoClassCount Λ`.

## Main declarations

* `ModuleCat.simpleIsoClassCount`, `ModuleCat.simpleIsoClassCount_def`,
  `ModuleCat.simpleIsoClassCount_eq_of_exhaustive`,
  `ModuleCat.exists_exhaustive_simple_family_card`,
  `ModuleCat.exists_exhaustive_indecomp_proj_family`, `ModuleCat.isArtinianRing_quotient`,
  `ModuleCat.simpleIsoClassCount_quotient_le`: simple isomorphism-class counts, projective-cover
  families, and quotient monotonicity.
* `ModuleCat.subsingleton_hom_iff_isTorsionBySet_traceIdeal`: Hom-vanishing from a projective
  module via `Module.traceIdeal` annihilation.
* `ModuleCat.summandIsoClassSet`, `ModuleCat.summandIsoClassSet_def`,
  `ModuleCat.mk_mem_summandIsoClassSet_iff`, `ModuleCat.indecSummandCount`,
  `ModuleCat.indecSummandCount_def`, `ModuleCat.IsBasicModule`, `ModuleCat.isBasicModule_def`,
  `ModuleCat.isBasicModule_iff`, `ModuleCat.indecSummandCount_eq_of_iso`,
  `ModuleCat.indecSummandCount_zero`, `ModuleCat.indecSummandCount_eq_one_of_indecomposable`,
  `ModuleCat.isBasicModule_of_iso`, `ModuleCat.isBasicModule_of_retract`,
  `ModuleCat.isBasicModule_zero`, `ModuleCat.isBasicModule_of_indecomposable`,
  `ModuleCat.isBasicModule_biproduct_iff`,
  `ModuleCat.isBasicModule_biproduct_of_indecomposable_iff`,
  `ModuleCat.isBasicModule_biprod_iff`, `ModuleCat.indecSummandCount_eq_card_of_biproduct`,
  `ModuleCat.indecSummandCount_le_of_retract`, `ModuleCat.indecSummandCount_biprod_le`,
  `ModuleCat.indecSummandCount_biprod_eq_add_of_disjoint`,
  `ModuleCat.exists_dedup_indecomposables_card`,
  `ModuleCat.pos_indecomposableMultiplicity_of_mem_additiveClosure`,
  `ModuleCat.retract_of_indecomposable_mem_additiveClosure`,
  `ModuleCat.biproductLinearEquivPi`,
  `ModuleCat.instIsNoetherianBiprod`, `ModuleCat.instIsArtinianBiprod`,
  `ModuleCat.instIsNoetherianBiproduct`, `ModuleCat.instIsArtinianBiproduct`,
  `ModuleCat.instIsNoetherianZero`, `ModuleCat.instIsArtinianZero`: summand counting, basic modules,
  deduplication, and `additiveClosure` retract membership.
* `ModuleCat.simpleIsoClassCount_quotient_traceIdeal_add_le`: simple-count drop inequality under
  quotienting by the trace ideal of a finitely generated projective module.
-/

@[expose] public section

namespace ModuleCat

open CategoryTheory CategoryTheory.Limits TauCeti
open scoped ZeroObject

universe u

/-! ### 1. Simple Isomorphism-Class Count and Projective Covers -/

section SimpleClassCount

private lemma card_le_of_exhaustive_noniso {Λ : Type u} [Ring Λ] {α β : Type} [Fintype α]
    [Fintype β] (A : α → ModuleCat.{u} Λ) (B : β → ModuleCat.{u} Λ)
    (hAnoniso : Pairwise fun i j ↦ ¬ Nonempty (A i ≅ A j))
    (hBexh : ∀ i, ∃ j, Nonempty (A i ≅ B j)) : Fintype.card α ≤ Fintype.card β := by
  classical
  choose f hf using hBexh
  have hinj : Function.Injective f := fun i₁ i₂ heq ↦ by
    by_contra hne
    obtain ⟨e₁⟩ := hf i₁; obtain ⟨e₂⟩ := hf i₂
    exact hAnoniso hne ⟨e₁ ≪≫ eqToIso (congrArg B heq) ≪≫ e₂.symm⟩
  exact Fintype.card_le_of_injective f hinj

private lemma isSimpleModule_restrictScalars_mk {Λ : Type u} [Ring Λ]
    (I : Ideal Λ) [I.IsTwoSided] (M : ModuleCat.{u} (Λ ⧸ I))
    (hM : IsSimpleModule (Λ ⧸ I) M) :
    IsSimpleModule Λ ((restrictScalars (Ideal.Quotient.mk I)).obj M) := by
  have : RingHomSurjective (Ideal.Quotient.mk I) := ⟨Ideal.Quotient.mk_surjective⟩
  let φ : (restrictScalars (Ideal.Quotient.mk I)).obj M →ₛₗ[Ideal.Quotient.mk I] M :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (φ.isSimpleModule_iff_of_bijective Function.bijective_id).mpr hM

private lemma nonempty_linearEquiv_of_restrictScalars_mk {Λ : Type u} [Ring Λ]
    (I : Ideal Λ) [I.IsTwoSided] {M N : ModuleCat.{u} (Λ ⧸ I)}
    (e : (restrictScalars (Ideal.Quotient.mk I)).obj M ≅
      (restrictScalars (Ideal.Quotient.mk I)).obj N) :
    Nonempty (M ≅ N) := by
  let hmk := Ideal.Quotient.mk_surjective (I := I)
  refine ⟨LinearEquiv.toModuleIso
    { toFun := e.hom.hom
      invFun := e.inv.hom
      left_inv := fun x ↦ ModuleCat.inv_hom_apply e x
      right_inv := fun y ↦ ModuleCat.hom_inv_apply e y
      map_add' := fun x y ↦ e.hom.hom.map_add x y
      map_smul' := fun q x ↦ by
        obtain ⟨r, rfl⟩ := hmk q
        change e.hom.hom (r • (show (restrictScalars (Ideal.Quotient.mk I)).obj M from x)) =
          r • (show (restrictScalars (Ideal.Quotient.mk I)).obj N from e.hom.hom x)
        exact e.hom.hom.map_smul r x }⟩

/-- Number of isomorphism classes of simple left `Λ`-modules over a left Artinian ring `Λ`,
defined via `TauCeti.exists_isExhaustiveSimpleFamily Λ`. -/
noncomputable def simpleIsoClassCount (Λ : Type u) [Ring Λ] [IsArtinianRing Λ] : ℕ :=
  (TauCeti.exists_isExhaustiveSimpleFamily Λ).choose

/-- Definitional unfolding of `ModuleCat.simpleIsoClassCount`. -/
theorem simpleIsoClassCount_def (Λ : Type u) [Ring Λ] [IsArtinianRing Λ] :
    simpleIsoClassCount Λ = (TauCeti.exists_isExhaustiveSimpleFamily Λ).choose :=
  rfl

/-- Every left Artinian ring `Λ` admits an exhaustive pairwise non-isomorphic family of simple
modules in `ModuleCat.{u} Λ` indexed by `Fin (simpleIsoClassCount Λ)`. -/
theorem exists_exhaustive_simple_family_card (Λ : Type u) [Ring Λ] [IsArtinianRing Λ] :
    ∃ S : Fin (simpleIsoClassCount Λ) → ModuleCat.{u} Λ,
      (∀ i, IsSimpleModule Λ (S i)) ∧
      (Pairwise fun i j ↦ ¬ Nonempty (S i ≅ S j)) ∧
      (∀ M : ModuleCat.{u} Λ, IsSimpleModule Λ M → ∃ i, Nonempty (M ≅ S i)) := by
  obtain ⟨T, hT, hTnoniso, hTexh⟩ := (TauCeti.exists_isExhaustiveSimpleFamily Λ).choose_spec
  refine ⟨fun i ↦ (T i).obj, hT, ?_, ?_⟩
  · intro i j hij ⟨e⟩
    exact (hTnoniso hij).false e.toLinearEquiv
  · intro M hM
    let : Module.Finite Λ M := inferInstance
    obtain ⟨i, ⟨e⟩⟩ := (TauCeti.isExhaustiveSimpleFamily_iff T).mp hTexh (FGModuleCat.of Λ M) hM
    exact ⟨i, ⟨e.toModuleIso⟩⟩

/-- Any finite exhaustive pairwise non-isomorphic family of simple modules in `ModuleCat.{u} Λ`
has cardinality equal to `simpleIsoClassCount Λ`. -/
theorem simpleIsoClassCount_eq_of_exhaustive {Λ : Type u} [Ring Λ] [IsArtinianRing Λ]
    {n : ℕ} (S : Fin n → ModuleCat.{u} Λ)
    (hS : ∀ i, IsSimpleModule Λ (S i))
    (hnoniso : Pairwise fun i j ↦ ¬ Nonempty (S i ≅ S j))
    (hexh : ∀ M : ModuleCat.{u} Λ, IsSimpleModule Λ M → ∃ i, Nonempty (M ≅ S i)) :
    simpleIsoClassCount Λ = n := by
  obtain ⟨T, hT, hTnoniso, hTexh⟩ := exists_exhaustive_simple_family_card Λ
  exact le_antisymm
    (by simpa using card_le_of_exhaustive_noniso T S hTnoniso fun i ↦ hexh (T i) (hT i))
    (by simpa using card_le_of_exhaustive_noniso S T hnoniso fun j ↦ hTexh (S j) (hS j))

/-- Over a left Artinian ring `Λ`, projective covers of an exhaustive simple family form an
exhaustive pairwise non-isomorphic family of indecomposable finitely generated projective modules
indexed by `Fin (simpleIsoClassCount Λ)`. -/
theorem exists_exhaustive_indecomp_proj_family (Λ : Type u) [Ring Λ] [IsArtinianRing Λ] :
    ∃ P : Fin (simpleIsoClassCount Λ) → (TauCeti.finiteProjectiveModules Λ).FullSubcategory,
      (∀ i, TauCeti.IsIndecomposableModule Λ (P i).obj) ∧
      (Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[Λ] ↥(P j).obj)) ∧
      TauCeti.IsExhaustiveIndecomposableProjectiveFamily P := by
  classical
  obtain ⟨S, hS, hSnoniso, hSexh⟩ := exists_exhaustive_simple_family_card Λ
  choose Q hcov using fun i : Fin (simpleIsoClassCount Λ) ↦
    TauCeti.exists_isProjectiveCover Λ (S i)
  let P : Fin (simpleIsoClassCount Λ) → (TauCeti.finiteProjectiveModules Λ).FullSubcategory :=
    fun i ↦
      let : IsSimpleModule Λ (S i) := hS i
      ⟨ModuleCat.of Λ ↥(Q i),
        finiteProjectiveModules_iff.mpr ⟨(hcov i).finite, (hcov i).projective⟩⟩
  let π : ∀ i, ↥(P i).obj →ₗ[Λ] S i := fun i ↦ Finsupp.linearCombination Λ id ∘ₗ (Q i).subtype
  have hcov' : ∀ i, IsProjectiveCover (π i) := hcov
  have hind : ∀ i, IsIndecomposableModule Λ (P i).obj := fun i ↦
    let : IsSimpleModule Λ (S i) := hS i
    (hcov' i).isIndecomposableModule
  refine ⟨P, hind, fun i j hij ↦ ⟨fun e ↦ ?_⟩, ?_⟩
  · have : IsSimpleModule Λ (S i) := hS i; have : IsSimpleModule Λ (S j) := hS j
    have : Nontrivial (S i) := IsSimpleModule.nontrivial Λ (S i)
    have : Nontrivial (S j) := IsSimpleModule.nontrivial Λ (S j)
    have : Module.Finite Λ ↥(P i).obj := (hcov i).finite
    have : Module.Projective Λ ↥(P i).obj := (hcov' i).projective
    have : IsSimpleModule Λ (↥(P i).obj ⧸ Ring.jacobson Λ • (⊤ : Submodule Λ ↥(P i).obj)) :=
      (hind i).isSimpleModule_quotient_jacobson_smul_top (TauCeti.isFiniteLength_of_finite Λ _)
    have hker_i := ker_eq_jacobson_smul_top_of_ne_zero
      (P := ↥(P i).obj) (LinearMap.ne_zero_of_surjective (hcov' i).surjective)
    have hker_j := ker_eq_jacobson_smul_top_of_ne_zero (P := ↥(P i).obj)
      (LinearMap.ne_zero_of_surjective (f := (π j).comp e.toLinearMap)
        ((hcov' j).surjective.comp e.surjective))
    have eSi := (Submodule.quotEquivOfEq _ _ hker_i.symm).trans
      ((π i).quotKerEquivOfSurjective (hcov' i).surjective)
    have eSj := (Submodule.quotEquivOfEq _ _ hker_j.symm).trans
      (((π j).comp e.toLinearMap).quotKerEquivOfSurjective
        ((hcov' j).surjective.comp e.surjective))
    exact hSnoniso hij ⟨(eSi.symm.trans eSj).toModuleIso⟩
  · rw [isExhaustiveIndecomposableProjectiveFamily_iff]
    intro X hX
    have hhead := hX.isSimpleModule_quotient_jacobson_smul_top
      (TauCeti.isFiniteLength_of_finite Λ X.obj)
    obtain ⟨i, ⟨eS⟩⟩ := hSexh
      (ModuleCat.of Λ (X.obj ⧸ Ring.jacobson Λ • (⊤ : Submodule Λ X.obj))) hhead
    have hmkQ : IsProjectiveCover (Ring.jacobson Λ • (⊤ : Submodule Λ X.obj)).mkQ :=
      isProjectiveCover_mkQ_smul_top_of_isNilpotent IsSemiprimaryRing.isNilpotent
    obtain ⟨eP, -⟩ := (hmkQ.comp eS.toLinearEquiv.surjective
      (by rw [LinearEquiv.ker]; exact isSuperfluous_bot)).exists_linearEquiv (hcov' i)
    exact ⟨i, ⟨eP⟩⟩

/-- Any quotient of a left Artinian ring by a two-sided ideal is left Artinian. -/
theorem isArtinianRing_quotient (Λ : Type u) [Ring Λ] [IsArtinianRing Λ]
    (I : Ideal Λ) [I.IsTwoSided] : IsArtinianRing (Λ ⧸ I) :=
  inferInstance

/-- Passing to a quotient ring `Λ ⧸ I` does not increase the number of simple isomorphism
classes. -/
theorem simpleIsoClassCount_quotient_le {Λ : Type u} [Ring Λ] [IsArtinianRing Λ]
    (I : Ideal Λ) [I.IsTwoSided] :
    simpleIsoClassCount (Λ ⧸ I) ≤ simpleIsoClassCount Λ := by
  obtain ⟨SQ, hSQ, hSQnoniso, -⟩ := exists_exhaustive_simple_family_card (Λ ⧸ I)
  obtain ⟨S, hS, -, hSexh⟩ := exists_exhaustive_simple_family_card Λ
  let R_SQ : Fin (simpleIsoClassCount (Λ ⧸ I)) → ModuleCat.{u} Λ := fun i ↦
    (restrictScalars (Ideal.Quotient.mk I)).obj (SQ i)
  have hRSQ : ∀ i, IsSimpleModule Λ (R_SQ i) := fun i ↦
    isSimpleModule_restrictScalars_mk I (SQ i) (hSQ i)
  have hRnoniso : Pairwise fun i j ↦ ¬ Nonempty (R_SQ i ≅ R_SQ j) := fun i j hij ⟨e⟩ ↦
    hSQnoniso hij (nonempty_linearEquiv_of_restrictScalars_mk I e)
  simpa using card_le_of_exhaustive_noniso R_SQ S hRnoniso fun i ↦ hSexh (R_SQ i) (hRSQ i)

end SimpleClassCount

/-! ### 2. Trace Ideal of a Projective Module -/

section TraceIdeal

/-- For a projective left `Λ`-module `P` and any left `Λ`-module `M`, `P ⟶ M` is subsingleton
if and only if `Module.traceIdeal Λ P` annihilates `M`. -/
theorem subsingleton_hom_iff_isTorsionBySet_traceIdeal {Λ : Type u} [Ring Λ]
    (P M : ModuleCat.{u} Λ) [Module.Projective Λ P] :
    Subsingleton (P ⟶ M) ↔ Module.IsTorsionBySet Λ M (Module.traceIdeal Λ P : Set Λ) := by
  constructor
  · intro hsub
    rw [Module.isTorsionBySet_iff_subset_annihilator, SetLike.coe_subset_coe,
      Module.traceIdeal_le_iff]
    intro φ x
    rw [Module.mem_annihilator]
    intro m
    have hf : ModuleCat.ofHom ((LinearMap.toSpanSingleton Λ M m).comp φ) = (0 : P ⟶ M) :=
      Subsingleton.elim _ _
    have hfx := congrArg (fun g : P ⟶ M ↦ g.hom x) hf
    simpa using hfx
  · intro htor
    refine ⟨fun f g ↦ ?_⟩
    suffices h0 : ∀ h : P ⟶ M, h = 0 from (h0 f).trans (h0 g).symm
    intro h
    obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective Λ P›
    apply ModuleCat.hom_ext
    ext x
    have hx : (Finsupp.linearCombination Λ id) (s x) = x := LinearMap.congr_fun hs x
    rw [← hx, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, ModuleCat.hom_zero,
      LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul]
    exact @htor (h.hom i) ⟨s x i, Module.apply_mem_traceIdeal ((Finsupp.lapply i).comp s) x⟩

end TraceIdeal

/-! ### 3. Indecomposable Summand Count and Basic Modules -/

section SummandCountAndBasic

private lemma isNoetherian_of_retract {Λ : Type u} [Ring Λ] {N M : ModuleCat.{u} Λ}
    [IsNoetherian Λ M] (r : Retract N M) : IsNoetherian Λ N :=
  isNoetherian_of_surjective r.r.hom (LinearMap.range_eq_top.mpr fun x ↦
    ⟨r.i.hom x, DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp r.retract) x⟩)

private lemma isArtinian_of_retract {Λ : Type u} [Ring Λ] {N M : ModuleCat.{u} Λ}
    [IsArtinian Λ M] (r : Retract N M) : IsArtinian Λ N :=
  isArtinian_of_surjective M r.r.hom fun x ↦
    ⟨r.i.hom x, DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp r.retract) x⟩

private lemma indecomposable_of_iso {Λ : Type u} [Ring Λ] {X Y : ModuleCat.{u} Λ}
    (e : X ≅ Y) (hX : Indecomposable X) : Indecomposable Y :=
  (indecomposable_iff_isIndecomposableModule Y).mpr
    (((indecomposable_iff_isIndecomposableModule X).mp hX).of_linearEquiv e.toLinearEquiv)

private def linearEquiv_prod_fin_succ {Λ : Type u} [Ring Λ] {n : ℕ}
    (P : Fin (n + 1) → ModuleCat.{u} Λ) :
    (∀ i : Fin (n + 1), P i) ≃ₗ[Λ] P 0 × (∀ i : Fin n, P i.succ) where
  toFun v := (v 0, fun i ↦ v i.succ)
  invFun w := Fin.cons w.1 w.2
  left_inv v := by
    ext i
    refine Fin.cases rfl (fun j ↦ rfl) i
  right_inv w := by
    ext <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def linearEquiv_biproduct_fin_succ {Λ : Type u} [Ring Λ] {n : ℕ}
    (P : Fin (n + 1) → ModuleCat.{u} Λ) :
    ↥(biproduct P) ≃ₗ[Λ] ↥(P 0) × ↥(biproduct (fun i : Fin n ↦ P i.succ)) :=
  (biproductIsoPi P).toLinearEquiv.trans
    ((linearEquiv_prod_fin_succ P).trans
      ((LinearEquiv.refl Λ (P 0)).prodCongr
        (biproductIsoPi (fun i : Fin n ↦ P i.succ)).toLinearEquiv.symm))

/-- Canonical `Λ`-linear equivalence between a finite biproduct `⨁ X` over `ι : Type*` and the
dependent product `∀ i, X i`. -/
noncomputable def biproductLinearEquivPi {Λ : Type u} [Ring Λ] {ι : Type*} [Fintype ι]
    (X : ι → ModuleCat.{u} Λ) : ↥(biproduct X) ≃ₗ[Λ] ∀ i, ↥(X i) where
  toFun x i := (biproduct.π X i) x
  map_add' x y := funext fun i ↦ map_add (biproduct.π X i).hom x y
  map_smul' r x := funext fun i ↦ map_smul (biproduct.π X i).hom r x
  invFun v := ∑ i : ι, (biproduct.ι X i) (v i)
  left_inv x := by
    have htot : (∑ i : ι, biproduct.π X i ≫ biproduct.ι X i) = 𝟙 (biproduct X) :=
      biproduct.hom_ext' _ _ fun i ↦ by
        rw [Preadditive.comp_sum, Finset.sum_eq_single i]
        · rw [biproduct.ι_π_self_assoc, Category.comp_id]
        · intro j _ hji
          rw [biproduct.ι_π_ne_assoc _ (Ne.symm hji), zero_comp]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hx := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom htot) x
    simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_comp,
      LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at hx
    exact hx
  right_inv v := funext fun i ↦ by
    dsimp only
    rw [map_sum, Finset.sum_eq_single i]
    · exact ConcreteCategory.congr_hom (biproduct.ι_π_self X i) (v i)
    · intro j _ hji
      have h0 : ((biproduct.ι X j ≫ biproduct.π X i) : X j ⟶ X i) = 0 :=
        biproduct.ι_π_ne X hji
      exact ConcreteCategory.congr_hom h0 (v j)
    · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- A binary biproduct of Noetherian modules in `ModuleCat.{u} Λ` is Noetherian. -/
scoped instance instIsNoetherianBiprod {Λ : Type u} [Ring Λ]
    (M N : ModuleCat.{u} Λ) [IsNoetherian Λ M] [IsNoetherian Λ N] :
    IsNoetherian Λ ↥(M ⊞ N) :=
  isNoetherian_of_linearEquiv (biprodIsoProd M N).toLinearEquiv.symm

/-- A binary biproduct of Artinian modules in `ModuleCat.{u} Λ` is Artinian. -/
scoped instance instIsArtinianBiprod {Λ : Type u} [Ring Λ]
    (M N : ModuleCat.{u} Λ) [IsArtinian Λ M] [IsArtinian Λ N] :
    IsArtinian Λ ↥(M ⊞ N) :=
  isArtinian_of_linearEquiv (biprodIsoProd M N).toLinearEquiv.symm

/-- A finite biproduct of Noetherian modules in `ModuleCat.{u} Λ` is Noetherian. -/
scoped instance instIsNoetherianBiproduct {Λ : Type u} [Ring Λ]
    {ι : Type*} [Finite ι] (X : ι → ModuleCat.{u} Λ) [∀ i, IsNoetherian Λ (X i)] :
    IsNoetherian Λ ↥(biproduct X) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  exact isNoetherian_of_linearEquiv (biproductLinearEquivPi X).symm

/-- A finite biproduct of Artinian modules in `ModuleCat.{u} Λ` is Artinian. -/
scoped instance instIsArtinianBiproduct {Λ : Type u} [Ring Λ]
    {ι : Type*} [Finite ι] (X : ι → ModuleCat.{u} Λ) [∀ i, IsArtinian Λ (X i)] :
    IsArtinian Λ ↥(biproduct X) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  exact isArtinian_of_linearEquiv (biproductLinearEquivPi X).symm

/-- The zero object of `ModuleCat.{u} Λ` is Noetherian. -/
scoped instance instIsNoetherianZero {Λ : Type u} [Ring Λ] :
    IsNoetherian Λ ↥(0 : ModuleCat.{u} Λ) :=
  have : Subsingleton ↥(0 : ModuleCat.{u} Λ) :=
    ModuleCat.isZero_iff_subsingleton.mp (isZero_zero _)
  inferInstance

/-- The zero object of `ModuleCat.{u} Λ` is Artinian. -/
scoped instance instIsArtinianZero {Λ : Type u} [Ring Λ] :
    IsArtinian Λ ↥(0 : ModuleCat.{u} Λ) :=
  have : Subsingleton ↥(0 : ModuleCat.{u} Λ) :=
    ModuleCat.isZero_iff_subsingleton.mp (isZero_zero _)
  isArtinian_of_finite

private lemma indecomposableMultiplicity_retract_le {Λ : Type u} [Ring Λ]
    {N M X : ModuleCat.{u} Λ} [IsNoetherian Λ M] [IsArtinian Λ M] [IsArtinian Λ N]
    (r : Retract N M) :
    TauCeti.indecomposableMultiplicity Λ N X ≤ TauCeti.indecomposableMultiplicity Λ M X := by
  let K := LinearMap.ker r.r.hom
  have : IsNoetherian Λ N := isNoetherian_of_retract r
  have hadd := TauCeti.indecomposableMultiplicity_eq_add_of_exact_of_rightInverse
    (A := Λ) (M := M) (N := X) (M₁ := K) (M₃ := N)
    (f := K.subtype) (g := r.r.hom) (σ := r.i.hom)
    K.injective_subtype (LinearMap.exact_subtype_ker_map r.r.hom)
    (fun x ↦ DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp r.retract) x)
  omega

private lemma indecomposableMultiplicity_biprod_eq {Λ : Type u} [Ring Λ]
    (M N X : ModuleCat.{u} Λ) [IsNoetherian Λ M] [IsArtinian Λ M]
    [IsNoetherian Λ N] [IsArtinian Λ N] :
    TauCeti.indecomposableMultiplicity Λ ↥(M ⊞ N) X =
      TauCeti.indecomposableMultiplicity Λ M X + TauCeti.indecomposableMultiplicity Λ N X := by
  rw [TauCeti.indecomposableMultiplicity_eq_of_linearEquiv (biprodIsoProd M N).toLinearEquiv,
    TauCeti.indecomposableMultiplicity_prod]

private lemma indecomposableMultiplicity_biproduct_fin {Λ : Type u} [Ring Λ]
    {n : ℕ} (P : Fin n → ModuleCat.{u} Λ) [∀ i, IsNoetherian Λ (P i)] [∀ i, IsArtinian Λ (P i)]
    (X : ModuleCat.{u} Λ) :
    TauCeti.indecomposableMultiplicity Λ ↥(biproduct P) X =
      ∑ i : Fin n, TauCeti.indecomposableMultiplicity Λ (P i) X := by
  induction n with
  | zero =>
    have : Subsingleton ↥(biproduct P) := (biproductIsoPi P).toLinearEquiv.toEquiv.subsingleton
    rw [TauCeti.indecomposableMultiplicity_eq_zero_of_subsingleton, Finset.univ_eq_empty,
      Finset.sum_empty]
  | succ n ih =>
    rw [TauCeti.indecomposableMultiplicity_eq_of_linearEquiv (linearEquiv_biproduct_fin_succ P),
      TauCeti.indecomposableMultiplicity_prod, ih (fun i ↦ P i.succ), Fin.sum_univ_succ]

private lemma indecomposableMultiplicity_biproduct_eq_sum {Λ : Type u} [Ring Λ]
    {ι : Type*} [Fintype ι] (P : ι → ModuleCat.{u} Λ)
    [∀ i, IsNoetherian Λ (P i)] [∀ i, IsArtinian Λ (P i)] (X : ModuleCat.{u} Λ) :
    TauCeti.indecomposableMultiplicity Λ ↥(biproduct P) X =
      ∑ i : ι, TauCeti.indecomposableMultiplicity Λ (P i) X := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let ePi : ↥(biproduct P) ≃ₗ[Λ] ↥(biproduct (fun k ↦ P (e.symm k))) :=
    (biproductLinearEquivPi P).trans
      ((LinearEquiv.piCongrLeft Λ (fun j ↦ ↥(P j)) e.symm).symm.trans
        (biproductLinearEquivPi (fun k ↦ P (e.symm k))).symm)
  rw [TauCeti.indecomposableMultiplicity_eq_of_linearEquiv ePi,
    indecomposableMultiplicity_biproduct_fin]
  exact e.symm.sum_comp (fun i ↦ TauCeti.indecomposableMultiplicity Λ (P i) X)

private lemma indecomposableMultiplicity_biproduct_pos_iff {Λ : Type u} [Ring Λ]
    {ι : Type*} [Finite ι] (P : ι → ModuleCat.{u} Λ)
    [∀ i, IsNoetherian Λ (P i)] [∀ i, IsArtinian Λ (P i)]
    (hP : ∀ i, Indecomposable (P i)) (X : ModuleCat.{u} Λ) :
    0 < TauCeti.indecomposableMultiplicity Λ ↥(biproduct P) X ↔ ∃ i, Nonempty (X ≅ P i) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  rw [indecomposableMultiplicity_biproduct_eq_sum, Finset.sum_pos_iff]
  constructor
  · rintro ⟨i, -, hi⟩
    refine ⟨i, ?_⟩
    by_contra hno
    have hne : IsEmpty (↥(P i) ≃ₗ[Λ] ↥X) := ⟨fun e ↦ hno ⟨e.symm.toModuleIso⟩⟩
    have hind : IsIndecomposableModule Λ (P i) :=
      (indecomposable_iff_isIndecomposableModule _).mp (hP i)
    rw [TauCeti.indecomposableMultiplicity_eq_zero_of_isEmpty_linearEquiv hind hne] at hi
    exact Nat.lt_irrefl 0 hi
  · rintro ⟨i, ⟨e⟩⟩
    refine ⟨i, Finset.mem_univ i, ?_⟩
    have hind : IsIndecomposableModule Λ (P i) :=
      (indecomposable_iff_isIndecomposableModule _).mp (hP i)
    rw [TauCeti.indecomposableMultiplicity_self hind e.symm.toLinearEquiv]
    exact Nat.zero_lt_one

/-- The set of isomorphism classes of indecomposable direct summands of an Artinian module `M`
in `ModuleCat.{u} Λ`. -/
noncomputable def summandIsoClassSet {Λ : Type u} [Ring Λ] (M : ModuleCat.{u} Λ)
    [IsArtinian Λ M] :
    Set (Quotient (CategoryTheory.isIsomorphicSetoid (ModuleCat.{u} Λ))) :=
  { C | ∃ X : ModuleCat.{u} Λ,
    Indecomposable X ∧ 0 < TauCeti.indecomposableMultiplicity Λ M X ∧ C = Quotient.mk _ X }

/-- Definitional unfolding of `ModuleCat.summandIsoClassSet`. -/
theorem summandIsoClassSet_def {Λ : Type u} [Ring Λ] (M : ModuleCat.{u} Λ) [IsArtinian Λ M] :
    summandIsoClassSet M = { C | ∃ X : ModuleCat.{u} Λ,
      Indecomposable X ∧ 0 < TauCeti.indecomposableMultiplicity Λ M X ∧ C = Quotient.mk _ X } :=
  rfl

/-- Membership characterization for `ModuleCat.summandIsoClassSet`. -/
theorem mem_summandIsoClassSet_iff {Λ : Type u} [Ring Λ] (M : ModuleCat.{u} Λ)
    [IsArtinian Λ M] (C : Quotient (CategoryTheory.isIsomorphicSetoid (ModuleCat.{u} Λ))) :
    C ∈ summandIsoClassSet M ↔ ∃ X : ModuleCat.{u} Λ,
      Indecomposable X ∧ 0 < TauCeti.indecomposableMultiplicity Λ M X ∧ C = Quotient.mk _ X :=
  Iff.rfl

/-- An isomorphism class `Quotient.mk _ X` belongs to `summandIsoClassSet M` if and only if
`X` is indecomposable and has positive Krull–Schmidt multiplicity in `M`. -/
@[simp]
theorem mk_mem_summandIsoClassSet_iff {Λ : Type u} [Ring Λ] (M X : ModuleCat.{u} Λ)
    [IsArtinian Λ M] :
    Quotient.mk (CategoryTheory.isIsomorphicSetoid (ModuleCat.{u} Λ)) X ∈ summandIsoClassSet M ↔
      Indecomposable X ∧ 0 < TauCeti.indecomposableMultiplicity Λ M X := by
  constructor
  · rintro ⟨Y, hY, hpos, heq⟩
    obtain ⟨e⟩ := Quotient.exact heq
    refine ⟨indecomposable_of_iso e.symm hY, ?_⟩
    rwa [TauCeti.indecomposableMultiplicity_congr e.toLinearEquiv]
  · exact fun ⟨hX, hpos⟩ ↦ ⟨X, hX, hpos, rfl⟩

/-- The number of pairwise non-isomorphic indecomposable direct summands of an Artinian module
`M` in `ModuleCat.{u} Λ`. -/
noncomputable def indecSummandCount {Λ : Type u} [Ring Λ] (M : ModuleCat.{u} Λ)
    [IsArtinian Λ M] : ℕ :=
  Nat.card (summandIsoClassSet M)

/-- Definitional unfolding of `ModuleCat.indecSummandCount`. -/
theorem indecSummandCount_def {Λ : Type u} [Ring Λ] (M : ModuleCat.{u} Λ) [IsArtinian Λ M] :
    indecSummandCount M = Nat.card (summandIsoClassSet M) :=
  rfl

/-- An Artinian module `M` is **basic** if every indecomposable module occurs with Krull–Schmidt
multiplicity at most `1` in `M`. -/
def IsBasicModule {Λ : Type u} [Ring Λ] (M : ModuleCat.{u} Λ) [IsArtinian Λ M] : Prop :=
  ∀ X : ModuleCat.{u} Λ, Indecomposable X → TauCeti.indecomposableMultiplicity Λ M X ≤ 1

/-- Definitional unfolding of `ModuleCat.IsBasicModule`. -/
theorem isBasicModule_def {Λ : Type u} [Ring Λ] (M : ModuleCat.{u} Λ) [IsArtinian Λ M] :
    IsBasicModule M =
      ∀ X : ModuleCat.{u} Λ, Indecomposable X → TauCeti.indecomposableMultiplicity Λ M X ≤ 1 :=
  rfl

/-- Characterization of `ModuleCat.IsBasicModule`. -/
@[simp, grind =]
theorem isBasicModule_iff {Λ : Type u} [Ring Λ] (M : ModuleCat.{u} Λ) [IsArtinian Λ M] :
    IsBasicModule M ↔
      ∀ X : ModuleCat.{u} Λ, Indecomposable X → TauCeti.indecomposableMultiplicity Λ M X ≤ 1 :=
  Iff.rfl

private lemma exists_indecomp_biproduct_fin {Λ : Type u} [Ring Λ] (M : ModuleCat.{u} Λ)
    [IsNoetherian Λ M] [IsArtinian Λ M] :
    ∃ (n : ℕ) (P : Fin n → ModuleCat.{u} Λ)
      (_ : ∀ i, IsNoetherian Λ (P i)) (_ : ∀ i, IsArtinian Λ (P i)),
      (∀ i, Indecomposable (P i)) ∧ Nonempty (M ≅ biproduct P) := by
  obtain ⟨n, P, hP, ⟨e⟩⟩ := TauCeti.exists_indecomposable_iso_biproduct M
  exact ⟨n, P,
    fun i ↦ isNoetherian_of_retract ⟨biproduct.ι P i ≫ e.inv, e.hom ≫ biproduct.π P i, by simp⟩,
    fun i ↦ isArtinian_of_retract ⟨biproduct.ι P i ≫ e.inv, e.hom ≫ biproduct.π P i, by simp⟩,
    hP, ⟨e⟩⟩

private lemma exists_iso_summand_of_pos_multiplicity {Λ : Type u} [Ring Λ]
    {M X : ModuleCat.{u} Λ} [IsNoetherian Λ M] [IsArtinian Λ M]
    (hpos : 0 < TauCeti.indecomposableMultiplicity Λ M X) :
    Nonempty (Retract X M) := by
  obtain ⟨n, P, hNoe, hArt, hP, ⟨e⟩⟩ := exists_indecomp_biproduct_fin M
  rw [TauCeti.indecomposableMultiplicity_eq_of_linearEquiv e.toLinearEquiv,
    indecomposableMultiplicity_biproduct_pos_iff P hP] at hpos
  obtain ⟨i, ⟨eX⟩⟩ := hpos
  exact ⟨⟨eX.hom ≫ biproduct.ι P i ≫ e.inv, e.hom ≫ biproduct.π P i ≫ eX.inv, by simp⟩⟩

private lemma nonempty_linearEquiv_of_pos_multiplicity {Λ : Type u} [Ring Λ]
    {A B : ModuleCat.{u} Λ} [IsArtinian Λ A] (hA : IsIndecomposableModule Λ A)
    (hpos : 0 < TauCeti.indecomposableMultiplicity Λ A B) : Nonempty (↥A ≃ₗ[Λ] ↥B) := by
  by_contra hno
  rw [TauCeti.indecomposableMultiplicity_eq_zero_of_isEmpty_linearEquiv hA
    (not_nonempty_iff.mp hno)] at hpos
  exact Nat.lt_irrefl 0 hpos

private lemma summandIsoClassSet_finite {Λ : Type u} [Ring Λ] (M : ModuleCat.{u} Λ)
    [IsNoetherian Λ M] [IsArtinian Λ M] : (summandIsoClassSet M).Finite := by
  obtain ⟨n, P, hNoe, hArt, hP, ⟨e⟩⟩ := exists_indecomp_biproduct_fin M
  refine (Set.finite_range (fun i : Fin n ↦
    Quotient.mk (CategoryTheory.isIsomorphicSetoid (ModuleCat.{u} Λ)) (P i))).subset ?_
  rintro C ⟨X, -, hpos, rfl⟩
  rw [TauCeti.indecomposableMultiplicity_eq_of_linearEquiv e.toLinearEquiv,
    indecomposableMultiplicity_biproduct_pos_iff P hP] at hpos
  obtain ⟨i, ⟨eX⟩⟩ := hpos
  exact ⟨i, Quotient.sound ⟨eX.symm⟩⟩

private lemma summandIsoClassSet_eq_of_iso {Λ : Type u} [Ring Λ] {M N : ModuleCat.{u} Λ}
    [IsNoetherian Λ M] [IsArtinian Λ M] [IsArtinian Λ N] (e : M ≅ N) :
    summandIsoClassSet M = summandIsoClassSet N := by
  ext C; simp only [mem_summandIsoClassSet_iff]
  refine exists_congr fun X ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  rw [TauCeti.indecomposableMultiplicity_eq_of_linearEquiv (N := X) e.toLinearEquiv]

private lemma summandIsoClassSet_biprod {Λ : Type u} [Ring Λ] (M N : ModuleCat.{u} Λ)
    [IsNoetherian Λ M] [IsArtinian Λ M] [IsNoetherian Λ N] [IsArtinian Λ N] :
    summandIsoClassSet (M ⊞ N) = summandIsoClassSet M ∪ summandIsoClassSet N := by
  ext C
  constructor
  · rintro ⟨X, hX, hpos, rfl⟩
    rw [indecomposableMultiplicity_biprod_eq] at hpos
    by_cases h1 : TauCeti.indecomposableMultiplicity Λ M X = 0
    · exact Or.inr ⟨X, hX, by omega, rfl⟩
    · exact Or.inl ⟨X, hX, Nat.pos_of_ne_zero h1, rfl⟩
  · rintro (⟨X, hX, hpos, rfl⟩ | ⟨X, hX, hpos, rfl⟩)
    · exact ⟨X, hX, by rw [indecomposableMultiplicity_biprod_eq]; omega, rfl⟩
    · exact ⟨X, hX, by rw [indecomposableMultiplicity_biprod_eq]; omega, rfl⟩

/-- Isomorphic finite-length modules have equal indecomposable summand counts. -/
theorem indecSummandCount_eq_of_iso {Λ : Type u} [Ring Λ] {M N : ModuleCat.{u} Λ}
    [IsNoetherian Λ M] [IsArtinian Λ M] [IsArtinian Λ N] (e : M ≅ N) :
    indecSummandCount M = indecSummandCount N := by
  rw [indecSummandCount_def, indecSummandCount_def, summandIsoClassSet_eq_of_iso e]

/-- Every zero object has indecomposable summand count `0`. -/
@[simp]
theorem indecSummandCount_zero {Λ : Type u} [Ring Λ] (M : ModuleCat.{u} Λ)
    [IsArtinian Λ M] (hM : IsZero M) : indecSummandCount M = 0 := by
  have : Subsingleton M := ModuleCat.isZero_iff_subsingleton.mp hM
  have hbot : summandIsoClassSet M = ∅ := by
    ext C
    simp [mem_summandIsoClassSet_iff, TauCeti.indecomposableMultiplicity_eq_zero_of_subsingleton]
  rw [indecSummandCount_def, hbot, Nat.card_coe_set_eq, Set.ncard_empty]

/-- Every indecomposable Artinian module has indecomposable summand count `1`. -/
theorem indecSummandCount_eq_one_of_indecomposable {Λ : Type u} [Ring Λ] {M : ModuleCat.{u} Λ}
    [IsArtinian Λ M] (hM : Indecomposable M) : indecSummandCount M = 1 := by
  have hind : IsIndecomposableModule Λ M := (indecomposable_iff_isIndecomposableModule M).mp hM
  have hset : summandIsoClassSet M =
      {Quotient.mk (CategoryTheory.isIsomorphicSetoid (ModuleCat.{u} Λ)) M} := by
    ext C
    refine ⟨fun ⟨X, _, hpos, hC⟩ ↦ hC ▸ Quotient.sound
      ⟨(nonempty_linearEquiv_of_pos_multiplicity hind hpos).some.symm.toModuleIso⟩, fun hC ↦ ?_⟩
    exact Set.mem_singleton_iff.mp hC ▸ ⟨M, hM, by
      rw [TauCeti.indecomposableMultiplicity_self hind (LinearEquiv.refl Λ M)]
      exact Nat.zero_lt_one, rfl⟩
  rw [indecSummandCount_def, hset, Nat.card_coe_set_eq, Set.ncard_singleton]

/-- Basicity is invariant under isomorphism. -/
theorem isBasicModule_of_iso {Λ : Type u} [Ring Λ] {M N : ModuleCat.{u} Λ}
    [IsNoetherian Λ M] [IsArtinian Λ M] [IsArtinian Λ N] (e : M ≅ N)
    (hM : IsBasicModule M) : IsBasicModule N := by
  rw [isBasicModule_iff] at hM ⊢; intro X hX
  rw [← TauCeti.indecomposableMultiplicity_eq_of_linearEquiv e.toLinearEquiv]
  exact hM X hX

/-- Every direct summand (retract) of a basic finite-length module is basic. -/
theorem isBasicModule_of_retract {Λ : Type u} [Ring Λ] {N M : ModuleCat.{u} Λ}
    [IsNoetherian Λ M] [IsArtinian Λ M] [IsArtinian Λ N] (r : Retract N M)
    (hM : IsBasicModule M) : IsBasicModule N := by
  rw [isBasicModule_iff] at hM ⊢
  exact fun X hX ↦ (indecomposableMultiplicity_retract_le r).trans (hM X hX)

/-- Every zero object is basic. -/
theorem isBasicModule_zero {Λ : Type u} [Ring Λ] (M : ModuleCat.{u} Λ) [IsArtinian Λ M]
    (hM : IsZero M) : IsBasicModule M := by
  have : Subsingleton M := ModuleCat.isZero_iff_subsingleton.mp hM
  simp [TauCeti.indecomposableMultiplicity_eq_zero_of_subsingleton]

/-- Every indecomposable Artinian module is basic. -/
theorem isBasicModule_of_indecomposable {Λ : Type u} [Ring Λ] {M : ModuleCat.{u} Λ}
    [IsArtinian Λ M] (hM : Indecomposable M) : IsBasicModule M := by
  have hind : IsIndecomposableModule Λ M := (indecomposable_iff_isIndecomposableModule M).mp hM
  rw [isBasicModule_iff]
  intro X _
  by_cases h : Nonempty (M ≃ₗ[Λ] X)
  · rw [TauCeti.indecomposableMultiplicity_self hind h.some]
  · rw [TauCeti.indecomposableMultiplicity_eq_zero_of_isEmpty_linearEquiv hind
      (not_nonempty_iff.mp h)]
    exact Nat.zero_le 1

/-- A finite biproduct of finite-length modules is basic if and only if each summand is basic and
the summands share no indecomposable direct summands up to isomorphism. -/
theorem isBasicModule_biproduct_iff {Λ : Type u} [Ring Λ] {ι : Type*} [Finite ι]
    (X : ι → ModuleCat.{u} Λ) [∀ i, IsNoetherian Λ (X i)] [∀ i, IsArtinian Λ (X i)] :
    IsBasicModule (biproduct X) ↔
      (∀ i, IsBasicModule (X i)) ∧
      Pairwise fun i j ↦ Disjoint (summandIsoClassSet (X i)) (summandIsoClassSet (X j)) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  simp only [isBasicModule_iff, indecomposableMultiplicity_biproduct_eq_sum]
  constructor
  · intro h
    refine ⟨fun i Z hZ ↦ (Finset.single_le_sum (f := fun k ↦
        TauCeti.indecomposableMultiplicity Λ (X k) Z)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans (h Z hZ), fun i j hij ↦ ?_⟩
    dsimp only; rw [Set.disjoint_left]
    rintro C ⟨Z, hZ, hZi, rfl⟩ hCj
    obtain ⟨_, hZj⟩ := (mk_mem_summandIsoClassSet_iff (X j) Z).mp hCj
    have hle := h Z hZ
    have hsum : TauCeti.indecomposableMultiplicity Λ (X i) Z +
        TauCeti.indecomposableMultiplicity Λ (X j) Z ≤
        ∑ k : ι, TauCeti.indecomposableMultiplicity Λ (X k) Z := by
      simpa [Finset.sum_erase_eq_sub, hij] using Finset.add_le_sum (s := Finset.univ)
        (f := fun k ↦ TauCeti.indecomposableMultiplicity Λ (X k) Z)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ j) hij
    omega
  · rintro ⟨hbasic, hdisj⟩ Z hZ
    by_cases hex : ∃ i, 0 < TauCeti.indecomposableMultiplicity Λ (X i) Z
    · obtain ⟨i, hi⟩ := hex
      have hzero : ∀ j ≠ i, TauCeti.indecomposableMultiplicity Λ (X j) Z = 0 := fun j hji ↦ by
        by_contra hne
        exact (Set.disjoint_left.mp (hdisj hji))
          ((mk_mem_summandIsoClassSet_iff (X j) Z).mpr ⟨hZ, Nat.pos_of_ne_zero hne⟩)
          ((mk_mem_summandIsoClassSet_iff (X i) Z).mpr ⟨hZ, hi⟩)
      rw [Finset.sum_eq_single i (fun j _ hj ↦ hzero j hj)
        (fun hi' ↦ (hi' (Finset.mem_univ i)).elim)]
      exact hbasic i Z hZ
    · push Not at hex
      simp [fun i ↦ Nat.le_zero.mp (hex i)]

/-- A finite biproduct of finite-length indecomposable modules is basic if and only if the
summands are pairwise non-isomorphic. -/
theorem isBasicModule_biproduct_of_indecomposable_iff {Λ : Type u} [Ring Λ] {ι : Type*} [Finite ι]
    (X : ι → ModuleCat.{u} Λ) [∀ i, IsNoetherian Λ (X i)] [∀ i, IsArtinian Λ (X i)]
    (hX : ∀ i, Indecomposable (X i)) :
    IsBasicModule (biproduct X) ↔ Pairwise fun i j ↦ ¬ Nonempty (X i ≅ X j) := by
  rw [isBasicModule_biproduct_iff]
  refine ⟨fun ⟨_, hdisj⟩ i j hij ⟨e⟩ ↦ ?_,
    fun hnoniso ↦ ⟨fun i ↦ isBasicModule_of_indecomposable (hX i), ?_⟩⟩
  · have hind_i := (indecomposable_iff_isIndecomposableModule _).mp (hX i)
    have hind_j := (indecomposable_iff_isIndecomposableModule _).mp (hX j)
    refine Set.disjoint_left.mp (hdisj hij)
      ((mk_mem_summandIsoClassSet_iff (X i) (X i)).mpr ⟨hX i, by
        rw [TauCeti.indecomposableMultiplicity_self hind_i (LinearEquiv.refl Λ _)]
        exact Nat.zero_lt_one⟩)
      ((mk_mem_summandIsoClassSet_iff (X j) (X i)).mpr ⟨hX i, by
        rw [TauCeti.indecomposableMultiplicity_self hind_j e.symm.toLinearEquiv]
        exact Nat.zero_lt_one⟩)
  · intro i j hij
    rw [Set.disjoint_left]
    rintro C ⟨Z, hZ, hZi, rfl⟩ hCj
    obtain ⟨_, hZj⟩ := (mk_mem_summandIsoClassSet_iff (X j) Z).mp hCj
    have hind_i := (indecomposable_iff_isIndecomposableModule _).mp (hX i)
    have hind_j := (indecomposable_iff_isIndecomposableModule _).mp (hX j)
    exact hnoniso hij ⟨((nonempty_linearEquiv_of_pos_multiplicity hind_i hZi).some.trans
      (nonempty_linearEquiv_of_pos_multiplicity hind_j hZj).some.symm).toModuleIso⟩

/-- A binary biproduct `M ⊞ N` of finite-length modules is basic if and only if `M` and `N` are
basic and have disjoint sets of indecomposable summand isomorphism classes. -/
theorem isBasicModule_biprod_iff {Λ : Type u} [Ring Λ] (M N : ModuleCat.{u} Λ)
    [IsNoetherian Λ M] [IsArtinian Λ M] [IsNoetherian Λ N] [IsArtinian Λ N] :
    IsBasicModule (M ⊞ N) ↔
      IsBasicModule M ∧ IsBasicModule N ∧
        Disjoint (summandIsoClassSet M) (summandIsoClassSet N) := by
  simp only [isBasicModule_iff, indecomposableMultiplicity_biprod_eq]
  constructor
  · intro h
    refine ⟨fun X hX ↦ by have := h X hX; omega, fun X hX ↦ by have := h X hX; omega, ?_⟩
    rw [Set.disjoint_left]
    rintro C ⟨X, hX, hM, rfl⟩ hCN
    obtain ⟨_, hN⟩ := (mk_mem_summandIsoClassSet_iff N X).mp hCN
    have := h X hX; omega
  · rintro ⟨hM, hN, hdisj⟩ X hX
    by_cases h1 : 0 < TauCeti.indecomposableMultiplicity Λ M X
    · have h2 : TauCeti.indecomposableMultiplicity Λ N X = 0 := by
        by_contra hne
        exact Set.disjoint_left.mp hdisj ((mk_mem_summandIsoClassSet_iff M X).mpr ⟨hX, h1⟩)
          ((mk_mem_summandIsoClassSet_iff N X).mpr ⟨hX, Nat.pos_of_ne_zero hne⟩)
      have := hM X hX; omega
    · have h1' : TauCeti.indecomposableMultiplicity Λ M X = 0 := Nat.eq_zero_of_not_pos h1
      have := hN X hX; omega

/-- The indecomposable summand count of a finite biproduct of pairwise non-isomorphic
indecomposable finite-length modules equals the cardinality of the index type. -/
theorem indecSummandCount_eq_card_of_biproduct {Λ : Type u} [Ring Λ] {ι : Type*} [Finite ι]
    (X : ι → ModuleCat.{u} Λ) [∀ i, IsNoetherian Λ (X i)] [∀ i, IsArtinian Λ (X i)]
    (hX : ∀ i, Indecomposable (X i))
    (hnoniso : Pairwise fun i j ↦ ¬ Nonempty (X i ≅ X j)) :
    indecSummandCount (biproduct X) = Nat.card ι := by
  let f : ι → summandIsoClassSet (biproduct X) := fun i ↦
    ⟨Quotient.mk (CategoryTheory.isIsomorphicSetoid (ModuleCat.{u} Λ)) (X i),
      (mk_mem_summandIsoClassSet_iff (biproduct X) (X i)).mpr
        ⟨hX i, (indecomposableMultiplicity_biproduct_pos_iff X hX (X i)).mpr ⟨i, ⟨Iso.refl _⟩⟩⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ ?_, fun ⟨C, hC⟩ ↦ ?_⟩
    · by_contra hne
      exact hnoniso hne (Quotient.exact (congrArg Subtype.val hij))
    · obtain ⟨Z, hZ, hpos, rfl⟩ := hC
      rw [indecomposableMultiplicity_biproduct_pos_iff X hX] at hpos
      obtain ⟨i, ⟨e⟩⟩ := hpos
      exact ⟨i, Subtype.ext (Quotient.sound ⟨e.symm⟩)⟩
  rw [indecSummandCount_def]
  exact (Nat.card_eq_of_bijective f hbij).symm

/-- A retract of a finite-length module has indecomposable summand count at most that of the
ambient module. -/
theorem indecSummandCount_le_of_retract {Λ : Type u} [Ring Λ] {N M : ModuleCat.{u} Λ}
    [IsNoetherian Λ M] [IsArtinian Λ M] [IsArtinian Λ N] (r : Retract N M) :
    indecSummandCount N ≤ indecSummandCount M := by
  have hsub : summandIsoClassSet N ⊆ summandIsoClassSet M := fun _ ⟨X, hX, hpos, hC⟩ ↦
    ⟨X, hX, lt_of_lt_of_le hpos (indecomposableMultiplicity_retract_le r), hC⟩
  rw [indecSummandCount_def, indecSummandCount_def, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  exact Set.ncard_le_ncard hsub (summandIsoClassSet_finite M)

/-- The indecomposable summand count of a binary biproduct is at most the sum of the counts of
its factors. -/
theorem indecSummandCount_biprod_le {Λ : Type u} [Ring Λ] (M N : ModuleCat.{u} Λ)
    [IsNoetherian Λ M] [IsArtinian Λ M] [IsNoetherian Λ N] [IsArtinian Λ N] :
    indecSummandCount (M ⊞ N) ≤ indecSummandCount M + indecSummandCount N := by
  simp only [indecSummandCount_def, summandIsoClassSet_biprod, Nat.card_coe_set_eq]
  exact Set.ncard_union_le _ _

/-- When two finite-length modules share no indecomposable direct summands up to isomorphism, the
indecomposable summand count of their biproduct equals the sum of their counts. -/
theorem indecSummandCount_biprod_eq_add_of_disjoint {Λ : Type u} [Ring Λ] (M N : ModuleCat.{u} Λ)
    [IsNoetherian Λ M] [IsArtinian Λ M] [IsNoetherian Λ N] [IsArtinian Λ N]
    (hdisj : Disjoint (summandIsoClassSet M) (summandIsoClassSet N)) :
    indecSummandCount (M ⊞ N) = indecSummandCount M + indecSummandCount N := by
  simp only [indecSummandCount_def, summandIsoClassSet_biprod, Nat.card_coe_set_eq]
  exact Set.ncard_union_eq hdisj (summandIsoClassSet_finite M) (summandIsoClassSet_finite N)

/-- Deduplication of a finite-length module `M`: produces a family of `indecSummandCount M`
pairwise non-isomorphic indecomposable retracts of `M` exhausting all indecomposable summands
of `M` up to isomorphism, whose biproduct `B` is basic with `indecSummandCount B =
indecSummandCount M` and `TauCeti.additiveClosure B = TauCeti.additiveClosure M`. -/
theorem exists_dedup_indecomposables_card {Λ : Type u} [Ring Λ] (M : ModuleCat.{u} Λ)
    [IsNoetherian Λ M] [IsArtinian Λ M] :
    ∃ (X : Fin (indecSummandCount M) → ModuleCat.{u} Λ)
      (_ : ∀ i, IsNoetherian Λ (X i)) (_ : ∀ i, IsArtinian Λ (X i)),
      (∀ i, Indecomposable (X i)) ∧
      (Pairwise fun i j ↦ ¬ Nonempty (X i ≅ X j)) ∧
      (∀ i, Nonempty (Retract (X i) M)) ∧
      (∀ Y : ModuleCat.{u} Λ, Retract Y M → Indecomposable Y → ∃ i, Nonempty (Y ≅ X i)) ∧
      IsBasicModule (biproduct X) ∧
      indecSummandCount (biproduct X) = indecSummandCount M ∧
      TauCeti.additiveClosure (biproduct X) = TauCeti.additiveClosure M := by
  classical
  have : Finite (summandIsoClassSet M) := (summandIsoClassSet_finite M).to_subtype
  let e : (summandIsoClassSet M) ≃ Fin (indecSummandCount M) :=
    Finite.equivFinOfCardEq (indecSummandCount_def M).symm
  let X : Fin (indecSummandCount M) → ModuleCat.{u} Λ := fun i ↦ (e.symm i).2.choose
  have hXind : ∀ i, Indecomposable (X i) := fun i ↦ (e.symm i).2.choose_spec.1
  have hXmk : ∀ i, (e.symm i).1 =
      Quotient.mk (CategoryTheory.isIsomorphicSetoid (ModuleCat.{u} Λ)) (X i) := fun i ↦
    (e.symm i).2.choose_spec.2.2
  have hXret : ∀ i, Nonempty (Retract (X i) M) := fun i ↦
    exists_iso_summand_of_pos_multiplicity (e.symm i).2.choose_spec.2.1
  have hXNoe : ∀ i, IsNoetherian Λ (X i) := fun i ↦ isNoetherian_of_retract (hXret i).some
  have hXArt : ∀ i, IsArtinian Λ (X i) := fun i ↦ isArtinian_of_retract (hXret i).some
  have hXnoniso : Pairwise fun i j ↦ ¬ Nonempty (X i ≅ X j) := fun i j hij ⟨eij⟩ ↦ hij <|
    e.symm.injective <| Subtype.ext <| (hXmk i).trans
      ((Quotient.sound (s := CategoryTheory.isIsomorphicSetoid (ModuleCat.{u} Λ)) ⟨eij⟩).trans
        (hXmk j).symm)
  have hYex : ∀ Y : ModuleCat.{u} Λ, Retract Y M → Indecomposable Y →
      ∃ i, Nonempty (Y ≅ X i) := fun Y rY hY ↦ by
    have : IsArtinian Λ Y := isArtinian_of_retract rY
    have hYpos : 0 < TauCeti.indecomposableMultiplicity Λ M Y := by
      have h1 : TauCeti.indecomposableMultiplicity Λ Y Y = 1 :=
        TauCeti.indecomposableMultiplicity_self
          ((indecomposable_iff_isIndecomposableModule _).mp hY) (LinearEquiv.refl Λ Y)
      have hle := indecomposableMultiplicity_retract_le (X := Y) rY
      omega
    let C : summandIsoClassSet M :=
      ⟨Quotient.mk _ Y, (mk_mem_summandIsoClassSet_iff M Y).mpr ⟨hY, hYpos⟩⟩
    exact ⟨e C, Quotient.exact (by simpa [C] using hXmk (e C))⟩
  have hadd : TauCeti.additiveClosure (biproduct X) = TauCeti.additiveClosure M := by
    refine le_antisymm ?_ ?_
    · rw [TauCeti.additiveClosure_le_iff]
      refine (TauCeti.additiveClosure M).prop_of_isLimit (biproduct.isLimit X) fun ⟨i⟩ ↦ ?_
      exact TauCeti.additiveClosure_iff.mpr ⟨1, ⟨(hXret i).some.trans
        ⟨biproduct.ι (fun _ : Fin 1 ↦ M) 0, biproduct.π _ 0, by simp⟩⟩⟩
    · rw [TauCeti.additiveClosure_le_iff]
      obtain ⟨n, P, hP, ⟨eM⟩⟩ := TauCeti.exists_indecomposable_iso_biproduct M
      refine (TauCeti.additiveClosure (biproduct X)).prop_of_iso eM.symm
        ((TauCeti.additiveClosure (biproduct X)).prop_of_isLimit (biproduct.isLimit P) fun ⟨k⟩ ↦ ?_)
      obtain ⟨i, ⟨ePk⟩⟩ := hYex (P k)
        ⟨biproduct.ι P k ≫ eM.inv, eM.hom ≫ biproduct.π P k, by simp⟩ (hP k)
      exact (TauCeti.additiveClosure (biproduct X)).prop_of_retract
        ⟨ePk.hom ≫ biproduct.ι X i, biproduct.π X i ≫ ePk.inv, by simp⟩
        (TauCeti.additiveClosure_self (biproduct X))
  exact ⟨X, hXNoe, hXArt, hXind, hXnoniso, hXret, hYex,
    (isBasicModule_biproduct_of_indecomposable_iff X hXind).mpr hXnoniso,
    by simpa using indecSummandCount_eq_card_of_biproduct X hXind hXnoniso, hadd⟩

/-- An indecomposable module lying in `TauCeti.additiveClosure T` of a finite-length module `T`
occurs with positive Krull–Schmidt multiplicity in `T`. -/
theorem pos_indecomposableMultiplicity_of_mem_additiveClosure {Λ : Type u} [Ring Λ]
    {T X : ModuleCat.{u} Λ} [IsNoetherian Λ T] [IsArtinian Λ T]
    (hX : Indecomposable X) (hmem : TauCeti.additiveClosure T X) :
    0 < TauCeti.indecomposableMultiplicity Λ T X := by
  obtain ⟨m, ⟨r⟩⟩ := TauCeti.additiveClosure_iff.mp hmem
  have : IsArtinian Λ X := isArtinian_of_retract r
  have h1 : TauCeti.indecomposableMultiplicity Λ X X = 1 :=
    TauCeti.indecomposableMultiplicity_self
      ((indecomposable_iff_isIndecomposableModule _).mp hX) (LinearEquiv.refl Λ X)
  have hle := indecomposableMultiplicity_retract_le (X := X) r
  rw [indecomposableMultiplicity_biproduct_fin, Finset.sum_const, Finset.card_fin,
    smul_eq_mul] at hle
  by_contra h0
  rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hle
  omega

/-- An indecomposable module lying in `TauCeti.additiveClosure T` of a finite-length module `T`
is isomorphic to a direct summand (retract) of `T`. -/
theorem retract_of_indecomposable_mem_additiveClosure {Λ : Type u} [Ring Λ]
    {T X : ModuleCat.{u} Λ} [IsNoetherian Λ T] [IsArtinian Λ T]
    (hX : Indecomposable X) (hmem : TauCeti.additiveClosure T X) :
    Nonempty (Retract X T) :=
  exists_iso_summand_of_pos_multiplicity
    (pos_indecomposableMultiplicity_of_mem_additiveClosure hX hmem)

end SummandCountAndBasic

/-! ### 4. Simple-Count Drop Under Quotienting by a Trace Ideal -/

section TraceDrop

/-- **Simple-count drop under quotienting by a trace ideal**: for any finitely generated projective
left `Λ`-module `P` over a left Artinian ring `Λ`,
`simpleIsoClassCount (Λ ⧸ Module.traceIdeal Λ P) + indecSummandCount P ≤ simpleIsoClassCount Λ`. -/
theorem simpleIsoClassCount_quotient_traceIdeal_add_le {Λ : Type u} [Ring Λ] [IsArtinianRing Λ]
    (P : ModuleCat.{u} Λ) [Module.Finite Λ P] [Module.Projective Λ P] :
    simpleIsoClassCount (Λ ⧸ Module.traceIdeal Λ P) + indecSummandCount P ≤
      simpleIsoClassCount Λ := by
  classical
  let I := Module.traceIdeal Λ P
  obtain ⟨SQ, hSQ, hSQnoniso, -⟩ := exists_exhaustive_simple_family_card (Λ ⧸ I)
  obtain ⟨S, -, -, hSexh⟩ := exists_exhaustive_simple_family_card Λ
  obtain ⟨X, hXNoe, hXArt, hXind, hXnoniso, hXret, -, -, -, -⟩ :=
    exists_dedup_indecomposables_card P
  let S_ann : Fin (simpleIsoClassCount (Λ ⧸ I)) → ModuleCat.{u} Λ := fun i ↦
    (restrictScalars (Ideal.Quotient.mk I)).obj (SQ i)
  have hS_ann : ∀ i, IsSimpleModule Λ (S_ann i) := fun i ↦
    isSimpleModule_restrictScalars_mk I (SQ i) (hSQ i)
  have hS_ann_noniso : Pairwise fun i j ↦ ¬ Nonempty (S_ann i ≅ S_ann j) := fun i j hij ⟨e⟩ ↦
    hSQnoniso hij (nonempty_linearEquiv_of_restrictScalars_mk I e)
  have hHom_zero : ∀ i, Subsingleton (P ⟶ S_ann i) := fun i ↦ by
    rw [subsingleton_hom_iff_isTorsionBySet_traceIdeal]
    intro m ⟨a, ha⟩
    change Ideal.Quotient.mk I a • (m : SQ i) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_smul]
  have hXproj : ∀ j, Module.Projective Λ (X j) := fun j ↦
    Module.Projective.of_split (hXret j).some.i.hom (hXret j).some.r.hom
      (ModuleCat.hom_ext_iff.mp (hXret j).some.retract)
  have hXfin : ∀ j, Module.Finite Λ (X j) := fun j ↦
    Module.Finite.of_surjective (hXret j).some.r.hom fun x ↦ ⟨(hXret j).some.i.hom x,
      DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp (hXret j).some.retract) x⟩
  let H : Fin (indecSummandCount P) → ModuleCat.{u} Λ := fun j ↦
    ModuleCat.of Λ (X j ⧸ Ring.jacobson Λ • (⊤ : Submodule Λ (X j)))
  have hH_simple : ∀ j, IsSimpleModule Λ (H j) := fun j ↦
    have : Module.Finite Λ (X j) := hXfin j; have : Module.Projective Λ (X j) := hXproj j
    ((indecomposable_iff_isIndecomposableModule _).mp
      (hXind j)).isSimpleModule_quotient_jacobson_smul_top
      (TauCeti.isFiniteLength_of_finite Λ (X j))
  have hcovH : ∀ j, IsProjectiveCover
      (Ring.jacobson Λ • (⊤ : Submodule Λ (X j))).mkQ := fun j ↦
    have : Module.Projective Λ (X j) := hXproj j
    isProjectiveCover_mkQ_smul_top_of_isNilpotent IsSemiprimaryRing.isNilpotent
  have hH_noniso : Pairwise fun j₁ j₂ ↦ ¬ Nonempty (H j₁ ≅ H j₂) := fun j₁ j₂ hj ⟨e⟩ ↦ by
    have hcomp := (hcovH j₁).comp e.toLinearEquiv.surjective
      (by rw [LinearEquiv.ker]; exact isSuperfluous_bot)
    obtain ⟨eX, -⟩ := hcomp.exists_linearEquiv (hcovH j₂)
    exact hXnoniso hj ⟨eX.toModuleIso⟩
  have hdisj : ∀ i j, ¬ Nonempty (S_ann i ≅ H j) := fun i j ⟨e⟩ ↦ by
    have : IsSimpleModule Λ (H j) := hH_simple j
    have : Nontrivial (H j) := IsSimpleModule.nontrivial Λ (H j)
    obtain ⟨y, hy⟩ := exists_ne (0 : H j)
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ y
    let r := (hXret j).some
    let f : P ⟶ S_ann i :=
      r.r ≫ ModuleCat.ofHom (Ring.jacobson Λ • (⊤ : Submodule Λ (X j))).mkQ ≫ e.symm.hom
    have hfx := congrArg (fun g : P ⟶ S_ann i ↦ e.hom.hom (g.hom (r.i.hom x)))
      ((hHom_zero i).elim f 0)
    have hri : r.r.hom (r.i.hom x) = x :=
      DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp r.retract) x
    have hleft : e.hom.hom (f.hom (r.i.hom x)) = y := by
      change e.hom.hom (e.symm.hom.hom
        ((Ring.jacobson Λ • (⊤ : Submodule Λ (X j))).mkQ (r.r.hom (r.i.hom x)))) = y
      rw [hri, hx]
      exact DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp e.inv_hom_id) y
    exact hy (hleft.symm.trans (hfx.trans (by simp)))
  let comb : Fin (simpleIsoClassCount (Λ ⧸ I)) ⊕ Fin (indecSummandCount P) → ModuleCat.{u} Λ :=
    Sum.elim S_ann H
  have hcomb_noniso : Pairwise fun z₁ z₂ ↦ ¬ Nonempty (comb z₁ ≅ comb z₂) := by
    rintro (i₁ | j₁) (i₂ | j₂) hne ⟨e⟩
    · exact hS_ann_noniso (fun h ↦ hne (congrArg Sum.inl h)) ⟨e⟩
    · exact hdisj i₁ j₂ ⟨e⟩
    · exact hdisj i₂ j₁ ⟨e.symm⟩
    · exact hH_noniso (fun h ↦ hne (congrArg Sum.inr h)) ⟨e⟩
  simpa using card_le_of_exhaustive_noniso comb S hcomb_noniso fun z ↦
    hSexh (comb z) (Sum.rec hS_ann hH_simple z)

end TraceDrop

end ModuleCat
