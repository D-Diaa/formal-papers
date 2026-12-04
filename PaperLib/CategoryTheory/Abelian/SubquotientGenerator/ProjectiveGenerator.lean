module

public import PaperLib.CategoryTheory.Abelian.SubquotientGenerator.Basic
public import Mathlib.Algebra.Algebra.Opposite

import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Projective Generator and Endomorphism-Opposite Fullness on Subquotient Closures

For an exact, faithful `k`-linear functor `F : C ⥤ FGModuleCat.{w} k` on an abelian category `C`
and any object `Z : C`, this module constructs a universal minimal pair `(Q, q)` in `⟨Z⟩`,
establishes the evaluation isomorphism `evalAtGen : (Q ⟶ Y) ≃ₗ[k] F.obj Y` for `Y ∈ ⟨Z⟩`,
defines the canonical `(End Q)ᵐᵒᵖ`-action on `F.obj Y`, and proves `(End Q)ᵐᵒᵖ`-invariant
submodule realization and fullness of `F` on `⟨Z⟩` for `(End Q)ᵐᵒᵖ`-equivariant linear maps.

## Main declarations

- `CategoryTheory.SubquotientGenerator.IsUniversalMinimalPair`,
  `CategoryTheory.SubquotientGenerator.exists_universalMinimalPair`,
  `CategoryTheory.SubquotientGenerator.evalAtGen`,
  `CategoryTheory.SubquotientGenerator.evalAtGen_symm_map_hom`: maximal minimal pair `(Q, q)` and
  evaluation equivalence `(Q ⟶ Y) ≃ₗ[k] F.obj Y` on `⟨Z⟩`.
- `CategoryTheory.SubquotientGenerator.endOpAction`,
  `CategoryTheory.SubquotientGenerator.endOpAction_map_hom`,
  `CategoryTheory.SubquotientGenerator.exists_subobject_of_endOpInvariant`,
  `CategoryTheory.SubquotientGenerator.existsUnique_hom_of_endOpEquivariant`: `(End Q)ᵐᵒᵖ`-action,
  submodule realization, and fullness for equivariant maps.
-/

public section

universe u u' v' w

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ZeroObject

namespace CategoryTheory.SubquotientGenerator

/-! ### Projective generator `(Q, q)` of the subquotient closure -/

section ProjectiveGenerator

local instance instHasFiniteBiproductsAbelianPG {C : Type*} [Category* C] [Abelian C] :
    HasFiniteBiproducts C :=
  Abelian.hasFiniteBiproducts

private lemma fgModuleCat_injective_of_monoPG {k : Type u} [Field k]
    {X Y : FGModuleCat.{w} k} (f : X ⟶ Y) [Mono f] :
    Function.Injective f.hom.hom := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  let M : Submodule k X := Submodule.span k {x}
  let φ : FGModuleCat.of k M ⟶ X := FGModuleCat.ofHom M.subtype
  have hcomp : φ ≫ f = 0 := by
    apply FGModuleCat.hom_ext
    ext ⟨v, hv⟩
    change f.hom.hom v = 0
    exact (Submodule.span_le (p := LinearMap.ker f.hom.hom)).mpr (by simpa using hx) hv
  have hzero : φ = 0 := (cancel_mono f).mp (by simpa using hcomp)
  have h1 := LinearMap.congr_fun (congrArg (fun g ↦ g.hom.hom) hzero)
    ⟨x, Submodule.subset_span rfl⟩
  change x = 0 at h1
  exact h1

private lemma fgModuleCat_surjective_of_epiPG {k : Type u} [Field k]
    {X Y : FGModuleCat.{w} k} (f : X ⟶ Y) [Epi f] :
    Function.Surjective f.hom.hom := by
  rw [← LinearMap.range_eq_top, Submodule.eq_top_iff']
  let R : Submodule k Y := LinearMap.range f.hom.hom
  let q : Y ⟶ FGModuleCat.of k (Y ⧸ R) := FGModuleCat.ofHom R.mkQ
  have hcomp : f ≫ q = 0 := by
    apply FGModuleCat.hom_ext
    ext x
    change R.mkQ (f.hom.hom x) = 0
    exact (Submodule.Quotient.mk_eq_zero R).mpr ⟨x, rfl⟩
  have hzero : q = 0 := (cancel_epi f).mp (by simpa using hcomp)
  intro y
  have hy := LinearMap.congr_fun (congrArg (fun g ↦ g.hom.hom) hzero) y
  change R.mkQ y = 0 at hy
  exact (Submodule.Quotient.mk_eq_zero R).mp hy

private lemma fgModuleCat_isIso_of_bijectivePG {k : Type u} [Field k]
    {X Y : FGModuleCat.{w} k} (f : X ⟶ Y) (hf : Function.Bijective f.hom.hom) :
    IsIso f := by
  let e : X ≃ₗ[k] Y := LinearEquiv.ofBijective f.hom.hom hf
  let invHom : Y ⟶ X := FGModuleCat.ofHom e.symm.toLinearMap
  refine ⟨⟨invHom, ?_, ?_⟩⟩
  · apply FGModuleCat.hom_ext; ext x; exact e.left_inv x
  · apply FGModuleCat.hom_ext; ext y; exact e.right_inv y

private lemma map_comp_applyPG {k : Type u} [Field k] {C : Type u'} [Category.{v'} C]
    (F : C ⥤ FGModuleCat.{w} k) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (x : F.obj X) :
    (F.map (f ≫ g)).hom x = (F.map g).hom ((F.map f).hom x) := by
  rw [F.map_comp]
  rfl

private noncomputable def biprodTwoEquiv
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C]
    (F : C ⥤ FGModuleCat.{w} k) [F.Additive] (X Y : C) :
    F.obj (X ⊞ Y) ≃ₗ[k] F.obj X × F.obj Y where
  toFun v := ((F.map biprod.fst).hom v, (F.map biprod.snd).hom v)
  invFun p := (F.map biprod.inl).hom p.1 + (F.map biprod.inr).hom p.2
  map_add' u v := by ext <;> simp
  map_smul' c v := by ext <;> simp
  left_inv v := by
    have hsum :
        (F.map biprod.inl).hom ((F.map biprod.fst).hom v) +
          (F.map biprod.inr).hom ((F.map biprod.snd).hom v) =
          (F.map (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr)).hom v := by
      rw [F.map_add, F.map_comp, F.map_comp]
      rfl
    dsimp only
    rw [hsum, biprod.total, F.map_id]
    rfl
  right_inv p := by
    ext
    · change (F.map biprod.fst).hom
          ((F.map biprod.inl).hom p.1 + (F.map biprod.inr).hom p.2) = p.1
      rw [map_add, ← map_comp_applyPG F biprod.inl biprod.fst p.1,
        ← map_comp_applyPG F biprod.inr biprod.fst p.2,
        biprod.inl_fst, biprod.inr_fst, F.map_id, F.map_zero]
      simp
    · change (F.map biprod.snd).hom
          ((F.map biprod.inl).hom p.1 + (F.map biprod.inr).hom p.2) = p.2
      rw [map_add, ← map_comp_applyPG F biprod.inl biprod.snd p.1,
        ← map_comp_applyPG F biprod.inr biprod.snd p.2,
        biprod.inl_snd, biprod.inr_snd, F.map_zero, F.map_id]
      simp

/-- A minimal pair `(Q, q)` for `Z` is *universal* if `Module.finrank k (F.obj Q)` is maximal
among all minimal pairs `(P, p)` for `Z`. -/
def IsUniversalMinimalPair
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C]
    (F : C ⥤ FGModuleCat.{w} k) (Z Q : C) (q : F.obj Q) : Prop :=
  IsMinimalPair F Z Q q ∧
    ∀ (P : C) (p : F.obj P), IsMinimalPair F Z P p →
      Module.finrank k (F.obj P) ≤ Module.finrank k (F.obj Q)

theorem isUniversalMinimalPair_def
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C]
    (F : C ⥤ FGModuleCat.{w} k) (Z Q : C) (q : F.obj Q) :
    IsUniversalMinimalPair F Z Q q ↔
      IsMinimalPair F Z Q q ∧
        ∀ (P : C) (p : F.obj P), IsMinimalPair F Z P p →
          Module.finrank k (F.obj P) ≤ Module.finrank k (F.obj Q) := by
  unfold IsUniversalMinimalPair
  exact Iff.rfl

@[simp]
theorem isUniversalMinimalPair_iff
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C]
    (F : C ⥤ FGModuleCat.{w} k) (Z Q : C) (q : F.obj Q) :
    IsUniversalMinimalPair F Z Q q ↔
      IsMinimalPair F Z Q q ∧
        ∀ (P : C) (p : F.obj P), IsMinimalPair F Z P p →
          Module.finrank k (F.obj P) ≤ Module.finrank k (F.obj Q) :=
  isUniversalMinimalPair_def F Z Q q

/-- Extract the underlying minimal-pair witness from `IsUniversalMinimalPair F Z Q q`. -/
theorem IsUniversalMinimalPair.isMinimalPair
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C]
    {F : C ⥤ FGModuleCat.{w} k} {Z Q : C} {q : F.obj Q}
    (h : IsUniversalMinimalPair F Z Q q) : IsMinimalPair F Z Q q :=
  ((isUniversalMinimalPair_iff F Z Q q).mp h).1

/-- Maximality of `Module.finrank k (F.obj Q)` among all minimal pairs `(P, p)` for `Z`. -/
theorem IsUniversalMinimalPair.finrank_le
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C]
    {F : C ⥤ FGModuleCat.{w} k} {Z Q : C} {q : F.obj Q}
    (h : IsUniversalMinimalPair F Z Q q) (P : C) (p : F.obj P)
    (hP : IsMinimalPair F Z P p) :
    Module.finrank k (F.obj P) ≤ Module.finrank k (F.obj Q) :=
  ((isUniversalMinimalPair_iff F Z Q q).mp h).2 P p hP

/-- Every object `Z : C` admits a universal minimal pair `(Q, q)` in `⟨Z⟩`. -/
theorem exists_universalMinimalPair
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C] [CategoryTheory.Linear k C]
    (F : C ⥤ FGModuleCat.{w} k) [F.Additive] [F.Linear k]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (Z : C) :
    ∃ (Q : C) (q : F.obj Q), IsUniversalMinimalPair F Z Q q := by
  classical
  let Pdim : ℕ → Prop := fun n ↦
    ∃ (P : C) (p : F.obj P), IsMinimalPair F Z P p ∧ Module.finrank k (F.obj P) = n
  have hzero_min : IsMinimalPair F Z (0 : C) (0 : F.obj (0 : C)) := by
    rw [isMinimalPair_iff]
    refine ⟨(subquotientProp Z).prop_zero, fun T _ ↦ ?_⟩
    have h1 : 𝟙 (T : C) ≫ T.arrow = (0 : (T : C) ⟶ (T : C)) ≫ T.arrow := by
      exact (Limits.isZero_zero C).eq_of_tgt _ _
    have h2 : T.arrow ≫ (0 : (0 : C) ⟶ (T : C)) = 𝟙 (T : C) := by
      rw [comp_zero]
      exact ((cancel_mono T.arrow).mp h1).symm
    have h3 : (0 : (0 : C) ⟶ (T : C)) ≫ T.arrow = 𝟙 (0 : C) :=
      (Limits.isZero_zero C).eq_of_src _ _
    have hiso : IsIso T.arrow := ⟨⟨0, h2, h3⟩⟩
    exact (Subobject.isIso_arrow_iff_eq_top T).mp hiso
  have hzero_dim : Module.finrank k (F.obj (0 : C)) = 0 := by
    have hsub : Subsingleton (F.obj (0 : C)) := by
      refine ⟨fun x y ↦ ?_⟩
      have hid0 : 𝟙 (0 : C) = 0 := (Limits.isZero_zero C).eq_of_src _ _
      have hF0 : (𝟙 (F.obj (0 : C)) : F.obj (0 : C) ⟶ F.obj (0 : C)) = 0 := by
        rw [← F.map_id, hid0, F.map_zero]
      have hx : x = 0 := by
        calc
          x = (𝟙 (F.obj (0 : C)) : F.obj (0 : C) ⟶ F.obj (0 : C)).hom x := rfl
          _ = (0 : F.obj (0 : C) ⟶ F.obj (0 : C)).hom x := by rw [hF0]
          _ = 0 := rfl
      have hy : y = 0 := by
        calc
          y = (𝟙 (F.obj (0 : C)) : F.obj (0 : C) ⟶ F.obj (0 : C)).hom y := rfl
          _ = (0 : F.obj (0 : C) ⟶ F.obj (0 : C)).hom y := by rw [hF0]
          _ = 0 := rfl
      rw [hx, hy]
    exact Module.finrank_eq_zero_of_subsingleton k (F.obj (0 : C))
  have hP0 : Pdim 0 := ⟨0, 0, hzero_min, hzero_dim⟩
  let N := (Module.finrank k (F.obj Z)) ^ 2
  let n₀ := Nat.findGreatest Pdim N
  have hPn₀ : Pdim n₀ := Nat.findGreatest_spec (Nat.zero_le N) hP0
  obtain ⟨Q, q, hQmin, hQdim⟩ := hPn₀
  refine ⟨Q, q, hQmin, fun P p hP ↦ ?_⟩
  have hle : Module.finrank k (F.obj P) ≤ N := finrank_le_sq_of_isMinimalPair F hP
  have hPm : Pdim (Module.finrank k (F.obj P)) := ⟨P, p, hP, rfl⟩
  rw [hQdim]
  exact Nat.le_findGreatest hle hPm

private noncomputable def evalAtGenLinearMap
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C] [CategoryTheory.Linear k C]
    (F : C ⥤ FGModuleCat.{w} k) [F.Additive] [F.Linear k]
    {Q Y : C} (q : F.obj Q) :
    (Q ⟶ Y) →ₗ[k] F.obj Y where
  toFun f := (F.map f).hom q
  map_add' f g := by rw [F.map_add]; rfl
  map_smul' c f := by rw [F.map_smul]; rfl

private lemma evalAtGenLinearMap_injective
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C] [CategoryTheory.Linear k C]
    (F : C ⥤ FGModuleCat.{w} k) [F.Additive] [F.Linear k]
    [PreservesFiniteLimits F]
    {Z Q : C} {q : F.obj Q} (hQ : IsUniversalMinimalPair F Z Q q) (Y : C) :
    Function.Injective (evalAtGenLinearMap F (Y := Y) q) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  change (F.map f).hom q = 0 at hf
  let M : Submodule k (F.obj Q) := Submodule.span k {q}
  let φ : FGModuleCat.of k M ⟶ F.obj Q := FGModuleCat.ofHom M.subtype
  have hcomp : φ ≫ F.map f = 0 := by
    apply FGModuleCat.hom_ext
    ext ⟨v, hv⟩
    change (F.map f).hom v = 0
    exact (Submodule.span_le (p := LinearMap.ker (F.map f).hom.hom)).mpr
      (by simpa using hf) hv
  let ψ : FGModuleCat.of k M ⟶ F.obj (kernel f) :=
    kernel.lift (F.map f) φ hcomp ≫ (PreservesKernel.iso F f).inv
  have hfac : ψ ≫ F.map (kernel.ι f) = φ := by
    rw [Category.assoc, PreservesKernel.iso_inv_ι, kernel.lift_ι]
  let s : F.obj (kernel f) := ψ.hom ⟨q, Submodule.subset_span rfl⟩
  have hs : (F.map (kernel.ι f)).hom s = q := by
    have h1 := LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom) hfac)
      ⟨q, Submodule.subset_span rfl⟩
    change (F.map (kernel.ι f)).hom s = q at h1
    exact h1
  let T : Subobject Q := Subobject.mk (kernel.ι f)
  let eT : (T : C) ≅ kernel f := Subobject.underlyingIso (kernel.ι f)
  have heT : eT.inv ≫ T.arrow = kernel.ι f := Subobject.underlyingIso_arrow (kernel.ι f)
  have hqT : q ∈ Set.range (F.map T.arrow).hom := by
    refine ⟨(F.map eT.inv).hom s, ?_⟩
    rw [← map_comp_applyPG F eT.inv T.arrow s, heT, hs]
  have hT_top : T = ⊤ := hQ.isMinimalPair.eq_top T hqT
  have hisoT : IsIso T.arrow := (Subobject.isIso_arrow_iff_eq_top T).mpr hT_top
  have hisok : IsIso (kernel.ι f) := by
    rw [← heT]
    infer_instance
  rw [← cancel_epi (kernel.ι f), kernel.condition, comp_zero]

private lemma evalAtGenLinearMap_surjective
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C] [CategoryTheory.Linear k C]
    (F : C ⥤ FGModuleCat.{w} k) [F.Additive] [F.Linear k] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {Z Q : C} {q : F.obj Q} (hQ : IsUniversalMinimalPair F Z Q q)
    {Y : C} (hY : subquotientProp Z Y) :
    Function.Surjective (evalAtGenLinearMap F (Y := Y) q) := by
  have hepi_pres : F.PreservesEpimorphisms := preservesEpimorphisms_of_exact F
  intro y
  let xy : F.obj (Q ⊞ Y) := (biprodTwoEquiv F Q Y).symm (q, y)
  obtain ⟨S, ⟨s, hs⟩, hSmin⟩ := exists_minimal_subobject_mem F xy
  have hS_pair : IsMinimalPair F Z (S : C) s :=
    isMinimalPair_of_minimal_subobject F (subquotientProp_biprod hQ.isMinimalPair.mem hY) hs hSmin
  let p₁ : (S : C) ⟶ Q := S.arrow ≫ biprod.fst
  let p₂ : (S : C) ⟶ Y := S.arrow ≫ biprod.snd
  have hp₁s : (F.map p₁).hom s = q := by
    rw [show (F.map p₁).hom s = (F.map biprod.fst).hom ((F.map S.arrow).hom s) from
      map_comp_applyPG F S.arrow biprod.fst s, hs]
    exact congrArg _root_.Prod.fst ((biprodTwoEquiv F Q Y).apply_symm_apply (q, y))
  have hp₂s : (F.map p₂).hom s = y := by
    rw [show (F.map p₂).hom s = (F.map biprod.snd).hom ((F.map S.arrow).hom s) from
      map_comp_applyPG F S.arrow biprod.snd s, hs]
    exact congrArg _root_.Prod.snd ((biprodTwoEquiv F Q Y).apply_symm_apply (q, y))
  let I : Subobject Q := imageSubobject p₁
  have hI_mem : q ∈ Set.range (F.map I.arrow).hom := by
    refine ⟨(F.map (factorThruImageSubobject p₁)).hom s, ?_⟩
    rw [← map_comp_applyPG F (factorThruImageSubobject p₁) I.arrow s,
      imageSubobject_arrow_comp, hp₁s]
  have hI_top : I = ⊤ := hQ.isMinimalPair.eq_top I hI_mem
  have hisoI : IsIso I.arrow := (Subobject.isIso_arrow_iff_eq_top I).mpr hI_top
  have hepi_p₁ : Epi p₁ := by
    rw [← imageSubobject_arrow_comp p₁]
    exact epi_comp (factorThruImageSubobject p₁) I.arrow
  have hsurj_p₁ : Function.Surjective (F.map p₁).hom.hom :=
    fgModuleCat_surjective_of_epiPG (F.map p₁)
  have hle1 : Module.finrank k (F.obj Q) ≤ Module.finrank k (F.obj S) :=
    LinearMap.finrank_le_finrank_of_surjective hsurj_p₁
  have hle2 : Module.finrank k (F.obj S) ≤ Module.finrank k (F.obj Q) :=
    hQ.finrank_le (S : C) s hS_pair
  have hdim : Module.finrank k (F.obj S) = Module.finrank k (F.obj Q) :=
    le_antisymm hle2 hle1
  have hinj_p₁ : Function.Injective (F.map p₁).hom.hom :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj_p₁
  have hiso_Fp₁ : IsIso (F.map p₁) :=
    fgModuleCat_isIso_of_bijectivePG (F.map p₁) ⟨hinj_p₁, hsurj_p₁⟩
  have hiso_p₁ : IsIso p₁ := reflects_isomorphisms_of_exact_faithful F p₁ hiso_Fp₁
  refine ⟨inv p₁ ≫ p₂, ?_⟩
  change (F.map (inv p₁ ≫ p₂)).hom q = y
  have hs_inv : (F.map (inv p₁)).hom q = s := by
    rw [← hp₁s, ← map_comp_applyPG F p₁ (inv p₁) s, IsIso.hom_inv_id, F.map_id]
    rfl
  rw [map_comp_applyPG F (inv p₁) p₂ q, hs_inv, hp₂s]

/-- For a universal minimal pair `(Q, q)` of `Z` and any `Y ∈ ⟨Z⟩`, evaluating `F.map f` at `q`
gives a `k`-linear equivalence `(Q ⟶ Y) ≃ₗ[k] F.obj Y`. Thus `Q` is a projective generator of
`⟨Z⟩`. -/
noncomputable def evalAtGen
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C] [CategoryTheory.Linear k C]
    (F : C ⥤ FGModuleCat.{w} k) [F.Additive] [F.Linear k] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {Z Q : C} {q : F.obj Q} (hQ : IsUniversalMinimalPair F Z Q q)
    {Y : C} (hY : subquotientProp Z Y) :
    (Q ⟶ Y) ≃ₗ[k] F.obj Y :=
  LinearEquiv.ofBijective (evalAtGenLinearMap F q)
    ⟨evalAtGenLinearMap_injective F hQ Y, evalAtGenLinearMap_surjective F hQ hY⟩

theorem evalAtGen_def
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C] [CategoryTheory.Linear k C]
    (F : C ⥤ FGModuleCat.{w} k) [F.Additive] [F.Linear k] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {Z Q : C} {q : F.obj Q} (hQ : IsUniversalMinimalPair F Z Q q)
    {Y : C} (hY : subquotientProp Z Y) :
    (evalAtGen F hQ hY : (Q ⟶ Y) → F.obj Y) = fun f ↦ (F.map f).hom q := by
  unfold evalAtGen evalAtGenLinearMap
  rfl

@[simp]
theorem evalAtGen_apply
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C] [CategoryTheory.Linear k C]
    (F : C ⥤ FGModuleCat.{w} k) [F.Additive] [F.Linear k] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {Z Q : C} {q : F.obj Q} (hQ : IsUniversalMinimalPair F Z Q q)
    {Y : C} (hY : subquotientProp Z Y) (f : Q ⟶ Y) :
    evalAtGen F hQ hY f = (F.map f).hom q :=
  congrFun (evalAtGen_def F hQ hY) f

@[simp]
theorem map_evalAtGen_symm
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C] [CategoryTheory.Linear k C]
    (F : C ⥤ FGModuleCat.{w} k) [F.Additive] [F.Linear k] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {Z Q : C} {q : F.obj Q} (hQ : IsUniversalMinimalPair F Z Q q)
    {Y : C} (hY : subquotientProp Z Y) (y : F.obj Y) :
    (F.map ((evalAtGen F hQ hY).symm y)).hom q = y := by
  rw [← evalAtGen_apply F hQ hY]
  exact (evalAtGen F hQ hY).apply_symm_apply y

/-- Compatibility of `(evalAtGen F hQ).symm` with postcomposition by morphisms `g : Y₁ ⟶ Y₂`. -/
theorem evalAtGen_symm_map_hom
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C] [CategoryTheory.Linear k C]
    (F : C ⥤ FGModuleCat.{w} k) [F.Additive] [F.Linear k] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {Z Q : C} {q : F.obj Q} (hQ : IsUniversalMinimalPair F Z Q q)
    {Y₁ Y₂ : C} (hY₁ : subquotientProp Z Y₁) (hY₂ : subquotientProp Z Y₂)
    (g : Y₁ ⟶ Y₂) (y : F.obj Y₁) :
    (evalAtGen F hQ hY₂).symm ((F.map g).hom y) = (evalAtGen F hQ hY₁).symm y ≫ g := by
  apply (evalAtGen F hQ hY₂).injective
  rw [LinearEquiv.apply_symm_apply, evalAtGen_apply,
    map_comp_applyPG F ((evalAtGen F hQ hY₁).symm y) g q, map_evalAtGen_symm]

end ProjectiveGenerator

/-! ### `(End Q)ᵐᵒᵖ`-action, submodule realization, and fullness -/

section EndOpAction

local instance instHasFiniteBiproductsAbelianEO {C : Type*} [Category* C] [Abelian C] :
    HasFiniteBiproducts C :=
  Abelian.hasFiniteBiproducts

private noncomputable def endOpActionLinearMap
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C] [CategoryTheory.Linear k C]
    (F : C ⥤ FGModuleCat.{w} k) [F.Additive] [F.Linear k] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {Z Q : C} {q : F.obj Q} (hQ : IsUniversalMinimalPair F Z Q q)
    {Y : C} (hY : subquotientProp Z Y) (a : (End Q)ᵐᵒᵖ) :
    Module.End k (F.obj Y) :=
  (evalAtGen F hQ hY).toLinearMap.comp
    ((CategoryTheory.Linear.leftComp k Y a.unop.asHom).comp (evalAtGen F hQ hY).symm.toLinearMap)

/-- The canonical `k`-algebra homomorphism `(End Q)ᵐᵒᵖ →ₐ[k] Module.End k (F.obj Y)` for any
`Y ∈ ⟨Z⟩`, sending `op a` to the linear map `(F.map f).hom q ↦ (F.map (a.asHom ≫ f)).hom q`. -/
noncomputable def endOpAction
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C] [CategoryTheory.Linear k C]
    (F : C ⥤ FGModuleCat.{w} k) [F.Additive] [F.Linear k] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {Z Q : C} {q : F.obj Q} (hQ : IsUniversalMinimalPair F Z Q q)
    {Y : C} (hY : subquotientProp Z Y) :
    (End Q)ᵐᵒᵖ →ₐ[k] Module.End k (F.obj Y) where
  toFun := endOpActionLinearMap F hQ hY
  map_one' := by
    ext y
    dsimp [endOpActionLinearMap]
    simp
  map_mul' a b := by
    ext y
    dsimp [endOpActionLinearMap]
    change (F.map ((a * b).unop.asHom ≫ (evalAtGen F hQ hY).symm y)).hom q =
      (F.map (a.unop.asHom ≫ (evalAtGen F hQ hY).symm
        ((F.map (b.unop.asHom ≫ (evalAtGen F hQ hY).symm y)).hom q))).hom q
    have heq :
        (evalAtGen F hQ hY).symm
          ((F.map (b.unop.asHom ≫ (evalAtGen F hQ hY).symm y)).hom q) =
          b.unop.asHom ≫ (evalAtGen F hQ hY).symm y := by
      rw [← evalAtGen_apply F hQ hY]
      exact (evalAtGen F hQ hY).symm_apply_apply _
    have hmul : (a * b).unop.asHom = a.unop.asHom ≫ b.unop.asHom := rfl
    rw [heq, hmul, Category.assoc]
  map_zero' := by
    ext y
    dsimp [endOpActionLinearMap]
    simp
  map_add' a b := by
    ext y
    dsimp [endOpActionLinearMap]
    change (F.map ((a + b).unop.asHom ≫ (evalAtGen F hQ hY).symm y)).hom q =
      (F.map (a.unop.asHom ≫ (evalAtGen F hQ hY).symm y)).hom q +
        (F.map (b.unop.asHom ≫ (evalAtGen F hQ hY).symm y)).hom q
    have hadd : (a + b).unop.asHom = a.unop.asHom + b.unop.asHom := rfl
    rw [hadd, Preadditive.add_comp, F.map_add]
    rfl
  commutes' c := by
    ext y
    dsimp [endOpActionLinearMap]
    change (F.map ((algebraMap k (End Q) c).asHom ≫ (evalAtGen F hQ hY).symm y)).hom q = c • y
    have hsm : (algebraMap k (End Q) c).asHom = c • 𝟙 Q := by
      rw [Algebra.algebraMap_eq_smul_one]
      rfl
    rw [hsm, CategoryTheory.Linear.smul_comp, Category.id_comp, F.map_smul]
    change c • (F.map ((evalAtGen F hQ hY).symm y)).hom q = c • y
    rw [map_evalAtGen_symm]

theorem endOpAction_def
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C] [CategoryTheory.Linear k C]
    (F : C ⥤ FGModuleCat.{w} k) [F.Additive] [F.Linear k] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {Z Q : C} {q : F.obj Q} (hQ : IsUniversalMinimalPair F Z Q q)
    {Y : C} (hY : subquotientProp Z Y) (a : (End Q)ᵐᵒᵖ) (y : F.obj Y) :
    endOpAction F hQ hY a y = (F.map (a.unop.asHom ≫ (evalAtGen F hQ hY).symm y)).hom q := by
  dsimp [endOpAction, endOpActionLinearMap]
  exact evalAtGen_apply F hQ hY _

@[simp]
theorem endOpAction_apply_eval
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C] [CategoryTheory.Linear k C]
    (F : C ⥤ FGModuleCat.{w} k) [F.Additive] [F.Linear k] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {Z Q : C} {q : F.obj Q} (hQ : IsUniversalMinimalPair F Z Q q)
    {Y : C} (hY : subquotientProp Z Y) (a : (End Q)ᵐᵒᵖ) (f : Q ⟶ Y) :
    endOpAction F hQ hY a ((F.map f).hom q) = (F.map (a.unop.asHom ≫ f)).hom q := by
  rw [endOpAction_def, ← evalAtGen_apply F hQ hY f, LinearEquiv.symm_apply_apply]

/-- Morphisms in `C` induce `(End Q)ᵐᵒᵖ`-equivariant maps under `F`. -/
theorem endOpAction_map_hom
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C] [CategoryTheory.Linear k C]
    (F : C ⥤ FGModuleCat.{w} k) [F.Additive] [F.Linear k] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {Z Q : C} {q : F.obj Q} (hQ : IsUniversalMinimalPair F Z Q q)
    {Y₁ Y₂ : C} (hY₁ : subquotientProp Z Y₁) (hY₂ : subquotientProp Z Y₂)
    (g : Y₁ ⟶ Y₂) (a : (End Q)ᵐᵒᵖ) (y : F.obj Y₁) :
    (F.map g).hom (endOpAction F hQ hY₁ a y) =
      endOpAction F hQ hY₂ a ((F.map g).hom y) := by
  let f : Q ⟶ Y₁ := (evalAtGen F hQ hY₁).symm y
  have hy : y = (F.map f).hom q := (map_evalAtGen_symm F hQ hY₁ y).symm
  rw [hy, endOpAction_apply_eval,
    ← map_comp_applyPG F (a.unop.asHom ≫ f) g q, Category.assoc,
    ← map_comp_applyPG F f g q, endOpAction_apply_eval]

/-- Every `(End Q)ᵐᵒᵖ`-invariant `k`-submodule `M ≤ F.obj W` (`W ∈ ⟨Z⟩`) is the image of
`F.map S.arrow` for some subobject `S : Subobject W`. -/
theorem exists_subobject_of_endOpInvariant
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C] [CategoryTheory.Linear k C]
    (F : C ⥤ FGModuleCat.{w} k) [F.Additive] [F.Linear k] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {Z Q : C} {q : F.obj Q} (hQ : IsUniversalMinimalPair F Z Q q)
    {W : C} (hW : subquotientProp Z W) (M : Submodule k (F.obj W))
    (hM : ∀ (a : (End Q)ᵐᵒᵖ) (m : F.obj W), m ∈ M → endOpAction F hQ hW a m ∈ M) :
    ∃ S : Subobject W, M = LinearMap.range (F.map S.arrow).hom.hom := by
  have hepi_pres : F.PreservesEpimorphisms := preservesEpimorphisms_of_exact F
  let r := Module.finrank k M
  let b : Module.Basis (Fin r) k M := Module.finBasis k M
  let f : Fin r → (Q ⟶ W) := fun i ↦ (evalAtGen F hQ hW).symm (b i : F.obj W)
  let Φ : (⨁ fun _ : Fin r ↦ Q) ⟶ W := biproduct.desc f
  let S : Subobject W := imageSubobject Φ
  refine ⟨S, ?_⟩
  have hrange_eq : LinearMap.range (F.map S.arrow).hom.hom = LinearMap.range (F.map Φ).hom.hom := by
    let p : (⨁ fun _ : Fin r ↦ Q) ⟶ (S : C) := factorThruImageSubobject Φ
    have hp_epi : Epi (F.map p) := hepi_pres.preserves p
    have hp_surj : Function.Surjective (F.map p).hom.hom :=
      fgModuleCat_surjective_of_epiPG (F.map p)
    have hfac : (F.map S.arrow).hom.hom.comp (F.map p).hom.hom = (F.map Φ).hom.hom := by
      rw [← FGModuleCat.hom_hom_comp, ← F.map_comp]
      simp [p, S]
    rw [← hfac, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hp_surj)]
  rw [hrange_eq]
  apply le_antisymm
  · intro m hm
    let c : Fin r → k := b.repr ⟨m, hm⟩
    let x : F.obj (⨁ fun _ : Fin r ↦ Q) :=
      (biprodPiEquiv F Q r).symm fun i ↦ c i • q
    refine ⟨x, ?_⟩
    change (F.map Φ).hom x = m
    dsimp [x]
    rw [biprodPiEquiv_symm_apply, map_sum]
    have hterm : ∀ i : Fin r,
        (F.map Φ).hom ((F.map (biproduct.ι (fun _ : Fin r ↦ Q) i)).hom (c i • q)) =
          c i • (b i : F.obj W) := by
      intro i
      rw [← map_comp_applyPG F (biproduct.ι (fun _ : Fin r ↦ Q) i) Φ (c i • q)]
      dsimp [Φ]
      rw [biproduct.ι_desc, map_smul, map_evalAtGen_symm]
    simp_rw [hterm]
    have hsum : (⟨m, hm⟩ : M) = ∑ i : Fin r, c i • b i := (b.sum_repr ⟨m, hm⟩).symm
    simpa using (congrArg (Subtype.val : M → F.obj W) hsum).symm
  · rintro _ ⟨x, rfl⟩
    let v : Fin r → F.obj Q := biprodPiEquiv F Q r x
    have hx : x = ∑ i : Fin r, (F.map (biproduct.ι (fun _ : Fin r ↦ Q) i)).hom (v i) := by
      rw [← biprodPiEquiv_symm_apply F Q v, (biprodPiEquiv F Q r).symm_apply_apply x]
    change (F.map Φ).hom x ∈ M
    rw [hx, map_sum]
    refine Submodule.sum_mem M fun i _ ↦ ?_
    have heq :
        (F.map Φ).hom ((F.map (biproduct.ι (fun _ : Fin r ↦ Q) i)).hom (v i)) =
          (F.map (f i)).hom (v i) := by
      rw [← map_comp_applyPG F (biproduct.ι (fun _ : Fin r ↦ Q) i) Φ (v i)]
      dsimp [Φ]
      rw [biproduct.ι_desc]
    rw [heq]
    let a : Q ⟶ Q := (evalAtGen F hQ hQ.isMinimalPair.mem).symm (v i)
    have hva : v i = (F.map a).hom q :=
      (map_evalAtGen_symm F hQ hQ.isMinimalPair.mem (v i)).symm
    rw [hva, ← map_comp_applyPG F a (f i) q]
    have hact : (F.map (a ≫ f i)).hom q =
        endOpAction F hQ hW (MulOpposite.op (End.of a)) ((F.map (f i)).hom q) := by
      rw [endOpAction_apply_eval]
      rfl
    rw [hact, map_evalAtGen_symm]
    exact hM _ _ (b i).2

/-- Every `(End Q)ᵐᵒᵖ`-equivariant `k`-linear map `φ : F.obj Y₁ →ₗ[k] F.obj Y₂` between
objects `Y₁, Y₂ ∈ ⟨Z⟩` is of the form `(F.map f).hom.hom` for a unique `f : Y₁ ⟶ Y₂`. -/
theorem existsUnique_hom_of_endOpEquivariant
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C] [CategoryTheory.Linear k C]
    (F : C ⥤ FGModuleCat.{w} k) [F.Additive] [F.Linear k] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {Z Q : C} {q : F.obj Q} (hQ : IsUniversalMinimalPair F Z Q q)
    {Y₁ Y₂ : C} (hY₁ : subquotientProp Z Y₁) (hY₂ : subquotientProp Z Y₂)
    (φ : F.obj Y₁ →ₗ[k] F.obj Y₂)
    (hφ : ∀ (a : (End Q)ᵐᵒᵖ) (y : F.obj Y₁),
      φ (endOpAction F hQ hY₁ a y) = endOpAction F hQ hY₂ a (φ y)) :
    ∃! f : Y₁ ⟶ Y₂, (F.map f).hom.hom = φ := by
  have hmono_pres : F.PreservesMonomorphisms := preservesMonomorphisms_of_exact F
  have h₁₂ : subquotientProp Z (Y₁ ⊞ Y₂) := subquotientProp_biprod hY₁ hY₂
  let M : Submodule k (F.obj (Y₁ ⊞ Y₂)) :=
    { carrier := {x | φ ((F.map biprod.fst).hom x) = (F.map biprod.snd).hom x}
      zero_mem' := by simp
      add_mem' := fun hx hy ↦ by
        simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢
        rw [hx, hy]
      smul_mem' := fun c x hx ↦ by
        simp only [Set.mem_ofPred_eq, map_smul] at hx ⊢
        rw [hx] }
  have hM : ∀ (a : (End Q)ᵐᵒᵖ) (x : F.obj (Y₁ ⊞ Y₂)), x ∈ M →
      endOpAction F hQ h₁₂ a x ∈ M := by
    intro a x hx
    change φ ((F.map biprod.fst).hom (endOpAction F hQ h₁₂ a x)) =
      (F.map biprod.snd).hom (endOpAction F hQ h₁₂ a x)
    rw [endOpAction_map_hom F hQ h₁₂ hY₁ biprod.fst a x]
    rw [endOpAction_map_hom F hQ h₁₂ hY₂ biprod.snd a x]
    rw [hφ, hx]
  obtain ⟨G, hG⟩ := exists_subobject_of_endOpInvariant F hQ h₁₂ M hM
  let p₁ : (G : C) ⟶ Y₁ := G.arrow ≫ biprod.fst
  let p₂ : (G : C) ⟶ Y₂ := G.arrow ≫ biprod.snd
  have hinj_G : Function.Injective (F.map G.arrow).hom.hom :=
    fgModuleCat_injective_of_monoPG (F.map G.arrow)
  have hinj_p₁ : Function.Injective (F.map p₁).hom.hom := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    let x : F.obj (Y₁ ⊞ Y₂) := (F.map G.arrow).hom g
    have hxM : x ∈ M := hG ▸ ⟨g, rfl⟩
    have hfst : (F.map biprod.fst).hom x = 0 := by
      rw [show (F.map biprod.fst).hom x = (F.map p₁).hom g from
        (map_comp_applyPG F G.arrow biprod.fst g).symm]
      exact hg
    have hsnd : (F.map biprod.snd).hom x = 0 := by
      rw [← hxM, hfst, map_zero]
    have hx0 : x = 0 := by
      apply (biprodTwoEquiv F Y₁ Y₂).injective
      dsimp [biprodTwoEquiv]
      ext <;> simp [hfst, hsnd]
    exact hinj_G (hx0.trans (map_zero (F.map G.arrow).hom.hom).symm)
  have hsurj_p₁ : Function.Surjective (F.map p₁).hom.hom := by
    intro y
    let x : F.obj (Y₁ ⊞ Y₂) := (biprodTwoEquiv F Y₁ Y₂).symm (y, φ y)
    have hfst : (F.map biprod.fst).hom x = y :=
      congrArg _root_.Prod.fst ((biprodTwoEquiv F Y₁ Y₂).apply_symm_apply (y, φ y))
    have hsnd : (F.map biprod.snd).hom x = φ y :=
      congrArg _root_.Prod.snd ((biprodTwoEquiv F Y₁ Y₂).apply_symm_apply (y, φ y))
    have hxM : x ∈ M := by
      change φ ((F.map biprod.fst).hom x) = (F.map biprod.snd).hom x
      rw [hfst, hsnd]
    obtain ⟨g, hg⟩ := (hG ▸ hxM : x ∈ LinearMap.range (F.map G.arrow).hom.hom)
    refine ⟨g, ?_⟩
    change (F.map p₁).hom g = y
    rw [map_comp_applyPG F G.arrow biprod.fst g, hg, hfst]
  have hiso_Fp₁ : IsIso (F.map p₁) :=
    fgModuleCat_isIso_of_bijectivePG (F.map p₁) ⟨hinj_p₁, hsurj_p₁⟩
  have hiso_p₁ : IsIso p₁ := reflects_isomorphisms_of_exact_faithful F p₁ hiso_Fp₁
  let f : Y₁ ⟶ Y₂ := inv p₁ ≫ p₂
  have hf : (F.map f).hom.hom = φ := by
    ext y
    let g : F.obj G := (F.map (inv p₁)).hom y
    have hpg : (F.map p₁).hom g = y := by
      rw [← map_comp_applyPG F (inv p₁) p₁ y, IsIso.inv_hom_id, F.map_id]
      rfl
    have hxM : (F.map G.arrow).hom g ∈ M := hG ▸ ⟨g, rfl⟩
    change (F.map f).hom y = φ y
    rw [map_comp_applyPG F (inv p₁) p₂ y]
    change (F.map p₂).hom g = φ y
    rw [map_comp_applyPG F G.arrow biprod.snd g, ← hxM,
      ← map_comp_applyPG F G.arrow biprod.fst g]
    change φ ((F.map p₁).hom g) = φ y
    rw [hpg]
  refine ⟨f, hf, fun f' hf' ↦ ?_⟩
  apply F.map_injective
  apply FGModuleCat.hom_ext
  exact hf'.trans hf.symm

end EndOpAction

end CategoryTheory.SubquotientGenerator
