/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.LerayComparison.EdgeMap
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.ProjectiveLinePicard
public import PaperLib.AlgebraicGeometry.Sites.Kummer
public import PaperLib.AlgebraicGeometry.Sites.SmallFunctoriality
public import TauCeti.RingTheory.RootsOfUnity.Henselian
public import TauCeti.RingTheory.RootsOfUnity.ZMod

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.CategoryTheory.Sites.ConstantSheaf
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence

/-!
# Twisted Roots-of-Unity Sheaves, Kummer Chern Class, and `GL₂`-Invariance on `ℙ¹`
Small-étale infrastructure on `ℙ¹_R → Spec R` over `Scheme.smallEtaleTopology`: `GL₂(A)`-invariance
of `twistingZariskiClass`, transparent étale pullback, Kummer coboundary & Leray edge naturality,
`c₁(𝒪(1))`, and `μ_n^{⊗ r}` constant-sheaf trivialization over strictly Henselian local rings.
All results use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
## References
* Artin–Grothendieck–Verdier, *SGA 4*, Springer, 1972–1973; Milne, *Étale Cohomology*, Ch. VI §2.
-/
public section
noncomputable section
open CategoryTheory Abelian Limits Opposite TopologicalSpace AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.CategoryTheory TauCeti.Topology
open PaperLib.AlgebraicGeometry.Cohomology
open scoped TensorProduct Polynomial
universe u
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
private local instance (priority := high) instHasSheafifySmallEtaleAb (X : Scheme.{u}) :
    HasSheafify X.smallEtaleTopology AddCommGrpCat.{u} := inferInstance
private local instance (priority := high) instHasExtSmallEtaleAb (X : Scheme.{u}) :
    @HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) _ CategoryTheory.sheafIsAbelian :=
  (inferInstance : HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}))
private local instance (priority := high) instHasSheafifyOpensAb' (X : Scheme.{u}) :
    HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  TopCat.hasSheafify_addCommGrpCat X.toTopCat
private local instance (priority := high) instHasExtOpensAb' (X : Scheme.{u}) :
    @HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) _
      CategoryTheory.sheafIsAbelian := TopCat.Sheaf.hasExt_addCommGrpCat X.toTopCat
private local instance (priority := high) instPreservesFinLimOpensToEtalePB (X : Scheme.{u}) :
    PreservesFiniteLimits (X.opensToSmallEtalePullback AddCommGrpCat.{u}) :=
  have := X.instPreservesFiniteLimitsLanOpensToEtaleOp AddCommGrpCat.{u} (FA := (· →+ ·))
    (CA := AddCommGrpCat.carrier)
  X.instPreservesFiniteLimitsOpensToSmallEtalePullback AddCommGrpCat.{u}
private local instance (priority := high) instAdditiveOpensToEtalePB (X : Scheme.{u}) :
    (X.opensToSmallEtalePullback AddCommGrpCat.{u}).Additive :=
  Functor.sheafPullback_additive X.opensToEtale (J := _) (K := _)
private local instance (priority := high) instPreservesFinColimOpensToEtalePB (X : Scheme.{u}) :
    PreservesFiniteColimits (X.opensToSmallEtalePullback AddCommGrpCat.{u}) :=
  Functor.preservesFiniteColimits_sheafPullback X.opensToEtale (J := _) (K := _)
private lemma inv_ΓSpecIso_comp_SpecMap_appTop {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) : (Scheme.ΓSpecIso (.of R)).inv ≫ (Spec.map (CommRingCat.ofHom φ)).appTop =
      CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of S)).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]; exact Scheme.ΓSpecIso_naturality _
private lemma isUnit_nat_map {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (hn : IsUnit (n : R)) : IsUnit (n : S) := by simpa only [map_natCast] using hn.map φ
/-! ### Part 1: Functoriality of Zariski pullback and `GL₂`-invariance of `twistingZariskiClass` -/
section ZariskiGL2Invariance
private lemma ext_map_pullback_eq_of_natTrans {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] [HasExt.{u} A] [HasExt.{u} B]
    {pb₁ pb₂ : B ⥤ A} [pb₁.Additive] [pb₂.Additive]
    [PreservesFiniteLimits pb₁] [PreservesFiniteColimits pb₁]
    [PreservesFiniteLimits pb₂] [PreservesFiniteColimits pb₂] (τ : pb₁ ⟶ pb₂) {I_B G : B}
    {I_A K : A} {c₁ : I_A ⟶ pb₁.obj I_B} {c₂ : I_A ⟶ pb₂.obj I_B} (hc : c₁ ≫ τ.app I_B = c₂)
    {φ₁ : pb₁.obj G ⟶ K} {φ₂ : pb₂.obj G ⟶ K} (hφ : τ.app G ≫ φ₂ = φ₁) (n : ℕ) (x : Ext I_B G n) :
    ((Ext.mk₀ c₁).comp (x.mapExactFunctor pb₁) (zero_add n)).comp (Ext.mk₀ φ₁) (add_zero n) =
      ((Ext.mk₀ c₂).comp (x.mapExactFunctor pb₂) (zero_add n)).comp (Ext.mk₀ φ₂) (add_zero n) := by
  rw [← hφ, ← hc, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (add_zero n),
    Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (zero_add n),
    Ext.mapExactFunctor_comp_mk₀_natTransApp,
    ← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (zero_add n), Ext.mk₀_comp_mk₀]
private lemma conjugateIsoEquiv_symm_hom_comp {C D : Type*} [Category* C] [Category* D]
    {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (e : R₂ ≅ R₁)
    (A : C) (B : D) (h : L₂.obj A ⟶ B) :
    adj₁.homEquiv A B (((conjugateIsoEquiv adj₂ adj₁).symm e).hom.app A ≫ h) =
      adj₂.homEquiv A B h ≫ e.hom.app B := by
  have hunit := unit_conjugateEquiv adj₂ adj₁ ((conjugateEquiv adj₂ adj₁).symm e.hom) A
  rw [(conjugateEquiv adj₂ adj₁).apply_symm_apply] at hunit
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc]
  change (adj₁.unit.app A ≫ R₁.map (((conjugateEquiv adj₂ adj₁).symm e.hom).app A)) ≫ R₁.map h = _
  rw [← hunit, Category.assoc, ← e.hom.naturality, Category.assoc]
private lemma zariskiUnitCohomologyPullback_id_one (X : Scheme.{u}) (x : X.additiveUnitSheaf.H 1) :
    zariskiUnitCohomologyPullback (𝟙 X) 1 x = x := by
  let A := AddCommGrpCat.{u}; let J := Opens.grothendieckTopology X
  let iO := Opens.map (𝟙 X : X ⟶ X).base; let push := iO.sheafPushforwardContinuous A J J
  let pull := iO.sheafPullback A J J; let adj := iO.sheafAdjunctionContinuous A J J
  let ePush : 𝟭 (Sheaf J A) ≅ push := NatIso.ofComponents (fun _ ↦
    { hom := ⟨{ app _ := 𝟙 _, naturality _ _ _ := by ext _; rfl }⟩
      inv := ⟨{ app _ := 𝟙 _, naturality _ _ _ := by ext _; rfl }⟩ })
    fun _ ↦ Sheaf.hom_ext <| NatTrans.ext <| funext fun _ ↦ by ext _; rfl
  let ePull : pull ≅ 𝟭 _ := (conjugateIsoEquiv Adjunction.id adj).symm ePush
  let Z := (constantSheaf J A).obj (.of (ULift.{u} ℤ))
  have hc : ((𝟙 X : X ⟶ X).base.pullbackConstantSheafIso (.of (ULift.{u} ℤ))).inv ≫
      ePull.hom.app Z = 𝟙 Z := by
    apply ((constantSheafAdj J AddCommGrpCat.{u} isTerminalTop).homEquiv _ _).injective
    have h1 := (𝟙 X : X ⟶ X).base.constantSheafAdj_homEquiv_pullbackConstantSheafIso_inv (𝟙 Z)
    have h2 := conjugateIsoEquiv_symm_hom_comp adj Adjunction.id ePush Z Z (𝟙 Z)
    rw [CategoryTheory.Functor.map_id, Category.comp_id] at h1; dsimp only [Functor.id_obj] at h2
    rw [Category.comp_id, show Adjunction.id.homEquiv Z Z (𝟙 Z) = 𝟙 Z from by
      rw [Adjunction.homEquiv_unit]; simp, Category.id_comp, Adjunction.homEquiv_unit] at h2
    rw [Adjunction.homEquiv_naturality_right, h1]
    exact (Category.assoc _ _ _).trans (by
      change _ ≫ ((adj.unit.app Z ≫ push.map (ePull.hom.app Z)).hom.app _) = _
      rw [h2]; exact Category.comp_id _)
  have hgm : ePull.hom.app X.additiveUnitSheaf ≫ 𝟙 _ =
      (adj.homEquiv _ _).symm (additiveUnitPushHom (𝟙 X)) := by
    rw [Category.comp_id]; apply (adj.homEquiv _ _).injective
    have h2 := conjugateIsoEquiv_symm_hom_comp adj Adjunction.id ePush
      X.additiveUnitSheaf X.additiveUnitSheaf (𝟙 _)
    dsimp only [Functor.id_obj] at h2 ⊢
    rw [Category.comp_id, show Adjunction.id.homEquiv X.additiveUnitSheaf X.additiveUnitSheaf
      (𝟙 X.additiveUnitSheaf) = 𝟙 X.additiveUnitSheaf from by rw [Adjunction.homEquiv_unit]; simp,
      Category.id_comp] at h2
    dsimp only [ePull]; rw [h2, Equiv.apply_symm_apply]
    apply Sheaf.hom_ext; apply NatTrans.ext; funext _; ext _; rfl
  change Sheaf.H.map _ 1 ((𝟙 X : X ⟶ X).base.cohomologyPullback X.additiveUnitSheaf 1 x) = x
  rw [Sheaf.H.map_apply, TopCat.Hom.cohomologyPullback_apply]
  have heq := ext_map_pullback_eq_of_natTrans ePull.hom hc hgm 1 x
  simpa only [A, J, iO, pull, adj, Z, Ext.id_mapExactFunctor, Ext.mk₀_id_comp,
    Ext.comp_mk₀_id] using heq
private lemma zariskiUnitCohomologyPullback_comp_one {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : Z.additiveUnitSheaf.H 1) :
    zariskiUnitCohomologyPullback (f ≫ g) 1 x =
      zariskiUnitCohomologyPullback f 1 (zariskiUnitCohomologyPullback g 1 x) := by
  let A := AddCommGrpCat.{u}; let JX := Opens.grothendieckTopology X
  let JY := Opens.grothendieckTopology Y; let JZ := Opens.grothendieckTopology Z
  let fgO := Opens.map (f ≫ g).base; let fO := Opens.map f.base; let gO := Opens.map g.base
  let pushfg := fgO.sheafPushforwardContinuous A JZ JX; let pullfg := fgO.sheafPullback A JZ JX
  let adjfg := fgO.sheafAdjunctionContinuous A JZ JX
  let pushf := fO.sheafPushforwardContinuous A JY JX; let pullf := fO.sheafPullback A JY JX
  let adjf := fO.sheafAdjunctionContinuous A JY JX
  let pushg := gO.sheafPushforwardContinuous A JZ JY; let pullg := gO.sheafPullback A JZ JY
  let adjg := gO.sheafAdjunctionContinuous A JZ JY
  let ePush : pushf ⋙ pushg ≅ pushfg := NatIso.ofComponents (fun _ ↦
    { hom := ⟨{ app _ := 𝟙 _, naturality _ _ _ := by ext _; rfl }⟩
      inv := ⟨{ app _ := 𝟙 _, naturality _ _ _ := by ext _; rfl }⟩ })
    fun _ ↦ Sheaf.hom_ext <| NatTrans.ext <| funext fun _ ↦ by ext _; rfl
  let ePull : pullfg ≅ pullg ⋙ pullf := (conjugateIsoEquiv (adjg.comp adjf) adjfg).symm ePush
  let ZZ := (constantSheaf JZ A).obj (.of (ULift.{u} ℤ))
  have hc : ((f ≫ g).base.pullbackConstantSheafIso (.of (ULift.{u} ℤ))).inv ≫ ePull.hom.app ZZ =
      (f.base.pullbackConstantSheafIso (.of (ULift.{u} ℤ))).inv ≫
        pullf.map (g.base.pullbackConstantSheafIso (.of (ULift.{u} ℤ))).inv := by
    apply ((constantSheafAdj JX AddCommGrpCat.{u} isTerminalTop).homEquiv _ _).injective
    have hfg := (f ≫ g).base.constantSheafAdj_homEquiv_pullbackConstantSheafIso_inv (𝟙 ZZ)
    have hf := f.base.constantSheafAdj_homEquiv_pullbackConstantSheafIso_inv
      (g.base.pullbackConstantSheafIso (.of (ULift.{u} ℤ))).inv
    have hg := g.base.constantSheafAdj_homEquiv_pullbackConstantSheafIso_inv (𝟙 ZZ)
    have h2 := conjugateIsoEquiv_symm_hom_comp adjfg (adjg.comp adjf) ePush ZZ _ (𝟙 _)
    rw [CategoryTheory.Functor.map_id, Category.comp_id] at hfg hg
    rw [Category.comp_id, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit] at h2
    simp only [CategoryTheory.Functor.map_id] at h2
    dsimp only [JX, JY, JZ, pullf, pullg, pullfg, ZZ, Functor.comp_obj] at hfg hf hg h2 ⊢
    rw [Adjunction.homEquiv_naturality_right, hfg, hf, hg]
    exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (by
      change _ ≫ ((adjfg.unit.app ZZ ≫ pushfg.map (ePull.hom.app ZZ)).hom.app (op ⊤)) = _
      rw [h2]; exact congrArg (_ ≫ ·) (Category.comp_id _)))
  have hgm : ePull.hom.app Z.additiveUnitSheaf ≫
      (pullf.map ((adjg.homEquiv _ _).symm (additiveUnitPushHom g)) ≫
        (adjf.homEquiv _ _).symm (additiveUnitPushHom f)) =
      (adjfg.homEquiv _ _).symm (additiveUnitPushHom (f ≫ g)) := by
    apply (adjfg.homEquiv _ _).injective
    dsimp only [ePull]
    rw [conjugateIsoEquiv_symm_hom_comp adjfg (adjg.comp adjf) ePush,
      Adjunction.comp_homEquiv]; dsimp only [Equiv.trans_apply]
    rw [adjf.homEquiv_naturality_left, adjg.homEquiv_naturality_right,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    apply Sheaf.hom_ext; apply NatTrans.ext; funext U; ext a
    apply Additive.toMul.injective; apply Units.ext
    change ((f ≫ g).app U.unop) a.toMul.val = _; rw [Scheme.Hom.comp_app]; rfl
  have heq := ext_map_pullback_eq_of_natTrans ePull.hom hc hgm 1 x
  rw [Ext.comp_mapExactFunctor] at heq
  refine (?_ : zariskiUnitCohomologyPullback (f ≫ g) 1 x = _).trans
    (heq.trans (?_ : zariskiUnitCohomologyPullback f 1
      (zariskiUnitCohomologyPullback g 1 x) = _).symm)
  · change Sheaf.H.map _ 1 ((f ≫ g).base.cohomologyPullback Z.additiveUnitSheaf 1 x) = _
    rw [Sheaf.H.map_apply, TopCat.Hom.cohomologyPullback_apply]
  · change Sheaf.H.map _ 1 (f.base.cohomologyPullback Y.additiveUnitSheaf 1
        (Sheaf.H.map _ 1 (g.base.cohomologyPullback Z.additiveUnitSheaf 1 x))) = _
    rw [Sheaf.H.map_apply, TopCat.Hom.cohomologyPullback_apply, Sheaf.H.map_apply,
      TopCat.Hom.cohomologyPullback_apply]
    dsimp only [A, JX, JY, JZ, fO, gO, pullf, pullg, adjf, adjg]
    simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      ← Ext.comp_assoc_of_third_deg_zero _ _ _ (zero_add 1),
      ← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1),
      Ext.comp_assoc_of_third_deg_zero _ _ _ (add_zero 1), Ext.mk₀_comp_mk₀]
private lemma gl2Diag_val (k : Type u) [Field k] (a d : kˣ) :
    (gl2Diag k a d : Matrix (Fin 2) (Fin 2) k) = Matrix.of ![![(a : k), 0], ![0, (d : k)]] := rfl
private def gl2E12 {k : Type u} [Field k] (b : k) : Matrix.GeneralLinearGroup (Fin 2) k :=
  ⟨Matrix.of ![![1, b], ![0, 1]], Matrix.of ![![1, -b], ![0, 1]],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
private def gl2E21 {k : Type u} [Field k] (b : k) : Matrix.GeneralLinearGroup (Fin 2) k :=
  ⟨Matrix.of ![![1, 0], ![b, 1]], Matrix.of ![![1, 0], ![-b, 1]],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
private def gl2Swap (k : Type u) [Field k] : Matrix.GeneralLinearGroup (Fin 2) k :=
  ⟨Matrix.of ![![0, (1 : k)], ![-1, 0]], Matrix.of ![![0, -1], ![1, 0]],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
private lemma gl2_elem_identities {k : Type u} [Field k] (c : kˣ) (hc : c ≠ 1) (b : k) :
    gl2Diag k c 1 * gl2E12 (b * ((c : k) - 1)⁻¹) * (gl2Diag k c 1)⁻¹ *
        (gl2E12 (b * ((c : k) - 1)⁻¹))⁻¹ = gl2E12 b ∧
      gl2Diag k c 1 * gl2E21 (b * ((c : k)⁻¹ - 1)⁻¹) * (gl2Diag k c 1)⁻¹ *
        (gl2E21 (b * ((c : k)⁻¹ - 1)⁻¹))⁻¹ = gl2E21 b ∧
      gl2E12 (1 : k) * gl2E21 (-1) * gl2E12 1 = gl2Swap k := by
  have hc0 : (c : k) - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hc (Units.ext h))
  have hc0' : (c : k)⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hc (Units.ext (by
    have := congrArg (· * (c : k)) h; rwa [inv_mul_cancel₀ c.ne_zero, one_mul, eq_comm] at this)))
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, mul_assoc]
    apply Units.ext; ext i j; simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [gl2Diag_val, gl2E12]; field_simp [hc0]; ring
  · rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, mul_assoc]
    apply Units.ext; ext i j; simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    have h10 : b * ((c : k)⁻¹ - 1)⁻¹ = b * (c : k) + b * ((c : k)⁻¹ - 1)⁻¹ * (c : k) := by
      have h1c : (1 : k) - (c : k) = (c : k) * ((c : k)⁻¹ - 1) := by
        rw [mul_sub, mul_inv_cancel₀ c.ne_zero, mul_one]
      apply sub_eq_iff_eq_add.mp; rw [← mul_one_sub, h1c, mul_comm (c : k), ← mul_assoc,
        mul_assoc b, inv_mul_cancel₀ hc0', mul_one]
    fin_cases i <;> fin_cases j <;>
      first | (simp [gl2Diag_val, gl2E21]; done) | simpa [gl2Diag_val, gl2E21] using h10
  · refine eq_mul_inv_iff_mul_eq.mp (Units.ext <| by
      ext i j; simp only [Units.val_mul, Matrix.mul_apply]
      fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, gl2E12, gl2E21, gl2Swap])
private lemma gl2_bruhat_identities {k : Type u} [Field k] (a d : kˣ) :
    gl2Swap k * gl2Diag k d 1 * (gl2Swap k)⁻¹ = gl2Diag k 1 d ∧
      gl2Diag k a 1 * gl2Diag k 1 d = gl2Diag k a d :=
  ⟨mul_inv_eq_iff_eq_mul.mpr (Units.ext <| by
      ext i j; simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [gl2Diag_val, gl2Swap]),
    Units.ext <| by
      ext i j; simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [gl2Diag_val]⟩
private lemma gl2_act_eq_one_of_diag_one {k : Type u} [Field k]
    (hcard : ∃ c : kˣ, c ≠ 1) (act : Matrix.GeneralLinearGroup (Fin 2) k → ℤ)
    (hact_mul : ∀ h₁ h₂, act (h₁ * h₂) = act h₁ * act h₂) (hact_one : act 1 = 1)
    (hact_D1 : ∀ a : kˣ, act (gl2Diag k a 1) = 1) (h : Matrix.GeneralLinearGroup (Fin 2) k) :
    act h = 1 := by
  have hact_comm (x y : Matrix.GeneralLinearGroup (Fin 2) k) : act (x * y * x⁻¹ * y⁻¹) = 1 := by
    have hx : act x * act x⁻¹ = 1 := by rw [← hact_mul, mul_inv_cancel, hact_one]
    have hy : act y * act y⁻¹ = 1 := by rw [← hact_mul, mul_inv_cancel, hact_one]
    rw [hact_mul, hact_mul, hact_mul]; linear_combination (act y * act y⁻¹) * hx + hy
  obtain ⟨c, hc⟩ := hcard
  have hact_E12 (b : k) : act (gl2E12 b) = 1 := (gl2_elem_identities c hc b).1 ▸ hact_comm _ _
  have hact_E21 (b : k) : act (gl2E21 b) = 1 := (gl2_elem_identities c hc b).2.1 ▸ hact_comm _ _
  have hact_s : act (gl2Swap k) = 1 := by
    rw [← (gl2_elem_identities c hc 0).2.2, hact_mul, hact_mul, hact_E12, hact_E21, mul_one,
      mul_one]
  have hact_diag (a d : kˣ) : act (gl2Diag k a d) = 1 := by
    have hsi : act (gl2Swap k)⁻¹ = 1 := by
      have := hact_mul (gl2Swap k) (gl2Swap k)⁻¹
      rw [mul_inv_cancel, hact_one, hact_s, one_mul] at this; exact this.symm
    rw [← (gl2_bruhat_identities a d).2, ← (gl2_bruhat_identities a d).1, hact_mul, hact_mul,
      hact_mul, hact_D1, hact_s, hact_D1, hsi, mul_one, mul_one, mul_one]
  let M : Matrix (Fin 2) (Fin 2) k := h.val; have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by
    simpa [M, Matrix.det_fin_two] using Units.ne_zero h.det
  by_cases h10 : M 1 0 = 0
  · have h00 : M 0 0 ≠ 0 := fun h0 ↦ hdet (by simp [h0, h10])
    have h11 : M 1 1 ≠ 0 := fun h0 ↦ hdet (by simp [h0, h10])
    have hfac : h = gl2Diag k (Units.mk0 _ h00) (Units.mk0 _ h11) *
        gl2E12 ((M 0 0)⁻¹ * M 0 1) := Units.ext <| by
      ext i j; rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;>
        simp [gl2Diag_val, gl2E12, M, h10, mul_inv_cancel_left₀ h00]
    rw [hfac, hact_mul, hact_diag, hact_E12, mul_one]
  · let D := gl2Diag k (Units.mk0 _ (neg_ne_zero.mpr h10))
      (Units.mk0 _ (neg_ne_zero.mpr hdet) * (Units.mk0 _ h10)⁻¹)
    let P := gl2E12 (M 0 0 * (M 1 0)⁻¹) * gl2Swap k; let Q := D * gl2E12 ((M 1 0)⁻¹ * M 1 1)
    have hP : (P : Matrix (Fin 2) (Fin 2) k) = Matrix.of ![![-(M 0 0 * (M 1 0)⁻¹), 1], ![-1, 0]] :=
      by ext i j; rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
         fin_cases i <;> fin_cases j <;> simp [gl2E12, gl2Swap]
    have hQ : (Q : Matrix (Fin 2) (Fin 2) k) =
        Matrix.of ![![-M 1 0, -M 1 1], ![0, -((M 0 0 * M 1 1 - M 0 1 * M 1 0) * (M 1 0)⁻¹)]] := by
      ext i j; rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [D, gl2Diag_val, gl2E12]
      · field_simp [h10]
      · ring
    have hfac : h = P * Q := Units.ext <| by
      have h10' : h.val 1 0 ≠ 0 := h10
      ext i j; rw [Units.val_mul, hP, hQ, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [M]
      · field_simp [h10']
      · field_simp [h10']; ring
    rw [hfac, show P * Q = gl2E12 (M 0 0 * (M 1 0)⁻¹) * gl2Swap k * D *
        gl2E12 ((M 1 0)⁻¹ * M 1 1) from by simp only [P, Q, mul_assoc], hact_mul, hact_mul,
      hact_mul, hact_E12, hact_s, hact_diag, hact_E12, mul_one, mul_one, mul_one]
/-- For local `A` with `|ResidueField A| ≥ 3`, every `g ∈ GL₂(A)` fixes `twistingZariskiClass A`. -/
theorem projectiveLineGL2Aut_fixes_twistingZariskiClass (A : Type u) [CommRing A] [IsLocalRing A]
    (hcard : ∃ c : (IsLocalRing.ResidueField A)ˣ, c ≠ 1)
    (g : Matrix.GeneralLinearGroup (Fin 2) A) :
    zariskiUnitCohomologyPullback (projectiveLineGL2Aut A g).asIso.hom 1 (twistingZariskiClass A) =
      twistingZariskiClass A := by
  let k := IsLocalRing.ResidueField A; apply (projectiveLineClosedFiber_zariskiH1_bijective A).1
  rw [← zariskiUnitCohomologyPullback_comp_one,
    show projectiveLineClosedFiber A ≫ (projectiveLineGL2Aut A g).asIso.hom =
      (projectiveLineGL2Aut k (Matrix.GeneralLinearGroup.map (IsLocalRing.residue A) g)).asIso.hom ≫
        projectiveLineClosedFiber A from
      (projectiveLineGL2Aut_comm_map (IsLocalRing.residue A) g).symm,
    zariskiUnitCohomologyPullback_comp_one,
    show zariskiUnitCohomologyPullback (projectiveLineClosedFiber A) 1 (twistingZariskiClass A) =
      twistingZariskiClass k from twistingZariskiClass_pullback (IsLocalRing.residue A)]
  let e := projectiveLineZariskiH1Equiv k; have he (m : ℤ) : e m = m • twistingZariskiClass k := by
    have h := map_zsmul (projectiveLineZariskiH1Equiv k) m 1
    simp only [zsmul_eq_mul, Int.cast_id, mul_one, projectiveLineZariskiH1Equiv_one] at h; exact h
  let act (h : Matrix.GeneralLinearGroup (Fin 2) k) : ℤ := e.symm
    (zariskiUnitCohomologyPullback (projectiveLineGL2Aut k h).asIso.hom 1 (twistingZariskiClass k))
  have hact_mul (h₁ h₂ : Matrix.GeneralLinearGroup (Fin 2) k) : act (h₁ * h₂) = act h₁ * act h₂ :=
    by
      have hmul : (projectiveLineGL2Aut k (h₁ * h₂)).asIso.hom =
          (projectiveLineGL2Aut k h₂).asIso.hom ≫ (projectiveLineGL2Aut k h₁).asIso.hom :=
        congrArg (fun u ↦ u.asIso.hom) (map_mul (projectiveLineGL2Aut k) h₁ h₂)
      have hpull : zariskiUnitCohomologyPullback (projectiveLineGL2Aut k (h₁ * h₂)).asIso.hom 1
          (twistingZariskiClass k) = act h₁ • (act h₂ • twistingZariskiClass k) := by
        rw [hmul, zariskiUnitCohomologyPullback_comp_one,
          show zariskiUnitCohomologyPullback (projectiveLineGL2Aut k h₁).asIso.hom 1 _ =
            act h₁ • twistingZariskiClass k from (e.apply_symm_apply _).symm.trans (he _),
          map_zsmul, show zariskiUnitCohomologyPullback (projectiveLineGL2Aut k h₂).asIso.hom 1 _ =
            act h₂ • twistingZariskiClass k from (e.apply_symm_apply _).symm.trans (he _)]
      dsimp only [act]; rw [hpull, ← mul_zsmul]; exact e.symm_apply_eq.mpr (he _).symm
  have hact_one : act 1 = 1 := by
    dsimp only [act]; rw [show (projectiveLineGL2Aut k 1).asIso.hom = 𝟙 (projectiveLine k) from
      congrArg (fun u ↦ u.asIso.hom) (map_one (projectiveLineGL2Aut k)),
      zariskiUnitCohomologyPullback_id_one]
    exact e.symm_apply_eq.mpr (projectiveLineZariskiH1Equiv_one k).symm
  have hact_D1 (a : kˣ) : act (gl2Diag k a 1) = 1 := by
    dsimp only [act]; rw [projectiveLineGL2Aut_diag_one_fixes]
    exact e.symm_apply_eq.mpr (projectiveLineZariskiH1Equiv_one k).symm
  exact e.symm.injective ((gl2_act_eq_one_of_diag_one hcard act hact_mul hact_one hact_D1
    (Matrix.GeneralLinearGroup.map (IsLocalRing.residue A) g)).trans
    (e.symm_apply_eq.mpr (projectiveLineZariskiH1Equiv_one k).symm).symm)
end ZariskiGL2Invariance
/-! ### Part 2: Transparent étale pullback, Leray comparison, and Kummer Chern class -/
section EtalePicardAndChern
private def sheafPushforwardNatIso {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {D : Type*} [Category* D] {K : GrothendieckTopology D} {F G : C ⥤ D}
    [Functor.IsContinuous F J K] [Functor.IsContinuous G J K] (e : F ≅ G) :
    G.sheafPushforwardContinuous AddCommGrpCat.{u} J K ≅
      F.sheafPushforwardContinuous AddCommGrpCat.{u} J K :=
  NatIso.ofComponents (fun S ↦
    { hom := ⟨Functor.whiskerRight (NatIso.op e).hom S.obj⟩
      inv := ⟨Functor.whiskerRight (NatIso.op e).inv S.obj⟩
      hom_inv_id := Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ by
        change S.obj.map (e.hom.app U.unop).op ≫ S.obj.map (e.inv.app U.unop).op = 𝟙 _
        rw [← S.obj.map_comp, ← op_comp, Iso.inv_hom_id_app, op_id, S.obj.map_id]
      inv_hom_id := Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ by
        change S.obj.map (e.inv.app U.unop).op ≫ S.obj.map (e.hom.app U.unop).op = 𝟙 _
        rw [← S.obj.map_comp, ← op_comp, Iso.hom_inv_id_app, op_id, S.obj.map_id] })
    fun η ↦ Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦
      (η.hom.naturality (e.hom.app U.unop).op).symm
private lemma sheaf_H_equiv₀_map {C : Type*} [Category* C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{u}] [HasExt.{u} (Sheaf J AddCommGrpCat.{u})]
    (K : Sheaf J AddCommGrpCat.{u}) {T₁ T₂ : C} (h₁ : IsTerminal T₁) (h₂ : IsTerminal T₂)
    (e : T₁ ⟶ T₂) (y : K.H 0) : K.obj.map e.op (Sheaf.H.equiv₀ K h₂ y) = Sheaf.H.equiv₀ K h₁ y :=
  (ConcreteCategory.congr_hom ((toSheafify J _ ≫ (Abelian.Ext.addEquiv₀ y).hom).naturality e.op)
    (ULift.up 1)).symm
/-- Canonical site comparison `ℤ_X ⟶ f_ét^* ℤ_Y` for `f : X ⟶ Y`. -/
@[expose] def smallEtaleConstComp {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (.of (ULift ℤ)) ⟶
      (f.smallEtalePullback AddCommGrpCat.{u}).obj
        ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj (.of (ULift ℤ))) :=
  have : (f.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
    f.instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
  (f.smallEtaleBaseChange.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
    Y.smallEtaleTopology X.smallEtaleTopology (AddCommGrpCat.of (ULift ℤ))).inv
/-- Structure-sheaf morphism `𝒪_{Y_ét} ⟶ f_{*,ét} 𝒪_{X_ét}` induced by `f : X ⟶ Y`. -/
@[expose] def smallEtaleStructPushHom {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Y.smallEtaleStructureSheaf ⟶
      (f.smallEtalePushforward CommRingCat.{u}).obj X.smallEtaleStructureSheaf where
  hom :=
    { app U := ((Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U.unop)).hom ≫
        pullback.fst ((Scheme.Etale.forget Y).obj U.unop).hom f).appTop
      naturality {U V} φ := by
        let eU := Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U.unop)
        let eV := Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app V.unop)
        have hcomp : ((Scheme.Etale.forget X).map (f.smallEtaleBaseChange.map φ.unop)).left ≫
            (eU.hom ≫ pullback.fst ((Scheme.Etale.forget Y).obj U.unop).hom f) =
            (eV.hom ≫ pullback.fst ((Scheme.Etale.forget Y).obj V.unop).hom f) ≫
              ((Scheme.Etale.forget Y).map φ.unop).left := by
          rw [← Category.assoc]
          change ((f.smallEtaleBaseChange ⋙ Scheme.Etale.forget X).map φ.unop ≫
            f.smallEtaleBaseChangeCompForgetIso.hom.app U.unop).left ≫ _ = _
          rw [congrArg Over.Hom.left
              (f.smallEtaleBaseChangeCompForgetIso.hom.naturality φ.unop),
            CategoryTheory.Over.comp_left, Functor.comp_map, Category.assoc]
          have hpb : ((Over.pullback f).map ((Scheme.Etale.forget Y).map φ.unop)).left ≫
              pullback.fst ((Scheme.Etale.forget Y).obj U.unop).hom f =
              pullback.fst ((Scheme.Etale.forget Y).obj V.unop).hom f ≫
                ((Scheme.Etale.forget Y).map φ.unop).left := by
            dsimp [Over.pullback]; exact pullback.lift_fst _ _ _
          rw [hpb, ← Category.assoc]; rfl
        exact (Scheme.Hom.comp_appTop _ _).symm.trans
          ((congrArg Scheme.Hom.appTop hcomp.symm).trans (Scheme.Hom.comp_appTop _ _)) }
private def smallEtaleBaseChangeTerminalIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Scheme.Etale.mk (𝟙 X) ≅ f.smallEtaleBaseChange.obj (Scheme.Etale.mk (𝟙 Y)) :=
  (Scheme.Etale.forgetFullyFaithful X).preimageIso <|
    (Over.isoMk (@asIso _ _ _ _ (pullback.snd (𝟙 Y) f)
        (IsPullback.of_hasPullback (𝟙 Y) f).isIso_snd_of_isIso) (Category.comp_id _)).symm ≪≫
      (f.smallEtaleBaseChangeCompForgetIso.app (Scheme.Etale.mk (𝟙 Y))).symm
private lemma smallEtaleBaseChangeTerminalIso_hom_left_comp {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (smallEtaleBaseChangeTerminalIso f).hom.left ≫
      ((Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app (Scheme.Etale.mk (𝟙 Y)))).hom ≫
        pullback.fst (𝟙 Y) f) = f := by
  have h1 : (Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app (Scheme.Etale.mk (𝟙 Y)))).hom ≫
      pullback.fst (𝟙 Y) f = ((f.smallEtaleBaseChange.obj (Scheme.Etale.mk (𝟙 Y))).hom) ≫ f :=
    (congrArg (_ ≫ ·) ((Category.comp_id _).symm.trans pullback.condition)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f)
        (CategoryTheory.Over.w (f.smallEtaleBaseChangeCompForgetIso.hom.app
          (Scheme.Etale.mk (𝟙 Y))))))
  exact (congrArg (_ ≫ ·) h1).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ f) (MorphismProperty.Over.w (smallEtaleBaseChangeTerminalIso f).hom)).trans
      (Category.id_comp f)))
/-- Adjoint pullback morphism `f^*_ét G ⟶ K` attached to `α : G ⟶ f_{*,ét} K`. -/
@[expose] def smallEtalePullHom {X Y : Scheme.{u}} (f : X ⟶ Y)
    {G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}}
    {K : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (α : G ⟶ (f.smallEtalePushforward AddCommGrpCat.{u}).obj K) :
    (f.smallEtalePullback AddCommGrpCat.{u}).obj G ⟶ K :=
  ((f.smallEtaleAdjunction AddCommGrpCat.{u}).homEquiv G K).symm α
/-- Transparent contravariant pullback `f^* : H^q_ét(Y, G) →+ H^q_ét(X, K)` induced by `α`. -/
@[expose] def smallEtaleSheafCohomologyPullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    {G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}}
    {K : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (α : G ⟶ (f.smallEtalePushforward AddCommGrpCat.{u}).obj K) (q : ℕ) : G.H q →+ K.H q :=
  (Sheaf.H.map (smallEtalePullHom f α) q).comp
    (Sheaf.H.pullback (f.smallEtalePullback AddCommGrpCat.{u}) (smallEtaleConstComp f) G q)
/-- Naturality of `smallEtaleSheafCohomologyPullback` under a commuting square of sheaf maps. -/
theorem smallEtaleSheafCohomologyPullback_naturality {X Y : Scheme.{u}} (f : X ⟶ Y)
    {G₁ G₂ : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}}
    {K₁ K₂ : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    {α₁ : G₁ ⟶ (f.smallEtalePushforward AddCommGrpCat.{u}).obj K₁}
    {α₂ : G₂ ⟶ (f.smallEtalePushforward AddCommGrpCat.{u}).obj K₂} (φ : G₁ ⟶ G₂) (ψ : K₁ ⟶ K₂)
    (h : φ ≫ α₂ = α₁ ≫ (f.smallEtalePushforward AddCommGrpCat.{u}).map ψ) (q : ℕ) (x : G₁.H q) :
    smallEtaleSheafCohomologyPullback f α₂ q (Sheaf.H.map φ q x) =
      Sheaf.H.map ψ q (smallEtaleSheafCohomologyPullback f α₁ q x) := by
  have hpull : (f.smallEtalePullback AddCommGrpCat.{u}).map φ ≫ smallEtalePullHom f α₂ =
      smallEtalePullHom f α₁ ≫ ψ := by
    let adj := f.smallEtaleAdjunction AddCommGrpCat.{u}; apply (adj.homEquiv G₁ K₂).injective
    rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]
    dsimp only [smallEtalePullHom]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact h
  dsimp only [smallEtaleSheafCohomologyPullback, AddMonoidHom.comp_apply]
  rw [Sheaf.H.pullback_naturality, ← Sheaf.H.map_comp_apply, hpull, Sheaf.H.map_comp_apply]
private lemma smallEtaleSheafCohomologyPullback_zero {X Y : Scheme.{u}} (f : X ⟶ Y)
    {G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}}
    {K : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (α : G ⟶ (f.smallEtalePushforward AddCommGrpCat.{u}).obj K) (x : G.H 0) :
    Sheaf.H.equiv₀ K (Scheme.Etale.mkIdTerminal X) (smallEtaleSheafCohomologyPullback f α 0 x) =
      K.obj.map (smallEtaleBaseChangeTerminalIso f).hom.op
        (α.hom.app (op (Scheme.Etale.mk (𝟙 Y)))
          (Sheaf.H.equiv₀ G (Scheme.Etale.mkIdTerminal Y) x)) := by
  let eT := smallEtaleBaseChangeTerminalIso f; have huT := (Scheme.Etale.mkIdTerminal X).ofIso eT
  rw [← sheaf_H_equiv₀_map K (Scheme.Etale.mkIdTerminal X) huT eT.hom]; congr 1
  dsimp only [smallEtaleSheafCohomologyPullback, AddMonoidHom.comp_apply]
  rw [← Sheaf.H.equiv₀_naturality huT (smallEtalePullHom f α)]
  have : (f.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
    f.instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
  have : PreservesFiniteLimits (f.smallEtaleBaseChange.sheafPullback AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology) :=
    inferInstanceAs (PreservesFiniteLimits (f.smallEtalePullback AddCommGrpCat.{u}))
  rw [show Sheaf.H.equiv₀ ((f.smallEtalePullback AddCommGrpCat.{u}).obj G) huT
      (Sheaf.H.pullback (f.smallEtalePullback AddCommGrpCat.{u}) (smallEtaleConstComp f) G 0 x) =
      ((f.smallEtaleBaseChange.sheafAdjunctionContinuous AddCommGrpCat.{u}
          Y.smallEtaleTopology X.smallEtaleTopology).unit.app G).hom.app
        (op (Scheme.Etale.mk (𝟙 Y))) (Sheaf.H.equiv₀ G (Scheme.Etale.mkIdTerminal Y) x) from
    Sheaf.H.equiv₀_pullback_sheafPullback f.smallEtaleBaseChange (Scheme.Etale.mkIdTerminal Y) huT
      G x]
  rw [← f.smallEtaleAdjunction_def AddCommGrpCat.{u}]
  have happ := congrArg (fun η ↦ η.hom.app (op (Scheme.Etale.mk (𝟙 Y)))
      (Sheaf.H.equiv₀ G (Scheme.Etale.mkIdTerminal Y) x))
    (Equiv.apply_symm_apply ((f.smallEtaleAdjunction AddCommGrpCat.{u}).homEquiv G K) α)
  rw [Adjunction.homEquiv_unit] at happ; exact (ConcreteCategory.comp_apply _ _ _).symm.trans happ
/-- Covariant morphism `𝔾_{m,Y_ét} ⟶ f_{*,ét} 𝔾_{m,X_ét}`. -/
@[expose] def smallEtaleGmPushHom {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Y.smallEtaleGm ⟶ (f.smallEtalePushforward AddCommGrpCat.{u}).obj X.smallEtaleGm where
  hom := { app U := AddCommGrpCat.ofHom
             (Units.map ((smallEtaleStructPushHom f).hom.app U).hom.toMonoidHom).toAdditive,
           naturality {_ _} φ := by
             ext a; exact Additive.toMul.injective <| Units.ext
               congr($((smallEtaleStructPushHom f).hom.naturality φ) a.toMul.val) }
/-- Transparent contravariant pullback `f^* : H^q_ét(Y, 𝔾_m) →+ H^q_ét(X, 𝔾_m)`. -/
@[expose] def smallEtaleGmCohomologyPullback {X Y : Scheme.{u}} (f : X ⟶ Y) (q : ℕ) :
    Y.smallEtaleGm.H q →+ X.smallEtaleGm.H q :=
  smallEtaleSheafCohomologyPullback f (smallEtaleGmPushHom f) q
/-- Covariant pushforward morphism `μ_{n, Y_ét} ⟶ f_{*,ét} μ_{n, X_ét}`. -/
@[expose] def smallEtaleMuPushHom {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) :
    Y.smallEtaleMu n ⟶ (f.smallEtalePushforward AddCommGrpCat.{u}).obj (X.smallEtaleMu n) where
  hom := { app U := AddCommGrpCat.ofHom
             (restrictRootsOfUnity ((smallEtaleStructPushHom f).hom.app U).hom n).toAdditive
           naturality {U _} φ := by
             ext u; let w : rootsOfUnity n Γ(U.unop.left, ⊤) := Additive.toMul (u : Additive _)
             exact congrArg Additive.ofMul (Subtype.ext (Units.ext
               congr($((smallEtaleStructPushHom f).hom.naturality φ) w.1.val))) }
/-- Transparent contravariant pullback `f^* : H^q_ét(Y, μ_n) →+ H^q_ét(X, μ_n)`. -/
@[expose] def smallEtaleMuCohomologyPullback {X Y : Scheme.{u}} (f : X ⟶ Y) (n q : ℕ) :
    (Y.smallEtaleMu n).H q →+ (X.smallEtaleMu n).H q :=
  smallEtaleSheafCohomologyPullback f (smallEtaleMuPushHom f n) q
private def kummerPullbackShortComplexHom {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) :
    (Y.smallEtaleKummerShortComplex n).map (f.smallEtalePullback AddCommGrpCat.{u}) ⟶
      X.smallEtaleKummerShortComplex n where
  τ₁ := smallEtalePullHom f (smallEtaleMuPushHom f n)
  τ₂ := smallEtalePullHom f (smallEtaleGmPushHom f)
  τ₃ := smallEtalePullHom f (smallEtaleGmPushHom f)
  comm₁₂ := by
    let adj := f.smallEtaleAdjunction AddCommGrpCat.{u}; apply (adj.homEquiv _ _).injective
    dsimp only [ShortComplex.map_f]
    rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]
    dsimp only [smallEtalePullHom, adj]; erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    refine Sheaf.hom_ext <| NatTrans.ext <| funext fun ⟨U⟩ ↦ AddCommGrpCat.hom_ext <|
      AddMonoidHom.ext fun u ↦ ?_
    change (X.smallEtaleMuToGm n).hom.app _ ((smallEtaleMuPushHom f n).hom.app (op U) u) =
      (smallEtaleGmPushHom f).hom.app (op U) ((Y.smallEtaleMuToGm n).hom.app (op U) u)
    erw [Scheme.smallEtaleMuToGm_app_apply, Scheme.smallEtaleMuToGm_app_apply]; rfl
  comm₂₃ := by
    let adj := f.smallEtaleAdjunction AddCommGrpCat.{u}; apply (adj.homEquiv _ _).injective
    dsimp only [ShortComplex.map_g]
    rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]
    dsimp only [smallEtalePullHom, adj]; erw [Equiv.apply_symm_apply]
    refine Sheaf.hom_ext <| NatTrans.ext <| funext fun ⟨U⟩ ↦ AddCommGrpCat.hom_ext <|
      AddMonoidHom.ext fun u ↦ ?_
    change (X.smallEtalePowHom n).hom.app _ ((smallEtaleGmPushHom f).hom.app (op U) u) =
      (smallEtaleGmPushHom f).hom.app (op U) ((Y.smallEtalePowHom n).hom.app (op U) u)
    erw [Scheme.smallEtalePowHom_app_apply, Scheme.smallEtalePowHom_app_apply]
    let w : Γ(U.left, ⊤)ˣ := Additive.toMul (u : Additive Γ(U.left, ⊤)ˣ)
    exact Additive.toMul.injective <| Units.ext
      (map_pow ((smallEtaleStructPushHom f).hom.app (op U)).hom w.val n).symm
/-- Naturality of the degree-`1` Kummer connecting homomorphism under `f : X ⟶ Y`. -/
theorem kummerBrauerDelta_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ)
    (hnY : IsUnit (n : Γ(Y, ⊤))) (hnX : IsUnit (n : Γ(X, ⊤))) (p : Y.smallEtaleGm.H 1) :
    smallEtaleMuCohomologyPullback f n 2
        (Sheaf.H.δ (Scheme.shortExact_smallEtaleKummerShortComplex Y n hnY) 1 2 rfl p) =
      Sheaf.H.δ (Scheme.shortExact_smallEtaleKummerShortComplex X n hnX) 1 2 rfl
        (smallEtaleGmCohomologyPullback f 1 p) :=
  Sheaf.H.map_pullback_δ (f.smallEtalePullback AddCommGrpCat.{u}) (smallEtaleConstComp f)
    (Scheme.shortExact_smallEtaleKummerShortComplex Y n hnY)
    (Scheme.shortExact_smallEtaleKummerShortComplex X n hnX)
    (kummerPullbackShortComplexHom f n) 1 2 rfl p
/-- Naturality of the degree-`0` Kummer coboundary `kummerDelta` under `f : X ⟶ Y`. -/
theorem kummerDelta_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ)
    (hnY : IsUnit (n : Γ(Y, ⊤))) (hnX : IsUnit (n : Γ(X, ⊤))) (u : Additive Γ(Y, ⊤)ˣ) :
    smallEtaleMuCohomologyPullback f n 1 (Y.kummerDelta n hnY u) =
      X.kummerDelta n hnX (Additive.ofMul (Units.map f.appTop.hom.toMonoidHom u.toMul)) := by
  refine (Sheaf.H.map_pullback_δ (f.smallEtalePullback AddCommGrpCat.{u}) (smallEtaleConstComp f)
    (Scheme.shortExact_smallEtaleKummerShortComplex Y n hnY)
    (Scheme.shortExact_smallEtaleKummerShortComplex X n hnX) (kummerPullbackShortComplexHom f n)
    0 1 rfl (Y.smallEtaleGmH0AddEquiv.symm u)).trans (congrArg _ ?_)
  apply X.smallEtaleGmH0AddEquiv.injective
  change X.smallEtaleGmH0AddEquiv (smallEtaleSheafCohomologyPullback f (smallEtaleGmPushHom f) 0
    (Y.smallEtaleGmH0AddEquiv.symm u)) = X.smallEtaleGmH0AddEquiv (X.smallEtaleGmH0AddEquiv.symm _)
  rw [AddEquiv.apply_symm_apply, Scheme.smallEtaleGmH0AddEquiv_def]
  refine (smallEtaleSheafCohomologyPullback_zero f (smallEtaleGmPushHom f) _).trans ?_
  rw [show Sheaf.H.equiv₀ Y.smallEtaleGm (Scheme.Etale.mkIdTerminal Y)
      (Y.smallEtaleGmH0AddEquiv.symm u) = u from Y.smallEtaleGmH0AddEquiv.apply_symm_apply _]
  apply Additive.toMul.injective; apply Units.ext
  have hcomp := congrArg Scheme.Hom.appTop (smallEtaleBaseChangeTerminalIso_hom_left_comp f)
  rw [Scheme.Hom.comp_appTop] at hcomp; exact congrArg (fun k ↦ k u.toMul.val) hcomp
/-- Modulus reduction morphism `μ_{m'} ⟶ μ_m` (`ζ ↦ ζ ^ (m' / m)`) for `m ∣ m'`. -/
@[expose] def smallEtaleMuModulusHom (X : Scheme.{u}) {m m' : ℕ} (hd : m ∣ m') :
    X.smallEtaleMu m' ⟶ X.smallEtaleMu m where
  hom :=
    { app U := AddCommGrpCat.ofHom
        ({ toFun ζ := ⟨ζ.1 ^ (m' / m), (mem_rootsOfUnity m _).mpr <| by
            rw [← pow_mul, Nat.div_mul_cancel hd, (mem_rootsOfUnity m' ζ.1).mp ζ.2]⟩
           map_one' := Subtype.ext (one_pow _), map_mul' _ _ := Subtype.ext (mul_pow _ _ _) } :
            rootsOfUnity m' Γ(U.unop.left, ⊤) →* rootsOfUnity m Γ(U.unop.left, ⊤)).toAdditive
      naturality {U _} φ := by
        ext ζ; let w : rootsOfUnity m' Γ(U.unop.left, ⊤) := Additive.toMul (ζ : Additive _)
        exact Additive.toMul.injective <| Subtype.ext <| Units.ext <|
          (map_pow φ.unop.left.appTop.hom w.1.val (m' / m)).symm }
/-- Canonical isomorphism identifying `ε_{X,*} 𝔾_m` with `X.additiveUnitSheaf`. -/
@[expose] def smallEtaleGmPushforwardIsoAdditiveUnitSheaf (X : Scheme.{u}) :
    (X.smallEtaleToOpensPushforward AddCommGrpCat.{u}).obj X.smallEtaleGm ≅
      X.additiveUnitSheaf where
  hom := ⟨{ app U := AddCommGrpCat.ofHom
              (Units.map (Scheme.Opens.topIso (U.unop : X.Opens)).hom.hom.toMonoidHom).toAdditive
            naturality {U V} φ := by
              ext a; exact Additive.toMul.injective <| Units.ext <| congrArg (fun k ↦ k a.toMul.val)
                (show (X.homOfLE φ.unop.le).appTop ≫ (Scheme.Opens.topIso (V.unop : X.Opens)).hom =
                    (Scheme.Opens.topIso (U.unop : X.Opens)).hom ≫ X.presheaf.map φ by
                  simp only [Scheme.Opens.topIso_hom, Scheme.Hom.appTop, Scheme.homOfLE_app]
                  erw [← X.presheaf.map_comp, ← X.presheaf.map_comp]; congr 1) }⟩
  inv := ⟨{ app U := AddCommGrpCat.ofHom
              (Units.map (Scheme.Opens.topIso (U.unop : X.Opens)).inv.hom.toMonoidHom).toAdditive
            naturality {U V} φ := by
              ext a; exact Additive.toMul.injective <| Units.ext <| congrArg (fun k ↦ k a.toMul.val)
                (show (Scheme.Opens.topIso (U.unop : X.Opens)).inv ≫ (X.homOfLE φ.unop.le).appTop =
                    X.presheaf.map φ ≫ (Scheme.Opens.topIso (V.unop : X.Opens)).inv by
                  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
                  simp only [Scheme.Opens.topIso_hom, Scheme.Hom.appTop, Scheme.homOfLE_app]
                  erw [← X.presheaf.map_comp, ← X.presheaf.map_comp]; congr 1).symm }⟩
  hom_inv_id := Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ by
    ext a; exact Additive.toMul.injective <| Units.ext
      congr($((Scheme.Opens.topIso (U.unop : X.Opens)).hom_inv_id) a.toMul.val)
  inv_hom_id := Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ by
    ext a; exact Additive.toMul.injective <| Units.ext
      congr($((Scheme.Opens.topIso (U.unop : X.Opens)).inv_hom_id) a.toMul.val)
private def opensToEtaleBaseChangeOverIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Opens.map f.base ⋙ X.opensToEtale) ⋙ Scheme.Etale.forget X ≅
      (Y.opensToEtale ⋙ f.smallEtaleBaseChange) ⋙ Scheme.Etale.forget X :=
  NatIso.ofComponents (fun U ↦
    Over.isoMk ((isPullback_morphismRestrict f U).isoPullback ≪≫
        (Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app (Y.opensToEtale.obj U))).symm)
      ((Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (CategoryTheory.Over.w
        (f.smallEtaleBaseChangeCompForgetIso.inv.app (Y.opensToEtale.obj U)))).trans
        (isPullback_morphismRestrict f U).isoPullback_hom_snd))
    fun {U V} i ↦ by
      ext1
      let eU : _ ≅ pullback (Scheme.Opens.ι U) f :=
        Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app (Y.opensToEtale.obj U))
      let eV : _ ≅ pullback (Scheme.Opens.ι V) f :=
        Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app (Y.opensToEtale.obj V))
      let pMap : pullback (Scheme.Opens.ι U) f ⟶ pullback (Scheme.Opens.ι V) f :=
        ((Over.pullback f).map ((Scheme.Etale.forget Y).map (Y.opensToEtale.map i))).left
      have hnat : (f.smallEtaleBaseChange.map (Y.opensToEtale.map i)).left ≫ eV.hom =
          eU.hom ≫ pMap := congrArg CommaMorphism.left
            (f.smallEtaleBaseChangeCompForgetIso.hom.naturality (Y.opensToEtale.map i))
      apply (cancel_mono eV.hom).mp
      change X.homOfLE ((Opens.map f.base).map i).le ≫
          ((isPullback_morphismRestrict f V).isoPullback.hom ≫ eV.inv) ≫ eV.hom =
        ((isPullback_morphismRestrict f U).isoPullback.hom ≫ eU.inv) ≫
          (f.smallEtaleBaseChange.map (Y.opensToEtale.map i)).left ≫ eV.hom
      rw [Category.assoc _ eV.inv eV.hom, eV.inv_hom_id, Category.comp_id]
      refine Eq.trans ?_ ((Eq.symm ((Category.assoc _ eU.inv _).trans
        (congrArg (_ ≫ ·) (eU.inv_hom_id_assoc _)))).trans (congrArg (_ ≫ ·) hnat.symm))
      have hpFst : pMap ≫ pullback.fst (Scheme.Opens.ι V) f =
          pullback.fst (Scheme.Opens.ι U) f ≫ Y.homOfLE i.le := pullback.lift_fst _ _ _
      have hpSnd : pMap ≫ pullback.snd (Scheme.Opens.ι V) f =
          pullback.snd (Scheme.Opens.ι U) f := pullback.lift_snd _ _ _
      apply pullback.hom_ext
      · rw [Category.assoc, IsPullback.isoPullback_hom_fst, Category.assoc, hpFst,
          IsPullback.isoPullback_hom_fst_assoc, ← cancel_mono (Scheme.Opens.ι V), Category.assoc,
          morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι, Category.assoc, Scheme.homOfLE_ι,
          morphismRestrict_ι]
      · rw [Category.assoc, IsPullback.isoPullback_hom_snd, Scheme.homOfLE_ι, Category.assoc,
          hpSnd, IsPullback.isoPullback_hom_snd]
private def opensToEtaleBaseChangeIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Opens.map f.base ⋙ X.opensToEtale ≅ Y.opensToEtale ⋙ f.smallEtaleBaseChange :=
  ((Scheme.Etale.forgetFullyFaithful X).whiskeringRight Y.Opens).preimageIso
    (opensToEtaleBaseChangeOverIso f)
private lemma opensToEtaleBaseChangeIso_hom_app_left_comp {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) :
    ((opensToEtaleBaseChangeIso f).hom.app U).left ≫
      ((Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app (Y.opensToEtale.obj U))).hom ≫
        pullback.fst U.ι f) = f ∣_ U := by
  have h2 : ((opensToEtaleBaseChangeIso f).hom.app U).left =
      (isPullback_morphismRestrict f U).isoPullback.hom ≫
        (Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app (Y.opensToEtale.obj U))).inv :=
    congrArg (fun α ↦ (α.app U).left) (((Scheme.Etale.forgetFullyFaithful X).whiskeringRight
      Y.Opens).map_preimage (opensToEtaleBaseChangeOverIso f).hom)
  refine (congrArg (· ≫ _) h2).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _)).trans ?_
  exact (isPullback_morphismRestrict f U).isoPullback_hom_fst
private lemma ext_nested_pullback_eq {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
    [Abelian C₁] [Abelian C₂] [Abelian C₃] [HasExt.{u} C₁] [HasExt.{u} C₂] [HasExt.{u} C₃]
    (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {A₁ B₁ : C₁} {A₂ B₂ : C₂} {A₃ B₃ : C₃} (c₁ : A₂ ⟶ F.obj A₁) (c₂ : A₃ ⟶ G.obj A₂)
    (d₁ : F.obj B₁ ⟶ B₂) (d₂ : G.obj B₂ ⟶ B₃) {q : ℕ} (x : Ext A₁ B₁ q) :
    ((Ext.mk₀ c₂).comp ((((Ext.mk₀ c₁).comp (x.mapExactFunctor F) (zero_add q)).comp
      (Ext.mk₀ d₁) (add_zero q)).mapExactFunctor G) (zero_add q)).comp (Ext.mk₀ d₂) (add_zero q) =
      ((Ext.mk₀ (c₂ ≫ G.map c₁)).comp ((x.mapExactFunctor F).mapExactFunctor G) (zero_add q)).comp
        (Ext.mk₀ (G.map d₁ ≫ d₂)) (add_zero q) := by
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc_of_third_deg_zero _ _ _ (zero_add q),
    Ext.mk₀_comp_mk₀_assoc, Ext.comp_assoc_of_third_deg_zero _ _ _ (add_zero q), Ext.mk₀_comp_mk₀]
private def opensToEtalePushIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    have := Functor.isContinuous_comp (Opens.map f.base) X.opensToEtale
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) X.smallEtaleTopology
    have := Functor.isContinuous_comp Y.opensToEtale f.smallEtaleBaseChange
      (Opens.grothendieckTopology Y) Y.smallEtaleTopology X.smallEtaleTopology
    (Y.opensToEtale ⋙ f.smallEtaleBaseChange).sheafPushforwardContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology Y) X.smallEtaleTopology ≅
      (Opens.map f.base ⋙ X.opensToEtale).sheafPushforwardContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology Y) X.smallEtaleTopology :=
  have := Functor.isContinuous_comp (Opens.map f.base) X.opensToEtale
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) X.smallEtaleTopology
  have := Functor.isContinuous_comp Y.opensToEtale f.smallEtaleBaseChange
    (Opens.grothendieckTopology Y) Y.smallEtaleTopology X.smallEtaleTopology
  sheafPushforwardNatIso (opensToEtaleBaseChangeIso f)
private def opensToEtalePullbackIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Opens.map f.base).sheafPullback AddCommGrpCat.{u} (Opens.grothendieckTopology Y)
        (Opens.grothendieckTopology X) ⋙ X.opensToSmallEtalePullback AddCommGrpCat.{u} ≅
      Y.opensToSmallEtalePullback AddCommGrpCat.{u} ⋙ f.smallEtalePullback AddCommGrpCat.{u} :=
  (conjugateIsoEquiv
    ((Y.opensToSmallEtaleAdjunction AddCommGrpCat.{u}).comp
      (f.smallEtaleAdjunction AddCommGrpCat.{u}))
    (((Opens.map f.base).sheafAdjunctionContinuous AddCommGrpCat.{u}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).comp
      (X.opensToSmallEtaleAdjunction AddCommGrpCat.{u}))).symm (opensToEtalePushIso f)
private lemma zariskiToEtale_const_comm {X Y : Scheme.{u}} (f : X ⟶ Y) :
    ((X.opensToEtale.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
        (Opens.grothendieckTopology X) X.smallEtaleTopology (.of (ULift.{u} ℤ))).inv ≫
      (X.opensToSmallEtalePullback AddCommGrpCat.{u}).map
        (f.base.pullbackConstantSheafIso (.of (ULift.{u} ℤ))).inv) ≫
      (opensToEtalePullbackIso f).hom.app
        ((constantSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}).obj (.of (ULift ℤ))) =
      smallEtaleConstComp f ≫ (f.smallEtalePullback AddCommGrpCat.{u}).map
        (Y.opensToEtale.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
          (Opens.grothendieckTopology Y) Y.smallEtaleTopology (.of (ULift.{u} ℤ))).inv := by
  let A := AddCommGrpCat.{u}; let Z0 : A := .of (ULift.{u} ℤ)
  let pullY := Y.opensToSmallEtalePullback A; let adjY := Y.opensToSmallEtaleAdjunction A
  let pullX := X.opensToSmallEtalePullback A; let adjX := X.opensToSmallEtaleAdjunction A
  let pullF := f.smallEtalePullback A; let adjF := f.smallEtaleAdjunction A
  let JY := Opens.grothendieckTopology Y; let JX := Opens.grothendieckTopology X
  let JX' := X.smallEtaleTopology; let JY' := Y.smallEtaleTopology
  let adjZ := (Opens.map f.base).sheafAdjunctionContinuous A JY JX
  let ePull := opensToEtalePullbackIso f; let eZ := f.base.pullbackConstantSheafIso Z0
  let CX := (constantSheaf JX' A).obj Z0; let CY := (constantSheaf JY' A).obj Z0
  let eX : pullX.obj ((constantSheaf JX A).obj Z0) ≅ CX :=
    X.opensToEtale.sheafPullbackConstantSheafIso A JX JX' Z0
  let eY : pullY.obj ((constantSheaf JY A).obj Z0) ≅ CY :=
    Y.opensToEtale.sheafPullbackConstantSheafIso A JY JY' Z0
  have : (f.smallEtaleBaseChange.sheafPushforwardContinuous A JY' JX').IsRightAdjoint :=
    f.instIsRightAdjointSmallEtalePushforward A
  let eF : pullF.obj CY ≅ CX := f.smallEtaleBaseChange.sheafPullbackConstantSheafIso A JY' JX' Z0
  let cOY := (Functor.const Y.Opensᵒᵖ).obj Z0; let cEX := (Functor.const X.Etaleᵒᵖ).obj Z0
  let ZY := (presheafToSheaf JY A).obj cOY; let ZX := (presheafToSheaf JX' A).obj cEX
  let eZ' := (Opens.map f.base).sheafPullbackConstantSheafIso A JY JX Z0
  have heZ : eZ.inv = eZ'.inv := by
    apply ((constantSheafAdj JX A isTerminalTop).homEquiv _ _).injective
    have hL := f.base.constantSheafAdj_homEquiv_pullbackConstantSheafIso_inv (𝟙 ZY)
    erw [CategoryTheory.Functor.map_id, Category.comp_id] at hL
    have key := congrArg (fun α ↦ α.app (op (⊤ : Y.Opens)))
      ((Opens.map f.base).whiskerLeft_toSheafify_comp_sheafPullbackConstantSheafIso_inv A JY JX Z0)
    refine hL.trans (Eq.symm <| by
      simp only [ZY, cOY, eZ', constantSheafAdj, Adjunction.comp_homEquiv, Equiv.trans_apply,
        Adjunction.homEquiv_unit, Functor.comp_obj, Functor.op_obj, Functor.const_obj_obj,
        Functor.whiskerLeft_comp, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.id_obj,
        Functor.flip_obj_obj, ObjectProperty.ι_obj, evaluation_obj_obj,
        constantPresheafAdj_unit_app, evaluation_obj_map, Category.id_comp] at key ⊢; exact key)
  change (eX.inv ≫ pullX.map eZ.inv) ≫ ePull.hom.app ZY = eF.inv ≫ pullF.map eY.inv; rw [heZ]
  have hhom : pullX.map eZ'.hom ≫ eX.hom = ePull.hom.app ZY ≫ pullF.map eY.hom ≫ eF.hom := by
    apply (((sheafificationAdjunction JY A).comp (adjZ.comp adjX)).homEquiv cOY ZX).injective
    have hadjF : adjF = f.smallEtaleBaseChange.sheafAdjunctionContinuous A JY' JX' :=
      f.smallEtaleAdjunction_def A
    have h1 := (Opens.map f.base).homEquiv_sheafPullbackConstantSheafHom_comp A JY JX Z0
      (adjX.homEquiv _ ZX eX.hom)
    have h2 := X.opensToEtale.homEquiv_sheafPullbackConstantSheafHom_comp A JX JX' Z0 (𝟙 ZX)
    have h3 := Y.opensToEtale.homEquiv_sheafPullbackConstantSheafHom_comp A JY JY' Z0
      (adjF.homEquiv _ ZX eF.hom)
    have h4 :=
      f.smallEtaleBaseChange.homEquiv_sheafPullbackConstantSheafHom_comp A JY' JX' Z0 (𝟙 ZX)
    rw [Category.comp_id, Adjunction.comp_homEquiv] at h2 h4
    dsimp only [Equiv.trans_apply] at h2 h4; rw [Adjunction.homEquiv_id] at h2 h4
    rw [Adjunction.comp_homEquiv] at h1 h3; dsimp only [Equiv.trans_apply] at h1 h3
    rw [Adjunction.comp_homEquiv]; dsimp only [Equiv.trans_apply, ePull, opensToEtalePullbackIso]
    rw [conjugateIsoEquiv_symm_hom_comp (adjZ.comp adjX) (adjY.comp adjF) (opensToEtalePushIso f),
      Adjunction.comp_homEquiv, Adjunction.comp_homEquiv]
    dsimp only [Equiv.trans_apply, pullX, pullF, JX, JY]
    erw [adjX.homEquiv_naturality_left, adjF.homEquiv_naturality_left]
    rw [(sheafificationAdjunction JY A).homEquiv_naturality_right]
    dsimp only [eZ', eX, eY, eF] at h1 h2 h3 h4 ⊢
    erw [Functor.sheafPullbackConstantSheafIso_hom] at h1
    erw [Functor.sheafPullbackConstantSheafIso_hom] at h3
    erw [Functor.sheafPullbackConstantSheafIso_hom, Functor.sheafPullbackConstantSheafIso_hom,
      Functor.sheafPullbackConstantSheafIso_hom, Functor.sheafPullbackConstantSheafIso_hom]
    erw [h1, h2, h3]; rw [hadjF]; erw [h4]; apply NatTrans.ext; funext U
    exact (Category.id_comp _).symm.trans ((toSheafify X.smallEtaleTopology cEX).naturality
      ((opensToEtaleBaseChangeIso f).hom.app U.unop).op)
  have hstep := congrArg (fun k ↦ (eX.inv ≫ pullX.map eZ'.inv) ≫ k ≫ (eF.inv ≫ pullF.map eY.inv))
    hhom
  have hL' : (eX.inv ≫ pullX.map eZ'.inv) ≫ (pullX.map eZ'.hom ≫ eX.hom) = 𝟙 _ := by
    rw [Category.assoc, ← Category.assoc (pullX.map eZ'.inv), ← pullX.map_comp, eZ'.inv_hom_id,
      pullX.map_id, Category.id_comp]; exact eX.inv_hom_id
  have hR' : (pullF.map eY.hom ≫ eF.hom) ≫ (eF.inv ≫ pullF.map eY.inv) = 𝟙 _ := by
    rw [Category.assoc, ← Category.assoc eF.hom, eF.hom_inv_id, Category.id_comp,
      ← pullF.map_comp, eY.hom_inv_id]; exact pullF.map_id _
  rw [← Category.assoc _ (pullX.map eZ'.hom ≫ eX.hom), hL', Category.id_comp,
    Category.assoc (ePull.hom.app ZY), hR'] at hstep
  erw [Category.comp_id] at hstep; exact hstep.symm
/-- Naturality of the Zariski-to-étale Leray edge map for `𝔾_m` under any `f : X ⟶ Y`. -/
theorem zariskiToEtaleLerayEdge_gm_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) (q : ℕ)
    (x : Y.additiveUnitSheaf.H q) :
    smallEtaleGmCohomologyPullback f q
        (zariskiToEtaleLerayEdge Y Y.smallEtaleGm q
          (Sheaf.H.map (smallEtaleGmPushforwardIsoAdditiveUnitSheaf Y).inv q x)) =
      zariskiToEtaleLerayEdge X X.smallEtaleGm q
        (Sheaf.H.map (smallEtaleGmPushforwardIsoAdditiveUnitSheaf X).inv q
          (zariskiUnitCohomologyPullback f q x)) := by
  let A := AddCommGrpCat.{u}; let Z0 : A := .of (ULift.{u} ℤ)
  let pullY := Y.opensToSmallEtalePullback A; let adjY := Y.opensToSmallEtaleAdjunction A
  let pullX := X.opensToSmallEtalePullback A; let adjX := X.opensToSmallEtaleAdjunction A
  let pullF := f.smallEtalePullback A; let adjF := f.smallEtaleAdjunction A
  let JY := Opens.grothendieckTopology Y; let JX := Opens.grothendieckTopology X
  let pullZ := (Opens.map f.base).sheafPullback A JY JX
  let adjZ := (Opens.map f.base).sheafAdjunctionContinuous A JY JX
  let ePull := opensToEtalePullbackIso f; let eZ := f.base.pullbackConstantSheafIso Z0
  let αZs : pullZ.obj Y.additiveUnitSheaf ⟶ X.additiveUnitSheaf :=
    (adjZ.homEquiv _ _).symm (additiveUnitPushHom f)
  let eX : pullX.obj ((constantSheaf JX A).obj Z0) ≅ (constantSheaf X.smallEtaleTopology A).obj Z0
    := X.opensToEtale.sheafPullbackConstantSheafIso A JX X.smallEtaleTopology Z0
  let eY : pullY.obj ((constantSheaf JY A).obj Z0) ≅ (constantSheaf Y.smallEtaleTopology A).obj Z0
    := Y.opensToEtale.sheafPullbackConstantSheafIso A JY Y.smallEtaleTopology Z0
  have hgm : ePull.hom.app Y.additiveUnitSheaf ≫
      (pullF.map (pullY.map (smallEtaleGmPushforwardIsoAdditiveUnitSheaf Y).inv ≫
        adjY.counit.app Y.smallEtaleGm) ≫ smallEtalePullHom f (smallEtaleGmPushHom f)) =
      pullX.map (αZs ≫ (smallEtaleGmPushforwardIsoAdditiveUnitSheaf X).inv) ≫
        adjX.counit.app X.smallEtaleGm := by
    apply ((adjZ.comp adjX).homEquiv _ _).injective; dsimp only [ePull, opensToEtalePullbackIso]
    rw [conjugateIsoEquiv_symm_hom_comp (adjZ.comp adjX) (adjY.comp adjF) (opensToEtalePushIso f),
      Adjunction.comp_homEquiv, Adjunction.comp_homEquiv]
    dsimp only [Equiv.trans_apply, pullX, pullY, pullF]
    have hcY : adjY.homEquiv _ _ (adjY.counit.app Y.smallEtaleGm) = 𝟙 _ := by
      rw [Adjunction.homEquiv_unit]; exact adjY.right_triangle_components Y.smallEtaleGm
    have hcX : adjX.homEquiv _ X.smallEtaleGm (adjX.counit.app X.smallEtaleGm) = 𝟙 _ := by
      rw [Adjunction.homEquiv_unit]; exact adjX.right_triangle_components X.smallEtaleGm
    rw [adjF.homEquiv_naturality_left, Category.assoc, adjY.homEquiv_naturality_left,
      adjY.homEquiv_naturality_right, hcY, Category.id_comp, adjX.homEquiv_naturality_left,
      hcX, Category.comp_id, adjZ.homEquiv_naturality_right]
    dsimp only [smallEtalePullHom, αZs]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    apply Sheaf.hom_ext; apply NatTrans.ext; funext U
    refine AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun a ↦ Additive.toMul.injective <| Units.ext
      <| ?_
    have hmr' : (Scheme.Opens.topIso (U.unop : Y.Opens)).inv ≫ (f ∣_ U.unop).appTop =
        f.app U.unop ≫ (Scheme.Opens.topIso (f ⁻¹ᵁ U.unop)).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      simp only [Scheme.Opens.topIso_hom, Scheme.Hom.appTop, morphismRestrict_app',
        Scheme.Hom.appLE]
      erw [Category.assoc, ← X.presheaf.map_comp]
      exact (congrArg (f.app _ ≫ X.presheaf.map ·) (Subsingleton.elim _ _)).trans
        (f.naturality (eqToHom (Scheme.Opens.ι_image_top (U.unop : Y.Opens)).symm).op).symm
    have hfull : (Scheme.Opens.topIso (U.unop : Y.Opens)).inv ≫
        (((opensToEtaleBaseChangeIso f).hom.app U.unop).left ≫
          ((Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app
            (Y.opensToEtale.obj U.unop))).hom ≫
            pullback.fst (Scheme.Opens.ι (U.unop : Y.Opens)) f)).appTop =
        f.app U.unop ≫ (Scheme.Opens.topIso (f ⁻¹ᵁ U.unop)).inv :=
      (congrArg (_ ≫ ·) (congrArg Scheme.Hom.appTop
        (opensToEtaleBaseChangeIso_hom_app_left_comp f U.unop))).trans hmr'
    rw [Scheme.Hom.comp_appTop] at hfull; exact congrArg (fun k ↦ k a.toMul.val) hfull
  have heq := ext_map_pullback_eq_of_natTrans (pb₁ := pullZ ⋙ pullX) (pb₂ := pullY ⋙ pullF)
    ePull.hom (zariskiToEtale_const_comm f) hgm q x
  rw [Ext.comp_mapExactFunctor, Ext.comp_mapExactFunctor] at heq
  refine Eq.trans ?_ (heq.symm.trans (Eq.symm ?_))
  · have hY : zariskiToEtaleLerayEdge Y Y.smallEtaleGm q
        (Sheaf.H.map (smallEtaleGmPushforwardIsoAdditiveUnitSheaf Y).inv q x) =
        Sheaf.H.map (pullY.map (smallEtaleGmPushforwardIsoAdditiveUnitSheaf Y).inv ≫
          adjY.counit.app Y.smallEtaleGm) q (Sheaf.H.pullback pullY eY.inv Y.additiveUnitSheaf q x)
        := by rw [zariskiToEtaleLerayEdge_apply]; erw [Sheaf.H.pullback_naturality,
          ← Sheaf.H.map_comp_apply]
    dsimp only [smallEtaleGmCohomologyPullback, smallEtaleSheafCohomologyPullback,
      AddMonoidHom.comp_apply]
    rw [hY, Sheaf.H.map_apply]; erw [Sheaf.H.pullback_apply]; rw [Sheaf.H.map_apply]
    erw [Sheaf.H.pullback_apply]
    exact ext_nested_pullback_eq pullY pullF eY.inv (smallEtaleConstComp f) _ _ x
  · change zariskiToEtaleLerayEdge X X.smallEtaleGm q (Sheaf.H.map _ q
      (Sheaf.H.map αZs q (f.base.cohomologyPullback Y.additiveUnitSheaf q x))) = _
    rw [← Sheaf.H.map_comp_apply, zariskiToEtaleLerayEdge_apply, Sheaf.H.map_apply]
    erw [Sheaf.H.pullback_apply]; rw [Sheaf.H.map_apply, TopCat.Hom.cohomologyPullback_apply]
    exact ext_nested_pullback_eq pullZ pullX eZ.inv eX.inv _ _ x
/-- Canonical injective homomorphism `Pic(X) →+ H¹_ét(X, 𝔾_m)`. -/
@[expose] def picToEtaleH1Gm (X : Scheme.{u}) :
    Additive (LineBundleClass X) →+ X.smallEtaleGm.H 1 :=
  (zariskiToEtaleLerayEdge X X.smallEtaleGm 1).comp
    ((Sheaf.H.map (smallEtaleGmPushforwardIsoAdditiveUnitSheaf X).inv 1).comp
      (picAddEquivZariskiH1 X).toAddMonoidHom)
/-- For every scheme `X`, `picToEtaleH1Gm X : Pic(X) →+ H¹_ét(X, 𝔾_m)` is injective. -/
theorem picToEtaleH1Gm_injective (X : Scheme.{u}) : Function.Injective (picToEtaleH1Gm X) :=
  (zariskiToEtaleLerayEdge_one_injective X X.smallEtaleGm).comp <|
    (AddEquiv.injective ((Sheaf.functorH (Opens.grothendieckTopology X) 1).mapIso
      (smallEtaleGmPushforwardIsoAdditiveUnitSheaf X).symm).addCommGroupIsoToAddEquiv).comp
      (picAddEquivZariskiH1 X).injective
/-- Under Hilbert 90, `picToEtaleH1Gm X` is bijective. -/
theorem picToEtaleH1Gm_bijective_of_lerayEdge (X : Scheme.{u})
    (h90 : Function.Surjective (zariskiToEtaleLerayEdge X X.smallEtaleGm 1)) :
    Function.Bijective (picToEtaleH1Gm X) :=
  ⟨picToEtaleH1Gm_injective X, h90.comp <|
    (AddEquiv.surjective ((Sheaf.functorH (Opens.grothendieckTopology X) 1).mapIso
      (smallEtaleGmPushforwardIsoAdditiveUnitSheaf X).symm).addCommGroupIsoToAddEquiv).comp
      (picAddEquivZariskiH1 X).surjective⟩
/-- The canonical Kummer étale twisting class `c_ét(𝒪(1)) ∈ H¹_ét(ℙ¹_R, 𝔾_m)`. -/
@[expose] def twistingEtaleClass (R : Type u) [CommRing R] : (projectiveLine R).smallEtaleGm.H 1 :=
  zariskiToEtaleLerayEdge (projectiveLine R) (projectiveLine R).smallEtaleGm 1
    (Sheaf.H.map (smallEtaleGmPushforwardIsoAdditiveUnitSheaf (projectiveLine R)).inv 1
      (twistingZariskiClass R))
/-- The canonical Kummer first Chern class `c₁(𝒪(1)) ∈ H²_ét(ℙ¹_R, μ_n)` on `ℙ¹_R`. -/
@[expose] def twistingFirstChernClass (R : Type u) [CommRing R] (n : ℕ)
    (hn : IsUnit (n : Γ(projectiveLine R, ⊤))) : ((projectiveLine R).smallEtaleMu n).H 2 :=
  Sheaf.H.δ (Scheme.shortExact_smallEtaleKummerShortComplex (projectiveLine R) n hn) 1 2 rfl
    (twistingEtaleClass R)
/-- Base-change functoriality of `twistingFirstChernClass` along any `φ : R →+* S`. -/
theorem twistingFirstChernClass_pullback {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (n : ℕ) (hnR : IsUnit (n : Γ(projectiveLine R, ⊤)))
    (hnS : IsUnit (n : Γ(projectiveLine S, ⊤))) :
    smallEtaleMuCohomologyPullback (projectiveLineMap φ) n 2 (twistingFirstChernClass R n hnR) =
      twistingFirstChernClass S n hnS := by
  dsimp only [twistingFirstChernClass, twistingEtaleClass]
  rw [kummerBrauerDelta_pullback _ n hnR hnS, zariskiToEtaleLerayEdge_gm_pullback,
    twistingZariskiClass_pullback]
/-- Modulus reduction `μ_{m'} ⟶ μ_m` sends `twistingFirstChernClass R m'` to `m`. -/
theorem twistingFirstChernClass_modulus (R : Type u) [CommRing R] {m m' : ℕ} (hd : m ∣ m')
    (hm : IsUnit (m : Γ(projectiveLine R, ⊤))) (hm' : IsUnit (m' : Γ(projectiveLine R, ⊤))) :
    Sheaf.H.map (smallEtaleMuModulusHom (projectiveLine R) hd) 2
        (twistingFirstChernClass R m' hm') = twistingFirstChernClass R m hm := by
  let X := projectiveLine R
  let φ_sc : X.smallEtaleKummerShortComplex m' ⟶ X.smallEtaleKummerShortComplex m :=
    { τ₁ := smallEtaleMuModulusHom X hd, τ₂ := X.smallEtalePowHom (m' / m), τ₃ := 𝟙 X.smallEtaleGm
      comm₁₂ := Sheaf.hom_ext <| NatTrans.ext <| funext fun ⟨U⟩ ↦ AddCommGrpCat.hom_ext <|
        AddMonoidHom.ext fun ζ ↦ by
          change (X.smallEtaleMuToGm m).hom.app _ ((smallEtaleMuModulusHom X hd).hom.app _ ζ) =
            (X.smallEtalePowHom (m' / m)).hom.app _ ((X.smallEtaleMuToGm m').hom.app _ ζ)
          erw [Scheme.smallEtaleMuToGm_app_apply, Scheme.smallEtalePowHom_app_apply,
            Scheme.smallEtaleMuToGm_app_apply]; rfl
      comm₂₃ := Sheaf.hom_ext <| NatTrans.ext <| funext fun ⟨U⟩ ↦ AddCommGrpCat.hom_ext <|
        AddMonoidHom.ext fun u ↦ by
          change (X.smallEtalePowHom m).hom.app _ ((X.smallEtalePowHom (m' / m)).hom.app _ u) =
            (X.smallEtalePowHom m').hom.app _ u
          erw [Scheme.smallEtalePowHom_app_apply, Scheme.smallEtalePowHom_app_apply,
            Scheme.smallEtalePowHom_app_apply]
          let w : Γ(U.left, ⊤)ˣ := Additive.toMul (u : Additive Γ(U.left, ⊤)ˣ)
          exact Additive.toMul.injective <| Units.ext <| by
            change (w.val ^ (m' / m)) ^ m = w.val ^ m'; rw [← pow_mul, Nat.div_mul_cancel hd] }
  exact (Sheaf.H.δ_naturality 1 2 rfl (Scheme.shortExact_smallEtaleKummerShortComplex X m' hm')
    (Scheme.shortExact_smallEtaleKummerShortComplex X m hm) φ_sc (twistingEtaleClass R)).symm.trans
    (congrArg _ (Sheaf.H.map_id_apply (F := X.smallEtaleGm) (twistingEtaleClass R)))
/-- `GL₂(A)` fixes `twistingFirstChernClass A n hn` whenever `|ResidueField A| ≥ 3`. -/
theorem projectiveLineGL2Aut_fixes_twistingFirstChernClass (A : Type u) [CommRing A]
    [IsLocalRing A] (hcard : ∃ c : (IsLocalRing.ResidueField A)ˣ, c ≠ 1) (n : ℕ)
    (hn : IsUnit (n : Γ(projectiveLine A, ⊤))) (g : Matrix.GeneralLinearGroup (Fin 2) A) :
    smallEtaleMuCohomologyPullback (projectiveLineGL2Aut A g).asIso.hom n 2
        (twistingFirstChernClass A n hn) = twistingFirstChernClass A n hn := by
  dsimp only [twistingFirstChernClass, twistingEtaleClass]
  rw [kummerBrauerDelta_pullback _ n hn hn, zariskiToEtaleLerayEdge_gm_pullback,
    projectiveLineGL2Aut_fixes_twistingZariskiClass A hcard g]
end EtalePicardAndChern
/-! ### Part 3: Twisted roots-of-unity sheaves `μ_n^{⊗ r}`, constant comparison, and Chern twist -/
section TwistedRootsOfUnity
/-- The `r`-th Tate-twisted abelian group `μ_n(R)^{⊗ r}` as an object of `AddCommGrpCat`. -/
abbrev muTensorGroupCat (R : Type u) [CommRing R] (n : ℕ) : ℕ → AddCommGrpCat.{u}
  | 0 => AddCommGrpCat.of (ULift.{u} (ZMod n))
  | 1 => AddCommGrpCat.of (Additive (rootsOfUnity n R))
  | r + 2 => AddCommGrpCat.of (TensorProduct ℤ (muTensorGroupCat R n (r + 1))
      (Additive (rootsOfUnity n R)))
/-- The `r`-th Tate-twisted abelian group `μ_n(R)^{⊗ r}` (`ℤ/nℤ`, `μ_n(R)`, and tensor powers). -/
abbrev muTensorGroup (R : Type u) [CommRing R] (n r : ℕ) : Type u :=
  (muTensorGroupCat R n r : Type u)
/-- Functoriality `μ_n(R)^{⊗ r} →+ μ_n(S)^{⊗ r}` along a ring homomorphism `φ : R →+* S`. -/
@[expose] def muTensorGroupMap {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    ∀ r : ℕ, muTensorGroup R n r →+ muTensorGroup S n r
  | 0 => AddMonoidHom.id _
  | 1 => (restrictRootsOfUnity φ n).toAdditive
  | r + 2 => (TensorProduct.map (muTensorGroupMap φ n (r + 1)).toIntLinearMap
      (restrictRootsOfUnity φ n).toAdditive.toIntLinearMap).toAddMonoidHom
/-- Identity functoriality of `muTensorGroupMap`. -/
@[simp] theorem muTensorGroupMap_id (R : Type u) [CommRing R] (n : ℕ) :
    ∀ r : ℕ, muTensorGroupMap (RingHom.id R) n r = AddMonoidHom.id _
  | 0 => rfl | 1 => AddMonoidHom.ext fun _ ↦ rfl
  | r + 2 => AddMonoidHom.toIntLinearMap_injective <| TensorProduct.ext' fun a b ↦
      congrArg (· ⊗ₜ[ℤ] b) (DFunLike.congr_fun (muTensorGroupMap_id R n (r + 1)) a)
/-- Composition functoriality of `muTensorGroupMap`. -/
@[simp] theorem muTensorGroupMap_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (φ : R →+* S) (ψ : S →+* T) (n : ℕ) :
    ∀ r : ℕ, muTensorGroupMap (ψ.comp φ) n r =
      (muTensorGroupMap ψ n r).comp (muTensorGroupMap φ n r)
  | 0 => rfl | 1 => AddMonoidHom.ext fun _ ↦ rfl
  | r + 2 => AddMonoidHom.toIntLinearMap_injective <| TensorProduct.ext' fun a _ ↦
      congrArg (· ⊗ₜ[ℤ] _) (DFunLike.congr_fun (muTensorGroupMap_comp φ ψ n (r + 1)) a)
/-- Modulus reduction `μ_{m'}(R) →+ μ_m(R)` (`ζ ↦ ζ ^ (m' / m)`) for `m ∣ m'`. -/
@[expose] def rootsOfUnityModulusHom (R : Type u) [CommRing R] {m m' : ℕ} (hd : m ∣ m') :
    Additive (rootsOfUnity m' R) →+ Additive (rootsOfUnity m R) :=
  ({ toFun ζ := ⟨ζ.1 ^ (m' / m), (mem_rootsOfUnity m _).mpr <| by
      rw [← pow_mul, Nat.div_mul_cancel hd, (mem_rootsOfUnity m' ζ.1).mp ζ.2]⟩
     map_one' := Subtype.ext (one_pow _), map_mul' _ _ := Subtype.ext (mul_pow _ _ _) } :
      rootsOfUnity m' R →* rootsOfUnity m R).toAdditive
/-- Modulus reduction `μ_{m'}(R)^{⊗ r} →+ μ_m(R)^{⊗ r}` for `m ∣ m'`. -/
@[expose] def muTensorGroupModulusMap (R : Type u) [CommRing R] {m m' : ℕ} (hd : m ∣ m') :
    ∀ r : ℕ, muTensorGroup R m' r →+ muTensorGroup R m r
  | 0 => { toFun x := ULift.up (ZMod.castHom hd (ZMod m) x.down), map_zero' := congrArg ULift.up
             (map_zero _), map_add' a b := congrArg ULift.up (map_add _ a.down b.down) }
  | 1 => rootsOfUnityModulusHom R hd
  | r + 2 => (TensorProduct.map (muTensorGroupModulusMap R hd (r + 1)).toIntLinearMap
      (rootsOfUnityModulusHom R hd).toIntLinearMap).toAddMonoidHom
/-- Naturality of modulus reduction `muTensorGroupModulusMap` along any ring homomorphism `φ`. -/
theorem muTensorGroupModulusMap_naturality {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) {m m' : ℕ} (hd : m ∣ m') :
    ∀ r : ℕ, (muTensorGroupModulusMap S hd r).comp (muTensorGroupMap φ m' r) =
      (muTensorGroupMap φ m r).comp (muTensorGroupModulusMap R hd r)
  | 0 => AddMonoidHom.ext fun _ ↦ rfl
  | 1 => AddMonoidHom.ext fun ζ ↦ by
      apply Additive.toMul.injective; apply Subtype.ext; apply Units.ext
      let w : rootsOfUnity m' R := Additive.toMul (ζ : Additive (rootsOfUnity m' R))
      change φ w.1.val ^ (m' / m) = φ (w.1.val ^ (m' / m)); rw [map_pow]
  | r + 2 => AddMonoidHom.toIntLinearMap_injective <| TensorProduct.ext' fun a b ↦
      congrArg₂ (· ⊗ₜ[ℤ] ·)
        (DFunLike.congr_fun (muTensorGroupModulusMap_naturality φ hd (r + 1)) a)
        (DFunLike.congr_fun (muTensorGroupModulusMap_naturality φ hd 1) b)
private lemma muTensorGroupMap_bijective {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (n : ℕ) (hbij : Function.Bijective (restrictRootsOfUnity φ n)) :
    ∀ r : ℕ, Function.Bijective (muTensorGroupMap φ n r)
  | 0 => Function.bijective_id
  | 1 => Additive.ofMul.bijective.comp (hbij.comp Additive.toMul.bijective)
  | r + 2 => by
      let e := TensorProduct.congr
        (AddEquiv.ofBijective _ (muTensorGroupMap_bijective φ n hbij (r + 1))).toIntLinearEquiv
        (AddEquiv.ofBijective _ (muTensorGroupMap_bijective φ n hbij 1)).toIntLinearEquiv
      have heq : (muTensorGroupMap φ n (r + 2)).toIntLinearMap = e.toLinearMap :=
        TensorProduct.ext' fun _ _ ↦ rfl
      rw [show (muTensorGroupMap φ n (r + 2) : _ → _) = e from
        funext fun x ↦ LinearMap.congr_fun heq x]; exact e.bijective
/-- Residue reduction isomorphism `μ_n(A)^{⊗ r} ≃+ μ_n(k)^{⊗ r}` for Henselian local `A`. -/
@[expose] def muTensorGroupResidueEquiv (A : Type u) [CommRing A] [HenselianLocalRing A] {n : ℕ}
    (hn : IsUnit (n : A)) (r : ℕ) :
    muTensorGroup A n r ≃+ muTensorGroup (IsLocalRing.ResidueField A) n r :=
  AddEquiv.ofBijective (muTensorGroupMap (IsLocalRing.residue A) n r) (by
    refine muTensorGroupMap_bijective (IsLocalRing.residue A) n (by
      rw [show restrictRootsOfUnity (IsLocalRing.residue A) n = TauCeti.rootsOfUnityResidue n from
        MonoidHom.ext fun ζ ↦ Subtype.ext (Units.ext (TauCeti.coe_rootsOfUnityResidue n ζ).symm)]
      exact TauCeti.rootsOfUnityResidue_bijective hn) r)
/-- Choice-free bilinear pairing `μ_n(R)^{⊗ s} →+ μ_n(R) →+ μ_n(R)^{⊗ (s + 1)}`. -/
@[expose] def muTensorPair (R : Type u) [CommRing R] (n : ℕ) :
    ∀ s : ℕ, muTensorGroup R n s →+ Additive (rootsOfUnity n R) →+ muTensorGroup R n (s + 1)
  | 0 =>
    { toFun c := { toFun u := c.down • u, map_zero' := smul_zero _, map_add' _ _ := smul_add _ _ _ }
      map_zero' := AddMonoidHom.ext fun u ↦ zero_smul (ZMod n) u
      map_add' a b := AddMonoidHom.ext fun u ↦ add_smul a.down b.down u }
  | s + 1 =>
    { toFun a := (TensorProduct.mk ℤ (muTensorGroup R n (s + 1)) _ a).toAddMonoidHom
      map_zero' := AddMonoidHom.ext fun u ↦ TensorProduct.zero_tmul _ u
      map_add' a b := AddMonoidHom.ext fun u ↦ TensorProduct.add_tmul a b u }
/-- Functoriality of `muTensorPair` along any ring homomorphism `φ : R →+* S`. -/
theorem muTensorPair_map {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    ∀ (s : ℕ) (a : muTensorGroup R n s) (u : Additive (rootsOfUnity n R)),
      muTensorGroupMap φ n (s + 1) (muTensorPair R n s a u) =
        muTensorPair S n s (muTensorGroupMap φ n s a) ((restrictRootsOfUnity φ n).toAdditive u)
  | 0, a, u => ZMod.map_smul (restrictRootsOfUnity φ n).toAdditive a.down u
  | _ + 1, _, _ => rfl
/-- Modulus reduction compatibility of `muTensorPair` for `m ∣ m'`. -/
theorem muTensorPair_modulus (R : Type u) [CommRing R] {m m' : ℕ} (hd : m ∣ m') :
    ∀ (s : ℕ) (a : muTensorGroup R m' s) (u : Additive (rootsOfUnity m' R)),
      muTensorGroupModulusMap R hd (s + 1) (muTensorPair R m' s a u) =
        muTensorPair R m s (muTensorGroupModulusMap R hd s a) (rootsOfUnityModulusHom R hd u)
  | 0, a, u => by
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective a.down
    change rootsOfUnityModulusHom R hd (a.down • u) =
      (ZMod.castHom hd (ZMod m) a.down) • rootsOfUnityModulusHom R hd u
    rw [← hk, Int.cast_smul_eq_zsmul, map_zsmul, map_intCast, Int.cast_smul_eq_zsmul]
  | _ + 1, _, _ => rfl
/-- Presheaf `U ↦ μ_n(Γ(U, 𝒪_U))^{⊗ r}` on the small étale site `X.Etale`. -/
@[expose] def muTensorPresheaf (X : Scheme.{u}) (n r : ℕ) : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (muTensorGroup Γ(U.unop.left, ⊤) n r)
  map φ := AddCommGrpCat.ofHom (muTensorGroupMap φ.unop.left.appTop.hom n r)
  map_id U := AddCommGrpCat.hom_ext <| by
    change muTensorGroupMap (Scheme.Hom.appTop (𝟙 U.unop.left)).hom n r = AddMonoidHom.id _
    simpa only [Scheme.Hom.id_appTop, CommRingCat.hom_id] using muTensorGroupMap_id _ n r
  map_comp φ ψ := AddCommGrpCat.hom_ext <| by
    change muTensorGroupMap (Scheme.Hom.appTop (ψ.unop.left ≫ φ.unop.left)).hom n r =
      (muTensorGroupMap ψ.unop.left.appTop.hom n r).comp
        (muTensorGroupMap φ.unop.left.appTop.hom n r)
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp] using muTensorGroupMap_comp _ _ n r
/-- The Tate-twisted roots-of-unity sheaf `μ_n^{⊗ r}` on the small étale site of `X`. -/
@[expose] def smallEtaleMuTensor (X : Scheme.{u}) (n r : ℕ) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (muTensorPresheaf X n r)
/-- Canonical isomorphism identifying `smallEtaleMuTensor X n 1` with `X.smallEtaleMu n`. -/
@[expose] def smallEtaleMuTensorOneIso (X : Scheme.{u}) (n : ℕ) :
    smallEtaleMuTensor X n 1 ≅ X.smallEtaleMu n :=
  (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).mapIso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
        AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦ rfl) ≪≫
    @asIso _ _ _ _ ((sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u}).counit.app
      (X.smallEtaleMu n)) (isIso_sheafificationAdjunction_counit (X.smallEtaleMu n))
/-- The sheafification unit followed by `smallEtaleMuTensorOneIso` is the identity on sections. -/
theorem toSheafify_comp_smallEtaleMuTensorOneIso (X : Scheme.{u}) (n : ℕ) (U : X.Etaleᵒᵖ) :
    (toSheafify X.smallEtaleTopology (muTensorPresheaf X n 1)).app U ≫
      (smallEtaleMuTensorOneIso X n).hom.hom.app U = 𝟙 _ := by
  let J := X.smallEtaleTopology; let A := AddCommGrpCat.{u}
  let e : muTensorPresheaf X n 1 ≅ (X.smallEtaleMu n).obj := NatIso.ofComponents
    (fun _ ↦ Iso.refl _) fun _ ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦ rfl
  change (toSheafify J (muTensorPresheaf X n 1)).app U ≫ (((presheafToSheaf J A).map e.hom).hom.app
    U ≫ ((sheafificationAdjunction J A).counit.app (X.smallEtaleMu n)).hom.app U) = 𝟙 _
  erw [← Category.assoc, ← NatTrans.comp_app, ← toSheafify_naturality J e.hom, NatTrans.comp_app,
    Category.assoc]
  exact (Category.id_comp _).trans (congrArg (fun α ↦ α.app U)
    ((sheafificationAdjunction J A).right_triangle_components (X.smallEtaleMu n)))
/-- Presheaf-level pushforward `muTensorPresheaf Y n r ⟶ f_* muTensorPresheaf X n r`. -/
@[expose] def muTensorPresheafPushHom {X Y : Scheme.{u}} (f : X ⟶ Y) (n r : ℕ) :
    muTensorPresheaf Y n r ⟶ f.smallEtaleBaseChange.op ⋙ muTensorPresheaf X n r where
  app U := AddCommGrpCat.ofHom (muTensorGroupMap ((smallEtaleStructPushHom f).hom.app U).hom n r)
  naturality {_ _} φ := AddCommGrpCat.hom_ext <| (muTensorGroupMap_comp _ _ n r).symm.trans <|
    (congrArg (fun g ↦ muTensorGroupMap g n r)
      (congrArg CommRingCat.Hom.hom ((smallEtaleStructPushHom f).hom.naturality φ))).trans
      (muTensorGroupMap_comp _ _ n r)
/-- Pushforward morphism `μ_{n, Y_ét}^{⊗ r} ⟶ f_{*,ét} μ_{n, X_ét}^{⊗ r}` induced by `f`. -/
@[expose] def smallEtaleMuTensorPushHom {X Y : Scheme.{u}} (f : X ⟶ Y) (n r : ℕ) :
    smallEtaleMuTensor Y n r ⟶
      (f.smallEtalePushforward AddCommGrpCat.{u}).obj (smallEtaleMuTensor X n r) :=
  ((sheafificationAdjunction Y.smallEtaleTopology AddCommGrpCat.{u}).homEquiv _ _).symm
    (muTensorPresheafPushHom f n r ≫ Functor.whiskerLeft f.smallEtaleBaseChange.op
      (toSheafify X.smallEtaleTopology (muTensorPresheaf X n r)))
/-- Adjoint characterization of `smallEtaleMuTensorPushHom` on presheaves. -/
theorem homEquiv_smallEtaleMuTensorPushHom {X Y : Scheme.{u}} (f : X ⟶ Y) (n r : ℕ) :
    (sheafificationAdjunction Y.smallEtaleTopology AddCommGrpCat.{u}).homEquiv _ _
        (smallEtaleMuTensorPushHom f n r) =
      muTensorPresheafPushHom f n r ≫ Functor.whiskerLeft f.smallEtaleBaseChange.op
        (toSheafify X.smallEtaleTopology (muTensorPresheaf X n r)) := Equiv.apply_symm_apply _ _
/-- Contravariant étale cohomology pullback `f^* : H^q_ét(Y, μ_n^{⊗ r}) →+ H^q_ét(X, μ_n^{⊗ r})`. -/
@[expose] def smallEtaleMuTensorCohomologyPullback {X Y : Scheme.{u}} (f : X ⟶ Y) (n r q : ℕ) :
    (smallEtaleMuTensor Y n r).H q →+ (smallEtaleMuTensor X n r).H q :=
  smallEtaleSheafCohomologyPullback f (smallEtaleMuTensorPushHom f n r) q
/-- Modulus reduction morphism `μ_{m'}^{⊗ r} ⟶ μ_m^{⊗ r}` on `X_ét` for `m ∣ m'`. -/
@[expose] def smallEtaleMuTensorModulusHom (X : Scheme.{u}) {m m' : ℕ} (hd : m ∣ m') (r : ℕ) :
    smallEtaleMuTensor X m' r ⟶ smallEtaleMuTensor X m r :=
  (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map
    { app U := AddCommGrpCat.ofHom (muTensorGroupModulusMap Γ(U.unop.left, ⊤) hd r)
      naturality {_ _} φ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦
        DFunLike.congr_fun (muTensorGroupModulusMap_naturality φ.unop.left.appTop.hom hd r) x }
private def muTensorModPresheafHom (X : Scheme.{u}) {m m' : ℕ} (hd : m ∣ m') (r : ℕ) :
    muTensorPresheaf X m' r ⟶ muTensorPresheaf X m r where
  app U := AddCommGrpCat.ofHom (muTensorGroupModulusMap Γ(U.unop.left, ⊤) hd r)
  naturality {_ _} φ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦
    DFunLike.congr_fun (muTensorGroupModulusMap_naturality φ.unop.left.appTop.hom hd r) x
/-- Modulus reduction commutes with étale cohomology pullback in every degree `q` and twist `r`. -/
theorem smallEtaleMuTensorCohomologyPullback_modulus {X Y : Scheme.{u}} (f : X ⟶ Y) {m m' : ℕ}
    (hd : m ∣ m') (r q : ℕ) (x : (smallEtaleMuTensor Y m' r).H q) :
    smallEtaleMuTensorCohomologyPullback f m r q
        (Sheaf.H.map (smallEtaleMuTensorModulusHom Y hd r) q x) =
      Sheaf.H.map (smallEtaleMuTensorModulusHom X hd r) q
        (smallEtaleMuTensorCohomologyPullback f m' r q x) :=
  smallEtaleSheafCohomologyPullback_naturality f _ _ (by
    let J := X.smallEtaleTopology
    let adj := sheafificationAdjunction Y.smallEtaleTopology AddCommGrpCat.{u}
    apply (adj.homEquiv _ _).injective
    refine (adj.homEquiv_naturality_left (muTensorModPresheafHom Y hd r) _).trans
      (Eq.trans ?_ (adj.homEquiv_naturality_right (smallEtaleMuTensorPushHom f m' r) _).symm)
    dsimp only [adj]; rw [homEquiv_smallEtaleMuTensorPushHom, homEquiv_smallEtaleMuTensorPushHom]
    apply NatTrans.ext; funext U; let V := f.smallEtaleBaseChange.op.obj U
    change (AddCommGrpCat.ofHom (muTensorGroupModulusMap Γ(U.unop.left, ⊤) hd r) ≫
        (muTensorPresheafPushHom f m r).app U) ≫ (toSheafify J (muTensorPresheaf X m r)).app V =
      (muTensorPresheafPushHom f m' r).app U ≫ ((toSheafify J (muTensorPresheaf X m' r)).app V ≫
        (smallEtaleMuTensorModulusHom X hd r).hom.app V)
    have hnat : (toSheafify J (muTensorPresheaf X m' r)).app V ≫
        (smallEtaleMuTensorModulusHom X hd r).hom.app V =
        (muTensorModPresheafHom X hd r).app V ≫ (toSheafify J (muTensorPresheaf X m r)).app V :=
      (NatTrans.congr_app (toSheafify_naturality J (muTensorModPresheafHom X hd r)) V).symm
    exact (congrArg (· ≫ (toSheafify J (muTensorPresheaf X m r)).app V)
        (AddCommGrpCat.hom_ext (muTensorGroupModulusMap_naturality
          ((smallEtaleStructPushHom f).hom.app U).hom hd r).symm)).trans <|
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hnat.symm)) q x
/-- Compatibility of `smallEtaleMuTensorOneIso` with pushforward along `f : X ⟶ Y`. -/
theorem smallEtaleMuTensorOneIso_pushHom {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) :
    (smallEtaleMuTensorOneIso Y n).hom ≫ smallEtaleMuPushHom f n =
      smallEtaleMuTensorPushHom f n 1 ≫
        (f.smallEtalePushforward AddCommGrpCat.{u}).map (smallEtaleMuTensorOneIso X n).hom := by
  let adj := sheafificationAdjunction Y.smallEtaleTopology AddCommGrpCat.{u}
  apply (adj.homEquiv _ _).injective; dsimp only [smallEtaleMuTensor]; rw [Adjunction.homEquiv_unit]
  erw [adj.homEquiv_naturality_right, homEquiv_smallEtaleMuTensorPushHom]
  apply NatTrans.ext; funext U; let V := f.smallEtaleBaseChange.op.obj U
  change ((toSheafify Y.smallEtaleTopology (muTensorPresheaf Y n 1)).app U ≫
      (smallEtaleMuTensorOneIso Y n).hom.hom.app U) ≫ (smallEtaleMuPushHom f n).hom.app U =
    (muTensorPresheafPushHom f n 1).app U ≫
      ((toSheafify X.smallEtaleTopology (muTensorPresheaf X n 1)).app V ≫
        (smallEtaleMuTensorOneIso X n).hom.hom.app V)
  rw [toSheafify_comp_smallEtaleMuTensorOneIso, toSheafify_comp_smallEtaleMuTensorOneIso]
  apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro u; rfl
/-- Constant-sheaf comparison `μ_n(R)^{⊗ r}_{X_ét} ⟶ μ_{n, X_ét}^{⊗ r}` over `π : X ⟶ Spec R`. -/
@[expose] def smallEtaleMuTensorConstHom {R : Type u} [CommRing R] {X : Scheme.{u}}
    (π : X ⟶ Spec (.of R)) (n r : ℕ) :
    (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (.of (muTensorGroup R n r)) ⟶
      smallEtaleMuTensor X n r :=
  (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map
    { app U := AddCommGrpCat.ofHom
        (muTensorGroupMap ((Scheme.ΓSpecIso (.of R)).inv ≫ (U.unop.hom ≫ π).appTop).hom n r)
      naturality {_ _} φ := AddCommGrpCat.hom_ext <| (AddMonoidHom.comp_id _).trans <|
        (congrArg (fun g : CommRingCat.of R ⟶ _ ↦ muTensorGroupMap g.hom n r) (by
          rw [← MorphismProperty.Over.w φ.unop, Category.assoc, Scheme.Hom.comp_appTop,
            ← Category.assoc]; rfl)).trans (muTensorGroupMap_comp _ _ n r) }
/-- Any `n`-th root of unity whose distinct powers have unit differences is primitive. -/
theorem isPrimitiveRoot_of_sep {R : Type u} [CommRing R] [Nontrivial R] {n : ℕ}
    (hn : IsUnit (n : R)) (ζ : rootsOfUnity n R)
    (hsep : ∀ i j : Fin n, i ≠ j → IsUnit (((ζ : Rˣ) : R) ^ i.val - ((ζ : Rˣ) : R) ^ j.val)) :
    IsPrimitiveRoot (ζ : Rˣ) n := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  refine IsPrimitiveRoot.iff_def _ n |>.mpr ⟨(mem_rootsOfUnity n (ζ : Rˣ)).mp ζ.2, fun l hl ↦ ?_⟩
  by_contra hndvd
  have hpow_mod : (ζ : Rˣ) ^ (l % n) = 1 := by
    have h1 : (ζ : Rˣ) ^ (n * (l / n) + l % n) = 1 := (Nat.div_add_mod l n).symm ▸ hl
    rwa [pow_add, pow_mul, (mem_rootsOfUnity n (ζ : Rˣ)).mp ζ.2, one_pow, one_mul] at h1
  exact (hsep ⟨l % n, Nat.mod_lt l (Nat.pos_of_ne_zero hn0)⟩ ⟨0, Nat.pos_of_ne_zero hn0⟩
    (fun h ↦ hndvd (Nat.dvd_of_mod_eq_zero (congrArg Fin.val h)))).ne_zero
    (by rw [← Units.val_pow_eq_pow_val, hpow_mod, pow_zero, Units.val_one, sub_self])
/-- Every strictly Henselian local ring `A` with `IsUnit (n : A)` possesses a strongly separated
primitive `n`-th root of unity generating `rootsOfUnity n A`. -/
theorem exists_primitiveRoot_of_strictlyHenselian (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ}
    (hn : IsUnit (n : A)) :
    ∃ ζ : rootsOfUnity n A,
      (∀ i j : Fin n, i ≠ j → IsUnit (((ζ : Aˣ) : A) ^ i.val - ((ζ : Aˣ) : A) ^ j.val)) ∧
      (∀ u : rootsOfUnity n A, ∃ i : Fin n, u = ζ ^ i.val) := by
  let k := IsLocalRing.ResidueField A; have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have : NeZero n := ⟨hn0⟩; have : NeZero (n : k) :=
    ⟨(isUnit_nat_map (IsLocalRing.residue A) hn).ne_zero⟩
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k n
  let u₀ : rootsOfUnity n k :=
    ⟨Units.mk0 ζ₀ (hζ₀.ne_zero hn0), (mem_rootsOfUnity' n _).mpr hζ₀.pow_eq_one⟩
  let ζ := (TauCeti.rootsOfUnityEquivResidueField hn).symm u₀
  have hres : IsLocalRing.residue A ((ζ : Aˣ) : A) = ζ₀ := by
    simpa only [ζ, u₀, Units.val_mk0, TauCeti.coe_rootsOfUnityEquivResidueField] using congrArg
      (fun w : rootsOfUnity n k ↦ ((w : kˣ) : k))
      ((TauCeti.rootsOfUnityEquivResidueField hn).apply_symm_apply u₀)
  refine ⟨ζ, fun i j hij ↦ ?_, fun u ↦ ?_⟩
  · rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_sub, map_pow, map_pow, hres]
    exact sub_ne_zero.mpr fun h ↦ hij (Fin.ext (hζ₀.pow_inj i.isLt j.isLt h))
  · obtain ⟨m, hm, hmeq⟩ := hζ₀.eq_pow_of_pow_eq_one
      ((mem_rootsOfUnity' n _).mp (TauCeti.rootsOfUnityEquivResidueField hn u).2)
    refine ⟨⟨m, hm⟩, (TauCeti.rootsOfUnityEquivResidueField hn).injective (Subtype.ext <| Units.ext
      (by rw [map_pow, Subgroup.coe_pow, Units.val_pow_eq_pow_val,
        TauCeti.coe_rootsOfUnityEquivResidueField hn ζ, hres]; exact hmeq.symm))⟩
private lemma rootsOfUnity_partition_of_primitiveRoot {A : Type u} [CommRing A] [Nontrivial A]
    {n : ℕ} (hn : IsUnit (n : A)) (ζ : rootsOfUnity n A)
    (hsep : ∀ i j : Fin n, i ≠ j → IsUnit (((ζ : Aˣ) : A) ^ i.val - ((ζ : Aˣ) : A) ^ j.val))
    {S : Type u} [CommRing S] (φ : A →+* S) (u : rootsOfUnity n S) :
    ∃ e : Fin n → S, (∑ i : Fin n, e i) = 1 ∧
      ∀ i : Fin n, e i * (((u : Sˣ) : S) - φ (((ζ : Aˣ) : A) ^ i.val)) = 0 := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  let z : Aˣ := ζ.1; let uinv : A := (hn.unit⁻¹ : Aˣ); let e (i : Fin n) : S :=
    φ uinv * ∑ k ∈ Finset.range n, (φ ((↑z⁻¹ : A) ^ i.val) * ((u : Sˣ) : S)) ^ k
  have hzinvpow : (↑z⁻¹ : A) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, inv_pow,
      show z ^ n = 1 from Units.ext ((mem_rootsOfUnity' n z).mp ζ.2), inv_one]; rfl
  refine ⟨e, ?_, fun i ↦ ?_⟩
  · have hsum : (∑ i : Fin n, e i) = φ uinv * ∑ k ∈ Finset.range n, ((u : Sˣ) : S) ^ k *
        ∑ i ∈ Finset.range n, (φ ((↑z⁻¹ : A) ^ k)) ^ i := by
      simp only [e, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range
        (fun i ↦ ((u : Sˣ) : S) ^ k * (φ ((↑z⁻¹ : A) ^ k)) ^ i)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, ← map_pow, ← pow_mul, mul_comm i.val k, pow_mul, map_pow, mul_comm]
    rw [hsum, Finset.sum_eq_single 0]
    · simp only [pow_zero, one_mul, map_one, one_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, uinv, ← map_natCast φ, ← map_mul, hn.val_inv_mul]
    · intro k hk hk0
      have hunit : IsUnit ((↑z⁻¹ : A) ^ k - 1) := by
        have hz1 : (↑z⁻¹ : A) ^ k * (z : A) ^ k = 1 := by rw [← mul_pow, Units.inv_mul, one_pow]
        rw [show (↑z⁻¹ : A) ^ k - 1 = -((↑z⁻¹ : A) ^ k) * ((z : A) ^ k - 1) by
          linear_combination hz1]
        exact (IsUnit.neg ((Units.val_pow_eq_pow_val z⁻¹ k).symm ▸ (z⁻¹ ^ k).isUnit)).mul
          (by simpa only [pow_zero] using (hsep ⟨k, Finset.mem_range.mp hk⟩
            ⟨0, Nat.pos_of_ne_zero hn0⟩ (fun h ↦ hk0 (congrArg Fin.val h))))
      have hgeom := geom_sum_mul (φ ((↑z⁻¹ : A) ^ k)) n
      rw [← map_pow, ← pow_mul, mul_comm k n, pow_mul, hzinvpow, one_pow, map_one,
        sub_self, ← map_one φ, ← map_sub] at hgeom
      rw [(hunit.map φ).mul_left_eq_zero.mp hgeom, mul_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.pos_of_ne_zero hn0)) h0
  · let w : S := φ ((↑z⁻¹ : A) ^ i.val) * ((u : Sˣ) : S)
    have hgeom : (∑ k ∈ Finset.range n, w ^ k) * (w - 1) = 0 := by
      rw [geom_sum_mul, mul_pow, ← map_pow, ← pow_mul, mul_comm i.val n, pow_mul, hzinvpow,
        one_pow, map_one, one_mul, (mem_rootsOfUnity' n (u : Sˣ)).mp u.2, sub_self]
    have hsub : φ ((z : A) ^ i.val) * (w - 1) = ((u : Sˣ) : S) - φ ((z : A) ^ i.val) := by
      have hz1 : φ ((z : A) ^ i.val) * φ ((↑z⁻¹ : A) ^ i.val) = 1 := by
        rw [← map_mul, ← mul_pow, Units.mul_inv, one_pow, map_one]
      linear_combination ((u : Sˣ) : S) * hz1
    dsimp only [e]; rw [← hsub]; linear_combination (φ uinv * φ ((z : A) ^ i.val)) * hgeom
/-- Under any ring homomorphism `φ : A →+* B` into a local ring `B`, the image of a strongly
separated primitive `n`-th root of unity generates `rootsOfUnity n B`. -/
theorem rootsOfUnity_eq_pow_of_isLocalRing {A B : Type u} [CommRing A] [CommRing B]
    [IsLocalRing B] (φ : A →+* B) {n : ℕ} (hn : IsUnit (n : A)) (ζ : rootsOfUnity n A)
    (hsep : ∀ i j : Fin n, i ≠ j → IsUnit (((ζ : Aˣ) : A) ^ i.val - ((ζ : Aˣ) : A) ^ j.val))
    (u : rootsOfUnity n B) : ∃ i : Fin n, u = (restrictRootsOfUnity φ n ζ) ^ i.val := by
  have : Nontrivial A := φ.domain_nontrivial
  obtain ⟨e, hsum, hmul⟩ := rootsOfUnity_partition_of_primitiveRoot hn ζ hsep φ u
  have hex : ∃ i : Fin n, IsUnit (e i) := by
    by_contra hall; push Not at hall
    exact (IsLocalRing.maximalIdeal.isMaximal B).ne_top <| Ideal.eq_top_of_isUnit_mem _
      (hsum ▸ Ideal.sum_mem _ fun i _ ↦ (IsLocalRing.mem_maximalIdeal _).mpr (hall i)) isUnit_one
  obtain ⟨i, hi⟩ := hex; refine ⟨i, Subtype.ext (Units.ext ?_)⟩
  simpa only [Subgroup.coe_pow, Units.val_pow_eq_pow_val, restrictRootsOfUnity, MonoidHom.coe_mk,
    OneHom.coe_mk, Units.coe_map, MonoidHom.coe_ofClass, map_pow] using
    sub_eq_zero.mp (hi.mul_right_eq_zero.mp (hmul i))
/-- Over any strictly Henselian local ring `A` with `IsUnit (n : A)`, `μ_n^{⊗ r}` on the small
étale site of any `A`-scheme `X` is canonically constant, isomorphic to `(μ_n(A)^{⊗ r})_{X_ét}`. -/
theorem isIso_smallEtaleMuTensorConstHom {A : Type u} [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {X : Scheme.{u}} (π : X ⟶ Spec (.of A))
    {n : ℕ} (hn : IsUnit (n : A)) (r : ℕ) :
    IsIso (smallEtaleMuTensorConstHom π n r) := by
  obtain ⟨ζ, hsep, hpow⟩ := exists_primitiveRoot_of_strictlyHenselian A hn
  let α (s : ℕ) : (Functor.const X.Etaleᵒᵖ).obj (.of (muTensorGroup A n s)) ⟶
      muTensorPresheaf X n s :=
    { app U := AddCommGrpCat.ofHom
        (muTensorGroupMap ((Scheme.ΓSpecIso (.of A)).inv ≫ (U.unop.hom ≫ π).appTop).hom n s)
      naturality {_ _} φ := AddCommGrpCat.hom_ext <| (AddMonoidHom.comp_id _).trans <|
        (congrArg (fun g : CommRingCat.of A ⟶ _ ↦ muTensorGroupMap g.hom n s) (by
          rw [← MorphismProperty.Over.w φ.unop, Category.assoc, Scheme.Hom.comp_appTop,
            ← Category.assoc]; rfl)).trans (muTensorGroupMap_comp _ _ n s) }
  have hlocInj : Presheaf.IsLocallyInjective X.smallEtaleTopology (α r) := ⟨fun {U} a b hab ↦ by
    by_cases hne : Nonempty U.unop.left
    · obtain ⟨x⟩ := hne
      let γ : Γ(U.unop.left, ⊤) →+* U.unop.left.residueField x :=
        (U.unop.left.evaluation ⊤ x ⟨⟩).hom
      let ψ : A →+* U.unop.left.residueField x :=
        γ.comp ((Scheme.ΓSpecIso (.of A)).inv ≫ (U.unop.hom ≫ π).appTop).hom
      have hbij : Function.Bijective (restrictRootsOfUnity ψ n) := ⟨fun u₁ u₂ hu ↦ by
        obtain ⟨i, rfl⟩ := hpow u₁; obtain ⟨j, rfl⟩ := hpow u₂
        by_cases hij : i = j
        · rw [hij]
        · exfalso
          have h0 : ψ (((ζ : Aˣ) : A) ^ i.val - ((ζ : Aˣ) : A) ^ j.val) = 0 := by
            rw [map_sub, map_pow, map_pow]; exact sub_eq_zero.mpr (by
              simpa only [Subgroup.coe_pow, Units.val_pow_eq_pow_val, restrictRootsOfUnity,
                MonoidHom.coe_mk, OneHom.coe_mk, Units.coe_map, MonoidHom.coe_ofClass,
                map_pow] using congrArg (fun z : rootsOfUnity n _ ↦ z.1.val) hu)
          exact ((hsep i j hij).map ψ).ne_zero h0, fun w ↦
        let ⟨i, hi⟩ := rootsOfUnity_eq_pow_of_isLocalRing ψ hn ζ hsep w
        ⟨ζ ^ i.val, by rw [map_pow, hi]⟩⟩
      have hEq : a = b := (muTensorGroupMap_bijective ψ n hbij r).1 <| by
        rw [show ψ = γ.comp _ from rfl, muTensorGroupMap_comp]
        exact congrArg (muTensorGroupMap γ n r) hab
      rw [hEq, Presheaf.equalizerSieve_self_eq_top]; exact X.smallEtaleTopology.top_mem _
    · have hempty : IsEmpty U.unop.left := not_nonempty_iff.mp hne
      refine X.smallEtaleTopology.superset_covering
        (S := Sieve.ofArrows (Y := fun _ : PEmpty.{u + 1} ↦ U.unop) PEmpty.elim)
        (by rintro _ _ ⟨_, _, _, ⟨i⟩, _⟩; exact i.elim) ?_
      rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]; ext y; exact hempty.elim y⟩
  let rec hlocSurj : ∀ s : ℕ, Presheaf.IsLocallySurjective X.smallEtaleTopology (α s)
    | 0 => Presheaf.isLocallySurjective_of_surjective _ _ fun _ ↦ Function.surjective_id
    | 1 => ⟨fun {U} u ↦ by
        let φ := ((Scheme.ΓSpecIso (.of A)).inv ≫ (U.hom ≫ π).appTop).hom
        let u' : rootsOfUnity n Γ(U.left, ⊤) := Additive.toMul (u : Additive _)
        obtain ⟨e, hsum, hmul⟩ := rootsOfUnity_partition_of_primitiveRoot hn ζ hsep φ u'
        let V (i : Fin n) : X.Etale := Scheme.Etale.mk ((U.left.basicOpen (e i)).ι ≫ U.hom)
        let f (i : Fin n) : V i ⟶ U := MorphismProperty.Over.homMk (U.left.basicOpen (e i)).ι
        have hcov : Sieve.ofArrows V f ∈ X.smallEtaleTopology U := by
          rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
          ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; by_contra hno; push Not at hno
          have h1 : (1 : U.left.presheaf.stalk x) ∈ IsLocalRing.maximalIdeal _ := by
            rw [← map_one (U.left.presheaf.germ ⊤ x ⟨⟩).hom, ← hsum, map_sum]
            refine Ideal.sum_mem _ fun i _ ↦ (IsLocalRing.mem_maximalIdeal _).mpr fun hu ↦ hno i (by
              change x ∈ Set.range (U.left.basicOpen (e i)).ι.base
              rw [Scheme.Opens.range_ι]; exact (U.left.mem_basicOpen_top (e i) x).mpr hu)
          exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
            (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
        refine X.smallEtaleTopology.superset_covering ?_ hcov
        rintro W g ⟨_, h, _, ⟨i⟩, rfl⟩; refine ⟨Additive.ofMul (ζ ^ i.val), ?_⟩
        have hgi : (f i).left.appTop u'.1.val = (f i).left.appTop (φ (((ζ : Aˣ) : A) ^ i.val)) := by
          have htop : (f i).left.appTop =
              U.left.presheaf.map (homOfLE (U.left.basicOpen_le (e i))).op ≫
                (Scheme.Opens.topIso (U.left.basicOpen (e i))).inv := by
            change (U.left.basicOpen (e i)).ι.appTop = _
            rw [Iso.eq_comp_inv, Scheme.Opens.topIso_hom]; simp only [Scheme.Hom.appTop]
            erw [← U.left.presheaf.map_comp]; congr 1
          have hunit : IsUnit ((f i).left.appTop (e i)) := htop ▸
            (U.left.toRingedSpace.isUnit_res_basicOpen (e i)).map
              (Scheme.Opens.topIso (U.left.basicOpen (e i))).inv.hom
          have h0 := congrArg (f i).left.appTop (hmul i); rw [map_mul, map_sub, map_zero] at h0
          exact sub_eq_zero.mp (hunit.mul_right_eq_zero.mp h0)
        apply Additive.toMul.injective; apply Subtype.ext; apply Units.ext
        have hcomp : ((Scheme.ΓSpecIso (.of A)).inv ≫ (W.hom ≫ π).appTop).hom =
            h.left.appTop.hom.comp ((f i).left.appTop.hom.comp φ) := by
          have hw : h.left ≫ (f i).left ≫ U.hom = W.hom :=
            CategoryTheory.Over.w ((Scheme.Etale.forget X).map h)
          exact congrArg CommRingCat.Hom.hom (by
            rw [← hw, Category.assoc, Category.assoc, Scheme.Hom.comp_appTop,
              Scheme.Hom.comp_appTop, ← Category.assoc, ← Category.assoc]; rfl)
        change ((Scheme.ΓSpecIso (.of A)).inv ≫ (W.hom ≫ π).appTop).hom (((ζ : Aˣ) : A) ^ i.val) =
          (h ≫ f i).left.appTop u'.1.val
        rw [hcomp, RingHom.comp_apply, RingHom.comp_apply, ← hgi]
        exact congrArg (fun k ↦ k u'.1.val) (Scheme.Hom.comp_appTop h.left (f i).left).symm⟩
    | s + 2 => ⟨fun {U} x ↦ by
        have := hlocSurj (s + 1); have := hlocSurj 1
        refine TensorProduct.inductionOn
          (motive := fun y ↦ Presheaf.imageSieve (α (s + 2)) y ∈ X.smallEtaleTopology U) x
          (fun a b ↦ X.smallEtaleTopology.superset_covering ?_
            (X.smallEtaleTopology.intersection_covering
              (Presheaf.imageSieve_mem X.smallEtaleTopology (α (s + 1)) a)
              (Presheaf.imageSieve_mem X.smallEtaleTopology (α 1) b)))
          fun _ _ hy hz ↦ X.smallEtaleTopology.superset_covering ?_
            (X.smallEtaleTopology.intersection_covering hy hz)
        · rintro _ _ ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩; exact ⟨a' ⊗ₜ[ℤ] b', congrArg₂ (· ⊗ₜ[ℤ] ·) ha' hb'⟩
        · rintro _ _ ⟨⟨y', hy'⟩, ⟨z', hz'⟩⟩
          exact ⟨y' + z', (map_add ((α (s + 2)).app _).hom y' z').trans <|
            (congrArg₂ (· + ·) hy' hz').trans
              (map_add ((muTensorPresheaf X n (s + 2)).map _).hom _ _).symm⟩⟩
  have := hlocInj; have := hlocSurj r
  have := X.hasSheafCompose_smallEtaleTopology (forget AddCommGrpCat.{u})
  change IsIso ((presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map (α r))
  rw [← GrothendieckTopology.W_iff,
    (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).W_iff (A := AddCommGrpCat.{u})]
  intro Φ; rw [← isIso_iff_of_reflects_iso _ (forget AddCommGrpCat.{u}), isIso_iff_bijective]
  exact Φ.obj.toPresheafFiber_map_bijective (α r)
/-- Choice-free homomorphism `μ_n(R)^{⊗ r} →+ H⁰_ét(X, μ_n^{⊗ r})` over `π : X ⟶ Spec R`. -/
@[expose] def muTensorToH0 {R : Type u} [CommRing R] {X : Scheme.{u}} (π : X ⟶ Spec (.of R))
    (n r : ℕ) : muTensorGroup R n r →+ (smallEtaleMuTensor X n r).H 0 :=
  ((Sheaf.H.equiv₀ (smallEtaleMuTensor X n r)
      (Scheme.Etale.mkIdTerminal X)).symm.toAddMonoidHom).comp
    (((toSheafify X.smallEtaleTopology (muTensorPresheaf X n r)).app
      (op (Scheme.Etale.mk (𝟙 X)))).hom.comp
      (muTensorGroupMap ((Scheme.ΓSpecIso (.of R)).inv ≫ π.appTop).hom n r))
/-- Global-section evaluation formula for `muTensorToH0`. -/
@[simp] theorem equiv₀_muTensorToH0 {R : Type u} [CommRing R] {X : Scheme.{u}}
    (π : X ⟶ Spec (.of R)) (n r : ℕ) (a : muTensorGroup R n r) :
    Sheaf.H.equiv₀ (smallEtaleMuTensor X n r) (Scheme.Etale.mkIdTerminal X) (muTensorToH0 π n r a) =
      (toSheafify X.smallEtaleTopology (muTensorPresheaf X n r)).app (op (Scheme.Etale.mk (𝟙 X)))
        (muTensorGroupMap ((Scheme.ΓSpecIso (.of R)).inv ≫ π.appTop).hom n r a) :=
  (Sheaf.H.equiv₀ (smallEtaleMuTensor X n r) (Scheme.Etale.mkIdTerminal X)).apply_symm_apply _
/-- Functoriality of `muTensorToH0` under any base-change square over `φ : R →+* S`. -/
theorem muTensorToH0_pullback {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    {X Y : Scheme.{u}} (f : X ⟶ Y) (πX : X ⟶ Spec (.of S)) (πY : Y ⟶ Spec (.of R))
    (hsq : f ≫ πY = πX ≫ Spec.map (CommRingCat.ofHom φ)) (n r : ℕ) (a : muTensorGroup R n r) :
    smallEtaleMuTensorCohomologyPullback f n r 0 (muTensorToH0 πY n r a) =
      muTensorToH0 πX n r (muTensorGroupMap φ n r a) := by
  exact (Sheaf.H.equiv₀ (smallEtaleMuTensor X n r) (Scheme.Etale.mkIdTerminal X)).injective <| by
    let TY := op (Scheme.Etale.mk (𝟙 Y)); let eT := smallEtaleBaseChangeTerminalIso f
    dsimp only [smallEtaleMuTensorCohomologyPullback]
    rw [smallEtaleSheafCohomologyPullback_zero, equiv₀_muTensorToH0, equiv₀_muTensorToH0]
    let a₀ : (muTensorPresheaf Y n r).obj TY :=
      muTensorGroupMap ((Scheme.ΓSpecIso (.of R)).inv ≫ πY.appTop).hom n r a
    have hpush : (smallEtaleMuTensorPushHom f n r).hom.app TY
        ((toSheafify Y.smallEtaleTopology (muTensorPresheaf Y n r)).app TY a₀) =
        (toSheafify X.smallEtaleTopology (muTensorPresheaf X n r)).app _
          ((muTensorPresheafPushHom f n r).app TY a₀) := by
      have h0 := homEquiv_smallEtaleMuTensorPushHom f n r; erw [Adjunction.homEquiv_unit] at h0
      exact congrArg (fun η ↦ η.app TY a₀) h0
    have hnat := ConcreteCategory.congr_hom ((toSheafify X.smallEtaleTopology
      (muTensorPresheaf X n r)).naturality eT.hom.op) ((muTensorPresheafPushHom f n r).app TY a₀)
    refine (congrArg ((smallEtaleMuTensor X n r).obj.map eT.hom.op) hpush).trans
      (hnat.symm.trans ((ConcreteCategory.comp_apply _ _ _).trans (congrArg _ ?_)))
    have h5 : ((Scheme.ΓSpecIso (.of R)).inv ≫ πY.appTop) ≫ f.appTop =
        CommRingCat.ofHom φ ≫ ((Scheme.ΓSpecIso (.of S)).inv ≫ πX.appTop) := by
      rw [Category.assoc, ← Scheme.Hom.comp_appTop, hsq, Scheme.Hom.comp_appTop,
        ← Category.assoc, inv_ΓSpecIso_comp_SpecMap_appTop φ, Category.assoc]
    have h4 : f.appTop = ((smallEtaleStructPushHom f).hom.app TY) ≫ eT.hom.left.appTop :=
      (congrArg Scheme.Hom.appTop (smallEtaleBaseChangeTerminalIso_hom_left_comp f).symm).trans
        (Scheme.Hom.comp_appTop _ _)
    have hring : eT.hom.left.appTop.hom.comp (((smallEtaleStructPushHom f).hom.app TY).hom.comp
        ((Scheme.ΓSpecIso (.of R)).inv ≫ πY.appTop).hom) =
        ((Scheme.ΓSpecIso (.of S)).inv ≫ πX.appTop).hom.comp φ :=
      congrArg CommRingCat.Hom.hom ((congrArg (_ ≫ ·) h4.symm).trans h5)
    change muTensorGroupMap eT.hom.left.appTop.hom n r
        (muTensorGroupMap ((smallEtaleStructPushHom f).hom.app TY).hom n r
          (muTensorGroupMap ((Scheme.ΓSpecIso (.of R)).inv ≫ πY.appTop).hom n r a)) = _
    exact (congrArg _ (DFunLike.congr_fun (muTensorGroupMap_comp _ _ n r).symm a)).trans <|
      (DFunLike.congr_fun (muTensorGroupMap_comp _ _ n r).symm a).trans <|
      (congrArg (fun g ↦ muTensorGroupMap g n r a) hring).trans
        (DFunLike.congr_fun (muTensorGroupMap_comp _ _ n r) a)
end TwistedRootsOfUnity
end PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
