/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.ClosedShriek
public import PaperLib.AlgebraicGeometry.Cohomology.LowDegreeExact
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import TauCeti.Algebra.Homology.Ext.AcyclicResolution
import TauCeti.AlgebraicGeometry.Cohomology.Affine
import TauCeti.AlgebraicGeometry.Cohomology.Flasque
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Modules.Localization
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Restriction
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.CategoryTheory.Abelian.Injective.Ext
import TauCeti.CategoryTheory.Abelian.Injective.Resolution

/-!
# Closed Immersion Adjunction for `Ext` and Canonical Sheaves

For a closed immersion `i : X ⟶ P` of smooth `k`-schemes of relative dimensions `d` and `N`
with codimension `c` (`c + d = N`), this module establishes the Grothendieck-Serre closed
immersion shift theorem:
- `closedImmersion_ext_subsingleton_of_lt`:
  `Ext^q_P(i_* F, ω_P) = 0` for all `q < c` and all `F : X.Modules`;
- `closedImmersionExtShiftEquiv`:
  `Ext^{j + c}_P(i_* F, ω_P) ≃ₗ[k] Ext^j_X(F, ω_X)` for all `j : ℕ` and all `F : X.Modules`.

The proof applies the left-exact right adjoint `closedShriekZero i : P.Modules ⥤ X.Modules`
(which preserves injectives) to an injective resolution `R` of `ω_P`, obtaining a complex
`J = (closedShriekZero i)(R)` of injective `𝒪_X`-modules. Comparing sections of `J` on
regular charts with `ChartExt.regularChartExtEquiv` shows:
1. `J` is exact in degrees `< c`;
2. `H^c(J) ≅ ω_X` by gluing the canonical local identifications on regular charts;
3. `J` is exact in degrees `> c`, so `τ_{≥ c} J` is an injective resolution of `ω_X`;
4. Applying `Hom_X(F, -)` yields both low-degree vanishing and the `k`-linear degree shift.
-/

public section

open CategoryTheory Limits Abelian AlgebraicGeometry Opposite TopologicalSpace
open scoped ZeroObject AlgebraicGeometry.SerreDualityProof

universe u

namespace AlgebraicGeometry.SerreDualityProof

noncomputable section

section ClosedImmersionAdjunction

variable {k : Type u} [Field k] {X P : Scheme.{u}}
  [Scheme.Over X (Spec (.of k))] [Scheme.Over P (Spec (.of k))]
  (i : X ⟶ P) [i.IsOver (Spec (.of k))] [IsClosedImmersion i]
  (c d N : ℕ)
  [SmoothOfRelativeDimension d (X ↘ Spec (.of k))]
  [SmoothOfRelativeDimension N (P ↘ Spec (.of k))]

/-! ### 0. Evaluation Functors and Local Vanishing on Regular Charts -/

private abbrev evalAb (S : Scheme.{u}) (U : S.Opens) : S.Modules ⥤ AddCommGrpCat.{u} :=
  Scheme.Modules.toPresheaf S ⋙
    (CategoryTheory.evaluation S.Opensᵒᵖ AddCommGrpCat.{u}).obj (op U)

private instance instAdditiveEvalAb (S : Scheme.{u}) (U : S.Opens) :
    (evalAb S U).Additive where
  map_add := by intros; ext x; rfl

private instance instPreservesFiniteLimitsEvalAb (S : Scheme.{u}) (U : S.Opens) :
    PreservesFiniteLimits (evalAb S U) := by
  dsimp only [evalAb]
  have _ : PreservesFiniteLimits (Scheme.Modules.toPresheaf S) :=
    PreservesLimits.preservesFiniteLimits _
  have _ : PreservesFiniteLimits
      ((CategoryTheory.evaluation S.Opensᵒᵖ AddCommGrpCat.{u}).obj (op U)) :=
    ⟨fun J _ _ ↦ by
      have _ : HasLimitsOfShape J AddCommGrpCat.{u} := inferInstance
      exact inferInstance⟩
  exact comp_preservesFiniteLimits _ _

private def evalAbRes (S : Scheme.{u}) {U V : S.Opens} (h : U ≤ V) :
    evalAb S V ⟶ evalAb S U where
  app M := M.presheaf.map (homOfLE h).op
  naturality _ _ f := by
    ext s; exact (PresheafOfModules.naturality_apply f.val (homOfLE h).op s).symm

private def evalAbSmul (S : Scheme.{u}) (U : S.Opens) (a : Γ(S, U)) :
    evalAb S U ⟶ evalAb S U where
  app M := (M.smul a).asHom
  naturality M _ f := by
    ext s; let s' : Γ(M, U) := s; exact (Scheme.Modules.Hom.app_smul f a s').symm

private lemma exists_regularChart_le (hcd : c + d = N) (U : X.Opens) {x : X} (hx : x ∈ U) :
    ∃ C : RegularChart k i c d N, x ∈ i ⁻¹ᵁ C.V.1 ∧ i ⁻¹ᵁ C.V.1 ≤ U := by
  have hc : N - d = c := by omega
  obtain ⟨C₀, hx₀⟩ := exists_regularChart_mem (k := k) i d N x
  let C₁ : RegularChart k i c d N := hc ▸ C₀
  have hx₁ : x ∈ i ⁻¹ᵁ C₁.V.1 := by cases hc; exact hx₀
  have hmem : i x ∈ closedOpen i U ⊓ C₁.V.1 := by
    refine ⟨?_, hx₁⟩
    change x ∈ i ⁻¹ᵁ closedOpen i U; rwa [preimage_closedOpen i U]
  obtain ⟨g, hgle, hgx⟩ := (affOf C₁.V).exists_basicOpen_le (V := closedOpen i U ⊓ C₁.V.1)
    ⟨i x, hmem⟩ hx₁
  refine ⟨C₁.basicOpen g, hgx, ?_⟩
  have h1 : P.basicOpen g ≤ closedOpen i U := hgle.trans inf_le_left
  calc i ⁻¹ᵁ (C₁.basicOpen g).V.1 = i ⁻¹ᵁ P.basicOpen g := rfl
    _ ≤ i ⁻¹ᵁ closedOpen i U := Scheme.Hom.preimage_mono i h1
    _ = U := preimage_closedOpen i U

private lemma eq_of_locally_eq_regularChart (hcd : c + d = N) (M : X.Modules) (U : X.Opens)
    (s t : Γ(M, U))
    (h : ∀ (C : RegularChart k i c d N) (hCU : i ⁻¹ᵁ C.V.1 ≤ U),
      M.presheaf.map (homOfLE hCU).op s = M.presheaf.map (homOfLE hCU).op t) :
    s = t := by
  let ι := { p : RegularChart k i c d N // i ⁻¹ᵁ p.V.1 ≤ U }
  let cov : ι → Opens X := fun p ↦ i ⁻¹ᵁ p.1.V.1
  have hcov : U ≤ iSup cov := fun x hx ↦ by
    obtain ⟨C, hxC, hCU⟩ := exists_regularChart_le (k := k) i c d N hcd U hx
    exact Opens.mem_iSup.mpr ⟨⟨C, hCU⟩, hxC⟩
  let F : TopCat.Sheaf AddCommGrpCat X := (SheafOfModules.toSheaf X.ringCatSheaf).obj M
  exact F.eq_of_locally_eq' cov U (fun p ↦ homOfLE p.2) hcov s t fun p ↦ h p.1 p.2

private lemma isZero_of_regularChart_subsingleton (hcd : c + d = N) (M : X.Modules)
    (h : ∀ C : RegularChart k i c d N, Subsingleton Γ(M, i ⁻¹ᵁ C.V.1)) :
    IsZero M := by
  rw [Limits.IsZero.iff_id_eq_zero]
  apply Scheme.Modules.hom_ext; intro U; ext s
  apply eq_of_locally_eq_regularChart (k := k) i c d N hcd M U
  intro C _; have _ := h C; exact Subsingleton.elim _ _

/-! ### 1. Identifying Chart Homology of `(closedShriekZero i)(R)` with Local `Ext` -/

private lemma restrict_injective (V : P.affineOpens) (M : P.Modules) [Injective M] :
    Injective (M.restrict (affOf V).fromSpec) :=
  (Scheme.Modules.restrictFunctor (affOf V).fromSpec).injective_obj M

private lemma ext_subsingleton_restrict_injective (V : P.affineOpens)
    (A : (Spec Γ(P, V.1)).Modules) (M : P.Modules) [Injective M] (n : ℕ) :
    Subsingleton (Ext.{u} A (M.restrict (affOf V).fromSpec) (n + 1)) := by
  have _ : Injective (M.restrict (affOf V).fromSpec) := restrict_injective V M
  exact Ext.subsingleton_of_injective A (M.restrict (affOf V).fromSpec) n

private abbrev chartCoyoneda (V : P.affineOpens) :
    (Spec Γ(P, V.1)).Modules ⥤ AddCommGrpCat.{u} :=
  preadditiveCoyoneda.obj
    (op (((Scheme.Modules.pushforward i).obj (structureModule X)).restrict (affOf V).fromSpec))

private def chartCoyonedaCorep (V : P.affineOpens) :
    (chartCoyoneda i V ⋙ forget AddCommGrpCat).CorepresentableBy
      (((Scheme.Modules.pushforward i).obj (structureModule X)).restrict (affOf V).fromSpec) :=
  Functor.CorepresentableBy.mk (fun {_} ↦ Equiv.refl _) (fun _ _ ↦ rfl)

private def chartComplexIso (V : P.affineOpens) (K : CochainComplex P.Modules ℕ) :
    ((evalAb X (i ⁻¹ᵁ V.1)).mapHomologicalComplex _).obj
        (((closedShriekZero i).mapHomologicalComplex _).obj K) ≅
      ((chartCoyoneda i V).mapHomologicalComplex _).obj
        (((Scheme.Modules.restrictFunctor (affOf V).fromSpec).mapHomologicalComplex _).obj K) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (shriekZeroChartEquiv i V (K.X n)).toAddCommGrpIso)
    (fun n m _ ↦ by
      ext s
      exact (shriekZeroChartEquiv_naturality i V (K.d n m) s).symm)

private def chartExtEquiv (V : P.affineOpens) {ωP : P.Modules}
    (R : InjectiveResolution ωP) (r : ℕ) :
    Ext.{u}
        (((Scheme.Modules.pushforward i).obj (structureModule X)).restrict (affOf V).fromSpec)
        (ωP.restrict (affOf V).fromSpec) r ≃+
      (((chartCoyoneda i V).mapHomologicalComplex _).obj
        (((Scheme.Modules.restrictFunctor (affOf V).fromSpec).mapHomologicalComplex _).obj
          R.cocomplex)).homology r :=
  let RV := (Scheme.Modules.restrictFunctor (affOf V).fromSpec).mapInjectiveResolution R
  let hP : ∀ j n, Subsingleton
      (Ext.{u}
        (((Scheme.Modules.pushforward i).obj (structureModule X)).restrict (affOf V).fromSpec)
        (RV.cocomplex.X j) (n + 1)) :=
    fun j n ↦ ext_subsingleton_restrict_injective V _ (R.cocomplex.X j) n
  CochainComplex.extAddEquivHomologyOfResolution RV.ι₀
    RV.ι₀_comp_d RV.exact_ι₀ RV.cocomplex_exactAt_succ hP (chartCoyoneda i V)
    (chartCoyonedaCorep i V) r

private def chartHomologyEquiv (V : P.affineOpens) {ωP : P.Modules}
    (R : InjectiveResolution ωP) (r : ℕ) :
    (((evalAb X (i ⁻¹ᵁ V.1)).mapHomologicalComplex _).obj
        (((closedShriekZero i).mapHomologicalComplex _).obj R.cocomplex)).homology r ≃+
      Ext.{u}
        (((Scheme.Modules.pushforward i).obj (structureModule X)).restrict (affOf V).fromSpec)
        (ωP.restrict (affOf V).fromSpec) r :=
  ((HomologicalComplex.homologyMapIso (chartComplexIso i V R.cocomplex) r).addCommGroupIsoToAddEquiv
    ).trans (chartExtEquiv i V R r).symm

private lemma chartExtEquiv_chartHomologyEquiv (V : P.affineOpens) {ωP : P.Modules}
    (R : InjectiveResolution ωP) (r : ℕ)
    (x : (((evalAb X (i ⁻¹ᵁ V.1)).mapHomologicalComplex _).obj
        (((closedShriekZero i).mapHomologicalComplex _).obj R.cocomplex)).homology r) :
    chartExtEquiv i V R r (chartHomologyEquiv i V R r x) =
      HomologicalComplex.homologyMap (chartComplexIso i V R.cocomplex).hom r x :=
  (chartExtEquiv i V R r).apply_symm_apply _

private lemma mapInjectiveResolution_ι₀ {C D : Type*} [Category C] [Abelian C]
    [Category D] [Abelian D] (F : C ⥤ D) [F.Additive] [F.PreservesInjectiveObjects]
    [F.PreservesHomology] {Z : C} (R : InjectiveResolution Z) :
    (F.mapInjectiveResolution R).ι₀ = F.map R.ι₀ := by
  have h1 : (F.mapInjectiveResolution R).ι₀ = (F.mapInjectiveResolution R).ι.f 0 :=
    (congrArg Subtype.val (F.mapInjectiveResolution R).fromSingle₀Equiv_ι.symm).trans
      (CochainComplex.fromSingle₀Equiv_apply_coe _ _ _)
  have h2 : R.ι₀ = R.ι.f 0 :=
    (congrArg Subtype.val R.fromSingle₀Equiv_ι.symm).trans
      (CochainComplex.fromSingle₀Equiv_apply_coe _ _ _)
  rw [h1, h2]
  exact F.mapInjectiveResolution_ι_f_zero R

private lemma chartHomologyEquiv_smul (V : P.affineOpens) {ωP : P.Modules}
    (R : InjectiveResolution ωP) (r : ℕ) (a : Γ(P, V.1))
    (x : (((evalAb X (i ⁻¹ᵁ V.1)).mapHomologicalComplex _).obj
        (((closedShriekZero i).mapHomologicalComplex _).obj R.cocomplex)).homology r) :
    chartHomologyEquiv i V R r
        (HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex (evalAbSmul X (i ⁻¹ᵁ V.1) (i.app V.1 a)) _).app
            (((closedShriekZero i).mapHomologicalComplex _).obj R.cocomplex)) r x) =
      (Ext.mk₀ ((((Scheme.Modules.pushforward i).obj (structureModule X)).restrict
          (affOf V).fromSpec).globalSectionsSmul
          ((Scheme.ΓSpecIso Γ(P, V.1)).inv a))).comp
        (chartHomologyEquiv i V R r x) (zero_add r) := by
  let RV := (Scheme.Modules.restrictFunctor (affOf V).fromSpec).mapInjectiveResolution R
  let hP : ∀ j n, Subsingleton
      (Ext.{u}
        (((Scheme.Modules.pushforward i).obj (structureModule X)).restrict (affOf V).fromSpec)
        (RV.cocomplex.X j) (n + 1)) :=
    fun j n ↦ ext_subsingleton_restrict_injective V _ (R.cocomplex.X j) n
  let sm := (((Scheme.Modules.pushforward i).obj (structureModule X)).restrict
    (affOf V).fromSpec).globalSectionsSmul ((Scheme.ΓSpecIso Γ(P, V.1)).inv a)
  let τ : chartCoyoneda i V ⟶ chartCoyoneda i V := preadditiveCoyoneda.map sm.op
  apply (chartExtEquiv i V R r).injective
  have hnat : chartExtEquiv i V R r
      ((Ext.mk₀ sm).comp (chartHomologyEquiv i V R r x) (zero_add r)) =
      HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex τ _).app RV.cocomplex) r
        (chartExtEquiv i V R r (chartHomologyEquiv i V R r x)) :=
    CochainComplex.extAddEquivHomologyOfResolution_naturality RV.ι₀
      RV.ι₀_comp_d RV.exact_ι₀ RV.cocomplex_exactAt_succ hP (chartCoyoneda i V)
      (chartCoyonedaCorep i V) hP sm (chartCoyonedaCorep i V) τ (fun _ ↦ rfl) r _
  rw [hnat, chartExtEquiv_chartHomologyEquiv, chartExtEquiv_chartHomologyEquiv]
  have hcomm :
      (NatTrans.mapHomologicalComplex (evalAbSmul X (i ⁻¹ᵁ V.1) (i.app V.1 a)) _).app
          (((closedShriekZero i).mapHomologicalComplex _).obj R.cocomplex) ≫
        (chartComplexIso i V R.cocomplex).hom =
      (chartComplexIso i V R.cocomplex).hom ≫
        (NatTrans.mapHomologicalComplex τ _).app
          (((Scheme.Modules.restrictFunctor (affOf V).fromSpec).mapHomologicalComplex _).obj
            R.cocomplex) := by
    ext n s; exact shriekZeroChartEquiv_smul i V (R.cocomplex.X n) a s
  have hhom := congrArg (HomologicalComplex.homologyMap · r) hcomm
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hhom
  exact (ConcreteCategory.comp_apply _ _ x).symm.trans
    ((ConcreteCategory.congr_hom hhom x).trans (ConcreteCategory.comp_apply _ _ x))

private lemma chartHomologyEquiv_res {V V' : P.affineOpens} (hV'V : V'.1 ≤ V.1)
    {ωP : P.Modules} (R : InjectiveResolution ωP) (r : ℕ)
    (x : (((evalAb X (i ⁻¹ᵁ V.1)).mapHomologicalComplex _).obj
        (((closedShriekZero i).mapHomologicalComplex _).obj R.cocomplex)).homology r) :
    let φ := P.presheaf.map (homOfLE hV'V).op
    let _ : IsOpenImmersion (Spec.map φ) :=
      (affOf V).isOpenImmersion_SpecMap_presheaf_map (affOf V') (homOfLE hV'V).op
    let _ : PreservesLimits (Scheme.Modules.pullback (Spec.map φ)) :=
      (Spec.map φ).preservesLimits_pullback_of_isOpenImmersion
    let _ : PreservesFiniteLimits (Scheme.Modules.pullback (Spec.map φ)) :=
      PreservesLimits.preservesFiniteLimits _
    have hU'U : i ⁻¹ᵁ V'.1 ≤ i ⁻¹ᵁ V.1 := Scheme.Hom.preimage_mono i hV'V
    ((chartHomologyEquiv i V R r x).mapExactFunctor
          (Scheme.Modules.pullback (Spec.map φ))).comp
        (Ext.mk₀ ((restrictPullbackNatIso hV'V).hom.app ωP)) (add_zero r) =
      (Ext.mk₀ ((restrictPullbackNatIso hV'V).hom.app
          ((Scheme.Modules.pushforward i).obj (structureModule X)))).comp
        (chartHomologyEquiv i V' R r
          (HomologicalComplex.homologyMap
            ((NatTrans.mapHomologicalComplex (evalAbRes X hU'U) _).app
              (((closedShriekZero i).mapHomologicalComplex _).obj R.cocomplex)) r x))
        (zero_add r) := by
  dsimp only
  let S := (Scheme.Modules.pushforward i).obj (structureModule X)
  let φ := P.presheaf.map (homOfLE hV'V).op
  have _ : IsOpenImmersion (Spec.map φ) :=
    (affOf V).isOpenImmersion_SpecMap_presheaf_map (affOf V') (homOfLE hV'V).op
  let P_pb := Scheme.Modules.pullback (Spec.map φ)
  let _ : PreservesLimits P_pb := (Spec.map φ).preservesLimits_pullback_of_isOpenImmersion
  let _ : PreservesFiniteLimits P_pb := PreservesLimits.preservesFiniteLimits _
  have hU'U : i ⁻¹ᵁ V'.1 ≤ i ⁻¹ᵁ V.1 := Scheme.Hom.preimage_mono i hV'V
  let J := ((closedShriekZero i).mapHomologicalComplex _).obj R.cocomplex
  let RV := (Scheme.Modules.restrictFunctor (affOf V).fromSpec).mapInjectiveResolution R
  let RV' := (Scheme.Modules.restrictFunctor (affOf V').fromSpec).mapInjectiveResolution R
  let hPV : ∀ j n, Subsingleton
      (Ext.{u} (S.restrict (affOf V).fromSpec) (RV.cocomplex.X j) (n + 1)) :=
    fun j n ↦ ext_subsingleton_restrict_injective V _ (R.cocomplex.X j) n
  let hPV' : ∀ j n, Subsingleton
      (Ext.{u} (S.restrict (affOf V').fromSpec) (RV'.cocomplex.X j) (n + 1)) :=
    fun j n ↦ ext_subsingleton_restrict_injective V' _ (R.cocomplex.X j) n
  let KV := ((evalAb X (i ⁻¹ᵁ V.1)).mapHomologicalComplex _).obj J
  let KV' := ((evalAb X (i ⁻¹ᵁ V'.1)).mapHomologicalComplex _).obj J
  obtain ⟨cJ, hcJ⟩ := (AddCommGrpCat.epi_iff_surjective (KV.homologyπ r)).mp inferInstance x
  let s : Γ((closedShriekZero i).obj (R.cocomplex.X r), i ⁻¹ᵁ V.1) := KV.iCycles r cJ
  let f : S.restrict (affOf V).fromSpec ⟶ RV.cocomplex.X r :=
    shriekZeroChartEquiv i V (R.cocomplex.X r) s
  let cG : (((chartCoyoneda i V).mapHomologicalComplex _).obj RV.cocomplex).cycles r :=
    HomologicalComplex.cyclesMap (chartComplexIso i V R.cocomplex).hom r cJ
  have hcG : (((chartCoyoneda i V).mapHomologicalComplex _).obj RV.cocomplex).iCycles r cG =
      (chartCoyonedaCorep i V).homEquiv f :=
    ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (chartComplexIso i V R.cocomplex).hom r) cJ
  have hf : f ≫ RV.cocomplex.d r (r + 1) = 0 := by
    have h0 : (KV.d r (r + 1) s :
        Γ((closedShriekZero i).obj (R.cocomplex.X (r + 1)), i ⁻¹ᵁ V.1)) = 0 :=
      ConcreteCategory.congr_hom (KV.iCycles_d r (r + 1)) cJ
    exact (shriekZeroChartEquiv_naturality i V (R.cocomplex.d r (r + 1)) s).symm.trans
      ((congrArg (shriekZeroChartEquiv i V (R.cocomplex.X (r + 1))) h0).trans (map_zero _))
  have he_eq : chartHomologyEquiv i V R r x =
      RV.cocomplex.extMk RV.ι₀ RV.ι₀_comp_d RV.exact_ι₀
        RV.cocomplex_exactAt_succ f hf := by
    apply (chartExtEquiv i V R r).injective
    rw [chartExtEquiv_chartHomologyEquiv, ← hcJ]
    exact (ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality (chartComplexIso i V R.cocomplex).hom r) cJ).trans
      (CochainComplex.extAddEquivHomologyOfResolution_extMk RV.ι₀
        RV.ι₀_comp_d RV.exact_ι₀ RV.cocomplex_exactAt_succ hPV (chartCoyoneda i V)
        (chartCoyonedaCorep i V) f hf cG hcG).symm
  let resMap : KV ⟶ KV' := (NatTrans.mapHomologicalComplex (evalAbRes X hU'U) _).app J
  let cJ' : KV'.cycles r := HomologicalComplex.cyclesMap resMap r cJ
  let s' : Γ((closedShriekZero i).obj (R.cocomplex.X r), i ⁻¹ᵁ V'.1) := KV'.iCycles r cJ'
  have hs'_eq : s' = ((closedShriekZero i).obj (R.cocomplex.X r)).presheaf.map
      (homOfLE hU'U).op s :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i resMap r) cJ
  let f' : S.restrict (affOf V').fromSpec ⟶ RV'.cocomplex.X r :=
    shriekZeroChartEquiv i V' (R.cocomplex.X r) s'
  have hf'_eq : f' = (restrictPullbackNatIso hV'V).inv.app S ≫
      P_pb.map f ≫ (restrictPullbackNatIso hV'V).hom.app (R.cocomplex.X r) := by
    dsimp only [f', f]; rw [hs'_eq]; exact shriekZeroChartEquiv_res i hV'V (R.cocomplex.X r) s
  let cG' : (((chartCoyoneda i V').mapHomologicalComplex _).obj RV'.cocomplex).cycles r :=
    HomologicalComplex.cyclesMap (chartComplexIso i V' R.cocomplex).hom r cJ'
  have hcG' : (((chartCoyoneda i V').mapHomologicalComplex _).obj RV'.cocomplex).iCycles r cG' =
      (chartCoyonedaCorep i V').homEquiv f' :=
    ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (chartComplexIso i V' R.cocomplex).hom r) cJ'
  have hf' : f' ≫ RV'.cocomplex.d r (r + 1) = 0 := by
    have h0 : (KV'.d r (r + 1) s' :
        Γ((closedShriekZero i).obj (R.cocomplex.X (r + 1)), i ⁻¹ᵁ V'.1)) = 0 :=
      ConcreteCategory.congr_hom (KV'.iCycles_d r (r + 1)) cJ'
    exact (shriekZeroChartEquiv_naturality i V' (R.cocomplex.d r (r + 1)) s').symm.trans
      ((congrArg (shriekZeroChartEquiv i V' (R.cocomplex.X (r + 1))) h0).trans (map_zero _))
  have he'_eq : chartHomologyEquiv i V' R r (HomologicalComplex.homologyMap resMap r x) =
      RV'.cocomplex.extMk RV'.ι₀ RV'.ι₀_comp_d RV'.exact_ι₀
        RV'.cocomplex_exactAt_succ f' hf' := by
    apply (chartExtEquiv i V' R r).injective
    rw [chartExtEquiv_chartHomologyEquiv, ← hcJ]
    have h1 := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality resMap r) cJ
    have h2 := ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality (chartComplexIso i V' R.cocomplex).hom r) cJ'
    exact ((congrArg
      (HomologicalComplex.homologyMap (chartComplexIso i V' R.cocomplex).hom r) h1).trans
        h2).trans
      (CochainComplex.extAddEquivHomologyOfResolution_extMk RV'.ι₀
        RV'.ι₀_comp_d RV'.exact_ι₀ RV'.cocomplex_exactAt_succ hPV' (chartCoyoneda i V')
        (chartCoyonedaCorep i V') f' hf' cG' hcG').symm
  change ((chartHomologyEquiv i V R r x).mapExactFunctor P_pb).comp
      (Ext.mk₀ ((restrictPullbackNatIso hV'V).hom.app ωP)) (add_zero r) =
    (Ext.mk₀ ((restrictPullbackNatIso hV'V).hom.app S)).comp
      (chartHomologyEquiv i V' R r (HomologicalComplex.homologyMap resMap r x)) (zero_add r)
  rw [he_eq, he'_eq]
  let α : (P_pb.mapHomologicalComplex _).obj RV.cocomplex ⟶ RV'.cocomplex :=
    (NatTrans.mapHomologicalComplex (restrictPullbackNatIso hV'V).hom _).app R.cocomplex
  have hcomm : P_pb.map RV.ι₀ ≫ α.f 0 =
      (restrictPullbackNatIso hV'V).hom.app ωP ≫ RV'.ι₀ := by
    rw [mapInjectiveResolution_ι₀ (Scheme.Modules.restrictFunctor (affOf V).fromSpec) R,
      mapInjectiveResolution_ι₀ (Scheme.Modules.restrictFunctor (affOf V').fromSpec) R]
    exact (restrictPullbackNatIso hV'V).hom.naturality R.ι₀
  have _ : Mono (P_pb.map RV.ι₀) := Functor.map_mono P_pb RV.ι₀
  have hmap := extMk_mapExactFunctor P_pb RV.cocomplex RV.ι₀ RV.ι₀_comp_d RV.exact_ι₀
    RV.cocomplex_exactAt_succ f hf
  dsimp only at hmap; rw [hmap]
  have hcomp := CochainComplex.extMk_comp_mk₀ (P_pb.map RV.ι₀)
    (by
      change P_pb.map RV.ι₀ ≫ P_pb.map (RV.cocomplex.d 0 1) = 0
      rw [← P_pb.map_comp, RV.ι₀_comp_d, P_pb.map_zero])
    (RV.exact_ι₀.map P_pb)
    (fun j ↦ map_exactAt P_pb RV.cocomplex (RV.cocomplex_exactAt_succ j))
    RV'.ι₀ RV'.ι₀_comp_d RV'.exact_ι₀ RV'.cocomplex_exactAt_succ hcomm (P_pb.map f)
    (by
      change P_pb.map f ≫ P_pb.map (RV.cocomplex.d r (r + 1)) = 0
      rw [← P_pb.map_comp, hf, P_pb.map_zero])
  rw [hcomp, CochainComplex.mk₀_comp_extMk RV'.ι₀ RV'.ι₀_comp_d RV'.exact_ι₀
    RV'.cocomplex_exactAt_succ f' hf' ((restrictPullbackNatIso hV'V).hom.app S)]
  congr 1
  have hfeq : f' = (restrictPullbackNatIso hV'V).inv.app S ≫ P_pb.map f ≫ α.f r := hf'_eq
  rw [hfeq, Iso.hom_inv_id_app_assoc]

/-! ### 2. Stage 1: Exactness of `(closedShriekZero i)(R)` in Degrees `< c` -/

private theorem shriekResolution_exactAt_low (hcd : c + d = N)
    (R : InjectiveResolution (let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
      (canonicalSheaf k P).obj)) :
    let J := ((closedShriekZero i).mapHomologicalComplex _).obj R.cocomplex
    ∀ r < c, J.ExactAt r := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
  intro J r hr
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    have hlow : ∀ m < r, J.ExactAt m := fun m hm ↦ ih m hm (hm.trans hr)
    have hI : ∀ n, Injective (J.X n) := fun n ↦
      (closedShriekZero i).injective_obj (R.cocomplex.X n)
    refine HomologicalComplex.exactAt_iff_isZero_homology J r |>.mpr ?_
    apply isZero_of_regularChart_subsingleton (k := k) i c d N hcd
    intro C
    let eH : ((evalAb X (i ⁻¹ᵁ C.V.1)).obj (J.homology r)) ≅
        (((evalAb X (i ⁻¹ᵁ C.V.1)).mapHomologicalComplex _).obj J).homology r :=
      exactAtLowMapHomologyIso (evalAb X (i ⁻¹ᵁ C.V.1)) J hI hlow
    have _ : Subsingleton (Ext.{u}
        (((Scheme.Modules.pushforward i).obj (structureModule X)).restrict (affOf C.V).fromSpec)
        ((canonicalSheaf k P).obj.restrict (affOf C.V).fromSpec) r) :=
      regularChart_ext_subsingleton C (Nat.ne_of_lt hr)
    exact (eH.addCommGroupIsoToAddEquiv.trans
      (chartHomologyEquiv i C.V R r)).toEquiv.subsingleton

/-! ### 3. Stage 2: Gluing `ω_X ≅ H^c((closedShriekZero i)(R))` -/

private def chartSectionEquivOfV (hcd : c + d = N)
    (R : InjectiveResolution (let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
      (canonicalSheaf k P).obj))
    (V : P.affineOpens) :
    let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
    Γ((((closedShriekZero i).mapHomologicalComplex _).obj R.cocomplex).homology c,
        i ⁻¹ᵁ V.1) ≃+
      Ext.{u}
        (((Scheme.Modules.pushforward i).obj (structureModule X)).restrict (affOf V).fromSpec)
        ((canonicalSheaf k P).obj.restrict (affOf V).fromSpec) c :=
  let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
  let J := ((closedShriekZero i).mapHomologicalComplex _).obj R.cocomplex
  have hI : ∀ n, Injective (J.X n) := fun n ↦
    (closedShriekZero i).injective_obj (R.cocomplex.X n)
  have hlow : ∀ m < c, J.ExactAt m := shriekResolution_exactAt_low i c d N hcd R
  let eH := exactAtLowMapHomologyIso (evalAb X (i ⁻¹ᵁ V.1)) J hI hlow
  eH.addCommGroupIsoToAddEquiv.trans (chartHomologyEquiv i V R c)

private lemma chartSectionEquivOfV_res (hcd : c + d = N)
    (R : InjectiveResolution (let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
      (canonicalSheaf k P).obj))
    {V V' : P.affineOpens} (hV'V : V'.1 ≤ V.1)
    (s : Γ((((closedShriekZero i).mapHomologicalComplex _).obj R.cocomplex).homology c,
      i ⁻¹ᵁ V.1)) :
    let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
    let φ := P.presheaf.map (homOfLE hV'V).op
    let _ : IsOpenImmersion (Spec.map φ) :=
      (affOf V).isOpenImmersion_SpecMap_presheaf_map (affOf V') (homOfLE hV'V).op
    let _ : PreservesLimits (Scheme.Modules.pullback (Spec.map φ)) :=
      (Spec.map φ).preservesLimits_pullback_of_isOpenImmersion
    let _ : PreservesFiniteLimits (Scheme.Modules.pullback (Spec.map φ)) :=
      PreservesLimits.preservesFiniteLimits _
    have hU'U : i ⁻¹ᵁ V'.1 ≤ i ⁻¹ᵁ V.1 := Scheme.Hom.preimage_mono i hV'V
    ((chartSectionEquivOfV i c d N hcd R V s).mapExactFunctor
          (Scheme.Modules.pullback (Spec.map φ))).comp
        (Ext.mk₀ ((restrictPullbackNatIso hV'V).hom.app (canonicalSheaf k P).obj)) (add_zero c) =
      (Ext.mk₀ ((restrictPullbackNatIso hV'V).hom.app
          ((Scheme.Modules.pushforward i).obj (structureModule X)))).comp
        (chartSectionEquivOfV i c d N hcd R V'
          (((((closedShriekZero i).mapHomologicalComplex _).obj R.cocomplex).homology
            c).presheaf.map (homOfLE hU'U).op s))
        (zero_add c) := by
  dsimp only
  let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
  let φ := P.presheaf.map (homOfLE hV'V).op
  have _ : IsOpenImmersion (Spec.map φ) :=
    (affOf V).isOpenImmersion_SpecMap_presheaf_map (affOf V') (homOfLE hV'V).op
  have _ : PreservesLimits (Scheme.Modules.pullback (Spec.map φ)) :=
    (Spec.map φ).preservesLimits_pullback_of_isOpenImmersion
  have _ : PreservesFiniteLimits (Scheme.Modules.pullback (Spec.map φ)) :=
    PreservesLimits.preservesFiniteLimits _
  have hU'U : i ⁻¹ᵁ V'.1 ≤ i ⁻¹ᵁ V.1 := Scheme.Hom.preimage_mono i hV'V
  let J := ((closedShriekZero i).mapHomologicalComplex _).obj R.cocomplex
  have hI : ∀ n, Injective (J.X n) := fun n ↦
    (closedShriekZero i).injective_obj (R.cocomplex.X n)
  have hlow : ∀ m < c, J.ExactAt m := shriekResolution_exactAt_low i c d N hcd R
  let eH := exactAtLowMapHomologyIso (evalAb X (i ⁻¹ᵁ V.1)) J hI hlow
  let eH' := exactAtLowMapHomologyIso (evalAb X (i ⁻¹ᵁ V'.1)) J hI hlow
  have hres := chartHomologyEquiv_res i hV'V R c (eH.hom s)
  dsimp only at hres
  have hnat : eH'.hom ((evalAbRes X hU'U).app (J.homology c) s) =
      HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex (evalAbRes X hU'U) _).app J) c (eH.hom s) :=
    ConcreteCategory.congr_hom
      (exactAtLowMapHomologyIso_naturality (evalAbRes X hU'U) J hI hlow) s
  exact hres.trans (congrArg
    (fun z ↦ (Ext.mk₀ ((restrictPullbackNatIso hV'V).hom.app
      ((Scheme.Modules.pushforward i).obj (structureModule X)))).comp
      (chartHomologyEquiv i V' R c z) (zero_add c)) hnat.symm)

private def chartSectionEquiv (hcd : c + d = N)
    (R : InjectiveResolution (let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
      (canonicalSheaf k P).obj))
    (C : RegularChart k i c d N) :
    let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    Γ((canonicalSheaf k X).obj, i ⁻¹ᵁ C.V.1) ≃+
      Γ((((closedShriekZero i).mapHomologicalComplex _).obj R.cocomplex).homology c,
        i ⁻¹ᵁ C.V.1) :=
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
  (regularChartExtEquiv C).trans (chartSectionEquivOfV i c d N hcd R C.V).symm

private lemma chartSectionEquiv_indep (hcd : c + d = N)
    (R : InjectiveResolution (let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
      (canonicalSheaf k P).obj))
    (C₁ C₂ : RegularChart k i c d N) (hV : C₁.V = C₂.V) :
    HEq (chartSectionEquiv i c d N hcd R C₁) (chartSectionEquiv i c d N hcd R C₂) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
  cases C₁ with | mk V₁ hStdP₁ hStdX₁ f₁ hf₁ hI₁ hcd₁ =>
  cases C₂ with | mk V₂ hStdP₂ hStdX₂ f₂ hf₂ hI₂ hcd₂ =>
  dsimp only at hV; subst hV
  have heq := eq_of_heq (regularChartExtEquiv_indep
    (⟨V₁, hStdP₁, hStdX₁, f₁, hf₁, hI₁, hcd₁⟩ : RegularChart k i c d N)
    (⟨V₁, hStdP₂, hStdX₂, f₂, hf₂, hI₂, hcd₂⟩ : RegularChart k i c d N) rfl)
  exact heq_of_eq
    (congrArg (fun e ↦ e.trans (chartSectionEquivOfV i c d N hcd R V₁).symm) heq)

private lemma chartSectionEquiv_smul (hcd : c + d = N)
    (R : InjectiveResolution (let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
      (canonicalSheaf k P).obj))
    (C : RegularChart k i c d N) (a : Γ(X, i ⁻¹ᵁ C.V.1))
    (ω : let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
      Γ((canonicalSheaf k X).obj, i ⁻¹ᵁ C.V.1)) :
    let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    chartSectionEquiv i c d N hcd R C (a • ω) =
      a • chartSectionEquiv i c d N hcd R C ω := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
  obtain ⟨r, rfl⟩ := i.app_surjective C.V.1 (affOf C.V) a
  let J := ((closedShriekZero i).mapHomologicalComplex _).obj R.cocomplex
  have hI : ∀ n, Injective (J.X n) := fun n ↦
    (closedShriekZero i).injective_obj (R.cocomplex.X n)
  have hlow : ∀ m < c, J.ExactAt m := shriekResolution_exactAt_low i c d N hcd R
  let eH := exactAtLowMapHomologyIso (evalAb X (i ⁻¹ᵁ C.V.1)) J hI hlow
  let E := chartSectionEquivOfV i c d N hcd R C.V
  apply E.injective
  have hL : E (chartSectionEquiv i c d N hcd R C ((i.app C.V.1 r) • ω)) =
      regularChartExtEquiv C ((i.app C.V.1 r) • ω) := E.apply_symm_apply _
  have hR0 : E (chartSectionEquiv i c d N hcd R C ω) = regularChartExtEquiv C ω :=
    E.apply_symm_apply _
  rw [hL, regularChartExtEquiv_smul C r ω, ← hR0]
  let sm := evalAbSmul X (i ⁻¹ᵁ C.V.1) (i.app C.V.1 r)
  let s : (evalAb X (i ⁻¹ᵁ C.V.1)).obj (J.homology c) :=
    chartSectionEquiv i c d N hcd R C ω
  symm
  have hnat : eH.hom (sm.app (J.homology c) s) =
      HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex sm _).app J) c (eH.hom s) :=
    ConcreteCategory.congr_hom (exactAtLowMapHomologyIso_naturality sm J hI hlow) s
  exact (congrArg (chartHomologyEquiv i C.V R c) hnat).trans
    (chartHomologyEquiv_smul i C.V R c r (eH.hom s))

private lemma ext_precomp_iso_inj {C : Type*} [Category C] [Abelian C] [HasExt.{u} C]
    {A B Y : C} (e : A ≅ B) {n : ℕ} :
    Function.Injective (fun x : Ext.{u} B Y n ↦ (Ext.mk₀ e.hom).comp x (zero_add n)) := by
  intro a b hab
  have h1 := congrArg (fun z ↦ (Ext.mk₀ e.inv).comp z (zero_add n)) hab
  dsimp only at h1
  rw [← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (zero_add n),
    ← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (zero_add n),
    Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.mk₀_id_comp, Ext.mk₀_id_comp] at h1
  exact h1

private lemma regularChartExtEquiv_basicOpen_cancel (C : RegularChart k i c d N) (g : Γ(P, C.V.1))
    (ω : let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
      Γ((canonicalSheaf k X).obj, i ⁻¹ᵁ C.V.1)) :
    let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
    let C' := C.basicOpen g
    have hV'V : C'.V.1 ≤ C.V.1 := P.basicOpen_le g
    let φ := P.presheaf.map (homOfLE hV'V).op
    let _ : IsOpenImmersion (Spec.map φ) :=
      (affOf C.V).isOpenImmersion_SpecMap_presheaf_map (affOf C'.V) (homOfLE hV'V).op
    let _ : PreservesLimits (Scheme.Modules.pullback (Spec.map φ)) :=
      (Spec.map φ).preservesLimits_pullback_of_isOpenImmersion
    let _ : PreservesFiniteLimits (Scheme.Modules.pullback (Spec.map φ)) :=
      PreservesLimits.preservesFiniteLimits _
    ∀ (x y : Ext.{u}
        (((Scheme.Modules.pushforward i).obj (structureModule X)).restrict (affOf C'.V).fromSpec)
        ((canonicalSheaf k P).obj.restrict (affOf C'.V).fromSpec) c)
      (z : Ext.{u}
        (((Scheme.Modules.pushforward i).obj (structureModule X)).restrict (affOf C.V).fromSpec)
        ((canonicalSheaf k P).obj.restrict (affOf C.V).fromSpec) c),
      x = regularChartExtEquiv C'
          ((canonicalSheaf k X).obj.presheaf.map
            (homOfLE (Scheme.Hom.preimage_mono i hV'V)).op ω) →
      z = regularChartExtEquiv C ω →
      (z.mapExactFunctor (Scheme.Modules.pullback (Spec.map φ))).comp
        (Ext.mk₀ ((restrictPullbackNatIso hV'V).hom.app (canonicalSheaf k P).obj)) (add_zero c) =
        (Ext.mk₀ ((restrictPullbackNatIso hV'V).hom.app
          ((Scheme.Modules.pushforward i).obj (structureModule X)))).comp y (zero_add c) →
      x = y :=
  fun _ _ _ hx hz hres ↦ by
    subst hx; subst hz
    exact ext_precomp_iso_inj
      ((restrictPullbackNatIso _).app ((Scheme.Modules.pushforward i).obj (structureModule X)))
      ((regularChartExtEquiv_basicOpen C g ω).symm.trans hres)

private lemma chartSectionEquiv_basicOpen (hcd : c + d = N)
    (R : InjectiveResolution (let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
      (canonicalSheaf k P).obj))
    (C : RegularChart k i c d N) (g : Γ(P, C.V.1))
    (ω : let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
      Γ((canonicalSheaf k X).obj, i ⁻¹ᵁ C.V.1)) :
    let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    let C' := C.basicOpen g
    have hV'V : C'.V.1 ≤ C.V.1 := P.basicOpen_le g
    have hU'U : i ⁻¹ᵁ C'.V.1 ≤ i ⁻¹ᵁ C.V.1 := Scheme.Hom.preimage_mono i hV'V
    chartSectionEquiv i c d N hcd R C'
        ((canonicalSheaf k X).obj.presheaf.map (homOfLE hU'U).op ω) =
      ((((closedShriekZero i).mapHomologicalComplex _).obj R.cocomplex).homology c).presheaf.map
        (homOfLE hU'U).op (chartSectionEquiv i c d N hcd R C ω) :=
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
  (chartSectionEquivOfV i c d N hcd R (C.basicOpen g).V).injective <|
    regularChartExtEquiv_basicOpen_cancel i c d N C g ω _ _ _
      ((chartSectionEquivOfV i c d N hcd R (C.basicOpen g).V).apply_symm_apply _)
      ((chartSectionEquivOfV i c d N hcd R C.V).apply_symm_apply _)
      (chartSectionEquivOfV_res i c d N hcd R (P.basicOpen_le g)
        (chartSectionEquiv i c d N hcd R C ω))

private lemma chartSectionEquiv_overlap (hcd : c + d = N)
    (R : InjectiveResolution (let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
      (canonicalSheaf k P).obj))
    (C₁ C₂ : RegularChart k i c d N)
    (ω₁ : let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
      Γ((canonicalSheaf k X).obj, i ⁻¹ᵁ C₁.V.1))
    (ω₂ : let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
      Γ((canonicalSheaf k X).obj, i ⁻¹ᵁ C₂.V.1))
    (hω : let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
      (canonicalSheaf k X).obj.presheaf.map
          (homOfLE (inf_le_left : i ⁻¹ᵁ C₁.V.1 ⊓ i ⁻¹ᵁ C₂.V.1 ≤ _)).op ω₁ =
        (canonicalSheaf k X).obj.presheaf.map
          (homOfLE (inf_le_right : i ⁻¹ᵁ C₁.V.1 ⊓ i ⁻¹ᵁ C₂.V.1 ≤ _)).op ω₂) :
    let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    let H := (((closedShriekZero i).mapHomologicalComplex _).obj R.cocomplex).homology c
    H.presheaf.map (homOfLE (inf_le_left : i ⁻¹ᵁ C₁.V.1 ⊓ i ⁻¹ᵁ C₂.V.1 ≤ _)).op
        (chartSectionEquiv i c d N hcd R C₁ ω₁) =
      H.presheaf.map (homOfLE (inf_le_right : i ⁻¹ᵁ C₁.V.1 ⊓ i ⁻¹ᵁ C₂.V.1 ≤ _)).op
        (chartSectionEquiv i c d N hcd R C₂ ω₂) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
  let H := (((closedShriekZero i).mapHomologicalComplex _).obj R.cocomplex).homology c
  let W := i ⁻¹ᵁ C₁.V.1 ⊓ i ⁻¹ᵁ C₂.V.1
  let F : TopCat.Sheaf AddCommGrpCat X := (SheafOfModules.toSheaf X.ringCatSheaf).obj H
  let ι := { p : Γ(P, C₁.V.1) × Γ(P, C₂.V.1) // P.basicOpen p.1 = P.basicOpen p.2 }
  let cov : ι → Opens X := fun p ↦ i ⁻¹ᵁ P.basicOpen p.1.1
  have hle₁ : ∀ p : ι, cov p ≤ W := fun p ↦
    le_inf (Scheme.Hom.preimage_mono i (P.basicOpen_le p.1.1))
      (by
        change i ⁻¹ᵁ P.basicOpen p.1.1 ≤ i ⁻¹ᵁ C₂.V.1
        rw [p.2]
        exact Scheme.Hom.preimage_mono i (P.basicOpen_le p.1.2))
  have hcov : W ≤ iSup cov := by
    intro x ⟨hx₁, hx₂⟩
    obtain ⟨g₁, g₂, heq, hmem⟩ :=
      exists_basicOpen_le_affine_inter (affOf C₁.V) (affOf C₂.V) (i x) ⟨hx₁, hx₂⟩
    exact Opens.mem_iSup.mpr ⟨⟨⟨g₁, g₂⟩, heq⟩, hmem⟩
  refine F.eq_of_locally_eq' cov W (fun p ↦ homOfLE (hle₁ p)) hcov _ _
    fun ⟨⟨g₁, g₂⟩, heq⟩ ↦ ?_
  let C₁' := C₁.basicOpen g₁
  let C₂' := C₂.basicOpen g₂
  have hV₁ : C₁'.V.1 ≤ C₁.V.1 := P.basicOpen_le g₁
  have hV₂ : C₂'.V.1 ≤ C₂.V.1 := P.basicOpen_le g₂
  have hU₁ : i ⁻¹ᵁ C₁'.V.1 ≤ i ⁻¹ᵁ C₁.V.1 := Scheme.Hom.preimage_mono i hV₁
  have hU₂ : i ⁻¹ᵁ C₂'.V.1 ≤ i ⁻¹ᵁ C₂.V.1 := Scheme.Hom.preimage_mono i hV₂
  have hVeq : C₁'.V = C₂'.V := Subtype.ext heq
  have hUeq : i ⁻¹ᵁ C₁'.V.1 = i ⁻¹ᵁ C₂'.V.1 :=
    congrArg (fun V : P.affineOpens ↦ i ⁻¹ᵁ V.1) hVeq
  change H.presheaf.map (homOfLE _).op (H.presheaf.map (homOfLE _).op _) =
    H.presheaf.map (homOfLE _).op (H.presheaf.map (homOfLE _).op _)
  have hcomp₁ :
      H.presheaf.map (homOfLE (hle₁ ⟨⟨g₁, g₂⟩, heq⟩)).op
          (H.presheaf.map (homOfLE (inf_le_left : W ≤ i ⁻¹ᵁ C₁.V.1)).op
            (chartSectionEquiv i c d N hcd R C₁ ω₁)) =
        H.presheaf.map (homOfLE hU₁).op
          (chartSectionEquiv i c d N hcd R C₁ ω₁) := by
    rw [← ConcreteCategory.comp_apply, ← H.presheaf.map_comp]
    rfl
  have hcomp₂ :
      H.presheaf.map (homOfLE (hle₁ ⟨⟨g₁, g₂⟩, heq⟩)).op
          (H.presheaf.map (homOfLE (inf_le_right : W ≤ i ⁻¹ᵁ C₂.V.1)).op
            (chartSectionEquiv i c d N hcd R C₂ ω₂)) =
        H.presheaf.map (eqToHom hUeq).op
          (H.presheaf.map (homOfLE hU₂).op
            (chartSectionEquiv i c d N hcd R C₂ ω₂)) := by
    rw [← ConcreteCategory.comp_apply, ← H.presheaf.map_comp,
      ← ConcreteCategory.comp_apply, ← H.presheaf.map_comp]
    rfl
  have hb₁ : chartSectionEquiv i c d N hcd R C₁'
      ((canonicalSheaf k X).obj.presheaf.map (homOfLE hU₁).op ω₁) =
      H.presheaf.map (homOfLE hU₁).op (chartSectionEquiv i c d N hcd R C₁ ω₁) :=
    chartSectionEquiv_basicOpen i c d N hcd R C₁ g₁ ω₁
  have hb₂ : chartSectionEquiv i c d N hcd R C₂'
      ((canonicalSheaf k X).obj.presheaf.map (homOfLE hU₂).op ω₂) =
      H.presheaf.map (homOfLE hU₂).op (chartSectionEquiv i c d N hcd R C₂ ω₂) :=
    chartSectionEquiv_basicOpen i c d N hcd R C₂ g₂ ω₂
  rw [hcomp₁, hcomp₂, ← hb₁, ← hb₂]
  have hind := chartSectionEquiv_indep i c d N hcd R C₁' C₂' hVeq
  have hωeq :
      (canonicalSheaf k X).obj.presheaf.map (homOfLE hU₁).op ω₁ =
        (canonicalSheaf k X).obj.presheaf.map (eqToHom hUeq).op
          ((canonicalSheaf k X).obj.presheaf.map (homOfLE hU₂).op ω₂) := by
    have h1 := congrArg ((canonicalSheaf k X).obj.presheaf.map
      (homOfLE (hle₁ ⟨⟨g₁, g₂⟩, heq⟩)).op) hω
    rw [← ConcreteCategory.comp_apply, ← (canonicalSheaf k X).obj.presheaf.map_comp,
      ← ConcreteCategory.comp_apply, ← (canonicalSheaf k X).obj.presheaf.map_comp] at h1
    refine h1.trans ?_
    rw [← ConcreteCategory.comp_apply, ← (canonicalSheaf k X).obj.presheaf.map_comp]
    rfl
  have haux : ∀ (D₁ D₂ : RegularChart k i c d N) (hD : D₁.V = D₂.V)
      (hE : HEq (chartSectionEquiv i c d N hcd R D₁) (chartSectionEquiv i c d N hcd R D₂))
      (s₁ : Γ((canonicalSheaf k X).obj, i ⁻¹ᵁ D₁.V.1))
      (s₂ : Γ((canonicalSheaf k X).obj, i ⁻¹ᵁ D₂.V.1))
      (hs : s₁ = (canonicalSheaf k X).obj.presheaf.map
        (eqToHom (congrArg (fun V : P.affineOpens ↦ i ⁻¹ᵁ V.1) hD)).op s₂),
      chartSectionEquiv i c d N hcd R D₁ s₁ =
        H.presheaf.map (eqToHom (congrArg (fun V : P.affineOpens ↦ i ⁻¹ᵁ V.1) hD)).op
          (chartSectionEquiv i c d N hcd R D₂ s₂) := by
    intro D₁ D₂ hD hE s₁ s₂ hs
    cases D₁ with | mk V₁ a₁ b₁ f₁ hf₁ hI₁ hcd₁ =>
    cases D₂ with | mk V₂ a₂ b₂ f₂ hf₂ hI₂ hcd₂ =>
    dsimp only at hD
    subst hD
    simp only [eqToHom_refl, op_id, CategoryTheory.Functor.map_id,
      ConcreteCategory.id_apply] at hs ⊢
    rw [hs, eq_of_heq hE]
  exact haux C₁' C₂' hVeq hind _ _ hωeq

private lemma canonicalGluing (hcd : c + d = N)
    (R : InjectiveResolution (let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
      (canonicalSheaf k P).obj))
    (U : X.Opens)
    (s : let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
      Γ((canonicalSheaf k X).obj, U)) :
    let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    let H := (((closedShriekZero i).mapHomologicalComplex _).obj R.cocomplex).homology c
    ∃! t : Γ(H, U), ∀ (C : RegularChart k i c d N) (hCU : i ⁻¹ᵁ C.V.1 ≤ U),
      H.presheaf.map (homOfLE hCU).op t =
        chartSectionEquiv i c d N hcd R C
          ((canonicalSheaf k X).obj.presheaf.map (homOfLE hCU).op s) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
  let ωX := (canonicalSheaf k X).obj
  let H := (((closedShriekZero i).mapHomologicalComplex _).obj R.cocomplex).homology c
  let F : TopCat.Sheaf AddCommGrpCat X := (SheafOfModules.toSheaf X.ringCatSheaf).obj H
  let ι := { C : RegularChart k i c d N // i ⁻¹ᵁ C.V.1 ≤ U }
  let cov : ι → Opens X := fun p ↦ i ⁻¹ᵁ p.1.V.1
  have hcov : U ≤ iSup cov := by
    intro x hx
    obtain ⟨C, hxC, hCU⟩ := exists_regularChart_le (k := k) i c d N hcd U hx
    exact Opens.mem_iSup.mpr ⟨⟨C, hCU⟩, hxC⟩
  let sf : ∀ p : ι, Γ(H, cov p) := fun p ↦
    chartSectionEquiv i c d N hcd R p.1 (ωX.presheaf.map (homOfLE p.2).op s)
  have hcompat : TopCat.Presheaf.IsCompatible F.1 cov sf := by
    intro p q
    refine chartSectionEquiv_overlap i c d N hcd R p.1 q.1 _ _ ?_
    dsimp only [ωX]
    rw [← ConcreteCategory.comp_apply, ← (canonicalSheaf k X).obj.presheaf.map_comp,
      ← ConcreteCategory.comp_apply, ← (canonicalSheaf k X).obj.presheaf.map_comp]
    rfl
  obtain ⟨t, ht, huniq⟩ :=
    F.existsUnique_gluing' cov U (fun p ↦ homOfLE p.2) hcov sf hcompat
  exact ⟨t, fun C hCU ↦ ht ⟨C, hCU⟩, fun t' ht' ↦ huniq t' fun p ↦ ht' p.1 p.2⟩

private def canonicalToHomology (hcd : c + d = N)
    (R : InjectiveResolution (let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
      (canonicalSheaf k P).obj)) :
    let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    (canonicalSheaf k X).obj ⟶
      (((closedShriekZero i).mapHomologicalComplex _).obj R.cocomplex).homology c := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
  let ωX : X.Modules := (canonicalSheaf k X).obj
  let H : X.Modules :=
    (((closedShriekZero i).mapHomologicalComplex _).obj R.cocomplex).homology c
  let toFun (U : X.Opens) (s : Γ(ωX, U)) : Γ(H, U) :=
    (canonicalGluing i c d N hcd R U s).choose
  have hspec (U : X.Opens) (s : Γ(ωX, U)) (C : RegularChart k i c d N)
      (hCU : i ⁻¹ᵁ C.V.1 ≤ U) :
      H.presheaf.map (homOfLE hCU).op (toFun U s) =
        chartSectionEquiv i c d N hcd R C (ωX.presheaf.map (homOfLE hCU).op s) :=
    (canonicalGluing i c d N hcd R U s).choose_spec.1 C hCU
  have hadd (U : X.Opens) (s₁ s₂ : Γ(ωX, U)) :
      toFun U (s₁ + s₂) = toFun U s₁ + toFun U s₂ := by
    apply eq_of_locally_eq_regularChart (k := k) i c d N hcd H U
    intro C hCU
    rw [hspec U (s₁ + s₂) C hCU, map_add, map_add, ← hspec U s₁ C hCU,
      ← hspec U s₂ C hCU, ← map_add]
  have hsmul (U : X.Opens) (a : Γ(X, U)) (s : Γ(ωX, U)) :
      toFun U (a • s) = a • toFun U s := by
    apply eq_of_locally_eq_regularChart (k := k) i c d N hcd H U
    intro C hCU
    rw [hspec U (a • s) C hCU, Scheme.Modules.map_smul, chartSectionEquiv_smul,
      ← hspec U s C hCU, ← Scheme.Modules.map_smul]
  have hnat {U V : X.Opens} (h : V ≤ U) (s : Γ(ωX, U)) :
      toFun V (ωX.presheaf.map (homOfLE h).op s) =
        H.presheaf.map (homOfLE h).op (toFun U s) := by
    apply eq_of_locally_eq_regularChart (k := k) i c d N hcd H V
    intro C hCV
    have hCU : i ⁻¹ᵁ C.V.1 ≤ U := hCV.trans h
    rw [hspec V _ C hCV, ← ConcreteCategory.comp_apply, ← ωX.presheaf.map_comp,
      ← ConcreteCategory.comp_apply, ← H.presheaf.map_comp]
    exact (hspec U s C hCU).symm
  refine ⟨{
    app := fun U ↦ ModuleCat.ofHom
      { toFun := toFun U.unop
        map_add' := fun s₁ s₂ ↦ hadd U.unop s₁ s₂
        map_smul' := fun a s ↦ hsmul U.unop a s }
    naturality := fun {U V} f ↦ by
      ext s
      exact hnat (leOfHom f.unop) s }⟩

private lemma canonicalToHomology_app_chart (hcd : c + d = N)
    (R : InjectiveResolution (let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
      (canonicalSheaf k P).obj))
    (C : RegularChart k i c d N)
    (ω : let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
      Γ((canonicalSheaf k X).obj, i ⁻¹ᵁ C.V.1)) :
    let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    (canonicalToHomology i c d N hcd R).app (i ⁻¹ᵁ C.V.1) ω =
      chartSectionEquiv i c d N hcd R C ω := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
  let H : X.Modules :=
    (((closedShriekZero i).mapHomologicalComplex _).obj R.cocomplex).homology c
  have h1 : H.presheaf.map (homOfLE le_rfl).op
        ((canonicalToHomology i c d N hcd R).app (i ⁻¹ᵁ C.V.1) ω) =
      chartSectionEquiv i c d N hcd R C
        ((canonicalSheaf k X).obj.presheaf.map (homOfLE le_rfl).op ω) :=
    (canonicalGluing i c d N hcd R (i ⁻¹ᵁ C.V.1) ω).choose_spec.1 C le_rfl
  simpa only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id,
    ConcreteCategory.id_apply] using h1

private lemma isIso_canonicalToHomology (hcd : c + d = N)
    (R : InjectiveResolution (let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
      (canonicalSheaf k P).obj)) :
    let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    IsIso (canonicalToHomology i c d N hcd R) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
  let φ := canonicalToHomology i c d N hcd R
  let ωX : X.Modules := (canonicalSheaf k X).obj
  let H : X.Modules :=
    (((closedShriekZero i).mapHomologicalComplex _).obj R.cocomplex).homology c
  have hφ_nat {U₁ U₂ : X.Opens} (h : U₂ ≤ U₁) (x : Γ(ωX, U₁)) :
      φ.app U₂ (ωX.presheaf.map (homOfLE h).op x) =
        H.presheaf.map (homOfLE h).op (φ.app U₁ x) :=
    PresheafOfModules.naturality_apply φ.val (homOfLE h).op x
  have hbij : ∀ U : X.Opens, Function.Bijective (φ.app U) := fun U ↦ by
    refine ⟨fun s₁ s₂ h ↦ ?_, fun t ↦ ?_⟩
    · apply eq_of_locally_eq_regularChart (k := k) i c d N hcd ωX U
      intro C hCU
      apply (chartSectionEquiv i c d N hcd R C).injective
      rw [← canonicalToHomology_app_chart, ← canonicalToHomology_app_chart,
        hφ_nat hCU s₁, hφ_nat hCU s₂, h]
    · let ι := { C : RegularChart k i c d N // i ⁻¹ᵁ C.V.1 ≤ U }
      let cov : ι → Opens X := fun p ↦ i ⁻¹ᵁ p.1.V.1
      have hcov : U ≤ iSup cov := by
        intro x hx
        obtain ⟨C, hxC, hCU⟩ := exists_regularChart_le (k := k) i c d N hcd U hx
        exact Opens.mem_iSup.mpr ⟨⟨C, hCU⟩, hxC⟩
      let sf : ∀ p : ι, Γ(ωX, cov p) := fun p ↦
        (chartSectionEquiv i c d N hcd R p.1).symm (H.presheaf.map (homOfLE p.2).op t)
      let Fω : TopCat.Sheaf AddCommGrpCat X := (SheafOfModules.toSheaf X.ringCatSheaf).obj ωX
      have hcompat : TopCat.Presheaf.IsCompatible Fω.1 cov sf := by
        intro p q
        change ωX.presheaf.map (homOfLE (inf_le_left : cov p ⊓ cov q ≤ cov p)).op (sf p) =
          ωX.presheaf.map (homOfLE (inf_le_right : cov p ⊓ cov q ≤ cov q)).op (sf q)
        apply eq_of_locally_eq_regularChart (k := k) i c d N hcd ωX (cov p ⊓ cov q)
        intro D hD
        apply (chartSectionEquiv i c d N hcd R D).injective
        rw [← canonicalToHomology_app_chart, ← canonicalToHomology_app_chart,
          hφ_nat hD, hφ_nat hD, hφ_nat inf_le_left, hφ_nat inf_le_right,
          canonicalToHomology_app_chart, canonicalToHomology_app_chart]
        dsimp only [sf]
        rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
          ← ConcreteCategory.comp_apply, ← H.presheaf.map_comp,
          ← ConcreteCategory.comp_apply, ← H.presheaf.map_comp,
          ← ConcreteCategory.comp_apply, ← H.presheaf.map_comp,
          ← ConcreteCategory.comp_apply, ← H.presheaf.map_comp]
        exact congrArg (fun f ↦ H.presheaf.map f t) (Subsingleton.elim _ _)
      obtain ⟨s, hs, _⟩ :=
        Fω.existsUnique_gluing' cov U (fun p ↦ homOfLE p.2) hcov sf hcompat
      let s' : Γ(ωX, U) := s
      refine ⟨s', ?_⟩
      apply eq_of_locally_eq_regularChart (k := k) i c d N hcd H U
      intro C hCU
      rw [← hφ_nat hCU s', canonicalToHomology_app_chart]
      have hsc : ωX.presheaf.map (homOfLE hCU).op s' = sf ⟨C, hCU⟩ := hs ⟨C, hCU⟩
      rw [hsc]
      exact (chartSectionEquiv i c d N hcd R C).apply_symm_apply _
  exact Scheme.Modules.Hom.isIso_iff_isIso_app.mpr fun U ↦
    (ConcreteCategory.isIso_iff_bijective (φ.app U)).mpr (hbij U)

private def canonicalIsoHomology (hcd : c + d = N)
    (R : InjectiveResolution (let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
      (canonicalSheaf k P).obj)) :
    let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    (canonicalSheaf k X).obj ≅
      (((closedShriekZero i).mapHomologicalComplex _).obj R.cocomplex).homology c :=
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  have _ : IsIso (canonicalToHomology i c d N hcd R) :=
    isIso_canonicalToHomology i c d N hcd R
  asIso (canonicalToHomology i c d N hcd R)

/-! ### 4. Stage 3: Truncated Complex `τ_{≥ c} J` and Higher Exactness -/

private def truncObj {C : Type*} [Category C] [Abelian C]
    (J : CochainComplex C ℕ) (c : ℕ) : ℕ → C
  | 0 => J.opcycles c
  | m + 1 => J.X (c + m + 1)

private def truncD {C : Type*} [Category C] [Abelian C]
    (J : CochainComplex C ℕ) (c : ℕ) :
    ∀ m, truncObj J c m ⟶ truncObj J c (m + 1)
  | 0 => J.fromOpcycles c (c + 1)
  | m + 1 => J.d (c + m + 1) (c + m + 2)

private lemma truncD_comp {C : Type*} [Category C] [Abelian C]
    (J : CochainComplex C ℕ) (c : ℕ) (m : ℕ) :
    truncD J c m ≫ truncD J c (m + 1) = 0 := by
  cases m with
  | zero =>
    change J.fromOpcycles c (c + 1) ≫ J.d (c + 1) (c + 2) = 0
    rw [← cancel_epi (J.pOpcycles c), comp_zero, ← Category.assoc,
      HomologicalComplex.p_fromOpcycles, HomologicalComplex.d_comp_d]
  | succ m =>
    exact J.d_comp_d (c + m + 1) (c + m + 2) (c + m + 3)

private def truncComplex {C : Type*} [Category C] [Abelian C]
    (J : CochainComplex C ℕ) (c : ℕ) : CochainComplex C ℕ :=
  CochainComplex.of (truncObj J c) (truncD J c) (truncD_comp J c)

private lemma truncComplex_d_zero {C : Type*} [Category C] [Abelian C]
    (J : CochainComplex C ℕ) (c : ℕ) :
    (truncComplex J c).d 0 1 = J.fromOpcycles c (c + 1) :=
  CochainComplex.of_d (truncObj J c) (truncD J c) 0

private lemma truncComplex_d_succ {C : Type*} [Category C] [Abelian C]
    (J : CochainComplex C ℕ) (c m : ℕ) :
    (truncComplex J c).d (m + 1) (m + 2) = J.d (c + m + 1) (c + m + 2) :=
  CochainComplex.of_d (truncObj J c) (truncD J c) (m + 1)

private lemma truncComplex_injective {C : Type*} [Category C] [Abelian C]
    (J : CochainComplex C ℕ) (hI : ∀ n, Injective (J.X n))
    (c : ℕ) (hlow : ∀ m < c, J.ExactAt m) (n : ℕ) :
    Injective ((truncComplex J c).X n) := by
  cases n with
  | zero => exact exactAt_low_injective_opcycles J hI hlow c le_rfl
  | succ m => exact hI (c + m + 1)

private lemma truncComplex_exactAt_succ_iff {C : Type*} [Category C] [Abelian C]
    (J : CochainComplex C ℕ) (c m : ℕ) :
    (truncComplex J c).ExactAt (m + 1) ↔ J.ExactAt (c + m + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ m (m + 1) (m + 2) (by simp) (by simp),
    HomologicalComplex.exactAt_iff' J (c + m) (c + m + 1) (c + m + 2) (by simp) (by simp)]
  cases m with
  | zero =>
    have hcomm₁ : J.pOpcycles c ≫ (truncComplex J c).d 0 1 =
        J.d c (c + 1) ≫ 𝟙 (J.X (c + 1)) := by
      have hd : (truncComplex J c).d 0 1 = J.fromOpcycles c (c + 1) :=
        truncComplex_d_zero J c
      exact (congrArg (J.pOpcycles c ≫ ·) hd).trans
        ((J.p_fromOpcycles c (c + 1)).trans (Category.comp_id _).symm)
    have hcomm₂ :
        𝟙 (J.X (c + 1)) ≫ (truncComplex J c).d 1 2 =
          J.d (c + 1) (c + 2) ≫ 𝟙 (J.X (c + 2)) := by
      have hd : (truncComplex J c).d 1 2 = J.d (c + 1) (c + 2) := truncComplex_d_succ J c 0
      exact (Category.id_comp _).trans (hd.trans (Category.comp_id _).symm)
    let φ : J.sc' c (c + 1) (c + 2) ⟶ (truncComplex J c).sc' 0 1 2 :=
      { τ₁ := J.pOpcycles c
        τ₂ := 𝟙 _
        τ₃ := 𝟙 _
        comm₁₂ := hcomm₁
        comm₂₃ := hcomm₂ }
    have _ : Epi φ.τ₁ := inferInstanceAs (Epi (J.pOpcycles c))
    have _ : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
    have _ : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 _))
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).symm
  | succ m =>
    let eSC : (truncComplex J c).sc' (m + 1) (m + 2) (m + 3) ≅
        J.sc' (c + (m + 1)) (c + (m + 1) + 1) (c + (m + 1) + 2) :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by
          change 𝟙 _ ≫ J.d (c + m + 1) (c + m + 2) =
            (truncComplex J c).d (m + 1) (m + 2) ≫ 𝟙 _
          exact (Category.id_comp _).trans
            ((truncComplex_d_succ J c m).symm.trans (Category.comp_id _).symm))
        (by
          change 𝟙 _ ≫ J.d (c + m + 2) (c + m + 3) =
            (truncComplex J c).d (m + 2) (m + 3) ≫ 𝟙 _
          exact (Category.id_comp _).trans
            ((truncComplex_d_succ J c (m + 1)).symm.trans (Category.comp_id _).symm))
    exact ShortComplex.exact_iff_of_iso eSC

private lemma shortExact_iCycles_cokernel {C : Type*} [Category C] [Abelian C]
    (T : CochainComplex C ℕ) (r : ℕ) :
    (ShortComplex.mk (T.iCycles r) (cokernel.π (T.iCycles r))
      (cokernel.condition _)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
    inferInstance inferInstance

private def cyclesQuotToNext {C : Type*} [Category C] [Abelian C]
    (T : CochainComplex C ℕ) (r : ℕ) :
    cokernel (T.iCycles r) ⟶ T.cycles (r + 1) :=
  cokernel.desc (T.iCycles r) (T.toCycles r (r + 1)) (by
    rw [← cancel_mono (T.iCycles (r + 1)), Category.assoc, zero_comp,
      HomologicalComplex.toCycles_i, HomologicalComplex.iCycles_d])

private lemma shortExact_cyclesQuot_homology {C : Type*} [Category C] [Abelian C]
    (T : CochainComplex C ℕ) (r : ℕ) :
    (ShortComplex.mk (cyclesQuotToNext T r) (T.homologyπ (r + 1)) (by
      rw [← cancel_epi (cokernel.π (T.iCycles r)), comp_zero, ← Category.assoc,
        cyclesQuotToNext, cokernel.π_desc,
        HomologicalComplex.toCycles_comp_homologyπ])).ShortExact := by
  have hmono : Mono (cyclesQuotToNext T r) := by
    have hcomp : cyclesQuotToNext T r ≫ T.iCycles (r + 1) =
        cokernel.desc (T.iCycles r) (T.d r (r + 1)) (T.iCycles_d r (r + 1)) := by
      apply coequalizer.hom_ext
      simp [cyclesQuotToNext, HomologicalComplex.toCycles_i]
    have hmono_d :
        Mono (cokernel.desc (T.iCycles r) (T.d r (r + 1)) (T.iCycles_d r (r + 1))) := by
      let f := T.d r (r + 1)
      have hker := T.cyclesIsKernel r (r + 1) (by simp)
      have heK : kernel.lift f (T.iCycles r) (T.iCycles_d r (r + 1)) ≫ kernel.ι f =
          T.iCycles r := kernel.lift_ι _ _ _
      have heK' : hker.lift (KernelFork.ofι (kernel.ι f) (kernel.condition f)) ≫
          T.iCycles r = kernel.ι f := hker.fac _ WalkingParallelPair.zero
      let eC : cokernel (T.iCycles r) ≅ Abelian.coimage f :=
        { hom := cokernel.desc (T.iCycles r) (Abelian.coimage.π f)
            (by rw [← heK, Category.assoc, cokernel.condition, comp_zero])
          inv := cokernel.desc (kernel.ι f) (cokernel.π (T.iCycles r))
            (by rw [← heK', Category.assoc, cokernel.condition, comp_zero])
          hom_inv_id := by apply coequalizer.hom_ext; simp
          inv_hom_id := by apply coequalizer.hom_ext; simp }
      have hfac : cokernel.desc (T.iCycles r) f (T.iCycles_d r (r + 1)) =
          eC.hom ≫ Abelian.coimageImageComparison f ≫ Abelian.image.ι f := by
        apply coequalizer.hom_ext
        simp [eC, Abelian.coimage_image_factorisation]
      rw [hfac]
      have _ : Mono eC.hom := ⟨fun g h w ↦ by
        rw [← Category.comp_id g, ← eC.hom_inv_id, ← Category.assoc, w,
          Category.assoc, eC.hom_inv_id, Category.comp_id]⟩
      have _ : Mono (Abelian.coimageImageComparison f ≫ Abelian.image.ι f) := mono_comp _ _
      exact mono_comp _ _
    have _ : Mono (cyclesQuotToNext T r ≫ T.iCycles (r + 1)) := hcomp ▸ hmono_d
    exact mono_of_mono (cyclesQuotToNext T r) (T.iCycles (r + 1))
  have hex : (ShortComplex.mk (cyclesQuotToNext T r) (T.homologyπ (r + 1)) (by
      rw [← cancel_epi (cokernel.π (T.iCycles r)), comp_zero, ← Category.assoc,
        cyclesQuotToNext, cokernel.π_desc,
        HomologicalComplex.toCycles_comp_homologyπ])).Exact := by
    refine ShortComplex.exact_of_g_is_cokernel _ ?_
    have hcok := T.homologyIsCokernel r (r + 1) (by simp)
    have hto : T.toCycles r (r + 1) = cokernel.π (T.iCycles r) ≫ cyclesQuotToNext T r := by
      simp [cyclesQuotToNext]
    exact CokernelCofork.IsColimit.ofπ _ _
      (fun {Z} s hs ↦ hcok.desc
        (CokernelCofork.ofπ s (by rw [hto, Category.assoc, hs, comp_zero])))
      (fun {Z} s hs ↦ hcok.fac _ WalkingParallelPair.one)
      (fun {Z} s hs m hm ↦ by
        rw [← cancel_epi (T.homologyπ (r + 1))]
        have hfac : T.homologyπ (r + 1) ≫
            hcok.desc (CokernelCofork.ofπ s (by rw [hto, Category.assoc, hs, comp_zero])) = s :=
          hcok.fac _ WalkingParallelPair.one
        exact hm.trans hfac.symm)
  exact ShortComplex.ShortExact.mk' hex hmono inferInstance

private def truncComplexCyclesZeroIso {C : Type*} [Category C] [Abelian C]
    (J : CochainComplex C ℕ) (c : ℕ) :
    J.homology c ≅ (truncComplex J c).cycles 0 := by
  let T := truncComplex J c
  have hkerT := T.cyclesIsKernel 0 1 (by simp)
  have hkerJ := J.homologyIsKernel c (c + 1) (by simp)
  have hJ0 : (J.homologyι c : J.homology c ⟶ T.X 0) ≫ T.d 0 1 = 0 :=
    (congrArg ((J.homologyι c : J.homology c ⟶ T.X 0) ≫ ·) (truncComplex_d_zero J c)).trans
      (J.homologyι_comp_fromOpcycles c (c + 1))
  have hT0 : (T.iCycles 0 : T.cycles 0 ⟶ J.opcycles c) ≫ J.fromOpcycles c (c + 1) = 0 :=
    (congrArg ((T.iCycles 0 : T.cycles 0 ⟶ J.opcycles c) ≫ ·)
      (truncComplex_d_zero J c).symm).trans (T.iCycles_d 0 1)
  let fHom : J.homology c ⟶ T.cycles 0 :=
    hkerT.lift (KernelFork.ofι (J.homologyι c) hJ0)
  let fInv : T.cycles 0 ⟶ J.homology c :=
    hkerJ.lift (KernelFork.ofι (T.iCycles 0) hT0)
  have hfHom : fHom ≫ T.iCycles 0 = J.homologyι c :=
    hkerT.fac _ WalkingParallelPair.zero
  have hfInv : fInv ≫ J.homologyι c = T.iCycles 0 :=
    hkerJ.fac _ WalkingParallelPair.zero
  exact
    { hom := fHom
      inv := fInv
      hom_inv_id := (cancel_mono (J.homologyι c)).mp <|
        (Category.assoc fHom fInv (J.homologyι c)).trans
          ((congrArg (fHom ≫ ·) hfInv).trans (hfHom.trans (Category.id_comp _).symm))
      inv_hom_id := (cancel_mono (T.iCycles 0)).mp <|
        (Category.assoc fInv fHom (T.iCycles 0)).trans
          ((congrArg (fInv ≫ ·) hfHom).trans (hfInv.trans (Category.id_comp _).symm)) }

private lemma subsingleton_cohomology_of_iso {S : Scheme.{u}} {M N : S.Modules}
    (e : M ≅ N) (n : ℕ)
    [Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M n)] :
    Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology N n) := by
  have _ : Subsingleton
      ((TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyFunctor S n).obj M) := ‹_›
  exact ⟨fun x y ↦ ((TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyFunctor S n).mapIso
    e).symm.addCommGroupIsoToAddEquiv.injective (Subsingleton.elim _ _)⟩

private lemma mono_app_injective {S : Scheme.{u}} {M N : S.Modules}
    (f : M ⟶ N) [Mono f] (U : S.affineOpens) :
    Function.Injective (f.app U.1) := by
  have _ : Mono ((Scheme.Modules.restrictFunctor (affOf U).fromSpec).map f) :=
    Functor.map_mono _ f
  have hinj := TauCeti.AlgebraicGeometry.Scheme.Modules.sections_injective
    ((Scheme.Modules.restrictFunctor (affOf U).fromSpec).map f)
  intro x y hxy
  apply (M.fromSpecSectionsEquiv (affOf U)).injective
  apply hinj
  rw [Scheme.Modules.Hom.fromSpecSectionsEquiv_naturality,
    Scheme.Modules.Hom.fromSpecSectionsEquiv_naturality, hxy]

private lemma surjective_app_of_shortExact {S : Scheme.{u}} {K : ShortComplex S.Modules}
    (hK : K.ShortExact) (U : S.affineOpens)
    (h1 : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (K.X₁.restrict (affOf U).fromSpec) 1)) :
    Function.Surjective (K.g.app U.1) := by
  have hK' : (K.map (Scheme.Modules.restrictFunctor (affOf U).fromSpec)).ShortExact :=
    hK.map_of_exact (Scheme.Modules.restrictFunctor (affOf U).fromSpec)
  have hsurj := TauCeti.AlgebraicGeometry.Scheme.Modules.sections_surjective hK' h1
  intro y
  obtain ⟨x, hx⟩ := hsurj (K.X₃.fromSpecSectionsEquiv (affOf U) y)
  refine ⟨(K.X₂.fromSpecSectionsEquiv (affOf U)).symm x, ?_⟩
  apply (K.X₃.fromSpecSectionsEquiv (affOf U)).injective
  rw [← Scheme.Modules.Hom.fromSpecSectionsEquiv_naturality]
  change ((Scheme.Modules.restrictFunctor (affOf U).fromSpec).map K.g).app ⊤
      (K.X₂.fromSpecSectionsEquiv (affOf U) ((K.X₂.fromSpecSectionsEquiv (affOf U)).symm x)) =
    K.X₃.fromSpecSectionsEquiv (affOf U) y
  rw [LinearEquiv.apply_symm_apply]
  exact hx

private lemma truncComplex_cycles_acyclic_and_exact (hcd : c + d = N)
    (R : InjectiveResolution (let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
      (canonicalSheaf k P).obj)) (r : ℕ) :
    let J := ((closedShriekZero i).mapHomologicalComplex _).obj R.cocomplex
    let T := truncComplex J c
    (∀ (C : RegularChart k i c d N) (p : ℕ),
      Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        ((T.cycles r).restrict (affOf C.U).fromSpec) (p + 1))) ∧
    (r = 0 ∨ T.ExactAt r) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
  let J := ((closedShriekZero i).mapHomologicalComplex _).obj R.cocomplex
  let T := truncComplex J c
  have hI : ∀ n, Injective (J.X n) := fun n ↦
    (closedShriekZero i).injective_obj (R.cocomplex.X n)
  have hlow : ∀ m < c, J.ExactAt m := shriekResolution_exactAt_low i c d N hcd R
  induction r with
  | zero =>
    refine ⟨fun C p ↦ ?_, Or.inl rfl⟩
    let e0 : (canonicalSheaf k X).obj ≅ T.cycles 0 :=
      canonicalIsoHomology i c d N hcd R ≪≫ truncComplexCyclesZeroIso J c
    have _ : (canonicalSheaf k X).obj.IsQuasicoherent :=
      inferInstanceAs ((TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree X).obj
        (canonicalSheaf k X)).obj.IsQuasicoherent
    have _ : ((canonicalSheaf k X).obj.restrict (affOf C.U).fromSpec).IsQuasicoherent :=
      Scheme.Modules.isQuasicoherent_restrictFunctor _ _
    have _ : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        ((canonicalSheaf k X).obj.restrict (affOf C.U).fromSpec) (p + 1)) :=
      Scheme.Modules.subsingleton_cohomology_succ_of_isAffine _ p
    exact subsingleton_cohomology_of_iso
      ((Scheme.Modules.restrictFunctor (affOf C.U).fromSpec).mapIso e0) (p + 1)
  | succ r ih =>
    have hTr : Injective (T.X r) := truncComplex_injective J hI c hlow r
    have hQ_acyc : ∀ (C : RegularChart k i c d N) (p : ℕ),
        Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
          ((cokernel (T.iCycles r)).restrict (affOf C.U).fromSpec) (p + 1)) := fun C p ↦ by
      have hS₁ := (shortExact_iCycles_cokernel T r).map_of_exact
        (Scheme.Modules.restrictFunctor (affOf C.U).fromSpec)
      have _ : Injective ((T.X r).restrict (affOf C.U).fromSpec) :=
        (Scheme.Modules.restrictFunctor (affOf C.U).fromSpec).injective_obj_of_injective hTr
      have _ : ((T.X r).restrict (affOf C.U).fromSpec).presheaf.IsFlasque :=
        Scheme.Modules.isFlasque_of_injective _
      have hMid : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
          ((T.X r).restrict (affOf C.U).fromSpec) (p + 1)) :=
        Scheme.Modules.subsingleton_cohomology_succ_of_isFlasque _ p
      exact TauCeti.AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_X₃ hS₁
        (p + 1) (p + 2) rfl hMid (ih.1 C (p + 1))
    have hH_zero : IsZero (T.homology (r + 1)) := by
      apply isZero_of_regularChart_subsingleton (k := k) i c d N hcd
      intro C
      refine subsingleton_of_forall_eq 0 fun t ↦ ?_
      obtain ⟨z0, hz0⟩ := surjective_app_of_shortExact
        (shortExact_cyclesQuot_homology T r) C.U (hQ_acyc C 0) t
      let z : Γ(T.cycles (r + 1), C.U.1) := z0
      have hz : (T.homologyπ (r + 1)).app C.U.1 z = (t : Γ(T.homology (r + 1), C.U.1)) := hz0
      let x : Γ(J.X (c + r + 1), C.U.1) := (T.iCycles (r + 1)).app C.U.1 z
      have hx0 : (J.d (c + r + 1) (c + r + 2)).app C.U.1 x = 0 := by
        have h0 : (T.d (r + 1) (r + 2)).app C.U.1 ((T.iCycles (r + 1)).app C.U.1 z) = 0 := by
          rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
            T.iCycles_d (r + 1) (r + 2), Scheme.Modules.Hom.zero_app]
          rfl
        exact (congrArg (fun f : J.X (c + r + 1) ⟶ J.X (c + r + 2) ↦ f.app C.U.1 x)
          (truncComplex_d_succ J c r).symm).trans h0
      let KJ := ((evalAb X (i ⁻¹ᵁ C.V.1)).mapHomologicalComplex _).obj J
      have hExtSub : Subsingleton
          (Ext.{u} ((pushStruct i).restrict (affOf C.V).fromSpec)
            ((canonicalSheaf k P).obj.restrict (affOf C.V).fromSpec) (c + r + 1)) :=
        regularChart_ext_subsingleton C (by omega)
      have hHSub : Subsingleton (KJ.homology (c + r + 1)) :=
        (chartHomologyEquiv i C.V R (c + r + 1)).toEquiv.subsingleton
      have hKJEx : KJ.ExactAt (c + r + 1) :=
        (KJ.exactAt_iff_isZero_homology (c + r + 1)).mpr
          (AddCommGrpCat.isZero_iff_subsingleton.mpr hHSub)
      have hSCEx : (KJ.sc' (c + r) (c + r + 1) (c + r + 2)).Exact :=
        (KJ.exactAt_iff' (c + r) (c + r + 1) (c + r + 2) (by simp) (by simp)).mp hKJEx
      obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).mp hSCEx x hx0
      let y0 : Γ(J.X (c + r), C.U.1) := y
      have hy0 : (J.d (c + r) (c + r + 1)).app C.U.1 y0 = x := hy
      have hy' : ∃ y' : Γ(T.X r, C.U.1), (T.d r (r + 1)).app C.U.1 y' = x := by
        cases r with
        | zero =>
          refine ⟨(J.pOpcycles c).app C.U.1 y0, ?_⟩
          have h0 : (T.d 0 1).app C.U.1 ((J.pOpcycles c).app C.U.1 y0) =
              (J.fromOpcycles c (c + 1)).app C.U.1 ((J.pOpcycles c).app C.U.1 y0) :=
            congrArg (fun f : T.X 0 ⟶ T.X 1 ↦ f.app C.U.1 ((J.pOpcycles c).app C.U.1 y0))
              (truncComplex_d_zero J c)
          refine h0.trans ?_
          rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
            HomologicalComplex.p_fromOpcycles]
          exact hy0
        | succ m =>
          refine ⟨y0, ?_⟩
          exact (congrArg (fun f : T.X (m + 1) ⟶ T.X (m + 2) ↦ f.app C.U.1 y0)
            (truncComplex_d_succ J c m)).trans hy0
      obtain ⟨y', hdy'⟩ := hy'
      have hz_eq : (T.toCycles r (r + 1)).app C.U.1 y' = z := by
        apply mono_app_injective (T.iCycles (r + 1)) C.U
        rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
          HomologicalComplex.toCycles_i]
        exact hdy'
      have hcomp : (T.homologyπ (r + 1)).app C.U.1 ((T.toCycles r (r + 1)).app C.U.1 y') = 0 := by
        rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
          HomologicalComplex.toCycles_comp_homologyπ, Scheme.Modules.Hom.zero_app]
        rfl
      exact hz.symm.trans ((congrArg ((T.homologyπ (r + 1)).app C.U.1) hz_eq.symm).trans hcomp)
    have hEx : T.ExactAt (r + 1) :=
      (T.exactAt_iff_isZero_homology (r + 1)).mpr hH_zero
    have _ : IsIso (cyclesQuotToNext T r) :=
      (shortExact_cyclesQuot_homology T r).isIso_f_iff.mpr hH_zero
    refine ⟨fun C p ↦ ?_, Or.inr hEx⟩
    have _ := hQ_acyc C p
    exact subsingleton_cohomology_of_iso
      ((Scheme.Modules.restrictFunctor (affOf C.U).fromSpec).mapIso
        (asIso (cyclesQuotToNext T r))) (p + 1)

private def closedShriekInjectiveResolution (hcd : c + d = N)
    (R : InjectiveResolution (let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
      (canonicalSheaf k P).obj)) :
    let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    InjectiveResolution (canonicalSheaf k X).obj := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
  let J := ((closedShriekZero i).mapHomologicalComplex _).obj R.cocomplex
  let T := truncComplex J c
  have hI : ∀ n, Injective (J.X n) := fun n ↦
    (closedShriekZero i).injective_obj (R.cocomplex.X n)
  have hlow : ∀ m < c, J.ExactAt m := shriekResolution_exactAt_low i c d N hcd R
  let e0 : (canonicalSheaf k X).obj ≅ T.cycles 0 :=
    canonicalIsoHomology i c d N hcd R ≪≫ truncComplexCyclesZeroIso J c
  let ι₀ : (canonicalSheaf k X).obj ⟶ T.X 0 := e0.hom ≫ T.iCycles 0
  have hι₀ : ι₀ ≫ T.d 0 1 = 0 := by
    rw [Category.assoc, T.iCycles_d 0 1, comp_zero]
  refine
    { cocomplex := T
      injective := truncComplex_injective J hI c hlow
      ι := (CochainComplex.fromSingle₀Equiv _ _).symm ⟨ι₀, hι₀⟩
      quasiIso := ⟨fun n ↦ ?_⟩ }
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · have hexT : (ShortComplex.mk (T.iCycles 0) (T.d 0 1) (T.iCycles_d 0 1)).Exact :=
        ShortComplex.exact_of_f_is_kernel _ (T.cyclesIsKernel 0 1 (by simp))
      let eSC : ShortComplex.mk ι₀ (T.d 0 1) hι₀ ≅
          ShortComplex.mk (T.iCycles 0) (T.d 0 1) (T.iCycles_d 0 1) :=
        ShortComplex.isoMk e0 (Iso.refl _) (Iso.refl _) (by simp [ι₀]) (by simp)
      have hex0 : (ShortComplex.mk ι₀ (T.d 0 1) hι₀).Exact :=
        (ShortComplex.exact_iff_of_iso eSC).mpr hexT
      have hmono0 : Mono ι₀ := mono_comp _ _
      refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2 ⟨hex0, hmono0⟩
      exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by
          dsimp
          simp only [Category.id_comp]
          exact ((Category.comp_id _).trans
            (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero (C := T) ι₀ hι₀)).symm)
        (by simp)
    all_goals rfl
  | succ m =>
    rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _)]
    rcases (truncComplex_cycles_acyclic_and_exact i c d N hcd R (m + 1)).2 with h0 | hEx
    · exact absurd h0 (Nat.succ_ne_zero m)
    · exact hEx

/-! ### 5. Stage 4: `linearCoyoneda` Shift and Low-Degree Vanishing -/

private instance linearCoyonedaPreservesFiniteLimits {C : Type*} [Category C] [Preadditive C]
    [Linear k C] (M : C) : PreservesFiniteLimits ((linearCoyoneda k C).obj (op M)) := by
  have _ : PreservesLimits ((linearCoyoneda k C).obj (op M) ⋙ forget (ModuleCat k)) :=
    inferInstanceAs (PreservesLimits (coyoneda.obj (op M)))
  have _ : PreservesFiniteLimits ((linearCoyoneda k C).obj (op M) ⋙ forget (ModuleCat k)) :=
    PreservesLimits.preservesFiniteLimits _
  exact preservesFiniteLimits_of_reflects_of_preserves
    ((linearCoyoneda k C).obj (op M)) (forget (ModuleCat k))

private def linearCoyonedaPushforwardIso (F : X.Modules) :
    (linearCoyoneda k P.Modules).obj (op ((Scheme.Modules.pushforward i).obj F)) ≅
      closedShriekZero i ⋙ (linearCoyoneda k X.Modules).obj (op F) := by
  let adj := closedPushforwardShriekAdj i
  refine NatIso.ofComponents (fun M ↦ LinearEquiv.toModuleIso
    { toFun := (adj.homEquiv F M).toFun
      invFun := (adj.homEquiv F M).invFun
      left_inv := (adj.homEquiv F M).left_inv
      right_inv := (adj.homEquiv F M).right_inv
      map_add' := fun f g ↦ by
        simp only [Equiv.toFun_as_coe, Adjunction.homEquiv_unit, Functor.map_add,
          Preadditive.comp_add]
      map_smul' := fun r f ↦ by
        simp only [Equiv.toFun_as_coe, RingHom.id_apply, Adjunction.homEquiv_unit,
          Functor.map_smul, Linear.comp_smul] }) (fun {M N} φ ↦ ?_)
  ext f; exact adj.homEquiv_naturality_right f φ

private def shortComplexHomologyIsoOfEpiIsoMono {C : Type*} [Category C] [Abelian C]
    {S₁ S₂ : ShortComplex C} (φ : S₁ ⟶ S₂)
    [Epi φ.τ₁] [IsIso φ.τ₂] [Mono φ.τ₃] :
    S₁.homology ≅ S₂.homology := by
  let cInv : S₂.cycles ⟶ S₁.cycles :=
    S₁.liftCycles (S₂.iCycles ≫ inv φ.τ₂) (by
      rw [← cancel_mono φ.τ₃, zero_comp, Category.assoc, Category.assoc, ← φ.comm₂₃,
        IsIso.inv_hom_id_assoc, S₂.iCycles_g])
  have hc1 : ShortComplex.cyclesMap φ ≫ cInv = 𝟙 S₁.cycles := by
    rw [← cancel_mono S₁.iCycles, Category.assoc, ShortComplex.liftCycles_i, ← Category.assoc,
      ShortComplex.cyclesMap_i, Category.assoc, IsIso.hom_inv_id, Category.comp_id,
      Category.id_comp]
  have hc2 : cInv ≫ ShortComplex.cyclesMap φ = 𝟙 S₂.cycles := by
    rw [← cancel_mono S₂.iCycles, Category.assoc, ShortComplex.cyclesMap_i, ← Category.assoc,
      ShortComplex.liftCycles_i, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      Category.id_comp]
  have hto : S₁.toCycles ≫ ShortComplex.cyclesMap φ = φ.τ₁ ≫ S₂.toCycles := by
    rw [← cancel_mono S₂.iCycles, Category.assoc, ShortComplex.cyclesMap_i, ← Category.assoc,
      ShortComplex.toCycles_i, Category.assoc, ShortComplex.toCycles_i, ← φ.comm₁₂]
  have hdesc0 : S₂.toCycles ≫ cInv ≫ S₁.homologyπ = 0 := by
    rw [← cancel_epi φ.τ₁, comp_zero, ← Category.assoc, ← Category.assoc, ← hto,
      Category.assoc S₁.toCycles, hc1, Category.comp_id, ShortComplex.toCycles_comp_homologyπ]
  exact
    { hom := ShortComplex.homologyMap φ
      inv := S₂.descHomology (cInv ≫ S₁.homologyπ) hdesc0
      hom_inv_id := by
        rw [← cancel_epi S₁.homologyπ, Category.comp_id,
          ShortComplex.homologyπ_naturality_assoc, ShortComplex.π_descHomology,
          ← Category.assoc, hc1, Category.id_comp]
      inv_hom_id := by
        rw [← cancel_epi S₂.homologyπ, Category.comp_id, ← Category.assoc,
          ShortComplex.π_descHomology, Category.assoc, ShortComplex.homologyπ_naturality,
          ← Category.assoc, hc2, Category.id_comp] }

private def truncComplexMapHomologyIso {C D : Type*} [Category C] [Abelian C]
    [Category D] [Abelian D] (L : C ⥤ D) [L.Additive] [PreservesFiniteLimits L]
    (J : CochainComplex C ℕ) (hI : ∀ n, Injective (J.X n))
    {c : ℕ} (hlow : ∀ m < c, J.ExactAt m) (j : ℕ) :
    ((L.mapHomologicalComplex _).obj J).homology (c + j) ≅
      ((L.mapHomologicalComplex _).obj (truncComplex J c)).homology j := by
  let T := truncComplex J c
  let KJ := (L.mapHomologicalComplex _).obj J
  let KT := (L.mapHomologicalComplex _).obj T
  match j with
  | 0 =>
    have hIT : ∀ n, Injective (T.X n) := truncComplex_injective J hI c hlow
    have hlowT : ∀ m < 0, T.ExactAt m := fun m hm ↦ absurd hm (Nat.not_lt_zero m)
    exact (exactAtLowMapHomologyIso L J hI hlow).symm ≪≫
      L.mapIso (truncComplexCyclesZeroIso J c ≪≫ asIso (T.homologyπ 0)) ≪≫
      exactAtLowMapHomologyIso L T hIT hlowT
  | 1 =>
    have hEpi : Epi (L.map (J.pOpcycles c)) := by
      have h : L.map (J.pOpcycles c) =
          KJ.pOpcycles c ≫ (exactAtLowMapOpcyclesIso L J hI hlow c le_rfl).inv := by
        rw [← exactAtLowMapOpcyclesIso_pOpcycles L J hI hlow c le_rfl, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      rw [h]; exact epi_comp _ _
    let φ : KJ.sc' c (c + 1) (c + 2) ⟶ KT.sc' 0 1 2 :=
      { τ₁ := L.map (J.pOpcycles c), τ₂ := 𝟙 _, τ₃ := 𝟙 _
        comm₁₂ := by
          change L.map (J.pOpcycles c) ≫ L.map (T.d 0 1) = L.map (J.d c (c + 1)) ≫ 𝟙 _
          have h0 : L.map (J.pOpcycles c) ≫ L.map (T.d 0 1) =
              L.map (J.pOpcycles c) ≫ L.map (J.fromOpcycles c (c + 1)) :=
            congrArg (L.map (J.pOpcycles c) ≫ ·) (congrArg L.map (truncComplex_d_zero J c))
          exact h0.trans ((L.map_comp _ _).symm.trans
            ((congrArg L.map (J.p_fromOpcycles c (c + 1))).trans (Category.comp_id _).symm))
        comm₂₃ := by
          change 𝟙 _ ≫ L.map (T.d 1 2) = L.map (J.d (c + 1) (c + 2)) ≫ 𝟙 _
          exact (Category.id_comp _).trans
            ((congrArg L.map (truncComplex_d_succ J c 0)).trans (Category.comp_id _).symm) }
    have _ : Epi φ.τ₁ := hEpi
    have _ : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
    have _ : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 _))
    exact KJ.homologyIsoSc' c (c + 1) (c + 2) (by simp) (by simp) ≪≫
      shortComplexHomologyIsoOfEpiIsoMono φ ≪≫
      (KT.homologyIsoSc' 0 1 2 (by simp) (by simp)).symm
  | m + 2 =>
    let eSC : KJ.sc' (c + m + 1) (c + m + 2) (c + m + 3) ≅ KT.sc' (m + 1) (m + 2) (m + 3) :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        ((Category.id_comp _).trans
          ((congrArg L.map (truncComplex_d_succ J c m)).trans (Category.comp_id _).symm))
        ((Category.id_comp _).trans
          ((congrArg L.map (truncComplex_d_succ J c (m + 1))).trans (Category.comp_id _).symm))
    exact KJ.homologyIsoSc' (c + m + 1) (c + m + 2) (c + m + 3) (by simp) (by simp) ≪≫
      ShortComplex.homologyMapIso eSC ≪≫
      (KT.homologyIsoSc' (m + 1) (m + 2) (m + 3) (by simp) (by simp)).symm

/-- Low-degree vanishing for closed-immersion pushforward `Ext`:
`Ext^q_P(i_* F, ω_P) = 0` for all `q < c` and every `𝒪_X`-module `F`. -/
theorem closedImmersion_ext_subsingleton_of_lt (hcd : c + d = N) (F : X.Modules)
    (q : ℕ) (hq : q < c) :
    let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
    Subsingleton (Ext.{u} ((Scheme.Modules.pushforward i).obj F) (canonicalSheaf k P).obj q) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
  let R : InjectiveResolution (canonicalSheaf k P).obj :=
    Classical.choice (HasInjectiveResolution.out (Z := (canonicalSheaf k P).obj))
  let J := ((closedShriekZero i).mapHomologicalComplex _).obj R.cocomplex
  let L := (linearCoyoneda k X.Modules).obj (op F)
  have hI : ∀ n, Injective (J.X n) :=
    fun n ↦ (closedShriekZero i).injective_obj (R.cocomplex.X n)
  have hEx : ((L.mapHomologicalComplex _).obj J).ExactAt q :=
    exactAt_low_map_exactAt L J hI (shriekResolution_exactAt_low i c d N hcd R) q hq
  have hZero : IsZero (((L.mapHomologicalComplex _).obj J).homology q) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ q).mp hEx
  let eC : R.linearCoyonedaComplex k ((Scheme.Modules.pushforward i).obj F) ≅
      (L.mapHomologicalComplex _).obj J :=
    (NatIso.mapHomologicalComplex (linearCoyonedaPushforwardIso i F) _).app R.cocomplex
  have _ : Subsingleton
      ((R.linearCoyonedaComplex k ((Scheme.Modules.pushforward i).obj F)).homology q) :=
    ModuleCat.isZero_iff_subsingleton.mp (hZero.of_iso (HomologicalComplex.homologyMapIso eC q))
  exact (R.homologyLinearCoyonedaEquiv (k := k)
    (X := (Scheme.Modules.pushforward i).obj F) q).symm.toEquiv.subsingleton

/-- The Grothendieck-Serre closed-immersion degree-shift isomorphism
`Ext^{j + c}_P(i_* F, ω_P) ≃ₗ[k] Ext^j_X(F, ω_X)` for every `𝒪_X`-module `F` and `j`. -/
def closedImmersionExtShiftEquiv (hcd : c + d = N) (F : X.Modules) (j : ℕ) :
    let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
    Ext.{u} ((Scheme.Modules.pushforward i).obj F) (canonicalSheaf k P).obj (j + c) ≃ₗ[k]
      Ext.{u} F (canonicalSheaf k X).obj j := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  let _ := SmoothOfRelativeDimension.smooth N (P ↘ Spec (.of k))
  let R : InjectiveResolution (canonicalSheaf k P).obj :=
    Classical.choice (HasInjectiveResolution.out (Z := (canonicalSheaf k P).obj))
  let J := ((closedShriekZero i).mapHomologicalComplex _).obj R.cocomplex
  let RX := closedShriekInjectiveResolution i c d N hcd R
  have hI : ∀ n, Injective (J.X n) :=
    fun n ↦ (closedShriekZero i).injective_obj (R.cocomplex.X n)
  have hlow : ∀ m < c, J.ExactAt m := shriekResolution_exactAt_low i c d N hcd R
  let L := (linearCoyoneda k X.Modules).obj (op F)
  let eC : R.linearCoyonedaComplex k ((Scheme.Modules.pushforward i).obj F) ≅
      (L.mapHomologicalComplex _).obj J :=
    (NatIso.mapHomologicalComplex (linearCoyonedaPushforwardIso i F) _).app R.cocomplex
  let eH : (R.linearCoyonedaComplex k ((Scheme.Modules.pushforward i).obj F)).homology (j + c) ≅
      (RX.linearCoyonedaComplex k F).homology j :=
    HomologicalComplex.homologyMapIso eC (j + c) ≪≫
      eqToIso (congrArg (fun m ↦ ((L.mapHomologicalComplex _).obj J).homology m)
        (Nat.add_comm j c)) ≪≫
      truncComplexMapHomologyIso L J hI hlow j
  exact (R.homologyLinearCoyonedaEquiv (k := k)
      (X := (Scheme.Modules.pushforward i).obj F) (j + c)).symm ≪≫ₗ
    eH.toLinearEquiv ≪≫ₗ
    RX.homologyLinearCoyonedaEquiv (k := k) (X := F) j

end ClosedImmersionAdjunction
end
end AlgebraicGeometry.SerreDualityProof
end
