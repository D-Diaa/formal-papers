module

public import PaperLib.RingTheory.FinitisticDimension.FlatGluing
public import PaperLib.RingTheory.FinitisticDimension.Perfect
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
import Mathlib.Algebra.Module.LocalizedModule.AtPrime
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
import Mathlib.CategoryTheory.SmallObject.TransfiniteIteration
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.SetTheory.Cardinal.Regular
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Category.ModuleCat.Colimits
import TauCeti.Algebra.Category.ModuleCat.Ext.Extension
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.Algebra.Category.ModuleCat.Projective.SequentialColimit
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Homology.Ext.Coproduct
import TauCeti.Algebra.Module.LocalizedModule.Away.Basic
import TauCeti.RingTheory.Flat.LocalCriterion
import TauCeti.RingTheory.Flat.NonZeroDivisors
import TauCeti.RingTheory.Localization.Away.Presentation
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.Regular.ProjectiveDimension

/-!
# Positselski, Bazzoni–Positselski, and Perfect-Coefficient Finitistic Criteria

This module establishes the Positselski and Bazzoni–Positselski projective-dimension criteria
along a nonzerodivisor `s` in a commutative ring `R`, together with the finitistic-dimension
consequences of Bass's Theorem P:

1. **Positselski strong-flatness criterion**
   (`ModuleCat.hasProjectiveDimensionLE_one_of_flat_of_localized_and_quotient`): for a
   nonzerodivisor `s : R`, a flat module `F` whose localization `F_s` is projective over `R_s`
   and whose reductions `F / s^j F` are projective over `R / s^j R` for all `j ≥ 1` has
   projective dimension `≤ 1`.
2. **Bazzoni–Positselski almost-perfect criterion**
   (`ModuleCat.hasProjectiveDimensionLE_one_of_s_almostPerfect`): when `R_s` and all `R / s^j R`
   (`j ≥ 1`) are left perfect, every module `M` sitting in a short exact sequence
   `0 → F₁ → F₀ → M → 0` with flat `F₀, F₁` has projective dimension `≤ 1`.
3. **Bass finitistic zero characterization and local nilpotent-radical power series**:
   a nontrivial commutative ring `R` is left perfect iff `FPD(R) = 0` (which also forces
   `FFD(R) = 0`); consequently, for any local commutative ring `R` with nilpotent maximal ideal,
   `FPD(R⟦X⟧) = 1` and `FFD(R⟦X⟧) = 1`.

## Main declarations

- `ModuleCat.hasProjectiveDimensionLE_one_of_flat_of_localized_and_quotient`
- `ModuleCat.hasProjectiveDimensionLE_one_of_s_almostPerfect`
- `Ring.isLeftPerfect_iff_finitisticProjectiveDimension_eq_zero`,
  `Ring.finitisticProjectiveDimension_eq_zero_of_isLeftPerfect`,
  `Ring.finitisticFlatDimension_eq_zero_of_isLeftPerfect`
- `Ring.isLeftPerfect_powerSeries_quotient_span_X_pow`,
  `Ring.isLeftPerfect_localizationAway_X_of_isLocalRing_of_isNilpotent`,
  `Ring.finitisticDimensions_powerSeries_of_isLocalRing_of_isNilpotent`
- `ModuleCat.hasProjectiveDimensionLE_one_localizationAway_X_zmod_two`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

/-! ### 1. Positselski and Bazzoni–Positselski criteria along a regular element -/

namespace ModuleCat

section PositselskiAlmostPerfect

universe u v

open Polynomial

private lemma hasProjectiveDimensionLE_one_localizationAway
    {R : Type u} [CommRing R] (s : R) :
    HasProjectiveDimensionLE (ModuleCat.of R (Localization.Away s)) 1 := by
  have hS := TauCeti.awayPresentation_shortExact s
  rw [← TauCeti.awayPresentation_X₃ s]
  exact hS.hasProjectiveDimensionLT_X₃ 1
    (projective_iff_hasProjectiveDimensionLT_one.mp inferInstance)
    (hasProjectiveDimensionLT_of_ge _ 1 2 (by omega))

private noncomputable def retract_directSum_localizationAway
    {R : Type u} [CommRing R] {s : R}
    {M : Type (max u v)} [AddCommGroup M] [Module R M]
    [Module (Localization.Away s) M] [IsScalarTower R (Localization.Away s) M]
    [Module.Projective (Localization.Away s) M] :
    Retract (ModuleCat.of R M)
      (ModuleCat.of R (DirectSum M fun _ ↦ ULift.{v} (Localization.Away s))) := by
  classical
  let R_s := Localization.Away s
  have hσ := (Module.projective_def.mp ‹Module.Projective R_s M›).choose_spec
  let σ := (Module.projective_def.mp ‹Module.Projective R_s M›).choose
  let e := (Finsupp.mapRange.linearEquiv (ULift.moduleEquiv (R := R) (M := R_s))).symm.trans
    (finsuppLEquivDirectSum R (ULift.{v} R_s) M)
  exact
    { i := ModuleCat.ofHom (e.toLinearMap ∘ₗ σ.restrictScalars R)
      r := ModuleCat.ofHom ((Finsupp.linearCombination R_s id).restrictScalars R ∘ₗ
        e.symm.toLinearMap)
      retract := ModuleCat.hom_ext <| LinearMap.ext fun m ↦ by
        change (Finsupp.linearCombination R_s id) (e.symm (e (σ m))) = m
        rw [e.symm_apply_apply]; exact hσ m }

private lemma subsingleton_ext_one_of_projective_localizationAway
    {R : Type u} [CommRing R] {s : R}
    {M : Type (max u v)} [AddCommGroup M] [Module R M]
    [Module (Localization.Away s) M] [IsScalarTower R (Localization.Away s) M]
    [Module.Projective (Localization.Away s) M]
    {C : ModuleCat.{max u v} R}
    (hC : Subsingleton (Ext (ModuleCat.of R (ULift.{v} (Localization.Away s))) C 1)) :
    Subsingleton (Ext (ModuleCat.of R M) C 1) := by
  classical
  have : Small.{max u v} R := small_max R
  let R_s := Localization.Away s
  let ret := retract_directSum_localizationAway (s := s) (M := M)
  have hsum : Subsingleton (Ext (ModuleCat.of R (DirectSum M fun _ ↦ ULift.{v} R_s)) C 1) :=
    (Ext.coproductAddEquiv₁
      (ModuleCat.coproductCoconeIsColimit.{u, max u v, max u v}
        fun _ : M ↦ ModuleCat.of R (ULift.{v} R_s))
      C).subsingleton_congr.mpr inferInstance
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  have h0 : (Ext.mk₀ ret.r).comp x (zero_add 1) = 0 := Subsingleton.elim _ _
  calc x = (Ext.mk₀ (ret.i ≫ ret.r)).comp x (zero_add 1) := by rw [ret.retract, Ext.mk₀_id_comp]
    _ = (Ext.mk₀ ret.i).comp ((Ext.mk₀ ret.r).comp x (zero_add 1)) (zero_add 1) := by
          rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1)]
    _ = 0 := by rw [h0, Ext.comp_zero]

private noncomputable def localizedQuotSeqFunctor {R : Type u} [CommRing R] (s : R)
    (F : Type (max u v)) [AddCommGroup F] [Module R F] : ℕ ⥤ ModuleCat.{max u v} R :=
  CategoryTheory.Functor.ofSequence fun j ↦
    ModuleCat.ofHom (Submodule.mapQ
      (Ideal.span {s ^ (j + 1)} • (⊤ : Submodule R F))
      (Ideal.span {s ^ (j + 2)} • (⊤ : Submodule R F))
      (LinearMap.lsmul R F s) fun m hm ↦ by
        rw [Submodule.ideal_span_singleton_smul] at hm
        obtain ⟨x, -, rfl⟩ := Set.mem_smul_set.mp hm
        rw [Submodule.mem_comap, LinearMap.lsmul_apply, Submodule.ideal_span_singleton_smul]
        exact Set.mem_smul_set.mpr ⟨x, Submodule.mem_top, by rw [smul_smul, ← pow_succ']⟩)

private lemma localizedQuotSeq_isColimit {R : Type u} [CommRing R] {s : R}
    (hs : s ∈ nonZeroDivisors R) (F : Type (max u v)) [AddCommGroup F] [Module R F]
    [Module.Flat R F] :
    let incl := LocalizedModule.mkLinearMap (Submonoid.powers s) F
    let Q := LocalizedModule (Submonoid.powers s) F ⧸ LinearMap.range incl
    ∃ c : Cocone (localizedQuotSeqFunctor s F),
      c.pt = ModuleCat.of R Q ∧ Nonempty (IsColimit c) := by
  intro incl Q
  let seq := localizedQuotSeqFunctor s F
  have hreg (k : ℕ) : IsSMulRegular F (s ^ k) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (pow_mem hs k)
  let mkQ (j : ℕ) : seq.obj j ⟶ ModuleCat.of R Q :=
    ModuleCat.ofHom (Submodule.liftQ (Ideal.span {s ^ (j + 1)} • (⊤ : Submodule R F))
      ((LinearMap.range incl).mkQ ∘ₗ
        { toFun := fun m ↦ LocalizedModule.mk m ⟨s ^ (j + 1), ⟨j + 1, rfl⟩⟩
          map_add' := fun m₁ m₂ ↦ by
            rw [LocalizedModule.mk_add_mk, ← smul_add]
            exact (LocalizedModule.mk_cancel_common_left
              (⟨s ^ (j + 1), ⟨j + 1, rfl⟩⟩ : Submonoid.powers s) _ _).symm
          map_smul' := fun r m ↦ by simp [LocalizedModule.smul'_mk] }) fun m hm ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
        rw [Submodule.ideal_span_singleton_smul] at hm
        obtain ⟨x, -, rfl⟩ := Set.mem_smul_set.mp hm
        refine ⟨x, ?_⟩
        change LocalizedModule.mk x (1 : Submonoid.powers s) =
          LocalizedModule.mk (s ^ (j + 1) • x) (⟨s ^ (j + 1), ⟨j + 1, rfl⟩⟩ : Submonoid.powers s)
        rw [LocalizedModule.mk_eq]; exact ⟨1, by simp [Submonoid.smul_def]⟩)
  have hnat_step (j : ℕ) : seq.map (homOfLE (j.le_add_right 1)) ≫ mkQ (j + 1) = mkQ j := by
    apply ModuleCat.hom_ext; refine Submodule.linearMap_qext _ (LinearMap.ext fun m ↦ ?_)
    have hmap : (seq.map (homOfLE (j.le_add_right 1))).hom (Submodule.Quotient.mk m) =
        Submodule.Quotient.mk (s • m) := by
      simp only [seq, localizedQuotSeqFunctor, CategoryTheory.Functor.ofSequence_map_homOfLE_succ]
      rfl
    change (mkQ (j + 1)).hom ((seq.map (homOfLE (j.le_add_right 1))).hom
      (Submodule.Quotient.mk m)) = (mkQ j).hom (Submodule.Quotient.mk m)
    rw [hmap]
    change Submodule.Quotient.mk (LocalizedModule.mk (s • m) ⟨s ^ (j + 2), _⟩) =
      Submodule.Quotient.mk (LocalizedModule.mk m ⟨s ^ (j + 1), _⟩)
    congr 1; rw [LocalizedModule.mk_eq]; refine ⟨1, ?_⟩
    simp only [one_smul, Submonoid.mk_smul, smul_smul, pow_succ']; ring_nf
  have hnat_add (i d : ℕ) :
      seq.map (homOfLE (Nat.le_add_right i d)) ≫ mkQ (i + d) = mkQ i := by
    induction d with
    | zero => simp [CategoryTheory.Functor.map_id]
    | succ d ih =>
      rw [show homOfLE (Nat.le_add_right i (d + 1)) =
        homOfLE (Nat.le_add_right i d) ≫ homOfLE ((i + d).le_add_right 1) from rfl,
        Functor.map_comp, Category.assoc, hnat_step, ih]
  let c : Cocone seq :=
    { pt := ModuleCat.of R Q
      ι := { app := mkQ
             naturality := fun {i j} f ↦ by
               dsimp; rw [Category.comp_id]; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le f.le
               rw [Subsingleton.elim f (homOfLE (Nat.le_add_right i d))]; exact hnat_add i d } }
  let seq' : ULift.{max u v, 0} ℕ ⥤ ModuleCat.{max u v} R :=
    { obj := fun j ↦ seq.obj j.down, map := fun f ↦ seq.map (homOfLE f.down.down)
      map_id := fun j ↦ seq.map_id j.down, map_comp := fun _ _ ↦ seq.map_comp _ _ }
  let c' : Cocone seq' :=
    { pt := ModuleCat.of R Q
      ι := { app := fun j ↦ c.ι.app j.down
             naturality := fun _ _ f ↦ by
               dsimp [seq']; rw [Category.comp_id]; exact c.w (homOfLE f.down.down) } }
  let hc0 := ModuleCat.FilteredColimits.colimitCoconeIsColimit seq'
  let φ : ModuleCat.FilteredColimits.colimit seq' ⟶ ModuleCat.of R Q := hc0.desc c'
  have hφ_surj : Function.Surjective φ := fun q ↦ by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    induction z using LocalizedModule.induction_on with
    | h m t =>
      obtain ⟨k, hk⟩ := t.2
      refine ⟨ModuleCat.FilteredColimits.M.mk seq' ⟨⟨k⟩, Submodule.Quotient.mk (s • m)⟩, ?_⟩
      have hfac := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hc0.fac c' ⟨k⟩))
        (Submodule.Quotient.mk (s • m))
      change φ (ModuleCat.FilteredColimits.M.mk seq' ⟨⟨k⟩, Submodule.Quotient.mk (s • m)⟩) =
        Submodule.Quotient.mk (LocalizedModule.mk (s • m) ⟨s ^ (k + 1), _⟩) at hfac
      rw [hfac]; congr 1; rw [LocalizedModule.mk_eq]; refine ⟨1, ?_⟩
      simp only [Submonoid.smul_def, OneMemClass.coe_one, one_mul, smul_smul, pow_succ']
      rw [show (t : R) = s ^ k from hk.symm]; ring_nf
  have hφ_inj : Function.Injective φ := (injective_iff_map_eq_zero φ.hom).mpr fun x hx ↦ by
    obtain ⟨⟨j⟩, y, rfl⟩ := ModuleCat.FilteredColimits.M.mk_surjective seq' x
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hfac := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hc0.fac c' ⟨j⟩))
      (Submodule.Quotient.mk m)
    obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero _).mp (hfac.symm.trans hx)
    obtain ⟨⟨u, ⟨k, hk⟩⟩, hu⟩ := LocalizedModule.mk_eq.mp hz
    have hmul : s ^ k • (s ^ (j + 1) • z) = s ^ k • m := by
      have huk : u = s ^ k := hk.symm
      simpa only [Submonoid.smul_def, OneMemClass.coe_one, smul_smul, mul_one, huk] using hu
    have hm : m ∈ Ideal.span {s ^ (j + 1)} • (⊤ : Submodule R F) := by
      rw [← hreg k hmul, Submodule.ideal_span_singleton_smul]
      exact Set.mem_smul_set.mpr ⟨z, Submodule.mem_top, rfl⟩
    rw [(Submodule.Quotient.mk_eq_zero _).mpr hm]
    exact (ModuleCat.FilteredColimits.colimit_zero_eq seq' ⟨j⟩).symm
  have : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).mpr ⟨hφ_inj, hφ_surj⟩
  let hc' : IsColimit c' := hc0.ofIsoColimit (Cocone.ext (asIso φ) fun j ↦ hc0.fac c' j)
  let liftCocone (t : Cocone seq) : Cocone seq' :=
    { pt := t.pt
      ι := { app := fun j ↦ t.ι.app j.down
             naturality := fun _ _ f ↦ by
               dsimp [seq']; rw [Category.comp_id]; exact t.w (homOfLE f.down.down) } }
  exact ⟨c, rfl, ⟨{ desc := fun t ↦ hc'.desc (liftCocone t)
                    fac := fun t j ↦ hc'.fac (liftCocone t) ⟨j⟩
                    uniq := fun t m hm ↦ hc'.uniq (liftCocone t) m fun j ↦ hm j.down }⟩⟩

/-- **Positselski's strong-flatness projective-dimension criterion**: if `s` is a nonzerodivisor in
a commutative ring `R`, and `F : Type v` is a flat `R`-module such that `F_s` is projective over
`R_s` and `F ⧸ s^j F` is projective over `R ⧸ (s^j)` for every `j ≥ 1`, then
`HasProjectiveDimensionLE (ModuleCat.of R F) 1`. -/
theorem hasProjectiveDimensionLE_one_of_flat_of_localized_and_quotient
    {R : Type u} [CommRing R] [Small.{v} R] {s : R} (hs : s ∈ nonZeroDivisors R)
    (F : Type v) [AddCommGroup F] [Module R F] [Module.Flat R F]
    (hloc : Module.Projective (Localization.Away s) (LocalizedModule (Submonoid.powers s) F))
    (hquot : ∀ j ≥ 1, Module.Projective (R ⧸ Ideal.span {s ^ j})
      (F ⧸ (Ideal.span {s ^ j} • (⊤ : Submodule R F)))) :
    HasProjectiveDimensionLE (ModuleCat.of R F) 1 := by
  have : Small.{max u v} R := small_max R
  let Fu := ULift.{u} F
  have : Module.Flat R Fu := Module.Flat.ulift
  let eLoc : LocalizedModule (Submonoid.powers s) F ≃ₗ[Localization.Away s]
      LocalizedModule (Submonoid.powers s) Fu :=
    (IsLocalizedModule.iso (Submonoid.powers s)
      ((LocalizedModule.mkLinearMap (Submonoid.powers s) Fu).comp
        (ULift.moduleEquiv (R := R) (M := F)).symm.toLinearMap)).extendScalarsOfIsLocalization
      (Submonoid.powers s) (Localization.Away s)
  have : Module.Projective (Localization.Away s) (LocalizedModule (Submonoid.powers s) Fu) :=
    Module.Projective.of_equiv eLoc
  have hpd_Fs : HasProjectiveDimensionLE
      (ModuleCat.of R (LocalizedModule (Submonoid.powers s) Fu)) 1 :=
    hasProjectiveDimensionLE_one_of_projective_localizationAway s
      (LocalizedModule (Submonoid.powers s) Fu)
  let incl := LocalizedModule.mkLinearMap (Submonoid.powers s) Fu
  have hincl_inj : Function.Injective incl := fun x y hxy ↦ by
    obtain ⟨⟨u, ⟨k, hk⟩⟩, hu⟩ := LocalizedModule.mk_eq.mp hxy
    simp only [Submonoid.mk_smul, one_smul, ← hk] at hu
    exact Module.Flat.isSMulRegular_of_nonZeroDivisors (pow_mem hs k) hu
  let Q := LocalizedModule (Submonoid.powers s) Fu ⧸ LinearMap.range incl
  obtain ⟨c, hc_pt, ⟨hc⟩⟩ := localizedQuotSeq_isColimit hs Fu
  have hpd_stage (j : ℕ) : HasProjectiveDimensionLT ((localizedQuotSeqFunctor s Fu).obj j) 2 := by
    have : Module.Projective (R ⧸ Ideal.span {s ^ (j + 1)})
        (Fu ⧸ (Ideal.span {s ^ (j + 1)} • (⊤ : Submodule R Fu))) := by
      have := hquot (j + 1) (Nat.succ_pos j)
      exact Module.Projective.of_equiv <| LinearEquiv.ofLinearMap
        ((Ideal.span {s ^ (j + 1)}).mapQSMulTop
          (ULift.moduleEquiv (R := R) (M := F)).symm.toLinearMap)
        ((Ideal.span {s ^ (j + 1)}).mapQSMulTop
          (ULift.moduleEquiv (R := R) (M := F)).toLinearMap)
        (by rw [← Ideal.mapQSMulTop_comp]; simp) (by rw [← Ideal.mapQSMulTop_comp]; simp)
    have : HasProjectiveDimensionLE (ModuleCat.of (R ⧸ Ideal.span {s ^ (j + 1)})
        (Fu ⧸ (Ideal.span {s ^ (j + 1)} • (⊤ : Submodule R Fu)))) 0 :=
      projective_iff_hasProjectiveDimensionLT_one.mp
        ((IsProjective.iff_projective _).mp inferInstance)
    exact ModuleCat.hasProjectiveDimensionLE_of_isScalarTower_quotient (pow_mem hs (j + 1)) 0 _
  have hpd_Q : HasProjectiveDimensionLT (ModuleCat.of R Q) 3 :=
    hc_pt ▸ ModuleCat.hasProjectiveDimensionLT_succ_of_isColimit _ hc 2 hpd_stage
  let S := ModuleCat.shortComplexOfCompEqZero incl (LinearMap.range incl).mkQ
    (LinearMap.ext fun m ↦ (Submodule.Quotient.mk_eq_zero _).mpr ⟨m, rfl⟩)
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S
    (fun z ↦ by simp [S, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range])
    hincl_inj (Submodule.mkQ_surjective _)
  have hpd_Fu : HasProjectiveDimensionLE (ModuleCat.of R Fu) 1 :=
    hS.hasProjectiveDimensionLT_X₁ 2 hpd_Fs hpd_Q
  exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv.{max u v, v}
    (M := ModuleCat.of R Fu) (N := ModuleCat.of R F) ULift.moduleEquiv 1

private lemma subsingleton_ext_one_flat_of_s_almostPerfect
    {R : Type u} [CommRing R] {s : R} (hs : s ∈ nonZeroDivisors R)
    [Ring.IsLeftPerfect (Localization.Away s)]
    (hperfQ : ∀ j ≥ 1, Ring.IsLeftPerfect (R ⧸ Ideal.span {s ^ j}))
    (F : Type (max u v)) [AddCommGroup F] [Module R F] [Module.Flat R F]
    (C : ModuleCat.{max u v} R)
    (hC : Subsingleton (Ext (ModuleCat.of R (ULift.{v} (Localization.Away s))) C 1)) :
    Subsingleton (Ext (ModuleCat.of R F) C 1) := by
  have : Small.{max u v} R := small_max R
  let R_s := Localization.Away s
  let F_s := LocalizedModule (Submonoid.powers s) F
  have : Module.Flat R_s F_s :=
    Module.Flat.of_linearEquiv (LocalizedModule.equivTensorProduct (Submonoid.powers s) F)
  have : Module.Projective R_s F_s := Ring.IsLeftPerfect.projective_of_flat F_s
  have hExtFs : Subsingleton (Ext (ModuleCat.of R F_s) C 1) :=
    subsingleton_ext_one_of_projective_localizationAway hC
  let incl := LocalizedModule.mkLinearMap (Submonoid.powers s) F
  have hincl_inj : Function.Injective incl := fun x y hxy ↦ by
    obtain ⟨⟨u, ⟨k, hk⟩⟩, hu⟩ := LocalizedModule.mk_eq.mp hxy
    simp only [Submonoid.mk_smul, one_smul, ← hk] at hu
    exact Module.Flat.isSMulRegular_of_nonZeroDivisors (pow_mem hs k) hu
  let Q := F_s ⧸ LinearMap.range incl
  let seq := localizedQuotSeqFunctor s F
  obtain ⟨c, hc_pt, ⟨hc⟩⟩ := localizedQuotSeq_isColimit hs F
  have hpd_stage (j : ℕ) : HasProjectiveDimensionLT (seq.obj j) 2 := by
    have := hperfQ (j + 1) (Nat.succ_pos j)
    have : Module.Projective (R ⧸ Ideal.span {s ^ (j + 1)})
        (F ⧸ (Ideal.span {s ^ (j + 1)} • (⊤ : Submodule R F))) :=
      Ring.IsLeftPerfect.projective_of_flat _
    have : HasProjectiveDimensionLE (ModuleCat.of (R ⧸ Ideal.span {s ^ (j + 1)})
        (F ⧸ (Ideal.span {s ^ (j + 1)} • (⊤ : Submodule R F)))) 0 :=
      projective_iff_hasProjectiveDimensionLT_one.mp
        ((IsProjective.iff_projective _).mp inferInstance)
    exact ModuleCat.hasProjectiveDimensionLE_of_isScalarTower_quotient (pow_mem hs (j + 1)) 0 _
  have hsurj_ext (j : ℕ) : Function.Surjective
      (Ext.precomp (Ext.mk₀ (seq.map (homOfLE (j.le_add_right 1)))) C (zero_add 1)) := by
    let p_j : (F ⧸ Ideal.span {s ^ (j + 2)} • (⊤ : Submodule R F)) →ₗ[R]
        (F ⧸ Ideal.span {s} • (⊤ : Submodule R F)) :=
      Submodule.mapQ _ _ LinearMap.id fun m hm ↦ by
        rw [Submodule.ideal_span_singleton_smul] at hm
        obtain ⟨x, -, rfl⟩ := Set.mem_smul_set.mp hm
        rw [Submodule.mem_comap, LinearMap.id_apply, Submodule.ideal_span_singleton_smul]
        exact Set.mem_smul_set.mpr
          ⟨s ^ (j + 1) • x, Submodule.mem_top, by rw [smul_smul, ← pow_succ']⟩
    let φ_j : (F ⧸ Ideal.span {s ^ (j + 1)} • (⊤ : Submodule R F)) →ₗ[R]
        (F ⧸ Ideal.span {s ^ (j + 2)} • (⊤ : Submodule R F)) :=
      (seq.map (homOfLE (j.le_add_right 1))).hom
    have hφ_mk (m : F) : φ_j (Submodule.Quotient.mk m) = Submodule.Quotient.mk (s • m) := by
      simp only [φ_j, seq, localizedQuotSeqFunctor,
        CategoryTheory.Functor.ofSequence_map_homOfLE_succ]
      rfl
    have hφ_inj : Function.Injective φ_j := (injective_iff_map_eq_zero _).mpr fun q hq ↦ by
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [hφ_mk, Submodule.Quotient.mk_eq_zero, Submodule.ideal_span_singleton_smul] at hq
      obtain ⟨x, -, hx⟩ := Set.mem_smul_set.mp hq
      rw [Submodule.Quotient.mk_eq_zero, Submodule.ideal_span_singleton_smul]
      exact Set.mem_smul_set.mpr ⟨x, Submodule.mem_top,
        Module.Flat.isSMulRegular_of_nonZeroDivisors hs <| by
          change s • (s ^ (j + 1) • x) = s • m; rw [smul_smul, ← pow_succ', hx]⟩
    have hEx : Function.Exact φ_j p_j := fun q ↦ by
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      refine ⟨fun hm ↦ ?_, ?_⟩
      · change Submodule.Quotient.mk m = (0 : F ⧸ Ideal.span {s} • (⊤ : Submodule R F)) at hm
        rw [Submodule.Quotient.mk_eq_zero, Submodule.ideal_span_singleton_smul] at hm
        obtain ⟨x, -, rfl⟩ := Set.mem_smul_set.mp hm; exact ⟨Submodule.Quotient.mk x, hφ_mk x⟩
      · rintro ⟨q', hq'⟩; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q'
        rw [← hq', hφ_mk]
        change Submodule.Quotient.mk (s • x) = (0 : F ⧸ Ideal.span {s} • (⊤ : Submodule R F))
        rw [Submodule.Quotient.mk_eq_zero, Submodule.ideal_span_singleton_smul]
        exact Set.mem_smul_set.mpr ⟨x, Submodule.mem_top, rfl⟩
    let T := ModuleCat.shortComplexOfCompEqZero φ_j p_j hEx.linearMap_comp_eq_zero
    have hT : T.ShortExact := ModuleCat.shortComplex_shortExact T hEx hφ_inj fun q ↦ by
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact ⟨Submodule.Quotient.mk m, rfl⟩
    have : HasProjectiveDimensionLT
        (ModuleCat.of R (F ⧸ Ideal.span {s ^ 1} • (⊤ : Submodule R F))) 2 := hpd_stage 0
    have : HasProjectiveDimensionLT T.X₃ 2 := hasProjectiveDimensionLT_of_iso
      (Submodule.quotEquivOfEq (Ideal.span {s ^ 1} • (⊤ : Submodule R F))
        (Ideal.span {s} • (⊤ : Submodule R F)) (by rw [pow_one])).toModuleIso 2
    exact fun x ↦ Ext.contravariant_sequence_exact₁ hT C x (by omega : 1 + 1 = 2)
      (Ext.eq_zero_of_hasProjectiveDimensionLT _ 2 le_rfl)
  have hExtQ2 : Subsingleton (Ext (ModuleCat.of R Q) C 2) := by
    let T := ModuleCat.telescopeShortComplex seq c
    have hT : T.ShortExact := ModuleCat.shortExact_telescopeShortComplex seq hc
    have hpd_sum : HasProjectiveDimensionLT (ModuleCat.of R (DirectSum ℕ fun j ↦ seq.obj j)) 2 :=
      hasProjectiveDimensionLT_of_isColimit_cofan
        (ModuleCat.coproductCoconeIsColimit fun j ↦ seq.obj j) 2 hpd_stage
    have hExtSum2 (y : Ext T.X₂ C 2) : y = 0 := by
      have : HasProjectiveDimensionLT T.X₂ 2 := ModuleCat.telescopeShortComplex_X₂ seq c ▸ hpd_sum
      exact y.eq_zero_of_hasProjectiveDimensionLT 2 le_rfl
    have hsurj_diff : Function.Surjective (Ext.precomp (Ext.mk₀ T.f) C (zero_add 1)) := by
      let cof := ModuleCat.coproductCocone seq.obj
      let hcof := ModuleCat.coproductCoconeIsColimit seq.obj
      let eqv := Ext.coproductAddEquiv₁ hcof C
      let e1 : T.X₁ ≅ cof.pt := eqToIso (ModuleCat.telescopeShortComplex_X₁ seq c)
      let e2 : T.X₂ ≅ cof.pt := eqToIso (ModuleCat.telescopeShortComplex_X₂ seq c)
      intro z
      let z' : Ext cof.pt C 1 := (Ext.mk₀ e1.inv).comp z (zero_add 1)
      let x : ∀ j, Ext (seq.obj j) C 1 := eqv z'
      let y : ∀ j, Ext (seq.obj j) C 1 := Nat.rec 0 fun j yj ↦ (hsurj_ext j (yj - x j)).choose
      refine ⟨(Ext.mk₀ e2.hom).comp (eqv.symm y) (zero_add 1), ?_⟩
      apply (TauCeti.extAddEquivOfIso e1 (Iso.refl C) 1).injective
      apply eqv.injective; ext j
      have hcomm : cof.inj j ≫ e1.inv ≫ T.f ≫ e2.hom =
          cof.inj j - seq.map (homOfLE (j.le_add_right 1)) ≫ cof.inj (j + 1) := by
        have hT_f : e1.inv ≫ T.f ≫ e2.hom = ModuleCat.ofHom (ModuleCat.telescopeDiff seq) := by
          rw [ModuleCat.telescopeShortComplex_f seq c]
          change eqToHom (ModuleCat.telescopeShortComplex_X₁ seq c).symm ≫
              (eqToHom (ModuleCat.telescopeShortComplex_X₁ seq c) ≫
                ModuleCat.ofHom (ModuleCat.telescopeDiff seq) ≫
                eqToHom (ModuleCat.telescopeShortComplex_X₂ seq c).symm) ≫
              eqToHom (ModuleCat.telescopeShortComplex_X₂ seq c) = _
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
            Category.id_comp, Category.comp_id]
        rw [hT_f]; apply ModuleCat.hom_ext; ext m; exact ModuleCat.telescopeDiff_lof seq j m
      have hlhs : (TauCeti.extAddEquivOfIso e1 (Iso.refl C) 1)
          (((Ext.mk₀ T.f).precomp C (zero_add 1))
            ((Ext.mk₀ e2.hom).comp (eqv.symm y) (zero_add 1))) =
          (Ext.mk₀ (e1.inv ≫ T.f ≫ e2.hom)).comp (eqv.symm y) (zero_add 1) := by
        rw [TauCeti.extAddEquivOfIso_apply]
        change (Ext.mk₀ e1.inv).comp (((Ext.mk₀ T.f).comp ((Ext.mk₀ e2.hom).comp (eqv.symm y)
          (zero_add 1)) (zero_add 1)).comp (Ext.mk₀ (𝟙 C)) (add_zero 1)) (zero_add 1) = _
        rw [Ext.comp_mk₀_id, ← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1),
          Ext.mk₀_comp_mk₀, ← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1),
          Ext.mk₀_comp_mk₀, Category.assoc]
      have hrhs : (TauCeti.extAddEquivOfIso e1 (Iso.refl C) 1) z = z' := by
        rw [TauCeti.extAddEquivOfIso_apply]; change (Ext.mk₀ e1.inv).comp
          (z.comp (Ext.mk₀ (𝟙 C)) (add_zero 1)) (zero_add 1) = z'; rw [Ext.comp_mk₀_id]
      rw [hlhs, hrhs, Ext.coproductAddEquiv₁_apply]
      rw [← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1), Ext.mk₀_comp_mk₀,
        hcomm, Ext.mk₀_sub, Ext.sub_comp, ← Ext.mk₀_comp_mk₀,
        Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1),
        Ext.mk₀_comp_coproductAddEquiv₁_symm, Ext.mk₀_comp_coproductAddEquiv₁_symm]
      have hstep : (Ext.mk₀ (seq.map (homOfLE (j.le_add_right 1)))).comp (y (j + 1)) (zero_add 1) =
          y j - x j := (hsurj_ext j (y j - x j)).choose_spec
      rw [hstep, sub_sub_cancel]
    have hExtT3 : Subsingleton (Ext T.X₃ C 2) := subsingleton_of_forall_eq 0 fun he ↦ by
      obtain ⟨w, hw⟩ := Ext.contravariant_sequence_exact₃ hT C he (hExtSum2 _)
        (by omega : 1 + 1 = 2)
      obtain ⟨u, rfl⟩ := hsurj_diff w
      rw [← hw]; exact (TauCeti.exact_precomp₁ hT C 1 2 (by omega)).apply_apply_eq_zero u
    exact (TauCeti.extAddEquivOfIso
      (eqToIso ((ModuleCat.telescopeShortComplex_X₃ seq c).trans hc_pt)) (Iso.refl C)
      2).subsingleton_congr.mp hExtT3
  let S := ModuleCat.shortComplexOfCompEqZero incl (LinearMap.range incl).mkQ
    (LinearMap.ext fun m ↦ (Submodule.Quotient.mk_eq_zero _).mpr ⟨m, rfl⟩)
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S
    (fun z ↦ by simp [S, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range])
    hincl_inj (Submodule.mkQ_surjective _)
  refine subsingleton_of_forall_eq 0 fun e ↦ ?_
  obtain ⟨u, hu⟩ := Ext.contravariant_sequence_exact₁ hS C e (by omega : 1 + 1 = 2)
    (Subsingleton.elim _ _)
  rw [Subsingleton.elim u 0, Ext.comp_zero] at hu; exact hu.symm

/-- Filtered colimit elements over a `Type 0` nonempty linear order: every element of `colimit G`
comes from some `G.obj k`, and two images agree iff they agree at a larger index. -/
private lemma colimit_linearOrder_surj_and_eq {R : Type u} [CommRing R] {K' : Type 0}
    [LinearOrder K'] [Nonempty K'] (G : K' ⥤ ModuleCat.{max u v} R) :
    (∀ z : (colimit G : ModuleCat.{max u v} R), ∃ (k : K') (x : G.obj k), colimit.ι G k x = z) ∧
    (∀ {k₁ k₂ : K'} {x₁ : G.obj k₁} {x₂ : G.obj k₂},
      colimit.ι G k₁ x₁ = colimit.ι G k₂ x₂ →
      ∃ (k : K') (h₁ : k₁ ≤ k) (h₂ : k₂ ≤ k), G.map (homOfLE h₁) x₁ = G.map (homOfLE h₂) x₂) := by
  let Gu : ULift.{max u v, 0} K' ⥤ ModuleCat.{max u v} R :=
    { obj := fun k ↦ G.obj k.down, map := fun f ↦ G.map (homOfLE f.down.down)
      map_id := fun k ↦ G.map_id k.down, map_comp := fun _ _ ↦ G.map_comp _ _ }
  let cG : Cocone G :=
    { pt := ModuleCat.FilteredColimits.colimit Gu
      ι := { app := fun k ↦ (ModuleCat.FilteredColimits.colimitCocone Gu).ι.app ⟨k⟩
             naturality := fun {a b} f ↦ by
               dsimp; rw [Category.comp_id]
               exact (ModuleCat.FilteredColimits.colimitCocone Gu).w
                 (homOfLE (show (⟨a⟩ : ULift.{max u v, 0} K') ≤ ⟨b⟩ from f.le)) } }
  let cGu : Cocone Gu :=
    { pt := colimit G
      ι := { app := fun k ↦ colimit.ι G k.down
             naturality := fun _ _ f ↦ by
               dsimp [Gu]; rw [Category.comp_id]; exact colimit.w G (homOfLE f.down.down) } }
  let hcGu := ModuleCat.FilteredColimits.colimitCoconeIsColimit Gu
  let eF : colimit G ≅ ModuleCat.FilteredColimits.colimit Gu :=
    { hom := colimit.desc G cG, inv := hcGu.desc cGu
      hom_inv_id := colimit.hom_ext fun k ↦ by
        rw [Category.comp_id, colimit.ι_desc_assoc]; exact hcGu.fac cGu ⟨k⟩
      inv_hom_id := hcGu.hom_ext fun ⟨k⟩ ↦ by
        rw [← Category.assoc, hcGu.fac cGu ⟨k⟩, colimit.ι_desc]; exact (Category.comp_id _).symm }
  have hfac (k : K') (x : G.obj k) :
      eF.hom (colimit.ι G k x) = ModuleCat.FilteredColimits.M.mk Gu ⟨⟨k⟩, x⟩ :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (colimit.ι_desc cG k)) x
  refine ⟨fun z ↦ ?_, fun {k₁ k₂ x₁ x₂} h ↦ ?_⟩
  · obtain ⟨⟨k⟩, x, hx⟩ := ModuleCat.FilteredColimits.M.mk_surjective Gu (eF.hom z)
    exact ⟨k, x, eF.toLinearEquiv.injective ((hfac k x).trans hx)⟩
  · have heq : (Gu ⋙ forget (ModuleCat R)).ιColimitType ⟨k₁⟩ x₁ =
        (Gu ⋙ forget (ModuleCat R)).ιColimitType ⟨k₂⟩ x₂ :=
      (hfac k₁ x₁).symm.trans ((congrArg eF.hom h).trans (hfac k₂ x₂))
    rw [Functor.ιColimitType_eq_iff, ← Types.FilteredColimit.rel_eq_eqvGen_colimitTypeRel] at heq
    obtain ⟨⟨k⟩, f₁, f₂, hfk⟩ := heq
    exact ⟨k, f₁.down.down, f₂.down.down, hfk⟩

private lemma exists_embedding_ext_one_zero_of_shortExact
    {R : Type u} [CommRing R] (s : R)
    {K RsU : ModuleCat.{max u v} R} [Projective K] (b : Module.Basis ℕ R K)
    {f₀ : K ⟶ K} {g₀ : K ⟶ RsU} {hS0_zero : f₀ ≫ g₀ = 0}
    (hS0 : (ShortComplex.mk f₀ g₀ hS0_zero).ShortExact)
    (hbij_one : Function.Bijective (fun x : RsU ↦ s • x))
    (N : ModuleCat.{max u v} R) :
    ∃ (C : ModuleCat.{max u v} R) (i : N ⟶ C),
      Mono i ∧ Subsingleton (Ext RsU C 1) ∧
      Function.Bijective (fun d : (cokernel i : ModuleCat.{max u v} R) ↦ s • d) := by
  classical
  have hf₀_mono : Mono f₀ := hS0.mono_f
  let stepM (X : ModuleCat.{max u v} R) :
      ModuleCat.of R (DirectSum (K ⟶ X) fun _ ↦ K) ⟶
        ModuleCat.of R (DirectSum (K ⟶ X) fun _ ↦ K) :=
    ModuleCat.ofHom (DirectSum.lmap fun _ : (K ⟶ X) ↦ f₀.hom)
  let stepEv (X : ModuleCat.{max u v} R) :
      ModuleCat.of R (DirectSum (K ⟶ X) fun _ ↦ K) ⟶ X :=
    ModuleCat.ofHom (DirectSum.toModule R (K ⟶ X) X fun φ ↦ φ.hom)
  let Φ : SmallObject.SuccStruct (ModuleCat.{max u v} R) :=
    { X₀ := N
      succ := fun X ↦ pushout (stepM X) (stepEv X)
      toSucc := fun X ↦ pushout.inr (stepM X) (stepEv X) }
  let J := (Ordinal.omega.{0} 1).ToType
  have : Nonempty J := Ordinal.nonempty_toType_iff.mpr (Ordinal.omega_pos 1).ne'
  let _ : OrderBot J := WellFoundedLT.toOrderBot J
  let F := Φ.iterationFunctor J
  let C := Φ.iteration J
  let i : N ⟶ C := Φ.ιIteration J
  let W : MorphismProperty (ModuleCat.{max u v} R) :=
    fun _ _ g ↦ Mono g ∧ Function.Bijective (fun d : (cokernel g : ModuleCat.{max u v} R) ↦ s • d)
  have hW_step (X : ModuleCat.{max u v} R) : W (Φ.toSucc X) := by
    let ι := K ⟶ X
    let m := stepM X; let ev := stepEv X
    have hlmap {A B : ModuleCat.{max u v} R} (h : A ⟶ B)
        (a : DirectSum ι fun _ ↦ A) (φ : ι) :
        (DirectSum.lmap (fun _ : ι ↦ h.hom) a) φ = h (a φ) :=
      DFinsupp.mapRange_apply (fun _ ↦ h.hom) (fun _ ↦ map_zero h.hom) a φ
    have hm_inj : Function.Injective m := (injective_iff_map_eq_zero m.hom).mpr fun a ha ↦
      DFinsupp.ext fun φ ↦ (injective_iff_map_eq_zero f₀.hom).mp
        ((ModuleCat.mono_iff_injective f₀).mp hf₀_mono) (a φ) <| by
        rw [← hlmap f₀ a φ]
        exact (congrArg (fun z : DirectSum ι (fun _ ↦ K) ↦ z φ) ha).trans (DFinsupp.zero_apply φ)
    have hm : Mono m := (ModuleCat.mono_iff_injective m).mpr hm_inj
    have hpo : IsPushout m ev (pushout.inl m ev) (pushout.inr m ev) := IsPushout.of_hasPushout m ev
    have hinr_mono : Mono (pushout.inr m ev) :=
      Abelian.mono_inr_of_isColimit m ev (colimit.isColimit (span m ev))
    have : IsIso (cokernel.map m (pushout.inr m ev) ev (pushout.inl m ev) hpo.w) :=
      isIso_cokernel_map_of_isPushout hpo
    let hcoker_iso : cokernel m ≅ cokernel (pushout.inr m ev) :=
      asIso (cokernel.map m (pushout.inr m ev) ev (pushout.inl m ev) hpo.w)
    let π : ModuleCat.of R (DirectSum ι fun _ ↦ K) ⟶ ModuleCat.of R (DirectSum ι fun _ ↦ RsU) :=
      ModuleCat.ofHom (DirectSum.lmap fun _ : ι ↦ g₀.hom)
    have hπ_comp : m ≫ π = 0 := ModuleCat.hom_ext <| LinearMap.ext fun a ↦ DFinsupp.ext fun φ ↦ by
      change (DirectSum.lmap (fun _ : ι ↦ g₀.hom) (DirectSum.lmap (fun _ : ι ↦ f₀.hom) a)) φ = 0
      rw [hlmap g₀, hlmap f₀]
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hS0_zero) (a φ)
    have hlift_ds {A B : ModuleCat.{max u v} R} (h : A →ₗ[R] B) (b : DirectSum ι fun _ ↦ B)
        (hpre : ∀ φ, ∃ a : A, h a = b φ) :
        ∃ a : DirectSum ι fun _ ↦ A, DirectSum.lmap (fun _ : ι ↦ h) a = b := by
      refine ⟨DFinsupp.mk b.support fun φ ↦
        if hφ : φ.1 ∈ b.support then (hpre φ.1).choose else 0, DFinsupp.ext fun φ ↦ ?_⟩
      change (DFinsupp.mapRange (fun _ ↦ h) (fun _ ↦ map_zero h) _) φ = b φ
      rw [DFinsupp.mapRange_apply]
      by_cases hφ : φ ∈ b.support
      · simpa [hφ] using (hpre φ).choose_spec
      · simp [hφ, DFinsupp.notMem_support_iff.mp hφ]
    have hSπ : (ShortComplex.mk m π hπ_comp).ShortExact := by
      have hex_f : Function.Exact f₀.hom g₀.hom :=
        (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hS0.exact
      have hsurj_f : Function.Surjective g₀ := (ModuleCat.epi_iff_surjective g₀).mp hS0.epi_g
      refine ModuleCat.shortComplex_shortExact _ (fun a ↦ ⟨fun ha ↦ ?_, ?_⟩) hm_inj
        fun b ↦ hlift_ds g₀.hom b fun φ ↦ hsurj_f (b φ)
      · exact hlift_ds f₀.hom a fun φ ↦ (hex_f (a φ)).mp <| by
          rw [← hlmap g₀ a φ]
          exact (congrArg (fun z : DirectSum ι (fun _ ↦ RsU) ↦ z φ) ha).trans
            (DFinsupp.zero_apply φ)
      · rintro ⟨a, rfl⟩; exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hπ_comp) a
    let e_cm : cokernel (pushout.inr m ev) ≅ ModuleCat.of R (DirectSum ι fun _ ↦ RsU) :=
      hcoker_iso.symm ≪≫ (hSπ.gIsCokernel.coconePointUniqueUpToIso (colimit.isColimit _)).symm
    have hbij_ds : Function.Bijective (fun z : DirectSum ι (fun _ ↦ RsU) ↦ s • z) :=
      ⟨fun a b hab ↦ DFinsupp.ext fun φ ↦ hbij_one.1 <|
        congrArg (fun z : DirectSum ι (fun _ ↦ RsU) ↦ z φ) hab,
      fun b ↦ let ⟨a, ha⟩ := hlift_ds (LinearMap.lsmul R RsU s) b fun φ ↦ hbij_one.2 (b φ)
        ⟨a, (DFinsupp.ext fun φ ↦ (DFinsupp.mapRange_apply (fun _ ↦ LinearMap.lsmul R RsU s)
          (fun _ ↦ map_zero _) a φ).symm).trans ha⟩⟩
    refine ⟨hinr_mono, ?_⟩
    have hcomm : e_cm.hom.hom ∘
          (fun d : (cokernel (pushout.inr m ev) : ModuleCat.{max u v} R) ↦ s • d) =
        (fun z ↦ s • z) ∘ e_cm.hom.hom := funext fun d ↦ map_smul e_cm.hom.hom s d
    exact (Function.Bijective.of_comp_iff' (ConcreteCategory.bijective_of_isIso e_cm.hom) _).mp
      (hcomm ▸ hbij_ds.comp (ConcreteCategory.bijective_of_isIso e_cm.hom))
  have hW_iso {X Y : ModuleCat.{max u v} R} (g : X ⟶ Y) [IsIso g] : W g :=
    ⟨inferInstance, by
      have : Subsingleton (cokernel g : ModuleCat.{max u v} R) :=
        ModuleCat.isZero_iff_subsingleton.mp (isZero_cokernel_of_epi g)
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩⟩
  have hW_comp {X Y Z : ModuleCat.{max u v} R} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : W f) (hg : W g) :
      W (f ≫ g) := by
    have : Mono f := hf.1; have : Mono g := hg.1
    refine ⟨inferInstance, ?_⟩
    let L₃ := (CategoryTheory.kernelCokernelCompSequence.snakeInput f g).L₃
    have hS : L₃.ShortExact := TauCeti.kernelCokernelCompSequence_snakeInput_L₃_shortExact f g
    let e1 : L₃.X₁ ≅ cokernel f := eqToIso rfl
    let e2 : L₃.X₂ ≅ cokernel (f ≫ g) := eqToIso rfl
    let e3 : L₃.X₃ ≅ cokernel g := eqToIso rfl
    let p : cokernel f ⟶ cokernel (f ≫ g) := e1.inv ≫ L₃.f ≫ e2.hom
    let q : cokernel (f ≫ g) ⟶ cokernel g := e2.inv ≫ L₃.g ≫ e3.hom
    have hpq0 : p ≫ q = 0 := by simp [p, q, L₃.zero_assoc]
    have hS' : (ShortComplex.mk p q hpq0).ShortExact :=
      ShortComplex.shortExact_of_iso (ShortComplex.isoMk e1 e2 e3 (by simp [p]) (by simp [q])) hS
    have hEx : Function.Exact p.hom q.hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hS'.exact
    have hp_inj : Function.Injective p.hom := (ModuleCat.mono_iff_injective p).mp hS'.mono_f
    have hq_surj : Function.Surjective q.hom := (ModuleCat.epi_iff_surjective q).mp hS'.epi_g
    refine ⟨(injective_iff_map_eq_zero (LinearMap.lsmul R _ s)).mpr fun d hd ↦ ?_, fun d ↦ ?_⟩
    · change s • d = 0 at hd
      have hqd : s • q.hom d = 0 := by rw [← map_smul, hd, map_zero]
      obtain ⟨u, rfl⟩ := (hEx d).mp (hg.2.1 (hqd.trans (smul_zero s).symm))
      have hpu : p.hom (s • u) = 0 := by rw [map_smul]; exact hd
      have hsu : s • u = 0 := hp_inj (hpu.trans (map_zero p.hom).symm)
      rw [hf.2.1 (hsu.trans (smul_zero s).symm), map_zero]
    · obtain ⟨v, hv⟩ := hg.2.2 (q.hom d); obtain ⟨d', rfl⟩ := hq_surj v
      obtain ⟨u, hu⟩ := (hEx (d - s • d')).mp
        (by rw [map_sub, map_smul]; exact sub_eq_zero.mpr hv.symm)
      obtain ⟨u', hu'⟩ := hf.2.2 u
      refine ⟨d' + p.hom u', ?_⟩
      change s • (d' + p.hom u') = d
      rw [smul_add, ← map_smul, show s • u' = u from hu', hu, add_sub_cancel]
  have hW_colim {K' : Type 0} [LinearOrder K'] [OrderBot K']
      (G : K' ⥤ ModuleCat.{max u v} R)
      (hG : ∀ k : K', W (G.map (homOfLE (bot_le : ⊥ ≤ k)))) :
      W (colimit.ι G ⊥) := by
    have ⟨hsurjG, heqG⟩ := colimit_linearOrder_surj_and_eq G
    have hmono : Mono (colimit.ι G ⊥) := (ModuleCat.mono_iff_injective _).mpr <|
      (injective_iff_map_eq_zero _).mpr fun x hx ↦ by
        obtain ⟨k, _, _, hfk⟩ := heqG (k₁ := ⊥) (k₂ := ⊥) (x₁ := x) (x₂ := 0)
          (hx.trans (map_zero (colimit.ι G ⊥).hom).symm)
        exact (ModuleCat.mono_iff_injective (G.map (homOfLE bot_le))).mp (hG k).1
          (by simpa using hfk)
    refine ⟨hmono, ?_⟩
    have hpi_surj (d : (cokernel (colimit.ι G ⊥) : ModuleCat.{max u v} R)) :
        ∃ (k : K') (x : G.obj k), cokernel.π (colimit.ι G ⊥) (colimit.ι G k x) = d := by
      obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (cokernel.π _)).mp inferInstance d
      obtain ⟨k, x, rfl⟩ := hsurjG z; exact ⟨k, x, rfl⟩
    have hker_π {X Y : ModuleCat.{max u v} R} (g : X ⟶ Y) [Mono g] {y : Y}
        (hy : cokernel.π g y = 0) : ∃ x : X, g x = y :=
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
        (ShortComplex.cokernelSequence g)).mp (TauCeti.cokernelSequence_shortExact g).exact y).mp hy
    have hcond {X Y : ModuleCat.{max u v} R} (g : X ⟶ Y) (x : X) :
        cokernel.π g (g x) = 0 := by
      simp
    refine ⟨(injective_iff_map_eq_zero (LinearMap.lsmul R _ s)).mpr fun d hd ↦ ?_, fun d ↦ ?_⟩
    · obtain ⟨k, x, rfl⟩ := hpi_surj d
      have hsx : cokernel.π (colimit.ι G ⊥) (colimit.ι G k (s • x)) = 0 := by
        change s • cokernel.π (colimit.ι G ⊥) (colimit.ι G k x) = 0 at hd
        rwa [map_smul, map_smul]
      obtain ⟨y, hy⟩ := hker_π (colimit.ι G ⊥) hsx
      obtain ⟨k', _, hk, hfk⟩ := heqG hy
      have : Mono (G.map (homOfLE (bot_le : ⊥ ≤ k'))) := (hG k').1
      have hk' : cokernel.π (G.map (homOfLE (bot_le : ⊥ ≤ k'))) (G.map (homOfLE hk) (s • x)) = 0 :=
        hfk ▸ hcond (G.map (homOfLE (bot_le : ⊥ ≤ k'))) y
      have h0 : cokernel.π (G.map (homOfLE (bot_le : ⊥ ≤ k'))) (G.map (homOfLE hk) x) = 0 :=
        (hG k').2.1 (by dsimp only; rw [← map_smul, ← map_smul, hk', smul_zero])
      obtain ⟨z, hz⟩ := hker_π (G.map (homOfLE (bot_le : ⊥ ≤ k'))) h0
      have hcol : colimit.ι G k x = colimit.ι G ⊥ z := by
        calc colimit.ι G k x = colimit.ι G k' (G.map (homOfLE hk) x) :=
              (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (colimit.w G (homOfLE hk))) x).symm
          _ = colimit.ι G k' (G.map (homOfLE (bot_le : ⊥ ≤ k')) z) := congrArg _ hz.symm
          _ = colimit.ι G ⊥ z :=
              LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (colimit.w G (homOfLE bot_le))) z
      rw [hcol]; exact hcond (colimit.ι G ⊥) z
    · obtain ⟨k, x, rfl⟩ := hpi_surj d
      have : Mono (G.map (homOfLE (bot_le : ⊥ ≤ k))) := (hG k).1
      obtain ⟨u, hu⟩ := (hG k).2.2 (cokernel.π (G.map (homOfLE (bot_le : ⊥ ≤ k))) x)
      obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective (cokernel.π _)).mp inferInstance u
      have hdiff : cokernel.π (G.map (homOfLE (bot_le : ⊥ ≤ k))) (s • y - x) = 0 := by
        rw [map_sub, map_smul]; exact sub_eq_zero.mpr hu
      obtain ⟨z, hz⟩ := hker_π (G.map (homOfLE (bot_le : ⊥ ≤ k))) hdiff
      refine ⟨cokernel.π (colimit.ι G ⊥) (colimit.ι G k y), ?_⟩
      dsimp only; apply sub_eq_zero.mp; rw [← map_smul, ← map_sub, ← map_smul, ← map_sub, ← hz]
      have hcol : colimit.ι G k (G.map (homOfLE (bot_le : ⊥ ≤ k)) z) = colimit.ι G ⊥ z :=
        LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (colimit.w G (homOfLE bot_le))) z
      rw [hcol]; exact hcond (colimit.ι G ⊥) z
  have hWF (j : J) : W (F.map (homOfLE (bot_le : ⊥ ≤ j))) := by
    induction j using SuccOrder.limitRecOn with
    | isMin j hj =>
      have hjb : j = ⊥ := le_antisymm (hj bot_le) bot_le
      subst hjb
      rw [show homOfLE (bot_le : (⊥ : J) ≤ ⊥) = 𝟙 ⊥ from rfl, CategoryTheory.Functor.map_id]
      exact hW_iso _
    | succ j hj ih =>
      have hsplit : F.map (homOfLE (bot_le : ⊥ ≤ Order.succ j)) =
          F.map (homOfLE (bot_le : ⊥ ≤ j)) ≫ F.map (homOfLE (Order.le_succ j)) := by
        rw [← CategoryTheory.Functor.map_comp]; rfl
      rw [hsplit, Φ.iterationFunctor_map_succ j hj]
      exact hW_comp ih (hW_comp (hW_step _) (hW_iso _))
    | isSuccLimit j hj ih =>
      have hbot : ⊥ < j := hj.bot_lt
      let G : Set.Iio j ⥤ ModuleCat.{max u v} R := (Set.principalSegIio j).monotone.functor ⋙ F
      let _ : OrderBot (Set.Iio j) :=
        { bot := ⟨⊥, hbot⟩, bot_le := fun ⟨a, _⟩ ↦ Subtype.mk_le_mk.mpr (bot_le : ⊥ ≤ a) }
      have hcolG : W (colimit.ι G ⊥) := hW_colim G fun ⟨a, ha⟩ ↦ ih a ha
      obtain ⟨hcj⟩ := Functor.IsWellOrderContinuous.nonempty_isColimit (F := F) j hj
      let eLim : colimit G ≅ F.obj j := colimit.isoColimitCocone ⟨_, hcj⟩
      have hmap : F.map (homOfLE (bot_le : ⊥ ≤ j)) = colimit.ι G ⊥ ≫ eLim.hom := by
        simp [eLim, G]
      rw [hmap]; exact hW_comp hcolG (hW_iso _)
  have hWi : W i := hW_comp (hW_iso _) (hW_colim F hWF)
  have hExtC : Subsingleton (Ext RsU C 1) := by
    refine subsingleton_of_forall_eq 0 fun e ↦
      hS0.moduleCat_ext_eq_zero_of_exists_comp_eq (fun φ ↦ ?_) e
    have hsurjC := (colimit_linearOrder_surj_and_eq F).1
    choose jn xn hxn using fun n : ℕ ↦ hsurjC (φ (b n))
    let ord_n : ℕ → Ordinal.{0} := fun n ↦ (Ordinal.ToType.mk.symm (jn n)).1
    have hsup_lt : (⨆ n : ℕ, ord_n n) < Ordinal.omega.{0} 1 :=
      Ordinal.iSup_lt_omega_one fun n ↦ (Ordinal.ToType.mk.symm (jn n)).2
    let j₀ : J := Ordinal.ToType.mk ⟨⨆ n : ℕ, ord_n n, hsup_lt⟩
    have hle_j₀ (n : ℕ) : jn n ≤ j₀ := by
      rw [← Ordinal.ToType.mk.symm.le_iff_le, OrderIso.symm_apply_apply]
      exact Subtype.mk_le_mk.mpr (le_ciSup Ordinal.bddAbove_of_small n)
    let φ₀ : K ⟶ F.obj j₀ := ModuleCat.ofHom <|
      b.constr R fun n ↦ F.map (homOfLE (hle_j₀ n)) (xn n)
    have hφ₀ : φ₀ ≫ colimit.ι F j₀ = ModuleCat.ofHom φ := by
      apply ModuleCat.hom_ext; refine b.ext fun n ↦ ?_
      change colimit.ι F j₀ (b.constr R _ (b n)) = φ (b n)
      rw [b.constr_basis]
      exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (colimit.w F (homOfLE (hle_j₀ n)))) (xn n)).trans (hxn n)
    have hj₀_not_max : ¬ IsMax j₀ := by
      intro hmax
      have hsucc_lt : Order.succ (Ordinal.ToType.mk.symm j₀).1 < Ordinal.omega.{0} 1 := by
        have hlim : Order.IsSuccLimit (Ordinal.omega.{0} 1) := by
          rw [← Cardinal.ord_aleph 1]
          exact Cardinal.isSuccLimit_ord Cardinal.isRegular_aleph_one.aleph0_le
        exact hlim.succ_lt (Ordinal.ToType.mk.symm j₀).2
      let next : J := Ordinal.ToType.mk ⟨Order.succ (Ordinal.ToType.mk.symm j₀).1, hsucc_lt⟩
      have hlt : j₀ < next := by
        rw [← Ordinal.ToType.mk.symm.lt_iff_lt]
        change (Ordinal.ToType.mk.symm j₀).1 < (Ordinal.ToType.mk.symm next).1
        simp only [next, OrderIso.symm_apply_apply]; exact Order.lt_succ _
      exact not_lt_of_ge (hmax hlt.le) hlt
    let eSucc : F.obj (Order.succ j₀) ≅ Φ.succ (F.obj j₀) :=
      Φ.iterationFunctorObjSuccIso j₀ hj₀_not_max
    let incl₀ : K ⟶ ModuleCat.of R (DirectSum (K ⟶ F.obj j₀) fun _ ↦ K) :=
      ModuleCat.ofHom (DirectSum.lof R (K ⟶ F.obj j₀) (fun _ ↦ K) φ₀)
    let ψ_cat : K ⟶ colimit F :=
      incl₀ ≫ pushout.inl (stepM (F.obj j₀)) (stepEv (F.obj j₀)) ≫ eSucc.inv ≫
        colimit.ι F (Order.succ j₀)
    refine ⟨ψ_cat.hom, congrArg ModuleCat.Hom.hom ?_⟩
    change f₀ ≫ ψ_cat = ModuleCat.ofHom φ
    have hfm : f₀ ≫ incl₀ = incl₀ ≫ stepM (F.obj j₀) :=
      ModuleCat.hom_ext <| LinearMap.ext fun k ↦ by
        change DirectSum.lof R (K ⟶ F.obj j₀) (fun _ ↦ K) φ₀ (f₀.hom k) =
          DirectSum.lmap (fun _ ↦ f₀.hom) (DirectSum.lof R (K ⟶ F.obj j₀) (fun _ ↦ K) φ₀ k)
        exact (DirectSum.lmap_lof (R := R) (fun _ : K ⟶ F.obj j₀ ↦ f₀.hom) φ₀ k).symm
    have hiev : incl₀ ≫ stepEv (F.obj j₀) = φ₀ := ModuleCat.hom_ext <| LinearMap.ext fun k ↦
      DirectSum.toModule_lof (R := R) (ι := K ⟶ F.obj j₀) (M := fun _ ↦ K) (N := F.obj j₀)
        (φ := fun ψ ↦ ψ.hom) φ₀ k
    have hstep : Φ.toSucc (F.obj j₀) ≫ eSucc.inv = F.map (homOfLE (Order.le_succ j₀)) :=
      (Φ.iterationFunctor_map_succ j₀ hj₀_not_max).symm
    have hto : pushout.inr (stepM (F.obj j₀)) (stepEv (F.obj j₀)) = Φ.toSucc (F.obj j₀) := rfl
    dsimp only [ψ_cat]
    rw [← Category.assoc f₀ incl₀, hfm, Category.assoc, pushout.condition_assoc, hto,
      ← Category.assoc incl₀, hiev, ← Category.assoc (Φ.toSucc (F.obj j₀)), hstep, colimit.w, hφ₀]
  exact ⟨C, i, hWi.1, hExtC, hWi.2⟩

private lemma exists_embedding_ext_one_zero_and_bijective_smul_cokernel
    {R : Type u} [CommRing R] (s : R) (N : ModuleCat.{max u v} R) :
    ∃ (C : ModuleCat.{max u v} R) (i : N ⟶ C),
      Mono i ∧
      Subsingleton (Ext (ModuleCat.of R (ULift.{v} (Localization.Away s))) C 1) ∧
      Function.Bijective (fun d : (cokernel i : ModuleCat.{max u v} R) ↦ s • d) := by
  let S_pres := (TauCeti.awayPresentation s).map (ModuleCat.uliftFunctor.{v} R)
  have hS_pres : S_pres.ShortExact := (TauCeti.awayPresentation_shortExact s).map_of_exact _
  let K : ModuleCat.{max u v} R := ModuleCat.of R (ULift.{v} R[X])
  let RsU : ModuleCat.{max u v} R := ModuleCat.of R (ULift.{v} (Localization.Away s))
  let eK₁ : S_pres.X₁ ≅ K := eqToIso (by simp [S_pres, K, TauCeti.awayPresentation_X₁])
  let eK₂ : S_pres.X₂ ≅ K := eqToIso (by simp [S_pres, K, TauCeti.awayPresentation_X₂])
  let eRs : S_pres.X₃ ≅ RsU := eqToIso (by simp [S_pres, RsU, TauCeti.awayPresentation_X₃])
  let f₀ : K ⟶ K := eK₁.inv ≫ S_pres.f ≫ eK₂.hom
  let g₀ : K ⟶ RsU := eK₂.inv ≫ S_pres.g ≫ eRs.hom
  have hS0_zero : f₀ ≫ g₀ = 0 := by simp [f₀, g₀, S_pres.zero_assoc]
  have hS0 : (ShortComplex.mk f₀ g₀ hS0_zero).ShortExact :=
    ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk eK₁ eK₂ eRs (by simp [f₀]) (by simp [g₀])) hS_pres
  have : Module.Projective R (ULift.{v} R[X]) :=
    Module.Projective.of_equiv (ULift.moduleEquiv (R := R) (M := R[X])).symm
  have : Projective K := (IsProjective.iff_projective _).mp inferInstance
  let b : Module.Basis ℕ R K :=
    (Polynomial.basisMonomials R).map (ULift.moduleEquiv (R := R) (M := R[X])).symm
  have hbij_one : Function.Bijective (fun x : RsU ↦ s • x) :=
    (ULift.moduleEquiv (R := R) (M := Localization.Away s)).symm.bijective.comp <|
      (TauCeti.bijective_smul_of_localizationAwayModule
        (M := Localization.Away s) (r := s)).comp
        (ULift.moduleEquiv (R := R) (M := Localization.Away s)).bijective
  exact exists_embedding_ext_one_zero_of_shortExact s b hS0 hbij_one N

/-- **Bazzoni–Positselski almost-perfect projective-dimension criterion**: if `s` is a
nonzerodivisor in a commutative ring `R` such that `Localization.Away s` and every quotient
`R ⧸ Ideal.span {s ^ j}` (`j ≥ 1`) are left perfect, then every `R`-module `M : Type v` sitting in
a short exact sequence `0 → F₁ → F₀ → M → 0` with `Module.Flat R F₀` and `Module.Flat R F₁` has
`HasProjectiveDimensionLE (ModuleCat.of R M) 1`. -/
theorem hasProjectiveDimensionLE_one_of_s_almostPerfect
    {R : Type u} [CommRing R] [Small.{v} R] {s : R} (hs : s ∈ nonZeroDivisors R)
    [Ring.IsLeftPerfect (Localization.Away s)]
    (hperfQ : ∀ j ≥ 1, Ring.IsLeftPerfect (R ⧸ Ideal.span {s ^ j}))
    {F₁ F₀ M : Type v} [AddCommGroup F₁] [Module R F₁] [AddCommGroup F₀] [Module R F₀]
    [AddCommGroup M] [Module R M] [Module.Flat R F₀] [Module.Flat R F₁]
    (f : F₁ →ₗ[R] F₀) (g : F₀ →ₗ[R] M)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    HasProjectiveDimensionLE (ModuleCat.of R M) 1 := by
  have : Small.{max u v} R := small_max R
  let R_s := Localization.Away s
  have : Small.{max u v} R_s := small_max R_s
  let F₁u := ULift.{u} F₁; let F₀u := ULift.{u} F₀; let Mu := ULift.{u} M
  have : Module.Flat R F₁u := Module.Flat.ulift
  have : Module.Flat R F₀u := Module.Flat.ulift
  let S_M := (ModuleCat.shortComplexOfCompEqZero f g hfg.linearMap_comp_eq_zero).map
    (ModuleCat.uliftFunctor.{u} R)
  have hS_M : S_M.ShortExact := (ModuleCat.shortComplex_shortExact _ hfg hf hg).map_of_exact _
  have hpd_F₀ : HasProjectiveDimensionLE (ModuleCat.of R F₀u) 1 :=
    hasProjectiveDimensionLE_one_of_flat_of_localized_and_quotient hs F₀u
      (have : Module.Flat R_s (LocalizedModule (Submonoid.powers s) F₀u) :=
        Module.Flat.of_linearEquiv (LocalizedModule.equivTensorProduct _ _)
       Ring.IsLeftPerfect.projective_of_flat _)
      fun j hj ↦ have := hperfQ j hj; Ring.IsLeftPerfect.projective_of_flat _
  have hpd_Mu : HasProjectiveDimensionLE (ModuleCat.of R Mu) 1 := by
    refine hasProjectiveDimensionLT_of_enoughInjectives (ModuleCat.of R Mu) 2 fun N ↦ ?_
    obtain ⟨C, i, hi_mono, hExtC, hbijD⟩ :=
      exists_embedding_ext_one_zero_and_bijective_smul_cokernel.{u, v} s N
    have hExtF₁C : Subsingleton (Ext S_M.X₁ C 1) :=
      subsingleton_ext_one_flat_of_s_almostPerfect hs hperfQ F₁u C hExtC
    have hpd_SM2 : HasProjectiveDimensionLT S_M.X₂ 2 := hpd_F₀
    have hExtMC2 : Subsingleton (Ext (ModuleCat.of R Mu) C 2) := by
      refine subsingleton_of_forall_eq 0 fun e ↦ ?_
      obtain ⟨w, hw⟩ := Ext.contravariant_sequence_exact₃ hS_M C e
        (Ext.eq_zero_of_hasProjectiveDimensionLT _ 2 le_rfl) (by omega : 1 + 1 = 2)
      rw [Subsingleton.elim w 0, Ext.comp_zero] at hw; exact hw.symm
    have hExtMD1 : Subsingleton (Ext (ModuleCat.of R Mu) (cokernel i) 1) := by
      let instModD : Module R_s (cokernel i : ModuleCat.{max u v} R) := hbijD.localizationAwayModule
      have instTowerD : IsScalarTower R R_s (cokernel i : ModuleCat.{max u v} R) :=
        hbijD.isScalarTower_localizationAwayModule
      let D_loc : ModuleCat.{max u v} R_s := ModuleCat.of R_s (cokernel i : ModuleCat.{max u v} R)
      let eD : (ModuleCat.restrictScalars (algebraMap R R_s)).obj D_loc ≅ cokernel i :=
        ModuleCat.restrictScalarsAlgebraMapIso (S := R_s) (cokernel i : ModuleCat.{max u v} R)
      have : PreservesFiniteLimits
          (ModuleCat.extendScalars.{u, u, max u v} (algebraMap R R_s)) := by
        have hmap_ex (S : ShortComplex (ModuleCat.{max u v} R)) (hS : S.Exact) :
            (S.map (ModuleCat.extendScalars.{u, u, max u v} (algebraMap R R_s))).Exact := by
          have : Module.Flat R R_s := inferInstance
          have hEX :
              Function.Exact (LinearMap.lTensor R_s S.f.hom) (LinearMap.lTensor R_s S.g.hom) :=
            Module.Flat.lTensor_exact R_s
              ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS)
          let e (X : ModuleCat.{max u v} R) :
              (ModuleCat.extendScalars.{u, u, max u v} (algebraMap R R_s)).obj X ≅
                ModuleCat.of R_s (TensorProduct R R_s X) :=
            ModuleCat.extendScalarsAlgebraMapIso (S := R_s) X
          have hsq {A B : ModuleCat.{max u v} R} (h : A ⟶ B) :
              (ModuleCat.extendScalars.{u, u, max u v} (algebraMap R R_s)).map h ≫ (e B).hom =
                (e A).hom ≫ ModuleCat.ofHom (LinearMap.baseChange R_s h.hom) := by
            rw [← Iso.inv_comp_eq]; apply ModuleCat.hom_ext
            refine LinearMap.restrictScalars_injective R (TensorProduct.ext' fun r a ↦ ?_)
            exact (congrArg (e B).hom <|
              (congrArg ((ModuleCat.extendScalars (algebraMap R R_s)).map h)
                (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul A r a)).trans
              (ModuleCat.ExtendScalars.map_tmul (algebraMap R R_s) h r a)).trans
              ((ModuleCat.extendScalarsAlgebraMapIso_hom_tmul B r (h a)).trans
                (LinearMap.baseChange_tmul h.hom r a).symm)
          have hcomp0 : ModuleCat.ofHom (LinearMap.baseChange R_s S.f.hom) ≫
              ModuleCat.ofHom (LinearMap.baseChange R_s S.g.hom) = 0 :=
            ModuleCat.hom_ext <| LinearMap.restrictScalars_injective R hEX.linearMap_comp_eq_zero
          exact ShortComplex.exact_of_iso
            (ShortComplex.isoMk (e S.X₁) (e S.X₂) (e S.X₃) (hsq S.f).symm (hsq S.g).symm).symm
            ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
              (ShortComplex.mk _ _ hcomp0)).mpr hEX)
        exact ((((Functor.exact_tfae (ModuleCat.extendScalars.{u, u, max u v}
          (algebraMap R R_s))).out 2 4).mp hmap_ex) :
            PreservesFiniteLimits _ ∧ PreservesFiniteColimits _).1
      let adj := ModuleCat.extendRestrictScalarsAdj.{max u v, u, u} (algebraMap R R_s)
      have hS_loc : (S_M.map (ModuleCat.extendScalars (algebraMap R R_s))).ShortExact :=
        hS_M.map_of_exact _
      have hproj_loc (X : Type (max u v)) [AddCommGroup X] [Module R X] [Module.Flat R X] :
          Projective ((ModuleCat.extendScalars (algebraMap R R_s)).obj (ModuleCat.of R X)) := by
        let eX := (ModuleCat.of R X).extendScalarsLocalizationIso (Submonoid.powers s)
        have : Module.Flat R_s (LocalizedModule (Submonoid.powers s) X) :=
          Module.Flat.of_linearEquiv (LocalizedModule.equivTensorProduct (Submonoid.powers s) X)
        have : Module.Projective R_s (LocalizedModule (Submonoid.powers s) X) :=
          Ring.IsLeftPerfect.projective_of_flat _
        exact Projective.of_iso eX.symm ((IsProjective.iff_projective _).mp inferInstance)
      let Mloc : ModuleCat.{max u v} R_s :=
        (ModuleCat.extendScalars (algebraMap R R_s)).obj (ModuleCat.of R Mu)
      have hpd_F₀loc : HasProjectiveDimensionLT
          (S_M.map (ModuleCat.extendScalars (algebraMap R R_s))).X₂ 1 :=
        projective_iff_hasProjectiveDimensionLT_one.mp (hproj_loc F₀u)
      have hpd_Mloc : HasProjectiveDimensionLE Mloc 1 :=
        hS_loc.hasProjectiveDimensionLT_X₃ 1
          (projective_iff_hasProjectiveDimensionLT_one.mp (hproj_loc F₁u))
          (hasProjectiveDimensionLT_of_ge _ 1 2 (by omega))
      have hproj_Mloc : Module.Projective R_s Mloc :=
        Ring.IsLeftPerfect.projective_of_hasProjectiveDimensionLE (M := (Mloc : Type (max u v))) 1
      have : Projective Mloc :=
        (IsProjective.iff_projective (Mloc : Type (max u v))).mp hproj_Mloc
      have hExtLoc : Subsingleton (Ext Mloc D_loc 1) :=
        subsingleton_of_forall_eq 0 fun x ↦ x.eq_zero_of_projective
      exact ((adj.extEquiv (X := ModuleCat.of R Mu) (Y := D_loc) (n := 1)).trans
        (TauCeti.extAddEquivOfIso (Iso.refl _) eD 1)).subsingleton_congr.mp hExtLoc
    have hS_i := TauCeti.cokernelSequence_shortExact i
    refine subsingleton_of_forall_eq 0 fun e ↦ ?_
    obtain ⟨w, hw⟩ := Ext.covariant_sequence_exact₁ (ModuleCat.of R Mu) hS_i e
      (hExtMC2.elim _ _) (by omega : 1 + 1 = 2)
    have hw0 : w = 0 := Subsingleton.elim (α := Ext (ModuleCat.of R Mu) (cokernel i) 1) w 0
    rw [hw0, Ext.zero_comp] at hw; exact hw.symm
  exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv.{max u v, v}
    (M := ModuleCat.of R Mu) (N := ModuleCat.of R M) ULift.moduleEquiv 1

end PositselskiAlmostPerfect

/-! ### 2. Non-vacuity witness -/

section NonVacuity

/-- Non-vacuity witness: over `Polynomial (ZMod 2)`, the flat module
`Localization.Away (Polynomial.X : Polynomial (ZMod 2))` has free localization at `X` and
vanishing quotients modulo `(X^j)` for every `j ≥ 1`, so
`hasProjectiveDimensionLE_one_of_flat_of_localized_and_quotient` yields projective dimension at
most `1`. -/
theorem hasProjectiveDimensionLE_one_localizationAway_X_zmod_two :
    HasProjectiveDimensionLE
      (ModuleCat.of (Polynomial (ZMod 2))
        (Localization.Away (Polynomial.X : Polynomial (ZMod 2)))) 1 := by
  let R := Polynomial (ZMod 2)
  let s : R := Polynomial.X
  have hs : s ∈ nonZeroDivisors R := Polynomial.X_mem_nonZeroDivisors
  let F := Localization.Away s
  refine hasProjectiveDimensionLE_one_of_flat_of_localized_and_quotient hs F ?_ fun j _ ↦ ?_
  · have : IsLocalizedModule (Submonoid.powers s) (LinearMap.id (R := R) (M := F)) :=
      isLocalizedModule_id (Submonoid.powers s) F F
    let e : LocalizedModule (Submonoid.powers s) F ≃ₗ[F] F :=
      (IsLocalizedModule.iso (Submonoid.powers s)
        (LinearMap.id (R := R) (M := F))).extendScalarsOfIsLocalization (Submonoid.powers s) F
    exact Module.Projective.of_equiv e.symm
  · have htop : Ideal.span {s ^ j} • (⊤ : Submodule R F) = ⊤ := by
      rw [eq_top_iff]; intro x _
      obtain ⟨u, hu⟩ := IsLocalization.map_units F (⟨s ^ j, j, rfl⟩ : Submonoid.powers s)
      rw [Submodule.ideal_span_singleton_smul]
      refine Set.mem_smul_set.mpr ⟨(↑u⁻¹ : F) * x, Submodule.mem_top, ?_⟩
      change (s ^ j) • ((↑u⁻¹ : F) * x) = x
      rw [Algebra.smul_def, show algebraMap R F (s ^ j) = ↑u from hu.symm,
        ← mul_assoc, Units.mul_inv, one_mul]
    have : Subsingleton (F ⧸ (Ideal.span {s ^ j} • (⊤ : Submodule R F))) := by
      rw [htop]; infer_instance
    exact Module.projective_def.mpr ⟨0, fun x ↦ Subsingleton.elim _ _⟩

end NonVacuity

end ModuleCat

/-! ### 3. Bass finitistic characterization and local nilpotent-radical power series -/

namespace Ring

section PerfectFinitistic

open CategoryTheory PowerSeries

universe u v

/-- By Bass's Theorem P (`Ring.isLeftPerfect_tfae`), a nontrivial commutative ring `R` is left
perfect if and only if its big finitistic projective dimension vanishes. -/
theorem isLeftPerfect_iff_finitisticProjectiveDimension_eq_zero (R : Type u) [CommRing R]
    [Nontrivial R] :
    Ring.IsLeftPerfect R ↔ Ring.finitisticProjectiveDimension.{u} R = 0 := by
  have hle_iff : Ring.finitisticProjectiveDimension.{u} R ≤ (0 : ℕ) ↔
      Ring.finitisticProjectiveDimension.{u} R = 0 :=
    ⟨fun h ↦ le_antisymm h (Ring.zero_le_finitisticProjectiveDimension R), fun h ↦ h.le⟩
  rw [← hle_iff, Ring.finitisticProjectiveDimension_le_natCast_iff]
  refine ⟨fun _ M m hm ↦ ?_, fun h0 ↦ ((Ring.isLeftPerfect_tfae R).out 1 3).mpr ?_⟩
  · have : HasProjectiveDimensionLE (ModuleCat.of R M) m := hm
    have hproj : Module.Projective R M :=
      Ring.IsLeftPerfect.projective_of_hasProjectiveDimensionLE M m
    exact (projective_iff_hasProjectiveDimensionLE_zero M).mp
      ((IsProjective.iff_projective (R := R) M).mp hproj)
  · intro M _ _ hpd1
    have hpd0 : HasProjectiveDimensionLE (ModuleCat.of R M) 0 := h0 (ModuleCat.of R M) 1 hpd1
    exact (IsProjective.iff_projective (R := R) M).mpr
      ((projective_iff_hasProjectiveDimensionLE_zero (ModuleCat.of R M)).mpr hpd0)

/-- Every nontrivial commutative left perfect ring has `FPD(R) = 0` in any universe `v` with
`[Small.{v} R]`. -/
theorem finitisticProjectiveDimension_eq_zero_of_isLeftPerfect (R : Type u) [CommRing R]
    [Nontrivial R] [Ring.IsLeftPerfect R] [Small.{v} R] :
    Ring.finitisticProjectiveDimension.{v} R = 0 := by
  refine le_antisymm ?_ (Ring.zero_le_finitisticProjectiveDimension R)
  change Ring.finitisticProjectiveDimension.{v} R ≤ (0 : ℕ)
  rw [Ring.finitisticProjectiveDimension_le_natCast_iff]
  intro M m hm
  have : HasProjectiveDimensionLE (ModuleCat.of R M) m := hm
  have hproj : Module.Projective R M :=
    Ring.IsLeftPerfect.projective_of_hasProjectiveDimensionLE M m
  exact (projective_iff_hasProjectiveDimensionLE_zero M).mp
    ((IsProjective.iff_projective (R := R) M).mp hproj)

/-- Every nontrivial commutative left perfect ring has `FFD(R) = 0` in any universe `v` with
`[Small.{v} R]`. -/
theorem finitisticFlatDimension_eq_zero_of_isLeftPerfect (R : Type u) [CommRing R]
    [Nontrivial R] [Ring.IsLeftPerfect R] [Small.{v} R] :
    Ring.finitisticFlatDimension.{v} R = 0 := by
  refine le_antisymm ?_ (Ring.zero_le_finitisticFlatDimension R)
  change Ring.finitisticFlatDimension.{v} R ≤ (0 : ℕ)
  rw [Ring.finitisticFlatDimension_le_natCast_iff]
  have hall : ∀ (m : ℕ) (M : Type v) [AddCommGroup M] [Module R M],
      Module.HasFlatDimensionLE R M m → Module.HasFlatDimensionLE R M 0 := by
    intro m
    induction m with
    | zero => intro M _ _ h; exact h
    | succ m ih =>
      intro M _ _ h
      rw [Module.hasFlatDimensionLE_succ_iff] at h
      obtain ⟨F, hAG, hMod, f, hF, hf, hker⟩ := h
      have hker0 : Module.Flat R (LinearMap.ker f) :=
        Module.hasFlatDimensionLE_zero_iff.mp (ih (LinearMap.ker f) hker)
      have hker_proj : Module.Projective R (LinearMap.ker f) :=
        Ring.IsLeftPerfect.projective_of_flat (LinearMap.ker f)
      have hF_proj : Module.Projective R F := Ring.IsLeftPerfect.projective_of_flat F
      have hker_pd0 : HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.ker f)) 0 :=
        (projective_iff_hasProjectiveDimensionLE_zero _).mp
          ((IsProjective.iff_projective (R := R) (LinearMap.ker f)).mp hker_proj)
      have hM_pd1 : HasProjectiveDimensionLE (ModuleCat.of R M) 1 :=
        (f.hasProjectiveDimensionLE_succ_iff_ker hf 0).mpr hker_pd0
      have hM_proj : Module.Projective R M :=
        Ring.IsLeftPerfect.projective_of_hasProjectiveDimensionLE M 1
      have : Module.Flat R M := inferInstance
      exact Module.hasFlatDimensionLE_zero_of_flat
  exact fun M m hm ↦ hall m M hm

private lemma isNilpotent_ker_powerSeries_map {R : Type u} [CommRing R] {I : Ideal R}
    (hI : IsNilpotent I) :
    IsNilpotent (RingHom.ker (PowerSeries.map (Ideal.Quotient.mk I))) := by
  obtain ⟨s, hs⟩ := hI
  have hs_bot : I ^ s = ⊥ := hs.trans Ideal.zero_eq_bot
  refine ⟨s, ?_⟩
  rw [Ideal.zero_eq_bot, eq_bot_iff]
  intro g hg
  rw [Ideal.mem_bot]
  ext d
  rw [map_zero]
  have hmem_coeff : ∀ (k : ℕ) (f : R⟦X⟧),
      f ∈ (RingHom.ker (PowerSeries.map (Ideal.Quotient.mk I))) ^ k →
      ∀ m, PowerSeries.coeff m f ∈ I ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro f hf
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf ?_ ?_
      · intro p hp q hq m
        rw [PowerSeries.coeff_mul, pow_succ]
        refine Submodule.sum_mem _ fun uv _ ↦ ?_
        have hq_mem : PowerSeries.coeff uv.2 q ∈ I := by
          rw [RingHom.mem_ker] at hq
          have hc := congrArg (PowerSeries.coeff uv.2) hq
          rw [PowerSeries.coeff_map, map_zero, Ideal.Quotient.eq_zero_iff_mem] at hc
          exact hc
        exact Ideal.mul_mem_mul (ih p hp uv.1) hq_mem
      · intro x y hx hy m
        rw [map_add]
        exact Submodule.add_mem _ (hx m) (hy m)
  exact Ideal.mem_bot.mp (hs_bot ▸ hmem_coeff s g hg d)

/-- Over any commutative left perfect ring `R`, every truncation quotient
`R⟦X⟧ ⧸ Ideal.span {X ^ n}` is left perfect. -/
theorem isLeftPerfect_powerSeries_quotient_span_X_pow (R : Type u) [CommRing R]
    [Ring.IsLeftPerfect R] :
    ∀ n : ℕ, Ring.IsLeftPerfect (R⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : R⟦X⟧) ^ n})
  | 0 => by
    rw [pow_zero, Ideal.span_singleton_one]
    have : Subsingleton (R⟦X⟧ ⧸ (⊤ : Ideal R⟦X⟧)) := Ideal.Quotient.subsingleton_iff.mpr rfl
    refine ((Ring.isLeftPerfect_tfae (R⟦X⟧ ⧸ (⊤ : Ideal R⟦X⟧))).out 1 4).mpr ?_
    intro a _
    exact ⟨0, Subsingleton.elim _ _⟩
  | n + 1 => by
    let Q := R⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : R⟦X⟧) ^ (n + 1)}
    let π : R⟦X⟧ →+* Q := Ideal.Quotient.mk _
    let xbar : Q := π PowerSeries.X
    let J : Ideal Q := Ideal.span {xbar}
    have hxbar_pow : xbar ^ (n + 1) = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
    have hJ_nil : IsNilpotent J := by
      refine ⟨n + 1, ?_⟩
      rw [Ideal.span_singleton_pow, hxbar_pow, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    let φ : Q →+* R :=
      Ideal.Quotient.lift (Ideal.span {(PowerSeries.X : R⟦X⟧) ^ (n + 1)})
        PowerSeries.constantCoeff (fun f hf ↦ by
          obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hf
          simp [map_mul, map_pow])
    have hφ_surj : Function.Surjective φ := fun r ↦
      ⟨π (PowerSeries.C r), by change PowerSeries.constantCoeff (PowerSeries.C r) = r; simp⟩
    have hφ_ker : RingHom.ker φ = J := by
      ext q
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
      change PowerSeries.constantCoeff f = 0 ↔ π f ∈ J
      refine ⟨fun hf0 ↦ ?_, fun hqJ ↦ ?_⟩
      · have hdecomp := PowerSeries.eq_X_pow_mul_shift_add_trunc 1 f
        rw [pow_one, PowerSeries.trunc_one_left, PowerSeries.coeff_zero_eq_constantCoeff, hf0,
          map_zero, Polynomial.coe_zero, add_zero] at hdecomp
        rw [hdecomp, map_mul]
        exact Ideal.mem_span_singleton.mpr ⟨π (PowerSeries.mk fun i ↦ PowerSeries.coeff (i + 1) f),
          rfl⟩
      · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hqJ
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective c
        have hfg : π f = π (PowerSeries.X * g) := by rw [map_mul]; exact hc
        have h := congrArg φ hfg
        change PowerSeries.constantCoeff f = PowerSeries.constantCoeff (PowerSeries.X * g) at h
        simpa using h
    let eQ : (Q ⧸ J) ≃+* R :=
      (Ideal.quotEquivOfEq hφ_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ_surj)
    have : Ring.IsLeftPerfect (Q ⧸ J) := eQ.symm.isLeftPerfect_iff.mp ‹Ring.IsLeftPerfect R›
    exact Ring.IsLeftPerfect.of_isNilpotent_ker hJ_nil

/-- Over a local commutative ring `R` whose maximal ideal is nilpotent,
`Localization.Away (PowerSeries.X : R⟦X⟧)` is left perfect. -/
theorem isLeftPerfect_localizationAway_X_of_isLocalRing_of_isNilpotent
    (R : Type u) [CommRing R] [IsLocalRing R]
    (hJ : IsNilpotent (IsLocalRing.maximalIdeal R)) :
    Ring.IsLeftPerfect (Localization.Away (PowerSeries.X : R⟦X⟧)) := by
  let k := IsLocalRing.ResidueField R
  let π : R →+* k := IsLocalRing.residue R
  have hπ_surj : Function.Surjective π := Ideal.Quotient.mk_surjective
  let Φ : R⟦X⟧ →+* k⟦X⟧ := PowerSeries.map π
  have hΦ_surj : Function.Surjective Φ := PowerSeries.map_surjective π hπ_surj
  have hkerΦ_nil : IsNilpotent (RingHom.ker Φ) := isNilpotent_ker_powerSeries_map hJ
  have hΦX : Φ PowerSeries.X = PowerSeries.X := PowerSeries.map_X π
  let D := Localization.Away (PowerSeries.X : R⟦X⟧)
  let K := Localization.Away (PowerSeries.X : k⟦X⟧)
  have hAwayK : IsLocalization.Away (Φ PowerSeries.X) K := by rw [hΦX]; infer_instance
  let Ψ : D →+* K := IsLocalization.Away.map D K Φ PowerSeries.X
  have hΨ_surj : Function.Surjective Ψ := by
    rw [IsLocalization.Away.map_surjective_iff]
    intro a
    obtain ⟨b, rfl⟩ := hΦ_surj a
    exact ⟨b, 0, by simp⟩
  have hsub_map : Submonoid.map Φ (Submonoid.powers (PowerSeries.X : R⟦X⟧)) =
      Submonoid.powers (PowerSeries.X : k⟦X⟧) := by rw [Submonoid.map_powers, hΦX]
  have hΨ_eq : Ψ = IsLocalization.map (S := D) K Φ
      (hsub_map.symm ▸ (Submonoid.powers (PowerSeries.X : R⟦X⟧)).le_comap_map) := rfl
  have hkerΨ_nil : IsNilpotent (RingHom.ker Ψ) := by
    rw [hΨ_eq, IsLocalization.ker_map (S := D) (Q := K) Φ hsub_map]
    obtain ⟨s, hs⟩ := hkerΦ_nil
    exact ⟨s, by rw [Ideal.zero_eq_bot, ← Ideal.map_pow, hs, Ideal.zero_eq_bot, Ideal.map_bot]⟩
  let eK : K ≃+* LaurentSeries k :=
    (IsLocalization.algEquiv (Submonoid.powers (PowerSeries.X : k⟦X⟧)) K
      (LaurentSeries k)).toRingEquiv
  have : Ring.IsLeftPerfect (LaurentSeries k) := Ring.IsLeftPerfect.of_isSemiprimaryRing
  have hK_perf : Ring.IsLeftPerfect K := eK.symm.isLeftPerfect_iff.mp this
  let eQ : (D ⧸ RingHom.ker Ψ) ≃+* K := RingHom.quotientKerEquivOfSurjective hΨ_surj
  have : Ring.IsLeftPerfect (D ⧸ RingHom.ker Ψ) := eQ.symm.isLeftPerfect_iff.mp hK_perf
  exact Ring.IsLeftPerfect.of_isNilpotent_ker hkerΨ_nil

/-- If `R` is a local commutative ring whose maximal ideal is nilpotent, then
`FPD(R⟦X⟧) = 1` and `FFD(R⟦X⟧) = 1`. -/
theorem finitisticDimensions_powerSeries_of_isLocalRing_of_isNilpotent
    (R : Type u) [CommRing R] [IsLocalRing R]
    (hJ : IsNilpotent (IsLocalRing.maximalIdeal R)) :
    Ring.finitisticProjectiveDimension.{u} R⟦X⟧ = 1 ∧
      Ring.finitisticFlatDimension.{u} R⟦X⟧ = 1 := by
  have : Ring.IsLeftPerfect R :=
    Ring.IsLeftPerfect.of_isLocalRing_of_isTNilpotent (Ideal.IsTNilpotent.of_isNilpotent hJ)
  let D := Localization.Away (PowerSeries.X : R⟦X⟧)
  have : Ring.IsLeftPerfect D :=
    isLeftPerfect_localizationAway_X_of_isLocalRing_of_isNilpotent R hJ
  have hX : (PowerSeries.X : R⟦X⟧) ∈ nonZeroDivisors R⟦X⟧ :=
    MvPowerSeries.X_mem_nonZeroDivisors
  have hntD : Nontrivial D :=
    ⟨⟨0, 1, fun h01 ↦ by
      rw [← map_zero (algebraMap R⟦X⟧ D), ← map_one (algebraMap R⟦X⟧ D),
        IsLocalization.eq_iff_exists (Submonoid.powers (PowerSeries.X : R⟦X⟧))] at h01
      obtain ⟨⟨_, n, rfl⟩, hn⟩ := h01
      simp only [mul_zero, mul_one] at hn
      exact zero_notMem_nonZeroDivisors (hn ▸ pow_mem hX n)⟩⟩
  have hFFD_R : Ring.finitisticFlatDimension.{u} R = 0 :=
    finitisticFlatDimension_eq_zero_of_isLeftPerfect R
  have hFFD_D : Ring.finitisticFlatDimension.{u} D = 0 :=
    finitisticFlatDimension_eq_zero_of_isLeftPerfect D
  have hFFD_A : Ring.finitisticFlatDimension.{u} R⟦X⟧ = 1 := by
    rw [Ring.finitisticFlatDimension_powerSeries R, hFFD_R, hFFD_D, zero_add, sup_of_le_left]
    exact zero_le_one
  have hFPD_R : Ring.finitisticProjectiveDimension.{u} R = 0 :=
    finitisticProjectiveDimension_eq_zero_of_isLeftPerfect R
  have hFPD_ge : (1 : WithBot ℕ∞) ≤ Ring.finitisticProjectiveDimension.{u} R⟦X⟧ := by
    have h1 := Ring.finitisticProjectiveDimension_add_one_le_powerSeries.{u} R
    rwa [hFPD_R, zero_add] at h1
  have hFPD_le : Ring.finitisticProjectiveDimension.{u} R⟦X⟧ ≤ (1 : ℕ) := by
    rw [Ring.finitisticProjectiveDimension_le_natCast_iff]
    intro M m hm
    have : HasProjectiveDimensionLE (ModuleCat.of R⟦X⟧ M) m := hm
    have hfd_fin : Module.flatDimension R⟦X⟧ M ≠ ⊤ :=
      Module.flatDimension_ne_top_iff.mpr
        ⟨m, Module.HasFlatDimensionLE.of_hasProjectiveDimensionLE (n := m)⟩
    have hfd_le1 : Module.HasFlatDimensionLE R⟦X⟧ M 1 := by
      have hle := Ring.flatDimension_le_finitisticFlatDimension M hfd_fin
      rw [hFFD_A] at hle
      exact (Module.flatDimension_le_iff 1).mp hle
    rw [Module.hasFlatDimensionLE_succ_iff] at hfd_le1
    obtain ⟨F₀, hAG₀, hMod₀, g, hFlat₀, hg, hker0⟩ := hfd_le1
    have hFlat₁ : Module.Flat R⟦X⟧ (LinearMap.ker g) :=
      Module.hasFlatDimensionLE_zero_iff.mp hker0
    exact ModuleCat.hasProjectiveDimensionLE_one_of_s_almostPerfect hX
      (fun j _ ↦ isLeftPerfect_powerSeries_quotient_span_X_pow R j)
      (LinearMap.ker g).subtype g Subtype.val_injective (LinearMap.exact_subtype_ker_map g) hg
  exact ⟨le_antisymm hFPD_le hFPD_ge, hFFD_A⟩

end PerfectFinitistic

end Ring
