/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.EtaleDim.AffineEtaleCoproduct
public import PaperLib.NumberTheory.Iwasawa.EtaleDim.ClosedFiberSplit
public import PaperLib.NumberTheory.Iwasawa.EtaleDim.FieldEtaleGalois
public import PaperLib.NumberTheory.Iwasawa.EtaleDim.GenericPointPush
public import PaperLib.NumberTheory.Iwasawa.EtaleDim.GenericPointVanishing
public import PaperLib.NumberTheory.Iwasawa.EtaleDim.SliceEtalePullback
public import PaperLib.NumberTheory.Iwasawa.EtaleDim.TwoRowLeray

import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Injective.Resolution
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution
import TauCeti.RepresentationTheory.Homological.ContCohomology.Functoriality
import TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution.ChangeOfGroup
import TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution.Comparison

/-!
# Local Vanishing, Pushforward Comparison, and Coproduct Support in Étale Cohomology

Following J. S. Milne (*Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Ch. II, §2) and
M. Artin, A. Grothendieck, and J.-L. Verdier (*SGA 4*, Exposé V–VII), this module establishes three
reusable cohomological tools under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Dedekind `R^1 j_* μ_n` Decomposition**:
   for any Dedekind domain `R` with fraction field `K` and `IsUnit (n : R)`, identifies
   `∐_v i_{v,*} (ℤ/n) ≅ R^1 j_* μ_n` via the short exact sequence
   `0 → Div_R --(n • ·)--> Div_R → R^1 j_* μ_n → 0` factoring the Kummer connecting map
   (`exists_r1GenericPushMuIso_dedekind`).
2. **Acyclic Pushforward Cohomology Presheaves and Coproduct Finite Support**:
   identifies `(u_* E).cohomologyPresheaf q ≅ u.op ⋙ E.cohomologyPresheaf q` whenever
   `R^k u_* E = 0` for all `k ≥ 1` (`cohomologyPresheafPushforwardIso`), provides functorial
   connecting maps `h'Delta` on sheaf cohomology presheaves, and proves that every class in
   `(∐ G).H' 1 U` over an affine étale scheme `U` decomposes as a finite sum over summands
   (`exists_finset_decomp_H'1_coproduct`).
3. **Local Stabilizer Vanishing on Field Étale Sites**:
   shows that a cohomology class `x ∈ (galoisSheaf K Y).H' (n + 1) U` pulls back to zero along
   `f : W ⟶ U` whenever its cocycle restriction vanishes in continuous cohomology
   `H^{n+1}_cont(Γ_w, Y)` at every open point stabilizer `Γ_w` of `W`
   (`galoisSheaf_H'_kill_of_contCohom_kill`).
-/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory CategoryTheory.Limits Opposite
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open PaperLib.EtaleCohomology PaperLib.NumberTheory.Iwasawa.DedekindEtalePic
open PaperLib.NumberTheory.Iwasawa.EtaleDim.AffineEtaleCoproduct
open PaperLib.NumberTheory.Iwasawa.EtaleDim.ClosedFiberSplit
open PaperLib.NumberTheory.Iwasawa.EtaleDim.ClosedImmersionExact
open PaperLib.NumberTheory.Iwasawa.EtaleDim.FieldEtaleGalois
open PaperLib.NumberTheory.Iwasawa.EtaleDim.GenericPointPush
open PaperLib.NumberTheory.Iwasawa.EtaleDim.GenericPointVanishing
open PaperLib.NumberTheory.Iwasawa.EtaleDim.SliceEtalePullback
open PaperLib.NumberTheory.Iwasawa.EtaleDim.StrictHenselPush
open PaperLib.NumberTheory.Iwasawa.EtaleDim.TwoRowLeray
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.EtaleYonedaCup hiding ZModULift
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme
  TauCeti.CategoryTheory TauCeti.ContCohomology

namespace PaperLib.NumberTheory.Iwasawa.EtaleDim.EtaleLocalVanishing

universe u

/-! ### Section 1: Dedekind `R^1 j_* μ_n` Decomposition -/

section DedekindR1Mu

private def constIntToZModDed (R : Type u) [CommRing R] (n : ℕ) :
    constInt R ⟶ constZMod R n :=
  (constantSheaf (specScheme R).smallEtaleTopology AddCommGrpCat.{u}).map
    (AddCommGrpCat.ofHom
      { toFun := fun k ↦ ULift.up (k.down : ZMod n)
        map_zero' := ULift.ext Int.cast_zero
        map_add' := fun _ _ ↦ ULift.ext (Int.cast_add _ _) })

private lemma shortExact_constInt_constZMod (R : Type u) [CommRing R] {n : ℕ} (hn : 0 < n) :
    ∃ h0 : (n • 𝟙 (constInt R)) ≫ constIntToZModDed R n = 0,
      ShortComplex.ShortExact (ShortComplex.mk (n • 𝟙 (constInt R)) (constIntToZModDed R n) h0) :=
  by
  let fZ : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ AddCommGrpCat.of (ULift.{u} ℤ) :=
    n • 𝟙 (AddCommGrpCat.of (ULift.{u} ℤ))
  let gZ : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ AddCommGrpCat.of (ULift.{u} (ZMod n)) :=
    AddCommGrpCat.ofHom
      { toFun := fun k ↦ ULift.up (k.down : ZMod n)
        map_zero' := ULift.ext Int.cast_zero
        map_add' := fun _ _ ↦ ULift.ext (Int.cast_add _ _) }
  have hfg : fZ ≫ gZ = 0 := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun k ↦ ULift.ext (by
    change ((n • k.down : ℤ) : ZMod n) = 0
    rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]))
  have hSE_Z : (ShortComplex.mk fZ gZ hfg).ShortExact := by
    refine
      { exact := (ShortComplex.ab_exact_iff _).mpr fun k hk ↦ ?_
        mono_f := (AddCommGrpCat.mono_iff_injective _).mpr
          ((injective_iff_map_eq_zero _).mpr fun k hk ↦ ULift.ext (by
            have h1 : (n : ℤ) * k.down = 0 := by
              simpa [fZ, nsmul_eq_mul] using congrArg ULift.down hk
            exact (mul_eq_zero.mp h1).resolve_left (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hn))))
        epi_g := (AddCommGrpCat.epi_iff_surjective _).mpr fun y ↦ by
          obtain ⟨k, hk⟩ := ZMod.intCast_surjective y.down
          exact ⟨⟨k⟩, ULift.ext hk⟩ }
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k.down n).mp (congrArg ULift.down hk)
    exact ⟨⟨q⟩, ULift.ext (by simpa [fZ, nsmul_eq_mul, mul_comm] using hq.symm)⟩
  let cs := constantSheaf (specScheme R).smallEtaleTopology AddCommGrpCat.{u}
  have _ : cs.Additive := Functor.additive_of_preserves_binary_products cs
  have _ : PreservesFiniteLimits cs := comp_preservesFiniteLimits _ _
  have _ : PreservesColimitsOfSize.{0, 0} cs :=
    (constantSheafAdj (specScheme R).smallEtaleTopology AddCommGrpCat.{u}
      (isTerminalEtaleId (specScheme R))).leftAdjoint_preservesColimits
  have _ : PreservesFiniteColimits cs := PreservesColimitsOfSize.preservesFiniteColimits cs
  have hf_eq : cs.map fZ = n • 𝟙 (constInt R) := by
    dsimp only [fZ]; rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  have h0 : (n • 𝟙 (constInt R)) ≫ constIntToZModDed R n = 0 := by
    change (n • 𝟙 (constInt R)) ≫ cs.map gZ = 0
    rw [← hf_eq, ← cs.map_comp, hfg, cs.map_zero]
  refine ⟨h0, ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := (ShortComplex.mk fZ gZ hfg).map cs)
      (S₂ := ShortComplex.mk (n • 𝟙 (constInt R)) (constIntToZModDed R n) h0)
      (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by change 𝟙 _ ≫ (n • 𝟙 (constInt R)) = cs.map fZ ≫ 𝟙 _; simp [hf_eq])
      ((Category.id_comp _).trans (Category.comp_id _).symm))
    (hSE_Z.map_of_exact cs)⟩

private lemma isIso_stalk_coproduct_closedPoint {R : Type u} [CommRing R] [IsDedekindDomain R]
    (x : PrimeSpectrum R) (hx0 : x.asIdeal ≠ ⊥)
    (G : ∀ v : HeightOneSpectrum R, EtSh (R ⧸ v.asIdeal)) :
    let _ : HasColimitsOfShape (Discrete (HeightOneSpectrum R)) (EtSh R) :=
      CategoryTheory.Sheaf.instHasColimitsOfShape
    let Fv (v : HeightOneSpectrum R) := (closedPointPushforward R v.asIdeal).obj (G v)
    let fib := (shSitePoint R (ptSepClos R x)).sheafFiber (A := AddCommGrpCat.{u})
    IsIso (fib.map (Limits.Sigma.ι Fv ⟨x.asIdeal, x.isPrime, hx0⟩)) := by
  classical
  let _ : HasColimitsOfShape (Discrete (HeightOneSpectrum R)) (EtSh R) :=
    CategoryTheory.Sheaf.instHasColimitsOfShape
  let Fv (v : HeightOneSpectrum R) := (closedPointPushforward R v.asIdeal).obj (G v)
  let fib := (shSitePoint R (ptSepClos R x)).sheafFiber (A := AddCommGrpCat.{u})
  let v₀ : HeightOneSpectrum R := ⟨x.asIdeal, x.isPrime, hx0⟩
  let hc := isColimitOfPreserves fib (coproductIsCoproduct Fv)
  let coc : Cocone (Discrete.functor Fv ⋙ fib) := Cocone.mk (fib.obj (Fv v₀))
    { app := fun ⟨v⟩ ↦ if h : v = v₀ then eqToHom (congrArg (fun w ↦ fib.obj (Fv w)) h) else 0
      naturality := fun ⟨v⟩ ⟨w⟩ f ↦ by
        have hvw : v = w := Discrete.eq_of_hom f; subst hvw
        have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp }
  refine ⟨⟨hc.desc coc, by simpa [coc] using hc.fac coc ⟨v₀⟩, hc.hom_ext fun ⟨v⟩ ↦ ?_⟩⟩
  by_cases hv : v = v₀
  · subst hv
    have hf' : fib.map (Limits.Sigma.ι Fv v₀) ≫ hc.desc coc = 𝟙 _ := by
      simpa [coc] using hc.fac coc ⟨v₀⟩
    change (fib.map (Limits.Sigma.ι Fv v₀) ≫ hc.desc coc) ≫ _ = _ ≫ 𝟙 _
    rw [hf', Category.id_comp, Category.comp_id]; rfl
  · exact (isZero_stalk_closedPointPushforward_of_ne R v.asIdeal _ _ (by
      rw [ker_algebraMap_ptSepClos]; intro hle
      exact hv (HeightOneSpectrum.ext (v.isMaximal.eq_of_le x.isPrime.ne_top hle)))).eq_of_src _ _

private lemma preservesZeroMorphisms_stalkFiber {R : Type u} [CommRing R] (x : PrimeSpectrum R) :
    ((shSitePoint R (ptSepClos R x)).sheafFiber (A := AddCommGrpCat.{u})).PreservesZeroMorphisms :=
  ⟨fun X Y ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦ by
    let Φ := shSitePoint R (ptSepClos R x)
    obtain ⟨U, u, s, rfl⟩ := Φ.toPresheafFiber_jointly_surjective (P := X.obj) z
    change (Φ.presheafFiber.map (0 : X ⟶ Y).hom).hom (Φ.toPresheafFiber U u X.obj s) = 0
    refine (ConcreteCategory.comp_apply (Φ.toPresheafFiber U u X.obj)
      (Φ.presheafFiber.map (0 : X ⟶ Y).hom) s).symm.trans ?_
    rw [ConcreteCategory.congr_hom (Φ.toPresheafFiber_naturality (0 : X ⟶ Y).hom U u) s]
    change Φ.toPresheafFiber U u Y.obj 0 = 0
    exact map_zero _)⟩

/-- **Dedekind `R^1 j_* μ_n` Decomposition**: for any Dedekind domain `R` with fraction field `K`,
`0 < n`, and `IsUnit (n : R)`,
`∐_v i_{v,*} (ℤ/n) ≅ R^1 j_* μ_n`, together with the short exact sequence
`0 → Div_R --(n • ·)--> Div_R --q--> R^1 j_* μ_n → 0` factoring the Kummer connecting map. -/
theorem exists_r1GenericPushMuIso_dedekind (R K : Type u) [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (n : ℕ) (hn : 0 < n) (hnR : IsUnit (n : R)) :
    let _ : HasColimitsOfShape (Discrete (HeightOneSpectrum R)) (EtSh R) :=
      CategoryTheory.Sheaf.instHasColimitsOfShape
    let hnK : IsUnit ((n : ℕ) : Γ(specScheme K, ⊤)) :=
      (isUnit_natCast_specScheme_iff K n).mpr
        (by rw [← map_natCast (algebraMap R K) n]; exact hnR.map (algebraMap R K))
    let hKummer := shortExact_etaleKummerSequence (specScheme K) n hnK
    let δ := genericPushConnectingDelta R K hKummer
    ∃ (q : etaleDivisorSheaf R ⟶
        (genericHigherDirectImage R K 1).obj (muEtaleSheaf (specScheme K) n))
      (_ : (∐ fun v : HeightOneSpectrum R ↦
          (closedPointPushforward R v.asIdeal).obj (constZMod (R ⧸ v.asIdeal) n)) ≅
        (genericHigherDirectImage R K 1).obj (muEtaleSheaf (specScheme K) n))
      (hq0 : (n • 𝟙 (etaleDivisorSheaf R)) ≫ q = 0),
      Epi q ∧ etaleDivisorMap R K ≫ q = δ ∧
      ShortComplex.ShortExact (ShortComplex.mk (n • 𝟙 (etaleDivisorSheaf R)) q hq0) := by
  let _ : HasColimitsOfShape (Discrete (HeightOneSpectrum R)) (EtSh R) :=
    CategoryTheory.Sheaf.instHasColimitsOfShape
  have hnK : IsUnit ((n : ℕ) : Γ(specScheme K, ⊤)) :=
    (isUnit_natCast_specScheme_iff K n).mpr
      (by rw [← map_natCast (algebraMap R K) n]; exact hnR.map (algebraMap R K))
  have hnRΓ : IsUnit ((n : ℕ) : Γ(specScheme R, ⊤)) := (isUnit_natCast_specScheme_iff R n).mpr hnR
  let hKummer := shortExact_etaleKummerSequence (specScheme K) n hnK
  let δ : (genericPushforward R K).obj (gmEtaleSheaf (specScheme K)) ⟶
      (genericHigherDirectImage R K 1).obj (muEtaleSheaf (specScheme K) n) :=
    genericPushConnectingDelta R K hKummer
  have hR1_ex := shortExact_genericPush_r1 R K hKummer (isZero_r1_genericPush_gm R K)
  have _ : (genericPushforward R K).Additive := Functor.additive_of_preserves_binary_products _
  have _ : Epi δ := hR1_ex.2.epi_g
  have hmulδ : (n • 𝟙 ((genericPushforward R K).obj (gmEtaleSheaf (specScheme K)))) ≫ δ = 0 := by
    have h1 : (genericPushforward R K).map (etalePowHom (specScheme K) n) ≫ δ = 0 :=
      genericPushforward_map_g_comp_connectingDelta R K hKummer
    have hpow : (genericPushforward R K).map (etalePowHom (specScheme K) n) =
        n • 𝟙 ((genericPushforward R K).obj (gmEtaleSheaf (specScheme K))) := by
      rw [etalePowHom_eq_nsmul, Functor.map_nsmul, CategoryTheory.Functor.map_id]
    rwa [hpow] at h1
  have hgmδ : gmToGenericPushGm R K ≫ δ = 0 := by
    have _ : Epi (etalePowHom (specScheme R) n) :=
      (shortExact_etaleKummerSequence (specScheme R) n hnRΓ).epi_g
    have _ : Epi (n • 𝟙 (gmEtaleSheaf (specScheme R))) := by rwa [← etalePowHom_eq_nsmul]
    have hcomm : (n • 𝟙 (gmEtaleSheaf (specScheme R))) ≫ gmToGenericPushGm R K =
        gmToGenericPushGm R K ≫ (n • 𝟙 _) := by
      rw [Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul, Category.comp_id]
    exact (cancel_epi (n • 𝟙 (gmEtaleSheaf (specScheme R)))).mp (by
      rw [← Category.assoc, hcomm, Category.assoc, hmulδ, comp_zero, comp_zero])
  have _ : IsIso (etaleDivisorComparison R K) := isIso_etaleDivisorComparison R K
  let q : etaleDivisorSheaf R ⟶
      (genericHigherDirectImage R K 1).obj (muEtaleSheaf (specScheme K) n) :=
    etaleDivisorComparison R K ≫ cokernel.desc (gmToGenericPushGm R K) δ hgmδ
  have hfac : etaleDivisorMap R K ≫ q = δ := by
    change (cokernel.π (gmToGenericPushGm R K) ≫ (asIso (etaleDivisorComparison R K)).inv) ≫
      ((asIso (etaleDivisorComparison R K)).hom ≫ cokernel.desc (gmToGenericPushGm R K) δ hgmδ) = δ
    rw [Category.assoc, Iso.inv_hom_id_assoc]; exact cokernel.π_desc _ _ _
  have _ : Epi (etaleDivisorMap R K) := (shortExact_etaleDivisorSequence R K).epi_g
  have hEpi_q : Epi q := by
    have _ : Epi (etaleDivisorMap R K ≫ q) := hfac.symm ▸ (inferInstance : Epi δ)
    exact epi_of_epi (etaleDivisorMap R K) q
  have hq0 : (n • 𝟙 (etaleDivisorSheaf R)) ≫ q = 0 := by
    have hcomm : etaleDivisorMap R K ≫ (n • 𝟙 (etaleDivisorSheaf R)) =
        (n • 𝟙 _) ≫ etaleDivisorMap R K := by
      rw [Preadditive.comp_nsmul, Category.comp_id, Preadditive.nsmul_comp, Category.id_comp]
    exact (cancel_epi (etaleDivisorMap R K)).mp (by
      rw [← Category.assoc, hcomm, Category.assoc, hfac, hmulδ, comp_zero])
  let FvZ (v : HeightOneSpectrum R) := (closedPointPushforward R v.asIdeal).obj
    (constInt (R ⧸ v.asIdeal))
  let FvM (v : HeightOneSpectrum R) := (closedPointPushforward R v.asIdeal).obj
    (constZMod (R ⧸ v.asIdeal) n)
  let pv (v : HeightOneSpectrum R) : FvZ v ⟶ FvM v :=
    (closedPointPushforward R v.asIdeal).map (constIntToZModDed (R ⧸ v.asIdeal) n)
  have hSE_v (v : HeightOneSpectrum R) :
      ∃ h0 : (n • 𝟙 (FvZ v)) ≫ pv v = 0,
        ShortComplex.ShortExact (ShortComplex.mk (n • 𝟙 (FvZ v)) (pv v) h0) := by
    obtain ⟨h0, hSE⟩ := shortExact_constInt_constZMod (R ⧸ v.asIdeal) hn
    let push := closedPointPushforward R v.asIdeal
    have _ : push.Additive := Functor.additive_of_preserves_binary_products push
    have _ : push.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels push
    have _ : PreservesFiniteColimits push :=
      Functor.preservesFiniteColimits_of_preservesHomology push
    have hfp : push.map (n • 𝟙 (constInt (R ⧸ v.asIdeal))) = n • 𝟙 (FvZ v) := by
      rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    have h0p : (n • 𝟙 (FvZ v)) ≫ pv v = 0 := by
      rw [← hfp]; change push.map _ ≫ push.map _ = 0
      rw [← push.map_comp, h0, push.map_zero]
    refine ⟨h0p, ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (S₁ := (ShortComplex.mk (n • 𝟙 (constInt (R ⧸ v.asIdeal)))
            (constIntToZModDed (R ⧸ v.asIdeal) n) h0).map push)
        (S₂ := ShortComplex.mk (n • 𝟙 (FvZ v)) (pv v) h0p)
        (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by change 𝟙 _ ≫ (n • 𝟙 (FvZ v)) = push.map _ ≫ 𝟙 _
            rw [Category.id_comp, Category.comp_id]; exact hfp.symm)
        (by change 𝟙 _ ≫ pv v = push.map _ ≫ 𝟙 _
            rw [Category.id_comp, Category.comp_id]))
      (hSE.map_of_exact push)⟩
  let p_sum : etaleDivisorSheaf R ⟶ ∐ FvM := Limits.Sigma.desc fun v ↦ pv v ≫ Limits.Sigma.ι FvM v
  have hp0 : (n • 𝟙 (etaleDivisorSheaf R)) ≫ p_sum = 0 := Limits.Sigma.hom_ext _ _ fun v ↦ by
    have hcomm : Limits.Sigma.ι FvZ v ≫ (n • 𝟙 (∐ FvZ)) =
        (n • 𝟙 (FvZ v)) ≫ Limits.Sigma.ι FvZ v := by
      rw [Preadditive.comp_nsmul, Category.comp_id, Preadditive.nsmul_comp, Category.id_comp]
    change Limits.Sigma.ι FvZ v ≫ (n • 𝟙 (∐ FvZ)) ≫ p_sum = Limits.Sigma.ι FvZ v ≫ 0
    rw [← Category.assoc, hcomm, Category.assoc]
    change (n • 𝟙 (FvZ v)) ≫ (Limits.Sigma.ι FvZ v ≫ p_sum) = Limits.Sigma.ι FvZ v ≫ 0
    rw [Limits.Sigma.ι_comp_desc, ← Category.assoc, (hSE_v v).choose, zero_comp, comp_zero]
  have hSE_p : (ShortComplex.mk (n • 𝟙 (etaleDivisorSheaf R)) p_sum hp0).ShortExact := by
    rw [shortExact_iff_forall_ptGeomHom]; intro x
    let fib := (shSitePoint R (ptSepClos R x)).sheafFiber (A := AddCommGrpCat.{u})
    have _ : fib.PreservesZeroMorphisms := preservesZeroMorphisms_stalkFiber x
    have _ : fib.Additive := Functor.additive_of_preserves_binary_products fib
    let hcZ := isColimitOfPreserves fib (coproductIsCoproduct FvZ)
    let hcM := isColimitOfPreserves fib (coproductIsCoproduct FvM)
    by_cases hx0 : x.asIdeal = ⊥
    · have h0Z : Limits.IsZero (fib.obj (etaleDivisorSheaf R)) :=
        (Limits.IsZero.iff_id_eq_zero _).mpr (hcZ.hom_ext fun ⟨v⟩ ↦
          (isZero_stalk_closedPointPushforward_of_ne R v.asIdeal _ _ (by
            rw [ker_algebraMap_ptSepClos, hx0]; intro hle
            exact v.ne_bot (le_bot_iff.mp hle))).eq_of_src _ _)
      have h0M : Limits.IsZero (fib.obj (∐ FvM)) :=
        (Limits.IsZero.iff_id_eq_zero _).mpr (hcM.hom_ext fun ⟨v⟩ ↦
          (isZero_stalk_closedPointPushforward_of_ne R v.asIdeal _ _ (by
            rw [ker_algebraMap_ptSepClos, hx0]; intro hle
            exact v.ne_bot (le_bot_iff.mp hle))).eq_of_src _ _)
      have hsubZ := AddCommGrpCat.isZero_iff_subsingleton.mp h0Z
      have hsubM := AddCommGrpCat.isZero_iff_subsingleton.mp h0M
      exact
        { exact := (ShortComplex.ab_exact_iff _).mpr fun _ _ ↦ ⟨0, hsubZ.elim _ _⟩
          mono_f := (AddCommGrpCat.mono_iff_injective _).mpr fun _ _ _ ↦ hsubZ.elim _ _
          epi_g := (AddCommGrpCat.epi_iff_surjective _).mpr fun _ ↦ ⟨0, hsubM.elim _ _⟩ }
    · let v₀ : HeightOneSpectrum R := ⟨x.asIdeal, x.isPrime, hx0⟩
      have hIsoZ := isIso_stalk_coproduct_closedPoint x hx0 (fun v ↦ constInt (R ⧸ v.asIdeal))
      have hIsoM := isIso_stalk_coproduct_closedPoint x hx0 (fun v ↦ constZMod (R ⧸ v.asIdeal) n)
      let eSC : (ShortComplex.mk (n • 𝟙 (FvZ v₀)) (pv v₀) (hSE_v v₀).choose).map fib ≅
          (ShortComplex.mk (n • 𝟙 (etaleDivisorSheaf R)) p_sum hp0).map fib :=
        ShortComplex.isoMk (@asIso _ _ _ _ _ hIsoZ) (@asIso _ _ _ _ _ hIsoZ)
          (@asIso _ _ _ _ _ hIsoM)
          (by dsimp only [ShortComplex.map, asIso]
              rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_nsmul,
                CategoryTheory.Functor.map_id]
              ext a; exact (map_nsmul (fib.map (Limits.Sigma.ι FvZ v₀)).hom n a).symm)
          (by change fib.map (Limits.Sigma.ι FvZ v₀) ≫ fib.map p_sum =
                fib.map (pv v₀) ≫ fib.map (Limits.Sigma.ι FvM v₀)
              rw [← fib.map_comp, ← fib.map_comp]
              exact congrArg fib.map (Limits.Sigma.ι_comp_desc _ _))
      exact ShortComplex.shortExact_of_iso eSC
        ((shortExact_iff_forall_ptGeomHom _).mp (hSE_v v₀).choose_spec x)
  have hSE_q : (ShortComplex.mk (n • 𝟙 (etaleDivisorSheaf R)) q hq0).ShortExact := by
    rw [shortExact_iff_forall_ptGeomHom]; intro x
    let fib := (shSitePoint R (ptSepClos R x)).sheafFiber (A := AddCommGrpCat.{u})
    have _ : fib.PreservesZeroMorphisms := preservesZeroMorphisms_stalkFiber x
    have _ : fib.Additive := Functor.additive_of_preserves_binary_products fib
    have _ : Epi q := hEpi_q
    refine
      { exact := ?_
        mono_f := ((shortExact_iff_forall_ptGeomHom _).mp hSE_p x).mono_f
        epi_g := fib.map_epi q }
    rw [ShortComplex.ab_exact_iff]; intro z hz
    have _ : Epi (fib.map (etaleDivisorMap R K)) := fib.map_epi _
    obtain ⟨w, hw⟩ := (AddCommGrpCat.epi_iff_surjective (fib.map (etaleDivisorMap R K))).mp
      inferInstance z
    have hwδ : (fib.map δ).hom w = 0 := by
      rw [← hfac, fib.map_comp, ConcreteCategory.comp_apply, hw]; exact hz
    obtain ⟨c, hc⟩ := (ShortComplex.ab_exact_iff _).mp (hR1_ex.2.exact.map fib) w hwδ
    let πK := cokernel.π ((genericPushforward R K).map (etaleKummerShortComplex (specScheme K) n).f)
    have _ : Epi (fib.map πK) := fib.map_epi _
    obtain ⟨w', hw'⟩ := (AddCommGrpCat.epi_iff_surjective (fib.map πK)).mp inferInstance c
    let w'' : fib.obj ((genericPushforward R K).obj (gmEtaleSheaf (specScheme K))) := w'
    have hnw' : n • w'' = w := by
      have hcomp0 : (genericPushforward R K).map (etaleKummerShortComplex (specScheme K) n).f ≫
          (genericPushforward R K).map (etaleKummerShortComplex (specScheme K) n).g = 0 := by
        rw [← (genericPushforward R K).map_comp, (etaleKummerShortComplex (specScheme K) n).zero,
          (genericPushforward R K).map_zero]
      have h1 := ConcreteCategory.congr_hom (congrArg fib.map (cokernel.π_desc _
        ((genericPushforward R K).map (etaleKummerShortComplex (specScheme K) n).g) hcomp0)) w'
      rw [fib.map_comp, ConcreteCategory.comp_apply, hw'] at h1
      have hc' : (fib.map (cokernel.desc _ ((genericPushforward R K).map
          (etaleKummerShortComplex (specScheme K) n).g) hcomp0)).hom c = w := hc
      rw [hc'] at h1
      have h1' : (fib.map ((genericPushforward R K).map (etalePowHom (specScheme K) n))).hom w'' =
          w := h1.symm
      rw [etalePowHom_eq_nsmul, Functor.map_nsmul, CategoryTheory.Functor.map_id,
        Functor.map_nsmul, CategoryTheory.Functor.map_id] at h1'
      exact h1'
    refine ⟨(fib.map (etaleDivisorMap R K)).hom w'', ?_⟩
    change (fib.map (n • 𝟙 (etaleDivisorSheaf R))).hom
      ((fib.map (etaleDivisorMap R K)).hom w'') = z
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    change n • (fib.map (etaleDivisorMap R K)).hom w'' = z
    rw [← map_nsmul, hnw', hw]
  exact ⟨q, IsColimit.coconePointUniqueUpToIso hSE_p.gIsCokernel hSE_q.gIsCokernel,
    hq0, hEpi_q, hfac, hSE_q⟩

end DedekindR1Mu

/-! ### Section 2: Cohomology Presheaf Pushforward, `H'` LES, and Coproduct Finite Support -/

section CohomologyPresheafTools

/-- **Acyclic Pushforward Cohomology Presheaf Isomorphism**: if `u : C ⥤ D` is a continuous
functor of sites whose sheaf pushforward has an exact left adjoint `pull` and `R^k u_* E = 0` for
all `k ≥ 1`, then `(u_* E).cohomologyPresheaf q ≅ u.op ⋙ E.cohomologyPresheaf q` in every degree
`q : ℕ`. -/
@[expose] def cohomologyPresheafPushforwardIso {C D : Type (u + 1)} [Category.{u} C]
    [Category.{u} D] (u : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [u.IsContinuous J K] [HasSheafify J AddCommGrpCat.{u}] [HasSheafify K AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf J AddCommGrpCat.{u})] [HasExt.{u} (Sheaf K AddCommGrpCat.{u})]
    [HasInjectiveResolutions (Sheaf K AddCommGrpCat.{u})]
    {pull : Sheaf J AddCommGrpCat.{u} ⥤ Sheaf K AddCommGrpCat.{u}}
    (adj : pull ⊣ u.sheafPushforwardContinuous AddCommGrpCat.{u} J K)
    [PreservesFiniteLimits pull] (E : Sheaf K AddCommGrpCat.{u})
    (hE : ∀ k, 1 ≤ k →
      Limits.IsZero ((u.sheafHigherDirectImage AddCommGrpCat.{u} J K k).obj E)) (q : ℕ) :
    ((u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj E).cohomologyPresheaf q ≅
      u.op ⋙ E.cohomologyPresheaf q := by
  let push := u.sheafPushforwardContinuous AddCommGrpCat.{u} J K
  let I := injectiveResolution E
  let L := (push.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  have _ : push.IsRightAdjoint := adj.isRightAdjoint
  have _ : pull.PreservesMonomorphisms := inferInstance
  let ιL : push.obj E ⟶ L.X 0 := push.map (I.ι.f 0)
  have _ : Mono ιL := push.map_mono (I.ι.f 0)
  have hιL : ιL ≫ L.d 0 1 = 0 := by
    change push.map (I.ι.f 0) ≫ push.map (I.cocomplex.d 0 1) = 0
    rw [← push.map_comp, I.ι_f_zero_comp_complex_d, push.map_zero]
  have hιL' : (ShortComplex.mk ιL (L.d 0 1) hιL).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (KernelFork.mapIsLimit _ I.isLimitKernelFork push)
  have hL : ∀ j, L.ExactAt (j + 1) := fun j ↦
    (HomologicalComplex.exactAt_iff_isZero_homology L (j + 1)).mpr
      (Limits.IsZero.of_iso (hE (j + 1) (Nat.succ_le_succ (Nat.zero_le j)))
        (I.isoRightDerivedObj push (j + 1)).symm)
  have hLV : ∀ (V : C) (j k : ℕ), Subsingleton ((L.X j).H' (k + 1) V) := fun V j k ↦ by
    have _ : Injective (L.X j) := Injective.injective_of_adjoint adj (I.cocomplex.X j)
    exact Abelian.Ext.subsingleton_of_injective _ _ _
  let W := (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ AddCommGrpCat.{u}).obj u.op
  let eSec : ((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).obj L ≅
      (W.mapHomologicalComplex _).obj
        (((sheafToPresheaf K AddCommGrpCat.{u}).mapHomologicalComplex _).obj I.cocomplex) :=
    (Functor.mapHomologicalComplexCompIso (Iso.refl _) _).app I.cocomplex ≪≫
      (NatIso.mapHomologicalComplex
        (u.sheafPushforwardContinuousCompSheafToPresheafIso AddCommGrpCat.{u} J K) _).app
          I.cocomplex ≪≫
      ((Functor.mapHomologicalComplexCompIso (Iso.refl _) _).app I.cocomplex).symm
  exact (Sheaf.H'.homologyIsoCohomologyPresheaf ιL hιL hιL' hL hLV q).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ q).mapIso eSec ≪≫
    (W.mapHomologicalComplexCompHomologyFunctorIso _ q).app _ ≪≫
    W.mapIso (Sheaf.H'.homologyIsoCohomologyPresheaf (I.ι.f 0) I.ι_f_zero_comp_complex_d
      I.exact₀ I.cocomplex_exactAt_succ
      (fun _ _ _ ↦ Abelian.Ext.subsingleton_of_injective _ _ _) q)

/-- Connecting homomorphism `S.X₃.H' q U →+ S.X₁.H' (q + 1) U` associated to a short exact sequence
`S` of abelian sheaves on a site `(C, J)`. -/
@[expose] def h'Delta {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{u}] [HasExt.{u} (Sheaf J AddCommGrpCat.{u})]
    {S : ShortComplex (Sheaf J AddCommGrpCat.{u})} (hS : S.ShortExact) (q : ℕ) (U : C) :
    S.X₃.H' q U →+ S.X₁.H' (q + 1) U where
  toFun x := (x : Abelian.Ext ((freeYonedaSheafFunctor J).obj U) S.X₃ q).comp hS.extClass rfl
  map_zero' := by
    change (0 : Abelian.Ext ((freeYonedaSheafFunctor J).obj U) S.X₃ q).comp hS.extClass rfl = 0
    rw [Abelian.Ext.zero_comp]
  map_add' a b := Abelian.Ext.add_comp a b hS.extClass rfl

/-- Restriction naturality of `h'Delta` along a morphism `f : V ⟶ U` in the site. -/
@[simp] theorem h'Delta_natural {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{u}] [HasExt.{u} (Sheaf J AddCommGrpCat.{u})]
    {S : ShortComplex (Sheaf J AddCommGrpCat.{u})} (hS : S.ShortExact) (q : ℕ)
    {U V : C} (f : V ⟶ U) (x : S.X₃.H' q U) :
    (S.X₁.cohomologyPresheaf (q + 1)).map f.op (h'Delta hS q U x) =
      h'Delta hS q V ((S.X₃.cohomologyPresheaf q).map f.op x) :=
  (Abelian.Ext.comp_assoc _ x hS.extClass (zero_add q) rfl (zero_add (q + 1))).symm

/-- Naturality of `h'Delta` under a morphism `φ : S₁ ⟶ S₂` of short exact sequences of sheaves. -/
theorem h'Delta_morph_natural {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{u}] [HasExt.{u} (Sheaf J AddCommGrpCat.{u})]
    {S₁ S₂ : ShortComplex (Sheaf J AddCommGrpCat.{u})} (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact)
    (φ : S₁ ⟶ S₂) (q : ℕ) (U : C) (x : S₁.X₃.H' q U) :
    (((Sheaf.cohomologyPresheafFunctor J (q + 1)).map φ.τ₁).app (op U)).hom (h'Delta h₁ q U x) =
      h'Delta h₂ q U ((((Sheaf.cohomologyPresheafFunctor J q).map φ.τ₃).app (op U)).hom x) := by
  let xE : Abelian.Ext ((freeYonedaSheafFunctor J).obj U) S₁.X₃ q := x
  change (xE.comp h₁.extClass rfl).comp (Abelian.Ext.mk₀ φ.τ₁) (add_zero (q + 1)) =
    (xE.comp (Abelian.Ext.mk₀ φ.τ₃) (add_zero q)).comp h₂.extClass rfl
  rw [Abelian.Ext.comp_assoc xE h₁.extClass (Abelian.Ext.mk₀ φ.τ₁) rfl (add_zero 1) rfl,
    Abelian.Ext.comp_assoc xE (Abelian.Ext.mk₀ φ.τ₃) h₂.extClass (add_zero q) (zero_add 1) rfl,
    ShortComplex.ShortExact.extClass_naturality h₁ h₂ φ]

private lemma h'Map_add {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{u}] [HasExt.{u} (Sheaf J AddCommGrpCat.{u})]
    {F G : Sheaf J AddCommGrpCat.{u}} (f g : F ⟶ G) (q : ℕ) (U : C) (x : F.H' q U) :
    (((Sheaf.cohomologyPresheafFunctor J q).map (f + g)).app (op U)).hom x =
      (((Sheaf.cohomologyPresheafFunctor J q).map f).app (op U)).hom x +
        (((Sheaf.cohomologyPresheafFunctor J q).map g).app (op U)).hom x := by
  let xE : Abelian.Ext ((freeYonedaSheafFunctor J).obj U) F q := x
  change xE.comp (Abelian.Ext.mk₀ (f + g)) (add_zero q) =
    xE.comp (Abelian.Ext.mk₀ f) (add_zero q) + xE.comp (Abelian.Ext.mk₀ g) (add_zero q)
  rw [Abelian.Ext.mk₀_add, Abelian.Ext.comp_add]

private lemma h'Map_sum {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{u}] [HasExt.{u} (Sheaf J AddCommGrpCat.{u})]
    {α : Type*} (s : Finset α) {F G : Sheaf J AddCommGrpCat.{u}} (f : α → (F ⟶ G))
    (q : ℕ) (U : C) (x : F.H' q U) :
    (((Sheaf.cohomologyPresheafFunctor J q).map (∑ i ∈ s, f i)).app (op U)).hom x =
      ∑ i ∈ s, (((Sheaf.cohomologyPresheafFunctor J q).map (f i)).app (op U)).hom x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let xE : Abelian.Ext ((freeYonedaSheafFunctor J).obj U) F q := x
    rw [Finset.sum_empty, Finset.sum_empty]
    change xE.comp (Abelian.Ext.mk₀ (0 : F ⟶ G)) (add_zero q) = 0
    rw [Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h'Map_add, ih]

private lemma subsingleton_H_coproduct_of_eq {X : Scheme.{u}} {A : Type u} [CommRing A]
    (hX : X = specScheme A) {ι : Type u} (F : ι → EtaleAbSheaf X) [HasCoproduct F] (p : ℕ)
    (hF : ∀ i, Subsingleton (Sheaf.H (F i) p)) : Subsingleton (Sheaf.H (∐ F) p) := by
  subst hX; exact subsingleton_H_coproduct_of_forall F p hF

/-- **Coproduct `H'` Vanishing over Affine Étale Schemes**: if `U` is an étale `Spec R`-scheme
with `U.left = specScheme A` and every summand `(G i).H' p U` is a subsingleton, then
`(∐ G).H' p U` is a subsingleton. -/
theorem subsingleton_H'_coproduct_of_spec {R A : Type u} [CommRing R] [CommRing A]
    (U : (specScheme R).Etale) (hU : U.left = specScheme A) {ι : Type u}
    (G : ι → EtSh R) [HasCoproduct G] (p : ℕ)
    (hG : ∀ i : ι, Subsingleton ((G i).H' p U)) : Subsingleton ((∐ G).H' p U) := by
  let pb := smallEtalePullback AddCommGrpCat.{u} U.hom
  let _ : HasColimit (Discrete.functor fun i : ι ↦ pb.obj (G i)) :=
    (CategoryTheory.Sheaf.instHasColimitsOfShape (J := U.left.smallEtaleTopology)
      (D := AddCommGrpCat.{u}) (K := Discrete ι)).has_colimit _
  let _ : HasColimit (Discrete.functor G ⋙ pb) :=
    (CategoryTheory.Sheaf.instHasColimitsOfShape (J := U.left.smallEtaleTopology)
      (D := AddCommGrpCat.{u}) (K := Discrete ι)).has_colimit _
  let ePull : pb.obj (∐ G) ≅ ∐ fun i : ι ↦ pb.obj (G i) := PreservesCoproduct.iso pb G
  have hSubA : ∀ i : ι, Subsingleton (Sheaf.H (pb.obj (G i)) p) := fun i ↦
    have _ := hG i
    (etaleH'AddEquivPullbackH (specScheme R) U (G i) p).symm.injective.subsingleton
  have hSubCop : Subsingleton (Sheaf.H (∐ fun i : ι ↦ pb.obj (G i)) p) :=
    subsingleton_H_coproduct_of_eq hU (fun i ↦ pb.obj (G i)) p hSubA
  have _ : Subsingleton ↑((Sheaf.functorH U.left.smallEtaleTopology p).obj
      (∐ fun i : ι ↦ pb.obj (G i))) := hSubCop
  have _ : Subsingleton (Sheaf.H (pb.obj (∐ G)) p) :=
    ((Sheaf.functorH U.left.smallEtaleTopology p).mapIso
      ePull).addCommGroupIsoToAddEquiv.injective.subsingleton
  exact (etaleH'AddEquivPullbackH (specScheme R) U (∐ G) p).injective.subsingleton

private def directSumCocone {C : Type*} [Category* C] {ι : Type u} [DecidableEq ι]
    (F : C ⥤ AddCommGrpCat.{u}) (G : ι → C) : Cocone (Discrete.functor G ⋙ F) where
  pt := AddCommGrpCat.of (DirectSum ι fun i ↦ F.obj (G i))
  ι :=
    { app := fun ⟨i⟩ ↦ AddCommGrpCat.ofHom (DirectSum.of (fun j ↦ F.obj (G j)) i)
      naturality := fun ⟨i⟩ ⟨j⟩ f ↦ by
        have h : i = j := Discrete.eq_of_hom f; subst h
        have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp }

private def isColimitDirectSumCocone {C : Type*} [Category* C] {ι : Type u}
    [DecidableEq ι] (F : C ⥤ AddCommGrpCat.{u}) (G : ι → C) :
    IsColimit (directSumCocone F G) where
  desc s :=
    let φ (j : ι) : F.obj (G j) →+ s.pt := (s.ι.app ⟨j⟩).hom
    AddCommGrpCat.ofHom (DirectSum.toAddMonoid φ)
  fac s := fun ⟨i⟩ ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ by
    let φ (j : ι) : F.obj (G j) →+ s.pt := (s.ι.app ⟨j⟩).hom
    let x' : F.obj (G i) := x
    change DirectSum.toAddMonoid φ (DirectSum.of (fun j ↦ F.obj (G j)) i x') = φ i x'
    exact DirectSum.toAddMonoid_of φ i x')
  uniq s m hm := AddCommGrpCat.hom_ext (DirectSum.addHom_ext fun i x ↦ by
    let φ (j : ι) : F.obj (G j) →+ s.pt := (s.ι.app ⟨j⟩).hom
    have h1 := ConcreteCategory.congr_hom (hm ⟨i⟩) x
    change m.hom (DirectSum.of (fun j ↦ F.obj (G j)) i x) = φ i x at h1
    change m.hom (DirectSum.of (fun j ↦ F.obj (G j)) i x) =
      DirectSum.toAddMonoid φ (DirectSum.of (fun j ↦ F.obj (G j)) i x)
    exact h1.trans (DirectSum.toAddMonoid_of φ i x).symm)

private def copProjCompl {R : Type u} [CommRing R] {ι : Type u} [DecidableEq ι]
    (G : ι → EtSh R) [HasCoproduct G] (T : Finset ι) : (∐ G) ⟶ (∐ G) :=
  Limits.Sigma.desc fun i ↦ if i ∈ T then 0 else Limits.Sigma.ι G i

/-- Projection `(∐ G) ⟶ G i` onto the `i`-th summand of a coproduct of étale abelian sheaves. -/
@[expose] def copProjSingle {R : Type u} [CommRing R] {ι : Type u} [DecidableEq ι]
    (G : ι → EtSh R) [HasCoproduct G] (i : ι) : (∐ G) ⟶ G i :=
  Limits.Sigma.desc fun j ↦ if h : j = i then eqToHom (congrArg G h) else 0

private lemma copProj_sum_add_compl {R : Type u} [CommRing R] {ι : Type u} [DecidableEq ι]
    (G : ι → EtSh R) [HasCoproduct G] (T : Finset ι) :
    (∑ i ∈ T, copProjSingle G i ≫ Limits.Sigma.ι G i) + copProjCompl G T = 𝟙 (∐ G) := by
  apply Limits.Sigma.hom_ext; intro j
  rw [Preadditive.comp_add, Preadditive.comp_sum, Category.comp_id]
  have h1 : ∀ i ∈ T, Limits.Sigma.ι G j ≫ copProjSingle G i ≫ Limits.Sigma.ι G i =
      if j = i then Limits.Sigma.ι G j else 0 := fun i _ ↦ by
    rw [← Category.assoc, copProjSingle, Limits.Sigma.ι_comp_desc]
    split_ifs with h
    · subst h; rw [eqToHom_refl, Category.id_comp]
    · rw [zero_comp]
  rw [Finset.sum_congr rfl h1, copProjCompl, Limits.Sigma.ι_comp_desc]
  by_cases hj : j ∈ T
  · rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij.symm]) (fun h ↦ (h hj).elim)]
    simp [hj]
  · rw [Finset.sum_eq_zero fun i hi ↦ by simp [show j ≠ i from fun h ↦ hj (h ▸ hi)]]
    simp [hj]

private lemma sheaf_eq_zero_of_cover_zero_away {R : Type u} [CommRing R] (F : EtSh R)
    {U : (specScheme R).Etale} {S : Sieve U} (hS : S ∈ (specScheme R).smallEtaleTopology U)
    (x : F.obj.obj (op U))
    (hx : ∀ ⦃W : (specScheme R).Etale⦄ (f : W ⟶ U), S f → (F.obj.map f.op).hom x = 0) : x = 0 := by
  let mkZ {A : AddCommGrpCat.{u}} (a : A) : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ A :=
    AddCommGrpCat.ofHom
      { toFun := fun n ↦ n.down • a
        map_zero' := by simp
        map_add' := fun _ _ ↦ by simp [add_zsmul] }
  have heq : mkZ x = mkZ (0 : F.obj.obj (op U)) :=
    ((F.property (AddCommGrpCat.of (ULift.{u} ℤ))) S hS).isSeparatedFor.ext fun _ f hf ↦
      AddCommGrpCat.hom_ext (AddMonoidHom.ext fun n ↦ by
        change (F.obj.map f.op).hom (n.down • x) = (F.obj.map f.op).hom (n.down • 0)
        rw [map_zsmul, map_zsmul, hx f hf, map_zero])
  simpa [mkZ] using ConcreteCategory.congr_hom heq ⟨1⟩

private lemma exists_finset_copProjCompl_eq_zero_sec {R A : Type u} [CommRing R] [CommRing A]
    {ι : Type u} [DecidableEq ι] (G : ι → EtSh R) [HasCoproduct G]
    (U : (specScheme R).Etale) (hU : U.left = specScheme A) (s : (∐ G).obj.obj (op U)) :
    ∃ T : Finset ι, ((copProjCompl G T).hom.app (op U)).hom s = 0 := by
  classical
  have hpt (w : U.left) : ∃ (T : Finset ι) (V : (specScheme R).Etale) (f : V ⟶ U),
      w ∈ Set.range f.left ∧
      ((∐ G).obj.map f.op).hom (((copProjCompl G T).hom.app (op U)).hom s) = 0 := by
    let pA : PrimeSpectrum A := (eqToHom hU : U.left ⟶ specScheme A) w
    let Ω := ptSepClos A pA
    let sw : Spec (.of Ω) ⟶ U.left :=
      specHom (algebraMap A Ω) ≫ (eqToHom hU.symm : specScheme A ⟶ U.left)
    have hsw : sw ⟨⊥, Ideal.isPrime_bot⟩ = w := by
      have hpA : (specHom (algebraMap A Ω) : specScheme Ω ⟶ specScheme A) ⟨⊥, Ideal.isPrime_bot⟩ =
          pA := PrimeSpectrum.ext (by
        change RingHom.ker (algebraMap A Ω) = pA.asIdeal
        exact ker_algebraMap_ptSepClos A pA)
      change (eqToHom hU.symm : specScheme A ⟶ U.left) (specHom (algebraMap A Ω) ⟨⊥, _⟩) = w
      rw [hpA]
      change ((eqToHom hU : U.left ⟶ specScheme A) ≫
        (eqToHom hU.symm : specScheme A ⟶ U.left)) w = w
      rw [eqToHom_trans, eqToHom_refl]; rfl
    let Φ := (specScheme R).pointSmallEtale (sw ≫ U.hom)
    let fib := Φ.sheafFiber (A := AddCommGrpCat.{u})
    have _ : fib.PreservesZeroMorphisms :=
      ⟨fun X Y ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦ by
        obtain ⟨W, u, t, rfl⟩ := Φ.toPresheafFiber_jointly_surjective (P := X.obj) z
        change (Φ.presheafFiber.map (0 : X ⟶ Y).hom).hom (Φ.toPresheafFiber W u X.obj t) = 0
        refine (ConcreteCategory.comp_apply _ _ t).symm.trans ?_
        rw [ConcreteCategory.congr_hom (Φ.toPresheafFiber_naturality (0 : X ⟶ Y).hom W u) t]
        change Φ.toPresheafFiber W u Y.obj 0 = 0; exact map_zero _)⟩
    let uW : Φ.fiber.obj U := Over.homMk sw rfl
    let hc := isColimitOfPreserves fib (coproductIsCoproduct G)
    let eDS : fib.obj (∐ G) ≅ AddCommGrpCat.of (DirectSum ι fun i ↦ fib.obj (G i)) :=
      IsColimit.coconePointUniqueUpToIso hc (isColimitDirectSumCocone fib G)
    let germ : fib.obj (∐ G) := (Φ.toPresheafFiber U uW (∐ G).obj).hom s
    let T : Finset ι := (eDS.hom.hom germ).support
    have hkill_germ : (fib.map (copProjCompl G T)).hom germ = 0 := by
      apply (AddCommGrpCat.mono_iff_injective eDS.hom).mp inferInstance
      rw [map_zero]
      let ψ : AddCommGrpCat.of (DirectSum ι fun i ↦ fib.obj (G i)) ⟶
          AddCommGrpCat.of (DirectSum ι fun i ↦ fib.obj (G i)) :=
        AddCommGrpCat.ofHom (DirectSum.toAddMonoid fun i ↦
          if i ∈ T then 0 else DirectSum.of (fun j ↦ fib.obj (G j)) i)
      have hcomm : fib.map (copProjCompl G T) ≫ eDS.hom = eDS.hom ≫ ψ := by
        apply hc.hom_ext; rintro ⟨i⟩
        have hfac : fib.map (Limits.Sigma.ι G i) ≫ eDS.hom =
            AddCommGrpCat.ofHom (DirectSum.of (fun j ↦ fib.obj (G j)) i) :=
          IsColimit.comp_coconePointUniqueUpToIso_hom hc (isColimitDirectSumCocone fib G) ⟨i⟩
        change fib.map (Limits.Sigma.ι G i) ≫ fib.map (copProjCompl G T) ≫ eDS.hom =
          (fib.map (Limits.Sigma.ι G i) ≫ eDS.hom) ≫ ψ
        rw [← Category.assoc, ← fib.map_comp, copProjCompl, Limits.Sigma.ι_comp_desc, hfac]
        split_ifs with hi
        · rw [fib.map_zero, zero_comp]
          refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ ?_)
          simp [ψ, DirectSum.toAddMonoid_of, hi]
        · rw [hfac]
          refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ ?_)
          simp [ψ, DirectSum.toAddMonoid_of, hi]
      refine (ConcreteCategory.congr_hom hcomm germ).trans ?_
      change DirectSum.toAddMonoid _ (eDS.hom.hom germ) = 0
      rw [← DirectSum.sum_support_of (eDS.hom.hom germ), map_sum]
      exact Finset.sum_eq_zero fun i hi ↦ by rw [DirectSum.toAddMonoid_of, ite_eq_left hi]; rfl
    have hnat := ConcreteCategory.congr_hom
      (Φ.toPresheafFiber_naturality (copProjCompl G T).hom U uW) s
    simp only [ConcreteCategory.comp_apply] at hnat
    have hgerms : (Φ.toPresheafFiber U uW (∐ G).obj).hom
        (((copProjCompl G T).hom.app (op U)).hom s) =
        (Φ.toPresheafFiber U uW (∐ G).obj).hom 0 :=
      (hnat.symm.trans hkill_germ).trans (map_zero _).symm
    obtain ⟨V, f, v, hfv, hfs⟩ := (Φ.toPresheafFiber_eq_iff' U uW _ 0).mp hgerms
    refine ⟨T, V, f, ⟨v.left ⟨⊥, Ideal.isPrime_bot⟩, ?_⟩, hfs.trans (map_zero _)⟩
    have hv' : v.left ≫ f.left = sw := congrArg Over.Hom.left hfv
    exact (Scheme.Hom.comp_apply v.left f.left _).symm.trans
      ((congrArg (fun φ : Spec (.of Ω) ⟶ U.left ↦ φ ⟨⊥, Ideal.isPrime_bot⟩) hv').trans hsw)
  choose Tf Vf ff hrange hkill using hpt
  have _ : CompactSpace U.left := hU.symm ▸ inferInstanceAs (CompactSpace (specScheme A))
  have hopen (w : U.left) : IsOpen (Set.range (ff w).left) := by
    have _ : Etale (ff w).left := Etale.of_comp (ff w).left U.hom
    have _ : UniversallyOpen (ff w).left := UniversallyOpen.of_flat _
    exact (ff w).left.isOpenMap.isOpen_range
  obtain ⟨finW, hcovW⟩ := (isCompact_univ : IsCompact (Set.univ : Set U.left)).elim_finite_subcover
    (fun w ↦ Set.range (ff w).left) hopen fun w _ ↦ Set.mem_iUnion.mpr ⟨w, hrange w⟩
  let T : Finset ι := finW.biUnion Tf
  refine ⟨T, ?_⟩
  let S : Sieve U := Sieve.ofArrows (fun w : finW ↦ Vf w.1) (fun w : finW ↦ ff w.1)
  have hS : S ∈ (specScheme R).smallEtaleTopology U := by
    rw [ofArrows_mem_smallEtaleTopology_iff, Set.eq_univ_iff_forall]; intro x
    obtain ⟨w, hw, hx⟩ := Set.mem_iUnion₂.mp (hcovW (Set.mem_univ x))
    exact Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hx⟩
  refine sheaf_eq_zero_of_cover_zero_away (∐ G) hS (((copProjCompl G T).hom.app (op U)).hom s) ?_
  rintro W g ⟨_, h, _, ⟨⟨w, hw⟩⟩, rfl⟩
  have hfac : copProjCompl G T = copProjCompl G (Tf w) ≫ copProjCompl G T := by
    apply Limits.Sigma.hom_ext; intro i
    dsimp only [copProjCompl]
    rw [Limits.Sigma.ι_comp_desc, ← Category.assoc, Limits.Sigma.ι_comp_desc]
    by_cases hiw : i ∈ Tf w
    · have hiT : i ∈ T := Finset.mem_biUnion.mpr ⟨w, hw, hiw⟩
      simp [hiw, hiT]
    · simp only [hiw, ↓reduceIte, Limits.Sigma.ι_comp_desc]
  rw [hfac, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ConcreteCategory.comp_apply,
    op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  have hnat := ConcreteCategory.congr_hom ((copProjCompl G T).hom.naturality (ff w).op)
    (((copProjCompl G (Tf w)).hom.app (op U)).hom s)
  simp only [ConcreteCategory.comp_apply] at hnat
  rw [← hnat, hkill w, map_zero, map_zero]

private lemma directSumMap_finset_sum {ι : Type u} [DecidableEq ι]
    {A B : ι → AddCommGrpCat.{u}} (f : ∀ i, A i ⟶ B i) (S : Finset ι) (x : ∀ i, A i) (j : ι) :
    (DirectSum.map (fun i ↦ (f i).hom) (∑ i ∈ S, DirectSum.of (fun k ↦ A k) i (x i))) j =
      if j ∈ S then (f j).hom (x j) else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, map_add, DirectSum.add_apply, ih, DirectSum.map_of]
    by_cases hja : j = a
    · subst hja
      rw [DirectSum.of_eq_same, ite_eq_right ha, add_zero,
        ite_eq_left (Finset.mem_insert_self j s)]
    · rw [DirectSum.of_eq_of_ne _ _ _ hja, zero_add]
      simp [Finset.mem_insert, hja]

/-- **Finite-Support Decomposition of Coproduct `H'^1`**: on an affine étale `Spec R`-scheme `U`,
every class `x ∈ (∐ G).H' 1 U` is a finite sum of images of its summand projections
`copProjSingle G i`. -/
theorem exists_finset_decomp_H'1_coproduct {R A : Type u} [CommRing R] [CommRing A]
    {ι : Type u} [DecidableEq ι] (G : ι → EtSh R) [HasCoproduct G]
    (U : (specScheme R).Etale) (hU : U.left = specScheme A) (x : (∐ G).H' 1 U) :
    ∃ T : Finset ι,
      x = ∑ i ∈ T, (((Sheaf.cohomologyPresheafFunctor (specScheme R).smallEtaleTopology 1).map
        (Limits.Sigma.ι G i)).app (op U)).hom
          ((((Sheaf.cohomologyPresheafFunctor (specScheme R).smallEtaleTopology 1).map
            (copProjSingle G i)).app (op U)).hom x) := by
  classical
  let _ : HasColimitsOfShape (Discrete ι) (EtSh R) :=
    CategoryTheory.Sheaf.instHasColimitsOfShape
  let I (i : ι) : EtSh R := Injective.under (G i)
  let ιI (i : ι) : G i ⟶ I i := Injective.ι (G i)
  let Q (i : ι) : EtSh R := cokernel (ιI i)
  let fCop : (∐ G) ⟶ (∐ I) := Limits.Sigma.desc fun i ↦ ιI i ≫ Limits.Sigma.ι I i
  let gCop : (∐ I) ⟶ (∐ Q) := Limits.Sigma.desc fun i ↦ cokernel.π (ιI i) ≫ Limits.Sigma.ι Q i
  have hfg : fCop ≫ gCop = 0 := Limits.Sigma.hom_ext _ _ fun i ↦ by
    rw [← Category.assoc, Limits.Sigma.ι_comp_desc, Category.assoc, Limits.Sigma.ι_comp_desc,
      ← Category.assoc, cokernel.condition, zero_comp, comp_zero]
  have hSE : (ShortComplex.mk fCop gCop hfg).ShortExact := by
    rw [shortExact_iff_forall_ptGeomHom]; intro pt
    let fib := (shSitePoint R (ptSepClos R pt)).sheafFiber (A := AddCommGrpCat.{u})
    let Si (i : ι) := ShortComplex.mk (ιI i) (cokernel.π (ιI i)) (cokernel.condition (ιI i))
    have hSEi (i : ι) : ((Si i).map fib).ShortExact :=
      (ShortComplex.ShortExact.mk'
        (ShortComplex.exact_of_g_is_cokernel (Si i) (cokernelIsCokernel (ιI i)))
        inferInstance inferInstance).map_of_exact fib
    let mkIso (H : ι → EtSh R) [HasCoproduct H] :=
      IsColimit.coconePointUniqueUpToIso (isColimitOfPreserves fib (coproductIsCoproduct H))
        (isColimitDirectSumCocone fib H)
    have hcomm {H₁ H₂ : ι → EtSh R} [HasCoproduct H₁] [HasCoproduct H₂] (α : ∀ i, H₁ i ⟶ H₂ i) :
        fib.map (Limits.Sigma.desc fun i ↦ α i ≫ Limits.Sigma.ι H₂ i) ≫ (mkIso H₂).hom =
          (mkIso H₁).hom ≫ AddCommGrpCat.ofHom (DirectSum.map fun i ↦ (fib.map (α i)).hom) :=
      (isColimitOfPreserves fib (coproductIsCoproduct H₁)).hom_ext fun ⟨i⟩ ↦ by
        have h1 := IsColimit.comp_coconePointUniqueUpToIso_hom
          (isColimitOfPreserves fib (coproductIsCoproduct H₁))
          (isColimitDirectSumCocone fib H₁) ⟨i⟩
        have h2 := IsColimit.comp_coconePointUniqueUpToIso_hom
          (isColimitOfPreserves fib (coproductIsCoproduct H₂))
          (isColimitDirectSumCocone fib H₂) ⟨i⟩
        have h1a (a : fib.obj (H₁ i)) : (mkIso H₁).hom.hom ((fib.map (Limits.Sigma.ι H₁ i)).hom a) =
            DirectSum.of (fun j ↦ fib.obj (H₁ j)) i a := ConcreteCategory.congr_hom h1 a
        have h2a (b : fib.obj (H₂ i)) : (mkIso H₂).hom.hom ((fib.map (Limits.Sigma.ι H₂ i)).hom b) =
            DirectSum.of (fun j ↦ fib.obj (H₂ j)) i b := ConcreteCategory.congr_hom h2 b
        refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a ↦ ?_)
        change (mkIso H₂).hom.hom
            ((fib.map (Limits.Sigma.desc fun j ↦ α j ≫ Limits.Sigma.ι H₂ j)).hom
              ((fib.map (Limits.Sigma.ι H₁ i)).hom a)) =
          DirectSum.map (fun j ↦ (fib.map (α j)).hom)
            ((mkIso H₁).hom.hom ((fib.map (Limits.Sigma.ι H₁ i)).hom a))
        have hcomp : (fib.map (Limits.Sigma.desc fun j ↦ α j ≫ Limits.Sigma.ι H₂ j)).hom
            ((fib.map (Limits.Sigma.ι H₁ i)).hom a) =
            (fib.map (Limits.Sigma.ι H₂ i)).hom ((fib.map (α i)).hom a) := by
          rw [← ConcreteCategory.comp_apply, ← fib.map_comp, Limits.Sigma.ι_comp_desc,
            fib.map_comp, ConcreteCategory.comp_apply]
        rw [hcomp, h2a, h1a, DirectSum.map_of]
    let fD : AddCommGrpCat.of (DirectSum ι fun i ↦ fib.obj (G i)) ⟶
        AddCommGrpCat.of (DirectSum ι fun i ↦ fib.obj (I i)) :=
      AddCommGrpCat.ofHom (DirectSum.map fun i ↦ (fib.map (ιI i)).hom)
    let gD : AddCommGrpCat.of (DirectSum ι fun i ↦ fib.obj (I i)) ⟶
        AddCommGrpCat.of (DirectSum ι fun i ↦ fib.obj (Q i)) :=
      AddCommGrpCat.ofHom (DirectSum.map fun i ↦ (fib.map (cokernel.π (ιI i))).hom)
    have hfgD : fD ≫ gD = 0 := AddCommGrpCat.hom_ext (DirectSum.addHom_ext fun i a ↦ by
      change DirectSum.map (fun j ↦ (fib.map (cokernel.π (ιI j))).hom)
        (DirectSum.map (fun j ↦ (fib.map (ιI j)).hom)
          (DirectSum.of (fun j ↦ fib.obj (G j)) i a)) = 0
      rw [DirectSum.map_of, DirectSum.map_of]
      have h0 : (fib.map (cokernel.π (ιI i))).hom ((fib.map (ιI i)).hom a) = 0 := by
        rw [← ConcreteCategory.comp_apply, ← fib.map_comp, cokernel.condition, fib.map_zero]; rfl
      rw [h0, map_zero])
    have hSED : (ShortComplex.mk fD gD hfgD).ShortExact :=
      { exact := (ShortComplex.ab_exact_iff _).mpr fun y hy ↦ by
          choose x hx using fun i ↦ (ShortComplex.ab_exact_iff _).mp (hSEi i).exact (y i) (by
            have hi := congrArg (fun z : DirectSum ι _ ↦ z i) hy; simpa [gD] using hi)
          refine ⟨∑ i ∈ y.support, DirectSum.of _ i (x i), DirectSum.ext fun j ↦ ?_⟩
          rw [show fD.hom _ j = _ from
            directSumMap_finset_sum (fun i ↦ fib.map (ιI i)) y.support x j]
          split_ifs with hj
          · exact hx j
          · exact (Classical.byContradiction fun hne ↦ hj (DFinsupp.mem_support_iff.mpr hne)).symm
        mono_f := (AddCommGrpCat.mono_iff_injective _).mpr fun a b hab ↦ DirectSum.ext fun i ↦
          (AddCommGrpCat.mono_iff_injective (fib.map (ιI i))).mp (hSEi i).mono_f
            (by simpa [fD] using congrArg (fun z : DirectSum ι _ ↦ z i) hab)
        epi_g := (AddCommGrpCat.epi_iff_surjective _).mpr fun z ↦ by
          choose y hy using fun i ↦
            (AddCommGrpCat.epi_iff_surjective (fib.map (cokernel.π (ιI i)))).mp (hSEi i).epi_g (z i)
          refine ⟨∑ i ∈ z.support, DirectSum.of _ i (y i), DirectSum.ext fun j ↦ ?_⟩
          rw [show gD.hom _ j = _ from
            directSumMap_finset_sum (fun i ↦ fib.map (cokernel.π (ιI i))) z.support y j]
          split_ifs with hj
          · exact hy j
          · exact (Classical.byContradiction fun hne ↦ hj (DFinsupp.mem_support_iff.mpr hne)).symm }
    exact ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (mkIso G) (mkIso I) (mkIso Q) (hcomm ιI).symm
        (hcomm (fun i ↦ cokernel.π (ιI i))).symm).symm hSED
  have hSubI : Subsingleton ((∐ I).H' 1 U) :=
    subsingleton_H'_coproduct_of_spec U hU I 1 fun i ↦
      Abelian.Ext.subsingleton_of_injective _ _ _
  have hx0 : (x : Abelian.Ext _ (∐ G) 1).comp (Abelian.Ext.mk₀ fCop) (add_zero 1) = 0 :=
    hSubI.elim _ _
  obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hSE x hx0 (zero_add 1)
  let s : (∐ Q).obj.obj (op U) :=
    freeYonedaSheafSectionsEquiv (specScheme R).smallEtaleTopology U (∐ Q)
      (Abelian.Ext.addEquiv₀ y)
  obtain ⟨T, hT⟩ := exists_finset_copProjCompl_eq_zero_sec Q U hU s
  let φ : ShortComplex.mk fCop gCop hfg ⟶ ShortComplex.mk fCop gCop hfg :=
    ShortComplex.homMk (copProjCompl G T) (copProjCompl I T) (copProjCompl Q T)
      (Limits.Sigma.hom_ext _ _ fun i ↦ by
        dsimp only [fCop, copProjCompl]
        rw [← Category.assoc, ← Category.assoc, Limits.Sigma.ι_comp_desc,
          Limits.Sigma.ι_comp_desc, Category.assoc, Limits.Sigma.ι_comp_desc]
        split_ifs with hi <;> simp)
      (Limits.Sigma.hom_ext _ _ fun i ↦ by
        dsimp only [gCop, copProjCompl]
        rw [← Category.assoc, ← Category.assoc, Limits.Sigma.ι_comp_desc,
          Limits.Sigma.ι_comp_desc, Category.assoc, Limits.Sigma.ι_comp_desc]
        split_ifs with hi <;> simp)
  have hyT : (((Sheaf.cohomologyPresheafFunctor (specScheme R).smallEtaleTopology 0).map
      (copProjCompl Q T)).app (op U)).hom y = 0 := by
    let y' : Abelian.Ext ((freeYonedaSheafFunctor (specScheme R).smallEtaleTopology).obj U)
        (∐ Q) 0 := y
    apply (Abelian.Ext.addEquiv₀ (X := (freeYonedaSheafFunctor
      (specScheme R).smallEtaleTopology).obj U) (Y := ∐ Q)).injective
    apply (freeYonedaSheafSectionsEquiv (specScheme R).smallEtaleTopology U (∐ Q)).injective
    change freeYonedaSheafSectionsEquiv _ U (∐ Q)
      (Abelian.Ext.addEquiv₀ (y'.comp (Abelian.Ext.mk₀ (copProjCompl Q T)) (add_zero 0))) =
      freeYonedaSheafSectionsEquiv _ U (∐ Q)
        (Abelian.Ext.addEquiv₀ (0 : Abelian.Ext _ (∐ Q) 0))
    rw [map_zero, map_zero, TauCeti.ext_addEquiv₀_comp_mk₀,
      freeYonedaSheafSectionsEquiv_naturality_right]
    exact hT
  have hxT : (((Sheaf.cohomologyPresheafFunctor (specScheme R).smallEtaleTopology 1).map
      (copProjCompl G T)).app (op U)).hom x = 0 := by
    rw [← hy]
    change (((Sheaf.cohomologyPresheafFunctor (specScheme R).smallEtaleTopology 1).map
      φ.τ₁).app (op U)).hom (h'Delta hSE 0 U y) = 0
    rw [h'Delta_morph_natural hSE hSE φ 0 U y]
    change h'Delta hSE 0 U
      ((((Sheaf.cohomologyPresheafFunctor (specScheme R).smallEtaleTopology 0).map
        (copProjCompl Q T)).app (op U)).hom y) = 0
    rw [hyT, map_zero]
  refine ⟨T, ?_⟩
  have h1 := congrArg (fun m : (∐ G) ⟶ (∐ G) ↦
    (((Sheaf.cohomologyPresheafFunctor (specScheme R).smallEtaleTopology 1).map m).app
      (op U)).hom x)
      (copProj_sum_add_compl G T).symm
  rw [h'Map_add, h'Map_sum, hxT, add_zero] at h1
  have hid : (((Sheaf.cohomologyPresheafFunctor (specScheme R).smallEtaleTopology 1).map
      (𝟙 (∐ G))).app (op U)).hom x = x := by rw [CategoryTheory.Functor.map_id]; rfl
  refine hid.symm.trans (h1.trans (Finset.sum_congr rfl fun i _ ↦ ?_))
  rw [CategoryTheory.Functor.map_comp]; rfl

end CohomologyPresheafTools

/-! ### Section 3: Killing Galois Sheaf Cohomology Classes via Open Stabilizers -/

section GaloisSheafKill

private structure RightCosetData {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (Γ : OpenSubgroup G) where
  R : Type u
  instTop : TopologicalSpace R
  instDisc : DiscreteTopology R
  qmk : G → R
  hqmk_cont : Continuous qmk
  rFn : R → G
  w : C(G, Γ.toSubgroup)
  hw_mul : ∀ (γ : Γ.toSubgroup) (g : G), w (γ.1 * g) = γ * w g
  h_decomp : ∀ g : G, (w g).1 * rFn (qmk g) = g
  h_qmk_mul : ∀ (γ : Γ.toSubgroup) (r : R), qmk (γ.1 * rFn r) = r
  h_w_mul : ∀ (γ : Γ.toSubgroup) (r : R), w (γ.1 * rFn r) = γ

private def mkRightCosetData {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (Γ : OpenSubgroup G) : RightCosetData Γ := by
  classical
  let R := Quotient (QuotientGroup.rightRel Γ.toSubgroup)
  let _ : TopologicalSpace R := ⊥
  let _ : DiscreteTopology R := ⟨rfl⟩
  let qmk : G → R := Quotient.mk (QuotientGroup.rightRel Γ.toSubgroup)
  have hqmk_cont : Continuous qmk := by
    rw [continuous_discrete_rng]; intro r
    obtain ⟨g₀, rfl⟩ := Quotient.exists_rep r
    have heq : qmk ⁻¹' {qmk g₀} = (fun x ↦ x * g₀) '' (Γ : Set G) := by
      ext g; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image, SetLike.mem_coe]
      constructor
      · intro h
        have hr : g₀ * g⁻¹ ∈ Γ.toSubgroup := QuotientGroup.rightRel_apply.mp (Quotient.exact h)
        exact ⟨g * g₀⁻¹, by simpa using Γ.toSubgroup.inv_mem hr, inv_mul_cancel_right g g₀⟩
      · rintro ⟨γ, hγ, rfl⟩
        exact Quotient.sound (QuotientGroup.rightRel_apply.mpr
          (by simpa [mul_assoc] using Γ.toSubgroup.inv_mem hγ))
    rw [heq]; exact (Homeomorph.mulRight g₀).isOpenMap _ Γ.isOpen
  let rFn : R → G := fun r ↦ if r = qmk 1 then 1 else Quotient.out r
  have hrFn_mk (r : R) : qmk (rFn r) = r := by
    dsimp only [rFn]; split_ifs with h; exacts [h.symm, Quotient.out_eq r]
  have hw_mem (g : G) : g * (rFn (qmk g))⁻¹ ∈ Γ.toSubgroup :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact (hrFn_mk (qmk g)))
  let w : C(G, Γ.toSubgroup) := ⟨fun g ↦ ⟨g * (rFn (qmk g))⁻¹, hw_mem g⟩,
    (continuous_id.mul
      ((continuous_of_discreteTopology (f := rFn)).comp hqmk_cont).inv).subtype_mk _⟩
  have h_qmk_mul (γ : Γ.toSubgroup) (r : R) : qmk (γ.1 * rFn r) = r :=
    (Quotient.sound (QuotientGroup.rightRel_apply.mpr
      (by simp [Γ.toSubgroup.inv_mem γ.2]))).trans (hrFn_mk r)
  exact
    { R := R, instTop := ⊥, instDisc := ⟨rfl⟩, qmk := qmk, hqmk_cont := hqmk_cont, rFn := rFn,
      w := w,
      hw_mul := fun γ g ↦ Subtype.ext (by
        have hq : qmk (γ.1 * g) = qmk g := Quotient.sound (QuotientGroup.rightRel_apply.mpr
          (by simp [Γ.toSubgroup.inv_mem γ.2]))
        change γ.1 * g * (rFn (qmk (γ.1 * g)))⁻¹ = γ.1 * (g * (rFn (qmk g))⁻¹)
        rw [hq, mul_assoc]),
      h_decomp := fun g ↦ inv_mul_cancel_right g _,
      h_qmk_mul := h_qmk_mul,
      h_w_mul := fun γ r ↦ Subtype.ext (by
        change γ.1 * rFn r * (rFn (qmk (γ.1 * rFn r)))⁻¹ = γ.1
        rw [h_qmk_mul, mul_inv_cancel_right]) }

private abbrev piRep {k : Type*} [Ring k] [TopologicalSpace k] {G : Type u} [Group G]
    (R : Type u) (Z : TopRep.{u} k G) : TopRep.{u} k G :=
  let _ := Z.hV1; let _ := Z.hV2; let _ := Z.hV3; let _ := Z.hV4; let _ := Z.hV5
  TopRep.of (ContRepresentation.ofMonoidHom (R := k) (G := G) (V := R → Z.V)
    { toFun := fun g ↦
        { toFun := fun (f : R → Z.V) (r : R) ↦ Z.ρ g (f r)
          map_add' := fun _ _ ↦ funext fun _ ↦ map_add (Z.ρ g) _ _
          map_smul' := fun c f ↦ funext fun r ↦ map_smul (Z.ρ g) c (f r)
          cont := continuous_pi fun r ↦ (Z.ρ g).continuous.comp (continuous_apply r) }
      map_one' := ContinuousLinearMap.ext fun (f : R → Z.V) ↦ funext fun r ↦ by
        change Z.ρ 1 (f r) = f r
        rw [← ContRepresentation.toMonoidHom_apply, map_one]; rfl
      map_mul' := fun g₁ g₂ ↦ ContinuousLinearMap.ext fun (f : R → Z.V) ↦ funext fun r ↦
        (ContRepresentation.apply_apply Z.ρ g₁ g₂ (f r)).symm })

private abbrev subHom {G : Type u} [Group G] [TopologicalSpace G]
    (Γ : OpenSubgroup G) : Γ.toSubgroup →* G :=
  (ContinuousMonoidHom.subgroupSubtype Γ.toSubgroup : Γ.toSubgroup →ₜ* G)

private def resCoindIsoCoindPi {k : Type*} [Ring k] [TopologicalSpace k] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (Γ : OpenSubgroup G) (D : RightCosetData Γ) (W : TopRep.{u} k G) :
    TopRep.res (subHom Γ) (TopRep.coind₁ W) ≅
      TopRep.coind₁ (piRep D.R (TopRep.res (subHom Γ) W)) := by
  let _ := D.instTop; let _ := D.instDisc
  let _ := W.hV1; let _ := W.hV2; let _ := W.hV3; let _ := W.hV4; let _ := W.hV5
  let _ : LocallyCompactSpace Γ.toSubgroup := Γ.isOpen.locallyCompactSpace
  let Z := piRep D.R (TopRep.res (subHom Γ) W)
  let toCLM : ContIntertwiningMap (TopRep.res (subHom Γ) (TopRep.coind₁ W)).ρ
      (TopRep.coind₁ Z).ρ :=
    { toFun := fun F ↦ ⟨fun γ r ↦ F (γ.1 * D.rFn r), continuous_pi fun r ↦
        F.continuous.comp (continuous_subtype_val.mul continuous_const)⟩
      map_add' := fun _ _ ↦ ContinuousMap.ext fun _ ↦ funext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ContinuousMap.ext fun _ ↦ funext fun _ ↦ rfl
      cont := ContinuousMap.continuous_of_continuous_uncurry _ (continuous_pi fun r ↦
        continuous_eval.comp (continuous_fst.prodMk
          ((continuous_subtype_val.comp continuous_snd).mul continuous_const)))
      isIntertwining' := fun γ ↦ ContinuousLinearMap.ext fun F ↦ ContinuousMap.ext fun h ↦
        funext fun r ↦ by
          change W.ρ γ.1 (F (γ.1⁻¹ * (h.1 * D.rFn r))) = W.ρ γ.1 (F ((γ⁻¹ * h).1 * D.rFn r))
          rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc] }
  have hqmk_nhds (g₀ : G) : ∀ᶠ g in nhds g₀, D.qmk g = D.qmk g₀ :=
    (isOpen_discrete {D.qmk g₀}).preimage D.hqmk_cont |>.mem_nhds rfl
  let invCLM : ContIntertwiningMap (TopRep.coind₁ Z).ρ
      (TopRep.res (subHom Γ) (TopRep.coind₁ W)).ρ :=
    { toFun := fun H ↦ ⟨fun g ↦ H (D.w g) (D.qmk g), continuous_iff_continuousAt.mpr fun g₀ ↦
        (((continuous_apply (D.qmk g₀)).comp (H.continuous.comp D.w.continuous)).continuousAt
          (x := g₀)).congr ((hqmk_nhds g₀).mono fun g hg ↦ by simp [hg])⟩
      map_add' := fun _ _ ↦ ContinuousMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ContinuousMap.ext fun _ ↦ rfl
      cont := ContinuousMap.continuous_of_continuous_uncurry _
        (continuous_iff_continuousAt.mpr fun ⟨H₀, g₀⟩ ↦ by
          have hc : Continuous fun p : (TopRep.coind₁ Z).V × G ↦ p.1 (D.w p.2) (D.qmk g₀) :=
            (continuous_apply (D.qmk g₀)).comp
              (continuous_eval.comp (continuous_fst.prodMk (D.w.continuous.comp continuous_snd)))
          refine (hc.continuousAt (x := (H₀, g₀))).congr ?_
          have hmem : Set.univ ×ˢ (D.qmk ⁻¹' {D.qmk g₀}) ∈ nhds (H₀, g₀) :=
            (isOpen_univ.prod ((isOpen_discrete _).preimage D.hqmk_cont)).mem_nhds ⟨trivial, rfl⟩
          exact Filter.mem_of_superset hmem fun p hp ↦ by
            have hq : D.qmk p.2 = D.qmk g₀ := hp.2
            change p.1 (D.w p.2) (D.qmk g₀) = p.1 (D.w p.2) (D.qmk p.2); rw [hq])
      isIntertwining' := fun γ ↦ ContinuousLinearMap.ext fun H ↦ ContinuousMap.ext fun g ↦ by
        have h1 : D.qmk (γ.1⁻¹ * g) = D.qmk g := by
          have hg := D.h_decomp g
          conv_lhs => rw [← hg, ← mul_assoc]
          exact D.h_qmk_mul (γ⁻¹ * D.w g) (D.qmk g)
        have h2 : D.w (γ.1⁻¹ * g) = γ⁻¹ * D.w g := D.hw_mul γ⁻¹ g
        change W.ρ γ.1 (H (γ⁻¹ * D.w g) (D.qmk g)) =
          W.ρ γ.1 (H (D.w (γ.1⁻¹ * g)) (D.qmk (γ.1⁻¹ * g)))
        rw [h1, h2] }
  exact
    { hom := TopRep.ofHom toCLM, inv := TopRep.ofHom invCLM
      hom_inv_id := TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext fun F ↦
        ContinuousMap.ext fun g ↦ by
          change F ((D.w g).1 * D.rFn (D.qmk g)) = F g; rw [D.h_decomp]))
      inv_hom_id := TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext fun H ↦
        ContinuousMap.ext fun γ ↦ funext fun r ↦ by
          change H (D.w (γ.1 * D.rFn r)) (D.qmk (γ.1 * D.rFn r)) = H γ r
          rw [D.h_w_mul, D.h_qmk_mul])) }

private def resolutionSectionLift {k : Type*} [Ring k] [TopologicalSpace k] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] (Γ : OpenSubgroup G)
    (Y : TopRep.{u} k G) (w : C(G, Γ.toSubgroup))
    (hw : ∀ (γ : Γ.toSubgroup) (g : G), w (γ.1 * g) = γ * w g) :
    ∀ n : ℕ, TopRep.resolutionX (TopRep.res (subHom Γ) Y) n ⟶
      TopRep.res (subHom Γ) (TopRep.resolutionX Y n)
  | 0 => 𝟙 _
  | n + 1 =>
    let _ : LocallyCompactSpace Γ.toSubgroup := Γ.isOpen.locallyCompactSpace
    let ih := resolutionSectionLift Γ Y w hw n
    let f : ContIntertwiningMap (TopRep.resolutionX (TopRep.res (subHom Γ) Y) (n + 1)).ρ
        (TopRep.res (subHom Γ) (TopRep.resolutionX Y (n + 1))).ρ :=
      { toFun := fun F ↦ ⟨fun g ↦ ih.hom (F (w g)),
          ih.hom.continuous.comp (F.continuous.comp w.continuous)⟩
        map_add' := fun _ _ ↦ ContinuousMap.ext fun _ ↦ map_add ih.hom _ _
        map_smul' := fun _ _ ↦ ContinuousMap.ext fun _ ↦ map_smul ih.hom _ _
        cont := ContinuousMap.continuous_of_continuous_uncurry _ <|
          ih.hom.continuous.comp
            (continuous_eval.comp (continuous_fst.prodMk (w.continuous.comp continuous_snd)))
        isIntertwining' := fun γ ↦ ContinuousLinearMap.ext fun F ↦ ContinuousMap.ext fun g ↦ by
          change ih.hom ((TopRep.resolutionX (TopRep.res (subHom Γ) Y) n).ρ γ (F (γ⁻¹ * w g))) =
            (TopRep.resolutionX Y n).ρ γ.1 (ih.hom (F (w (γ.1⁻¹ * g))))
          have h1 := hw γ⁻¹ g
          have h2 := TopRep.hom_comm_apply ih γ (F (γ⁻¹ * w g))
          rw [show (γ⁻¹ : Γ.toSubgroup).1 = γ.1⁻¹ from rfl] at h1
          rw [h1, h2]; rfl }
    TopRep.ofHom f

private lemma resolutionSectionLift_succ_apply {k : Type*} [Ring k] [TopologicalSpace k]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (Γ : OpenSubgroup G) (Y : TopRep.{u} k G) (w : C(G, Γ.toSubgroup))
    (hw : ∀ (γ : Γ.toSubgroup) (g : G), w (γ.1 * g) = γ * w g) (n : ℕ)
    (F : (TopRep.resolutionX (TopRep.res (subHom Γ) Y) (n + 1)).V) (g : G) :
    (resolutionSectionLift Γ Y w hw (n + 1)).hom F g =
      (resolutionSectionLift Γ Y w hw n).hom (F (w g)) := by
  dsimp only [resolutionSectionLift]; rw [TopRep.hom_ofHom]; rfl

private lemma resolutionSectionLift_comm_d {k : Type*} [Ring k] [TopologicalSpace k] {G : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (Γ : OpenSubgroup G) (Y : TopRep.{u} k G) (w : C(G, Γ.toSubgroup))
    (hw : ∀ (γ : Γ.toSubgroup) (g : G), w (γ.1 * g) = γ * w g) :
    ∀ (n : ℕ) (F : (TopRep.resolutionX (TopRep.res (subHom Γ) Y) n).V),
      (TopRep.d Y n).hom ((resolutionSectionLift Γ Y w hw n).hom F) =
        (resolutionSectionLift Γ Y w hw (n + 1)).hom
          ((TopRep.d (TopRep.res (subHom Γ) Y) n).hom F)
  | 0, F => ContinuousMap.ext fun g ↦ by
    rw [resolutionSectionLift_succ_apply]; simp [TopRep.d_zero, resolutionSectionLift]
  | n + 1, F => ContinuousMap.ext fun g ↦ by
    rw [TopRep.hom_d_succ_apply_apply, resolutionSectionLift_succ_apply,
      resolutionSectionLift_succ_apply, TopRep.hom_d_succ_apply_apply, map_sub,
      resolutionSectionLift_comm_d Γ Y w hw n (F (w g))]

private lemma topRep_hom_map_zero {k : Type*} [Ring k] [TopologicalSpace k]
    {G : Type u} [Monoid G] {A B : TopRep.{u} k G} (f : A ⟶ B) : f.hom 0 = 0 :=
  map_zero f.hom.toContinuousLinearMap

private lemma topRep_ρ_mul {k : Type*} [Ring k] [TopologicalSpace k]
    {G : Type u} [Monoid G] (A : TopRep.{u} k G) (g h : G) (a : A.V) :
    A.ρ (g * h) a = A.ρ g (A.ρ h a) :=
  (ContRepresentation.apply_apply A.ρ g h a).symm

private lemma exists_invariants_d_eq_of_res_cochainClass_eq_zero {k : Type*} [Ring k]
    [TopologicalSpace k] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] (Γ : OpenSubgroup G) (Y : TopRep.{u} k G) {n : ℕ}
    (z : (TopRep.resolutionX Y (n + 2)).V)
    (hz_inv : ∀ γ : Γ.toSubgroup, (TopRep.resolutionX Y (n + 2)).ρ γ.1 z = z)
    (hz : (TopRep.d Y (n + 2)).hom z = 0)
    (hres : (TopRep.res (subHom Γ) Y).cochainClass (n + 1)
        ⟨(_root_.ContinuousCohomology.resolutionMap
            (ContinuousMonoidHom.subgroupSubtype Γ.toSubgroup)
            (𝟙 (TopRep.res (subHom Γ) Y)) (n + 2)).hom z,
          fun γ ↦ (TauCeti.ContinuousCohomology.resolutionMap_ρ_apply
            (ContinuousMonoidHom.subgroupSubtype Γ.toSubgroup)
            (𝟙 (TopRep.res (subHom Γ) Y)) (n + 2) γ z).symm.trans (congrArg _ (hz_inv γ))⟩
        (Subtype.ext (by
          rw [TopRep.homogeneousCochains.d_apply,
            TauCeti.ContinuousCohomology.resolutionMap_d_apply, hz]
          exact topRep_hom_map_zero _)) = 0) :
    ∃ t : (TopRep.resolutionX Y (n + 1)).V,
      (∀ γ : Γ.toSubgroup, (TopRep.resolutionX Y (n + 1)).ρ γ.1 t = t) ∧
      (TopRep.d Y (n + 1)).hom t = z := by
  have _ : R1Space G := @T2Space.r1Space _ _ inferInstance
  have _ : WeaklyLocallyCompactSpace G := ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  have _ : LocallyCompactSpace G := WeaklyLocallyCompactSpace.locallyCompactSpace
  have _ : LocallyCompactSpace Γ.toSubgroup := Γ.isOpen.locallyCompactSpace
  let ιΓ : Γ.toSubgroup →ₜ* G := ContinuousMonoidHom.subgroupSubtype Γ.toSubgroup
  let YΓ := TopRep.res (ιΓ : Γ.toSubgroup →* G) Y
  let JΓ := ((TopRep.resFunctor (ιΓ : Γ.toSubgroup →* G)).mapHomologicalComplex
    _).obj (TopRep.resolution' Y)
  let D := mkRightCosetData Γ
  let Φ : TopRep.resolution' YΓ ⟶ JΓ :=
    { f := fun p ↦ resolutionSectionLift Γ Y D.w D.hw_mul (p + 1)
      comm' := fun p q hpq ↦ by
        obtain rfl : p + 1 = q := hpq
        apply TopRep.hom_ext; apply ContIntertwiningMap.ext; apply ContinuousLinearMap.ext; intro F
        simp only [TopRep.hom_comp, ContIntertwiningMap.toContinuousLinearMap_comp,
          ContinuousLinearMap.comp_apply, JΓ, YΓ, CochainComplex.of_d, TopRep.resolution'd_eq,
          Functor.mapHomologicalComplex_obj_d, ContIntertwiningMap.toContinuousLinearMap_apply]
        exact resolutionSectionLift_comm_d Γ Y D.w D.hw_mul (p + 1) F }
  let resC : JΓ ⟶ TopRep.resolution' YΓ :=
    { f := fun p ↦ _root_.ContinuousCohomology.resolutionMap ιΓ (𝟙 YΓ) (p + 1)
      comm' := fun p q hpq ↦ by
        obtain rfl : p + 1 = q := hpq
        simp only [JΓ, YΓ, CochainComplex.of_d, TopRep.resolution'd_eq,
          Functor.mapHomologicalComplex_obj_d]
        exact _root_.ContinuousCohomology.resolutionMap_comp_d ιΓ (𝟙 YΓ) (p + 1) }
  let cΓ : TopRep.ResolutionContraction YΓ JΓ := (TopRep.resolutionContraction Y).res ιΓ
  let eC (p : ℕ) := resCoindIsoCoindPi Γ D (TopRep.resolutionX Y p)
  let K : CochainComplex (TopRep.{u} k Γ.toSubgroup) ℕ :=
    CochainComplex.of
      (fun p ↦ TopRep.coind₁ (piRep D.R (TopRep.res (ιΓ : Γ.toSubgroup →* G)
        (TopRep.resolutionX Y p))))
      (fun p ↦ (eC p).inv ≫ JΓ.d p (p + 1) ≫ (eC (p + 1)).hom)
      (fun p ↦ by simp [Category.assoc])
  let toK : JΓ ⟶ K :=
    { f := fun p ↦ (eC p).hom
      comm' := fun p q hpq ↦ by obtain rfl : p + 1 = q := hpq; simp [K] }
  let fromK : K ⟶ JΓ :=
    { f := fun p ↦ (eC p).inv
      comm' := fun p q hpq ↦ by obtain rfl : p + 1 = q := hpq; simp [K, Category.assoc] }
  have hdiff0 : cΓ.ι ≫ ((𝟙 JΓ - resC ≫ Φ) ≫ toK).f 0 = 0 := by
    have h1 : cΓ.ι ≫ (resC ≫ Φ).f 0 = cΓ.ι := by
      apply TopRep.hom_ext; apply ContIntertwiningMap.ext; apply ContinuousLinearMap.ext; intro y
      apply ContinuousMap.ext; intro g
      simp only [cΓ, TopRep.ResolutionContraction.res_ι, HomologicalComplex.comp_f, resC, Φ,
        TopRep.hom_comp, ContIntertwiningMap.toContinuousLinearMap_comp,
        ContinuousLinearMap.comp_apply, ContIntertwiningMap.toContinuousLinearMap_apply]
      rw [resolutionSectionLift_succ_apply]
      simp only [TopRep.hom_ofHom, resolutionSectionLift, TopRep.hom_id,
        ContIntertwiningMap.id_apply, TopRep.resolutionContraction_ι]
      change ((_root_.ContinuousCohomology.resolutionMap ιΓ (𝟙 YΓ) 1).hom
        ((TopRep.d Y 0).hom y)) (D.w g) = ((TopRep.d Y 0).hom y) g
      simp only [TopRep.d_zero]
      rfl
    rw [HomologicalComplex.comp_f, ← Category.assoc, HomologicalComplex.sub_f_apply,
      Preadditive.comp_sub, HomologicalComplex.id_f, Category.comp_id, h1, sub_self, zero_comp]
  let hNull : Homotopy ((𝟙 JΓ - resC ≫ Φ) ≫ toK) 0 := cΓ.nullHomotopy _ hdiff0
  let hHom : Homotopy (𝟙 JΓ) (resC ≫ Φ) :=
    Homotopy.equivSubZero.symm
      (((Homotopy.ofEq (by ext p : 2; simp [toK, fromK])).trans
          (hNull.compRight fromK)).trans
        (Homotopy.ofEq (Limits.zero_comp)))
  have hres0 : TopRep.cochainClass YΓ (n + 1) _ _ = TopRep.cochainClass YΓ (n + 1) 0 (map_zero _) :=
    hres.trans (TopRep.cochainClass_zero (X := YΓ) (n := n + 1)).symm
  obtain ⟨a, ha⟩ := (TopRep.cochainClass_eq_cochainClass_iff (j := n) rfl _ _).mp hres0
  rw [sub_zero] at ha
  let t₁ : (TopRep.resolutionX Y (n + 1)).V := (Φ.f n).hom a.1
  let t₂ : (TopRep.resolutionX Y (n + 1)).V := (hHom.hom (n + 1) n).hom z
  refine ⟨t₁ + t₂, fun γ ↦ ?_, ?_⟩
  · rw [map_add]
    have h1 : (TopRep.resolutionX Y (n + 1)).ρ γ.1 t₁ = t₁ :=
      ((Φ.f n).hom.isIntertwining γ a.1).symm.trans (congrArg _ (a.2 γ))
    have h2 : (TopRep.resolutionX Y (n + 1)).ρ γ.1 t₂ = t₂ :=
      ((hHom.hom (n + 1) n).hom.isIntertwining γ z).symm.trans (congrArg _ (hz_inv γ))
    rw [h1, h2]
  · have hcomm := congrArg (fun φ ↦ φ.hom z) (hHom.comm (n + 1))
    rw [HomologicalComplex.id_f, HomologicalComplex.comp_f,
      dNext_eq _ (show (ComplexShape.up ℕ).Rel (n + 1) (n + 1 + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℕ).Rel n (n + 1) from rfl)] at hcomm
    have hdz0 : (hHom.hom (n + 2) (n + 1)).hom ((JΓ.d (n + 1) (n + 2)).hom z) = 0 := by
      have hJd : (JΓ.d (n + 1) (n + 2)).hom z = (TopRep.d Y (n + 2)).hom z := by
        dsimp only [JΓ, TopRep.resolution']
        rw [Functor.mapHomologicalComplex_obj_d, TopRep.resFunctor_map_hom,
          ContIntertwiningMap.restrict_apply]
        change ((CochainComplex.of Y.resolution'X Y.resolution'd _).d (n + 1) ((n + 1) + 1)).hom z =
          (TopRep.d Y (n + 2)).hom z
        simp only [CochainComplex.of_d, TopRep.resolution'd_eq]
      rw [hJd, hz]; exact topRep_hom_map_zero _
    let rhs₂ : (TopRep.resolutionX Y (n + 2)).V := (Φ.f (n + 1)).hom ((resC.f (n + 1)).hom z)
    have hcomm' : z = (TopRep.d Y (n + 1)).hom t₂ + rhs₂ := by
      have hdt₂ : (JΓ.d n (n + 1)).hom t₂ = (TopRep.d Y (n + 1)).hom t₂ := by
        dsimp only [JΓ, TopRep.resolution']
        rw [Functor.mapHomologicalComplex_obj_d, TopRep.resFunctor_map_hom,
          ContIntertwiningMap.restrict_apply]
        simp only [CochainComplex.of_d, TopRep.resolution'd_eq]
      let term1 : (TopRep.resolutionX Y (n + 2)).V :=
        (hHom.hom (n + 2) (n + 1)).hom ((JΓ.d (n + 1) (n + 2)).hom z)
      let term2 : (TopRep.resolutionX Y (n + 2)).V := (JΓ.d n (n + 1)).hom t₂
      change z = (term1 + term2) + rhs₂ at hcomm
      rw [show term1 = 0 from hdz0, zero_add,
        show term2 = (TopRep.d Y (n + 1)).hom t₂ from hdt₂] at hcomm
      exact hcomm
    have hΦa : (TopRep.d Y (n + 1)).hom t₁ = rhs₂ := by
      change (TopRep.d Y (n + 1)).hom ((Φ.f n).hom a.1) = _
      rw [resolutionSectionLift_comm_d Γ Y D.w D.hw_mul (n + 1) a.1]
      have ha' := congrArg Subtype.val ha; rw [TopRep.homogeneousCochains.d_apply] at ha'
      exact (congrArg _ ha').symm
    exact (map_add (TopRep.d Y (n + 1)).hom.toContinuousLinearMap t₁ t₂).trans
      ((congrArg (· + (TopRep.d Y (n + 1)).hom t₂) hΦa).trans ((add_comm _ _).trans hcomm'.symm))

/-- Open stabilizer subgroup of a geometric fiber point `w` of an étale `Spec K`-scheme `W`. -/
@[expose] def fieldFiberStab (K : Type u) [Field K] (W : (specScheme K).Etale)
    (w : (fieldPoint K).fiber.obj W) : OpenSubgroup (AbsoluteGaloisGroup K) :=
  ⟨{ carrier := {σ | fieldFiberSmul K W σ w = w}
     mul_mem' := fun {a b} ha hb ↦ by
       change fieldFiberSmul K W (a * b) w = w; rw [fieldFiberSmul_mul, hb, ha]
     one_mem' := fieldFiberSmul_one K W w
     inv_mem' := fun {a} ha ↦ by
       change fieldFiberSmul K W a⁻¹ w = w
       have h1 : fieldFiberSmul K W (a⁻¹ * a) w = fieldFiberSmul K W a⁻¹ w := by
         rw [fieldFiberSmul_mul, ha]
       rw [inv_mul_cancel, fieldFiberSmul_one] at h1; exact h1.symm },
   isOpen_stabilizer_fieldFiber K W w⟩

/-- **Local Stabilizer Vanishing on Field Étale Sites**: a cohomology class
`x ∈ (galoisSheaf K Y).H' (n + 1) U` pulls back to zero along `f : W ⟶ U` if any representing
cocycle restricts to zero in `H^{n+1}_cont(Γ_w, Y)` at every open point stabilizer
`Γ_w = fieldFiberStab K W w`. -/
theorem galoisSheaf_H'_kill_of_contCohom_kill (K : Type u) [Field K]
    (Y : TopRep.{u, 0, u} ℤ (AbsoluteGaloisGroup K)) (hY : IsSmoothDiscrete ℤ Y)
    {U W : (specScheme K).Etale} (f : W ⟶ U) (n : ℕ) (x : (galoisSheaf K Y).H' (n + 1) U)
    (hkill : let _ : Mono (galoisResolutionAug K Y) := mono_galoisResolutionAug K Y
      ∀ (s : ((galoisResolution K Y).X (n + 1)).obj.obj (op U))
        (hs : (((galoisResolution K Y).d (n + 1) (n + 1 + 1)).hom.app (op U)).hom s = 0),
        Sheaf.H'.resolutionClass (galoisResolutionAug K Y) (galoisResolutionAug_comp_d K Y)
          (exact_galoisResolutionAug K Y hY) (exactAt_galoisResolution K Y hY) U s hs = x →
        ∀ (w : (fieldPoint K).fiber.obj W),
          let Γw := fieldFiberStab K W w
          let ιw : Γw.toSubgroup →ₜ* AbsoluteGaloisGroup K :=
            ContinuousMonoidHom.subgroupSubtype Γw.toSubgroup
          let z : (TopRep.resolutionX Y (n + 2)).V := s.1 ((fieldPoint K).fiber.map f w)
          have hz_inv : ∀ γ : Γw.toSubgroup,
              (TopRep.resolutionX Y (n + 2)).ρ γ.1 z = z := fun γ ↦ by
            have h1 := (s.2 γ.1 ((fieldPoint K).fiber.map f w)).symm
            rw [← fieldFiberSmul_map K f γ.1 w, γ.2] at h1; exact h1
          (TopRep.res (ιw : Γw.toSubgroup →* AbsoluteGaloisGroup K) Y).cochainClass (n + 1)
            ⟨(_root_.ContinuousCohomology.resolutionMap ιw
                (𝟙 (TopRep.res (ιw : Γw.toSubgroup →* AbsoluteGaloisGroup K) Y)) (n + 2)).hom z,
              fun γ ↦ (TauCeti.ContinuousCohomology.resolutionMap_ρ_apply ιw
                (𝟙 (TopRep.res (ιw : Γw.toSubgroup →* AbsoluteGaloisGroup K) Y))
                (n + 2) γ z).symm.trans (congrArg _ (hz_inv γ))⟩
            (Subtype.ext (by
              rw [TopRep.homogeneousCochains.d_apply,
                TauCeti.ContinuousCohomology.resolutionMap_d_apply]
              have hdz : (TopRep.d Y (n + 2)).hom z = 0 := by
                have h1 := congrArg (fun t : galoisSheafSections K _ U ↦
                  t.1 ((fieldPoint K).fiber.map f w)) hs
                rwa [galoisResolution_d K Y (n + 1)] at h1
              rw [hdz]
              exact topRep_hom_map_zero _)) = 0) :
    ((galoisSheaf K Y).cohomologyPresheaf (n + 1)).map f.op x = 0 := by
  classical
  have _ : T2Space (AbsoluteGaloisGroup K) := krullTopology_t2
  have _ : Mono (galoisResolutionAug K Y) := mono_galoisResolutionAug K Y
  obtain ⟨s, hs, rfl⟩ := Sheaf.H'.resolutionClass_surjective (galoisResolutionAug K Y)
    (galoisResolutionAug_comp_d K Y) (exact_galoisResolutionAug K Y hY)
    (exactAt_galoisResolution K Y hY) U
    (fun j k ↦ subsingleton_h'_succ_galoisResolution K Y hY U j k) x
  rw [Sheaf.H'.cohomologyPresheaf_map_resolutionClass]
  rw [Sheaf.H'.resolutionClass_succ_eq_zero_iff _ _ _ _ W
    (fun j k ↦ subsingleton_h'_succ_galoisResolution K Y hY W j k)]
  let G := AbsoluteGaloisGroup K
  let rel : Setoid ((fieldPoint K).fiber.obj W) :=
    { r := fun w₁ w₂ ↦ ∃ σ : G, fieldFiberSmul K W σ w₁ = w₂
      iseqv :=
        { refl := fun w ↦ ⟨1, fieldFiberSmul_one K W w⟩
          symm := fun ⟨σ, hσ⟩ ↦ ⟨σ⁻¹, by
            rw [← hσ, ← fieldFiberSmul_mul, inv_mul_cancel, fieldFiberSmul_one]⟩
          trans := fun ⟨σ, hσ⟩ ⟨τ, hτ⟩ ↦ ⟨τ * σ, by rw [fieldFiberSmul_mul, hσ, hτ]⟩ } }
  have hex_orb (w : (fieldPoint K).fiber.obj W) :
      ∃ σ : G, fieldFiberSmul K W σ (Quotient.out (Quotient.mk rel w)) = w :=
    Quotient.exact (Quotient.out_eq (Quotient.mk rel w))
  have hprim (w : (fieldPoint K).fiber.obj W) :
      ∃ t : (TopRep.resolutionX Y (n + 1)).V,
        (∀ γ : (fieldFiberStab K W w).toSubgroup, (TopRep.resolutionX Y (n + 1)).ρ γ.1 t = t) ∧
        (TopRep.d Y (n + 1)).hom t = s.1 ((fieldPoint K).fiber.map f w) := by
    have hdz : (TopRep.d Y (n + 2)).hom (s.1 ((fieldPoint K).fiber.map f w)) = 0 := by
      have h1 := congrArg (fun t : galoisSheafSections K _ U ↦
        t.1 ((fieldPoint K).fiber.map f w)) hs
      rwa [galoisResolution_d K Y (n + 1)] at h1
    exact exists_invariants_d_eq_of_res_cochainClass_eq_zero (fieldFiberStab K W w) Y
      (s.1 ((fieldPoint K).fiber.map f w))
      (fun γ ↦ by
        have h1 := (s.2 γ.1 ((fieldPoint K).fiber.map f w)).symm
        rw [← fieldFiberSmul_map K f γ.1 w, γ.2] at h1; exact h1)
      hdz (hkill s hs rfl w)
  let tRep (o : Quotient rel) : (TopRep.resolutionX Y (n + 1)).V := (hprim o.out).choose
  have htRep_inv (o : Quotient rel) (γ : (fieldFiberStab K W o.out).toSubgroup) :
      (TopRep.resolutionX Y (n + 1)).ρ γ.1 (tRep o) = tRep o :=
    (hprim o.out).choose_spec.1 γ
  have htRep_d (o : Quotient rel) :
      (TopRep.d Y (n + 1)).hom (tRep o) = s.1 ((fieldPoint K).fiber.map f o.out) :=
    (hprim o.out).choose_spec.2
  let tFun (w : (fieldPoint K).fiber.obj W) : (TopRep.resolutionX Y (n + 1)).V :=
    (TopRep.resolutionX Y (n + 1)).ρ (hex_orb w).choose (tRep (Quotient.mk rel w))
  have htFun_eq (w : (fieldPoint K).fiber.obj W) (σ : G)
      (hσ : fieldFiberSmul K W σ (Quotient.out (Quotient.mk rel w)) = w) :
      tFun w = (TopRep.resolutionX Y (n + 1)).ρ σ (tRep (Quotient.mk rel w)) := by
    let τ := (hex_orb w).choose
    have hmem : fieldFiberSmul K W (σ⁻¹ * τ) (Quotient.out (Quotient.mk rel w)) =
        Quotient.out (Quotient.mk rel w) := by
      have h1 : fieldFiberSmul K W σ⁻¹ w = (Quotient.mk rel w).out := by
        conv_lhs => rw [← hσ]
        rw [← fieldFiberSmul_mul, inv_mul_cancel, fieldFiberSmul_one]
      rw [fieldFiberSmul_mul, (hex_orb w).choose_spec, h1]
    have hinv := htRep_inv (Quotient.mk rel w)
      (⟨σ⁻¹ * τ, hmem⟩ : (fieldFiberStab K W (Quotient.out (Quotient.mk rel w))).toSubgroup)
    have h2 : (TopRep.resolutionX Y (n + 1)).ρ (σ * (σ⁻¹ * τ)) (tRep (Quotient.mk rel w)) =
        (TopRep.resolutionX Y (n + 1)).ρ σ (tRep (Quotient.mk rel w)) := by
      rw [topRep_ρ_mul]
      exact congrArg ((TopRep.resolutionX Y (n + 1)).ρ σ) hinv
    rwa [mul_inv_cancel_left] at h2
  let tSec : galoisSheafSections K (TopRep.resolutionX Y (n + 1)) W := ⟨tFun, fun g w ↦ by
    have hq : Quotient.mk rel (fieldFiberSmul K W g w) = Quotient.mk rel w :=
      (Quotient.sound (s := rel) (show rel.r w (fieldFiberSmul K W g w) from ⟨g, rfl⟩)).symm
    have hσ : fieldFiberSmul K W (g * (hex_orb w).choose)
        (Quotient.out (Quotient.mk rel (fieldFiberSmul K W g w))) = fieldFiberSmul K W g w := by
      rw [hq, fieldFiberSmul_mul, (hex_orb w).choose_spec]
    rw [htFun_eq (fieldFiberSmul K W g w) (g * (hex_orb w).choose) hσ, hq]
    exact topRep_ρ_mul (TopRep.resolutionX Y (n + 1)) g (hex_orb w).choose
      (tRep (Quotient.mk rel w))⟩
  refine ⟨tSec, Subtype.ext (funext fun w ↦ ?_)⟩
  rw [galoisResolution_d K Y n]
  change (TopRep.d Y (n + 1)).hom (tFun w) = s.1 ((fieldPoint K).fiber.map f w)
  dsimp only [tFun]
  rw [TopRep.hom_comm_apply (TopRep.d Y (n + 1)), htRep_d, ← s.2, ← fieldFiberSmul_map,
    (hex_orb w).choose_spec]

end GaloisSheafKill

end PaperLib.NumberTheory.Iwasawa.EtaleDim.EtaleLocalVanishing
