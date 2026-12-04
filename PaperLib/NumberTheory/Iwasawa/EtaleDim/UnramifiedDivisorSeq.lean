/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.EtaleDim.GenericPointPush
public import PaperLib.NumberTheory.Iwasawa.EtaleDim.TwoRowLeray
public import PaperLib.NumberTheory.Iwasawa.EtaleDim.UnramifiedFiberAcyclicity
import TauCeti.RingTheory.StrictHenselization.DiscreteValuationRing

/-!
# Étale Divisor Sequence and `R^1 j_* μ_{ℓ^m}` Decomposition on `X_S`

For a number field `F`, a prime `ℓ`, and a set `S` of finite places of `F` containing all places
above `ℓ`, let `R_∞ := sMaximalIntegralClosure F S S` and `K_S := maximalUnramifiedSep F S`, with
`X_S := Spec R_∞` and generic-point inclusion `j : Spec K_S ⟶ X_S`.

This module establishes the étale divisor sequence and first higher direct image decomposition on
the locally DVR pro-cover `X_S` (Artin--Grothendieck--Verdier, SGA 4, Exp. IX--X; Milne,
*Étale Cohomology*, Ch. II, §3; Milne, *Arithmetic Duality Theorems*, Ch. II, §1):

1. **Étale divisor sequence on `X_S`** (`isIso_etaleDivisorComparisonS`,
   `shortExact_etaleDivisorSequenceS`):
   `0 → 𝔾_m → j_* 𝔾_m → ∐_{v : HeightOneSpectrum (S.integer F)} i_{v,*} ℤ_{Z_v} → 0` is short exact
   in `EtSh R_∞`, where `Z_v = Spec (closedFiberRing F S v)` is the closed fiber over `v`.
2. **Decomposition of `R^1 j_* μ_{ℓ^m}`** (`exists_r1GenericPushMuIsoS`):
   `R^1 j_* μ_{ℓ^m} ≅ ∐_v i_{v,*} (ℤ/ℓ^m)_{Z_v}`, together with the short exact sequence
   `0 → Div_∞ --ℓ^m--> Div_∞ --q--> R^1 j_* μ_{ℓ^m} → 0` factoring the Kummer connecting morphism
   `δ : j_* 𝔾_m ⟶ R^1 j_* μ_{ℓ^m}` through `etaleDivisorMapS`.
-/

public section

noncomputable section

namespace PaperLib.NumberTheory.Iwasawa.EtaleDim.UnramifiedDivisorSeq

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory CategoryTheory.Limits Opposite
open NumberField IsDedekindDomain TauCeti TauCeti.StrictHenselization
open PaperLib.NumberTheory.Iwasawa.DedekindEtalePic
open PaperLib.NumberTheory.Iwasawa.UnramifiedPicVanish
open PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.UnramifiedBrauer
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite
open PaperLib.NumberTheory.Iwasawa.EtaleDim.FieldEtaleGalois
open PaperLib.StrictHenselization
open PaperLib.NumberTheory.Iwasawa.EtaleDim.StrictHenselPush
open PaperLib.NumberTheory.Iwasawa.EtaleDim.GenericPointVanishing
open PaperLib.NumberTheory.Iwasawa.EtaleDim.GenericPointPush
open PaperLib.NumberTheory.Iwasawa.EtaleDim.ClosedImmersionExact
open PaperLib.NumberTheory.Iwasawa.EtaleDim.TwoRowLeray
open PaperLib.NumberTheory.Iwasawa.EtaleDim.UnramifiedCoverDvr
open PaperLib.NumberTheory.Iwasawa.EtaleDim.ClosedFiberSplit
open PaperLib.NumberTheory.Iwasawa.EtaleDim.UnramifiedFiberAcyclicity

universe u

variable {F : Type u} [Field F] [NumberField F]

/-! ### Section 1: Divisor Sequence and `R^1 j_* μ_{ℓ^m}` on `X_S` -/

section DivisorSequenceS

private theorem from_isTerminalEtaleId_left {R : Type u} [CommRing R] (W : (specScheme R).Etale) :
    ((isTerminalEtaleId (specScheme R)).from W).left = W.hom :=
  (Category.comp_id _).symm.trans
    (MorphismProperty.Over.w ((isTerminalEtaleId (specScheme R)).from W))

private theorem constIntHomOfSection_stalk_apply {R : Type u} [CommRing R] {F : EtSh R}
    (x : F.obj.obj (op (etaleId (specScheme R)))) (Φ : (specScheme R).smallEtaleTopology.Point)
    (u₀ : Φ.fiber.obj (etaleId (specScheme R))) :
    ((Φ.sheafFiber (A := AddCommGrpCat.{u})).map (constIntHomOfSection x)).hom
      ((Φ.sheafFiberConstantSheafIso (AddCommGrpCat.of (ULift.{u} ℤ))).inv.hom ⟨1⟩) =
      Φ.toPresheafFiber (etaleId (specScheme R)) u₀ F.obj x := by
  rw [Φ.sheafFiberConstantSheafIso_inv (AddCommGrpCat.of (ULift.{u} ℤ)) (etaleId (specScheme R)) u₀]
  have h1 : (CategoryTheory.toSheafify _ _).app (op (etaleId (specScheme R))) ≫
      Φ.toPresheafFiber (etaleId (specScheme R)) u₀ (constInt R).obj ≫
        (Φ.presheafFiber (A := AddCommGrpCat.{u})).map (constIntHomOfSection x).hom =
      (constPresheafHom x).app (op (etaleId (specScheme R))) ≫
        Φ.toPresheafFiber (etaleId (specScheme R)) u₀ F.obj := by
    rw [Φ.toPresheafFiber_naturality, ← Category.assoc]; congr 1
    exact congrArg (fun η : (Functor.const (specScheme R).Etaleᵒᵖ).obj
        (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ F.obj ↦ η.app (op (etaleId (specScheme R))))
      (toSheafify_sheafifyLift (specScheme R).smallEtaleTopology (constPresheafHom x) F.property)
  refine (ConcreteCategory.congr_hom h1 ⟨1⟩).trans
    (congrArg (Φ.toPresheafFiber (etaleId (specScheme R)) u₀ F.obj) ?_)
  change (1 : ℤ) • (F.obj.map ((isTerminalEtaleId _).from (etaleId (specScheme R))).op).hom x = x
  rw [one_zsmul, show (isTerminalEtaleId (specScheme R)).from (etaleId (specScheme R)) = 𝟙 _ from
    (isTerminalEtaleId _).hom_ext _ _, op_id, CategoryTheory.Functor.map_id]; rfl

private theorem isIso_stalk_constIntToClosedPoint_any (R : Type u) [CommRing R] (I : Ideal R)
    (x : PrimeSpectrum R) (hI : I ≤ x.asIdeal) :
    IsIso (((shSitePoint R (ptSepClos R x)).sheafFiber (A := AddCommGrpCat.{u})).map
      (constIntToClosedPoint R I)) := by
  let Ω := ptSepClos R x
  let _ : Algebra (R ⧸ I) Ω := (Ideal.Quotient.lift I (algebraMap R Ω) fun _ hr ↦
    RingHom.mem_ker.mp ((ker_algebraMap_ptSepClos R x).symm ▸ hI hr)).toAlgebra
  have : IsScalarTower R (R ⧸ I) Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let ΦR := shSitePoint R Ω; let ΦQ := shSitePoint (R ⧸ I) Ω
  have : IsIso (closedPointStalkMap R I Ω (constInt (R ⧸ I))) :=
    isIso_closedPointStalkMap R I x hI (constInt (R ⧸ I))
  let eR := ΦR.sheafFiberConstantSheafIso (AddCommGrpCat.of (ULift.{u} ℤ))
  let eQ := ΦQ.sheafFiberConstantSheafIso (AddCommGrpCat.of (ULift.{u} ℤ))
  have hcomp_id : eR.inv ≫ (ΦR.sheafFiber (A := AddCommGrpCat.{u})).map
      (constIntToClosedPoint R I) ≫ closedPointStalkMap R I Ω (constInt (R ⧸ I)) ≫ eQ.hom =
      𝟙 (AddCommGrpCat.of (ULift.{u} ℤ)) := by
    apply AddCommGrpCat.hom_ext; refine AddMonoidHom.ext fun n ↦ ?_
    conv_lhs => rw [show n = n.down • (⟨1⟩ : ULift.{u} ℤ) by ext; simp]
    conv_rhs => rw [show n = n.down • (⟨1⟩ : ULift.{u} ℤ) by ext; simp]
    rw [map_zsmul]; change n.down • _ = n.down • (⟨1⟩ : ULift.{u} ℤ); congr 1
    let uR : ΦR.fiber.obj (etaleId (specScheme R)) :=
      Over.homMk (specHom (algebraMap R Ω)) (Category.comp_id _)
    let x0 : ((closedPointPushforward R I).obj (constInt (R ⧸ I))).obj.obj
        (op (etaleId (specScheme R))) :=
      ((CategoryTheory.toSheafify (specScheme (R ⧸ I)).smallEtaleTopology
        ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u} ℤ)))).app
          (op ((closedPointBaseChange R I).obj (etaleId (specScheme R))))).hom ⟨1⟩
    have hst := constIntHomOfSection_stalk_apply x0 ΦR uR
    change eQ.hom.hom ((closedPointStalkMap R I Ω (constInt (R ⧸ I))).hom
      (((ΦR.sheafFiber (A := AddCommGrpCat.{u})).map (constIntHomOfSection x0)).hom
        (eR.inv.hom ⟨1⟩))) = ⟨1⟩
    rw [hst]
    exact (congrArg eQ.hom.hom (closedPointStalkMap_toPresheafFiber R I Ω (constInt (R ⧸ I))
      (etaleId (specScheme R)) uR x0)).trans (ConcreteCategory.congr_hom
      (ΦQ.toSheafify_toPresheafFiber_sheafFiberConstantSheafIso_hom (AddCommGrpCat.of (ULift.{u} ℤ))
        ((closedPointBaseChange R I).obj (etaleId (specScheme R)))
        (closedPointFiberPt R I Ω (etaleId (specScheme R)) uR)) ⟨1⟩)
  have : IsIso (eR.inv ≫ (ΦR.sheafFiber (A := AddCommGrpCat.{u})).map (constIntToClosedPoint R I) ≫
      closedPointStalkMap R I Ω (constInt (R ⧸ I)) ≫ eQ.hom) := hcomp_id ▸ inferInstance
  have : IsIso ((ΦR.sheafFiber (A := AddCommGrpCat.{u})).map (constIntToClosedPoint R I) ≫
      closedPointStalkMap R I Ω (constInt (R ⧸ I)) ≫ eQ.hom) := IsIso.of_isIso_comp_left eR.inv _
  exact IsIso.of_isIso_comp_right _ (closedPointStalkMap R I Ω (constInt (R ⧸ I)) ≫ eQ.hom)

private theorem epi_constIntToClosedPoint_any (R : Type u) [CommRing R] (I : Ideal R) :
    Epi (constIntToClosedPoint R I) := by
  have hC : Limits.IsZero (cokernel (constIntToClosedPoint R I)) :=
    isZero_of_forall_ptGeomHom fun x ↦ by
      let fib := (shSitePoint R (ptSepClos R x)).sheafFiber (A := AddCommGrpCat.{u})
      by_cases hI : I ≤ x.asIdeal
      · have : IsIso (fib.map (constIntToClosedPoint R I)) :=
          isIso_stalk_constIntToClosedPoint_any R I x hI
        exact AddCommGrpCat.isZero_iff_subsingleton.mp ((Limits.isZero_zero _).of_iso
          ((PreservesCokernel.iso fib _).trans (cokernel.ofEpi (fib.map _))))
      · have hnot : ¬ I ≤ RingHom.ker (algebraMap R (ptSepClos R x)) := by
          rwa [ker_algebraMap_ptSepClos R x]
        have : Subsingleton (fib.obj ((closedPointPushforward R I).obj (constInt (R ⧸ I)))) :=
          AddCommGrpCat.isZero_iff_subsingleton.mp
            (isZero_stalk_closedPointPushforward_of_ne R I (constInt (R ⧸ I)) (ptSepClos R x) hnot)
        have : Epi (fib.map (constIntToClosedPoint R I)) :=
          (AddCommGrpCat.epi_iff_surjective _).mpr fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
        exact AddCommGrpCat.isZero_iff_subsingleton.mp ((Limits.isZero_zero _).of_iso
          ((PreservesCokernel.iso fib _).trans (cokernel.ofEpi (fib.map _))))
  exact Preadditive.epi_of_cokernel_zero (hC.eq_of_tgt _ _)

private theorem div_uniformizer_of_unramified_ext {E : Type u} [Field E] [NumberField E]
    [Algebra F E] {R : Type u} [CommRing R] (S : Set (HeightOneSpectrum (𝓞 F)))
    [Algebra (S.integer F) R] (x : PrimeSpectrum R) (v : HeightOneSpectrum (S.integer F))
    (hv : x.asIdeal.comap (algebraMap (S.integer F) R) = v.asIdeal)
    (hur : Algebra.IsUnramifiedIn (𝓞 E) (heightOneSpectrumUnderSInteger F S v).asIdeal)
    {π : S.integer F}
    (hπ : Irreducible (algebraMap (S.integer F) (Localization.AtPrime v.asIdeal) π))
    (hπ_mem_v : π ∈ v.asIdeal) (hπ_mem_x : algebraMap (S.integer F) R π ∈ x.asIdeal)
    (a : R) (ha_mem : a ∈ x.asIdeal)
    (S' : Set (HeightOneSpectrum (𝓞 E))) (hS' : S' = primesAbovePullback (E := E) S)
    [Algebra (S.integer F) (S'.integer E)] [FaithfulSMul (S.integer F) (S'.integer E)]
    (hAlgTower : ∀ r : 𝓞 F, algebraMap (𝓞 E) (S'.integer E) (algebraMap (𝓞 F) (𝓞 E) r) =
      algebraMap (S.integer F) (S'.integer E) (algebraMap (𝓞 F) (S.integer F) r))
    (aL : S'.integer E) (incL : S'.integer E →+* R) (haL_map : incL aL = a)
    (hincL_comm : ∀ r : S.integer F,
      incL (algebraMap (S.integer F) (S'.integer E) r) = algebraMap (S.integer F) R r) :
    ∃ q : Localization.AtPrime x.asIdeal,
      algebraMap R (Localization.AtPrime x.asIdeal) a =
        algebraMap R (Localization.AtPrime x.asIdeal) (algebraMap (S.integer F) R π) * q := by
  subst hS'
  have : IsDiscreteValuationRing (Localization.AtPrime v.asIdeal) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (S.integer F) v.ne_bot _
  let PL : Ideal ((primesAbovePullback (E := E) S).integer E) := x.asIdeal.comap incL
  have : PL.IsPrime := Ideal.IsPrime.comap _
  have hPL_ne : PL ≠ ⊥ := fun hbot ↦ by
    have h1 : algebraMap (S.integer F) ((primesAbovePullback (E := E) S).integer E) π ∈ PL := by
      change incL _ ∈ x.asIdeal; rw [hincL_comm]; exact hπ_mem_x
    rw [hbot, Ideal.mem_bot] at h1
    have hπ0 : π = 0 := FaithfulSMul.algebraMap_injective (S.integer F)
      ((primesAbovePullback (E := E) S).integer E) (h1.trans (map_zero _).symm)
    rw [hπ0, map_zero] at hπ; exact hπ.ne_zero rfl
  let wL : HeightOneSpectrum ((primesAbovePullback (E := E) S).integer E) :=
    ⟨PL, inferInstance, hPL_ne⟩
  let v₀ := heightOneSpectrumUnderSInteger F S v
  let w₀ := heightOneSpectrumUnderSInteger E (primesAbovePullback (E := E) S) wL
  have hw₀_lies : w₀.asIdeal.LiesOver v₀.asIdeal := ⟨Ideal.ext fun r ↦ by
    rw [Ideal.mem_under, heightOneSpectrumUnderSInteger_asIdeal, Ideal.mem_comap,
      heightOneSpectrumUnderSInteger_asIdeal, Ideal.mem_comap, ← hv, Ideal.mem_comap]
    change _ ∈ x.asIdeal ↔ incL _ ∈ x.asIdeal
    rw [hAlgTower r, hincL_comm]⟩
  have : Algebra.IsUnramifiedAt (𝓞 F) w₀.asIdeal := hur w₀.asIdeal w₀.isPrime hw₀_lies
  let _ : Algebra (Localization.AtPrime v₀.asIdeal) (Localization.AtPrime w₀.asIdeal) :=
    (Localization.localRingHom v₀.asIdeal w₀.asIdeal (algebraMap (𝓞 F) (𝓞 E))
      hw₀_lies.over).toAlgebra
  have : IsScalarTower (𝓞 F) (Localization.AtPrime v₀.asIdeal)
      (Localization.AtPrime w₀.asIdeal) := IsScalarTower.of_algebraMap_eq fun r ↦
    (Localization.localRingHom_to_map _ _ _ hw₀_lies.over r).symm
  have hmap_max : v₀.asIdeal.map (algebraMap (𝓞 F) (Localization.AtPrime w₀.asIdeal)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime w₀.asIdeal) :=
    Algebra.IsUnramifiedAt.map_eq (R := 𝓞 F) (p := v₀.asIdeal) (q := w₀.asIdeal)
  have hwL_comap :
      wL.asIdeal.comap (algebraMap (S.integer F) ((primesAbovePullback (E := E) S).integer E)) =
        v.asIdeal := by
    rw [← hv]; exact Ideal.ext fun r ↦ by
      change incL _ ∈ x.asIdeal ↔ algebraMap (S.integer F) R r ∈ x.asIdeal; rw [hincL_comm]
  let jvL : S.integer F →+* Localization.AtPrime wL.asIdeal :=
    (algebraMap ((primesAbovePullback (E := E) S).integer E)
      (Localization.AtPrime wL.asIdeal)).comp
      (algebraMap (S.integer F) ((primesAbovePullback (E := E) S).integer E))
  let φvL : Localization.AtPrime v.asIdeal →+* Localization.AtPrime wL.asIdeal :=
    IsLocalization.map (M := v.asIdeal.primeCompl) (T := wL.asIdeal.primeCompl)
      (Localization.AtPrime wL.asIdeal)
      (algebraMap (S.integer F) ((primesAbovePullback (E := E) S).integer E))
      (fun _ ht htw ↦ ht (hwL_comap ▸ htw))
  have hφvL_eq (t : S.integer F) :
      φvL (algebraMap (S.integer F) (Localization.AtPrime v.asIdeal) t) = jvL t :=
    IsLocalization.map_eq (M := v.asIdeal.primeCompl) (T := wL.asIdeal.primeCompl) _ t
  have hmax_wL : IsLocalRing.maximalIdeal (Localization.AtPrime wL.asIdeal) =
      Ideal.span ({(jvL π)} : Set _) := by
    let eW := sIntegerAtPrimeEquiv E (primesAbovePullback (E := E) S) wL
    have hspan_v : IsLocalRing.maximalIdeal (Localization.AtPrime v.asIdeal) =
        Ideal.span ({(algebraMap (S.integer F) (Localization.AtPrime v.asIdeal) π)} : Set _) :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hπ
    have hmax_eq : IsLocalRing.maximalIdeal (Localization.AtPrime wL.asIdeal) =
        v.asIdeal.map jvL := by
      apply le_antisymm
      · rw [← IsLocalRing.map_ringEquiv_maximalIdeal eW, ← hmap_max, Ideal.map_le_iff_le_comap,
          Ideal.map_le_iff_le_comap]
        intro r hr
        have hr' : algebraMap (𝓞 F) (S.integer F) r ∈ v.asIdeal := hr
        have hcomm : eW (algebraMap (𝓞 F) (Localization.AtPrime w₀.asIdeal) r) =
            jvL (algebraMap (𝓞 F) (S.integer F) r) := by
          rw [IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) (Localization.AtPrime w₀.asIdeal) r,
            sIntegerAtPrimeEquiv_algebraMap E (primesAbovePullback (E := E) S) wL
              (algebraMap (𝓞 F) (𝓞 E) r)]
          exact congrArg (algebraMap _ (Localization.AtPrime wL.asIdeal)) (hAlgTower r)
        change eW (algebraMap (𝓞 F) (Localization.AtPrime w₀.asIdeal) r) ∈ v.asIdeal.map jvL
        rw [hcomm]; exact Ideal.mem_map_of_mem jvL hr'
      · rw [Ideal.map_le_iff_le_comap]; intro r hr
        exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime wL.asIdeal)
          wL.asIdeal (algebraMap (S.integer F) _ r)).mpr (Ideal.mem_comap.mp (hwL_comap.symm ▸ hr))
    rw [hmax_eq]; apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]; intro r hr
      have hr' : algebraMap (S.integer F) (Localization.AtPrime v.asIdeal) r ∈
          Ideal.span ({(algebraMap (S.integer F)
            (Localization.AtPrime v.asIdeal) π)} : Set _) := by
        rw [← hspan_v]; exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ _).mpr hr
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hr'
      rw [Ideal.mem_comap, Ideal.mem_span_singleton]
      refine ⟨φvL u, ?_⟩
      have h1 := congrArg φvL hu
      rw [map_mul, hφvL_eq, hφvL_eq] at h1; exact h1
    · rw [Ideal.span_singleton_le_iff_mem]; exact Ideal.mem_map_of_mem jvL hπ_mem_v
  have haL_in : algebraMap ((primesAbovePullback (E := E) S).integer E)
      (Localization.AtPrime wL.asIdeal) aL ∈ Ideal.span ({(jvL π)} : Set _) := by
    rw [← hmax_wL]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime wL.asIdeal)
      wL.asIdeal aL).mpr (show incL aL ∈ x.asIdeal from haL_map.symm ▸ ha_mem)
  obtain ⟨qL, hqL⟩ := Ideal.mem_span_singleton.mp haL_in
  let φL : Localization.AtPrime wL.asIdeal →+* Localization.AtPrime x.asIdeal :=
    IsLocalization.map (M := wL.asIdeal.primeCompl) (T := x.asIdeal.primeCompl)
      (Localization.AtPrime x.asIdeal) incL (fun _ h ↦ h)
  have hφL_eq (t : (primesAbovePullback (E := E) S).integer E) :
      φL (algebraMap _ (Localization.AtPrime wL.asIdeal) t) =
        algebraMap R (Localization.AtPrime x.asIdeal) (incL t) :=
    IsLocalization.map_eq (M := wL.asIdeal.primeCompl) (T := x.asIdeal.primeCompl) _ t
  refine ⟨φL qL, ?_⟩
  have h1 := congrArg φL hqL
  rw [map_mul, hφL_eq, haL_map, show φL (jvL π) =
    algebraMap R (Localization.AtPrime x.asIdeal) (algebraMap (S.integer F) R π) by
      dsimp only [jvL]; rw [RingHom.comp_apply, hφL_eq, hincL_comm π]] at h1
  exact h1

private theorem irreducible_uniformizer_of_unramified_layer {R : Type u} [CommRing R] [IsDomain R]
    (S : Set (HeightOneSpectrum (𝓞 F))) [Algebra (S.integer F) R] [IsLocallyDVR R]
    (hLayer : ∀ a : R, ∃ (L : UnramifiedSepLayer F S),
      let _ : NumberField L.field := instNumberFieldUnramifiedSepLayer L
      let _ : Algebra (S.integer F) (layerSInt F S L) := instAlgebraSIntegerLayerSInt F S L
      ∃ (aL : layerSInt F S L) (incL : layerSInt F S L →+* R), incL aL = a ∧
        ∀ r : S.integer F, incL (algebraMap (S.integer F) (layerSInt F S L) r) =
          algebraMap (S.integer F) R r)
    (x : PrimeSpectrum R) (hx0 : x.asIdeal ≠ ⊥) (v : HeightOneSpectrum (S.integer F))
    (hv : x.asIdeal.comap (algebraMap (S.integer F) R) = v.asIdeal) {π : S.integer F}
    (hπ : Irreducible (algebraMap (S.integer F) (Localization.AtPrime v.asIdeal) π)) :
    Irreducible (algebraMap R (Localization.AtPrime x.asIdeal) (algebraMap (S.integer F) R π)) := by
  have : IsDiscreteValuationRing (Localization.AtPrime x.asIdeal) :=
    IsLocallyDVR.isDiscreteValuationRing_atPrime x.asIdeal hx0
  have : IsDiscreteValuationRing (Localization.AtPrime v.asIdeal) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (S.integer F) v.ne_bot _
  let πR : Localization.AtPrime x.asIdeal :=
    algebraMap R (Localization.AtPrime x.asIdeal) (algebraMap (S.integer F) R π)
  have hπ_mem_v : π ∈ v.asIdeal := by
    have h1 : algebraMap (S.integer F) (Localization.AtPrime v.asIdeal) π ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime v.asIdeal) :=
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hπ).symm ▸ Ideal.subset_span rfl
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff
      (Localization.AtPrime v.asIdeal) v.asIdeal π).mp h1
  have hπ_mem_x : algebraMap (S.integer F) R π ∈ x.asIdeal := by rwa [← Ideal.mem_comap, hv]
  refine (IsDiscreteValuationRing.irreducible_iff_uniformizer πR).mpr (le_antisymm ?_ ?_)
  · intro z hz
    obtain ⟨⟨a, s⟩, hzs⟩ := IsLocalization.surj x.asIdeal.primeCompl z
    have ha_mem : a ∈ x.asIdeal := by
      have h1 : algebraMap R (Localization.AtPrime x.asIdeal) a ∈
          IsLocalRing.maximalIdeal (Localization.AtPrime x.asIdeal) := by
        rw [← hzs]; exact Ideal.mul_mem_right _ _ hz
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff
        (Localization.AtPrime x.asIdeal) x.asIdeal a).mp h1
    obtain ⟨L, aL, incL, haL_map, hincL_comm⟩ := hLayer a
    have : NumberField L.field := instNumberFieldUnramifiedSepLayer L
    let _ : Algebra (S.integer F) (layerSInt F S L) := instAlgebraSIntegerLayerSInt F S L
    have : FaithfulSMul (S.integer F) (layerSInt F S L) := instFaithfulSMulSIntegerLayerSInt F S L
    obtain ⟨q, ha_div⟩ := div_uniformizer_of_unramified_ext (E := L.field) S x v hv
      (L.mem.2.2 _ (heightOneSpectrumUnderSInteger_notMem F S v)) hπ hπ_mem_v hπ_mem_x a ha_mem
      (primesAbovePullback (E := L.field) S) rfl (fun r ↦ Subtype.ext
        ((IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L.field) L.field r).trans
          (IsScalarTower.algebraMap_apply (𝓞 F) F L.field r).symm))
      aL incL haL_map hincL_comm
    have hsu : IsUnit (algebraMap R (Localization.AtPrime x.asIdeal) s.1) :=
      IsLocalization.map_units _ s
    rw [Ideal.mem_span_singleton]
    refine ⟨q * hsu.unit⁻¹.1, ?_⟩
    apply hsu.mul_right_inj.mp
    rw [mul_comm, hzs, ha_div]
    calc πR * q = πR * (q * 1) := by ring
      _ = πR * (q * (hsu.unit⁻¹.1 * algebraMap R (Localization.AtPrime x.asIdeal) s.1)) := by
            rw [hsu.val_inv_mul]
      _ = algebraMap R (Localization.AtPrime x.asIdeal) s.1 * (πR * (q * hsu.unit⁻¹.1)) := by ring
  · rw [Ideal.span_singleton_le_iff_mem]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ _).mpr hπ_mem_x

private def closedPointConstIntToDivQuotAux {A R K : Type u} [CommRing A] [IsDedekindDomain A]
    [CommRing R] [Algebra A R] [Field K] [Algebra R K] [IsFractionRing R K]
    (hι_inj : Function.Injective (algebraMap A R)) (v : HeightOneSpectrum A) :
    (closedPointPushforward R (v.asIdeal.map (algebraMap A R))).obj
      (constInt (R ⧸ v.asIdeal.map (algebraMap A R))) ⟶
    cokernel (gmToGenericPushGm R K) := by
  let ι : A →+* R := algebraMap A R
  let Iv : Ideal R := v.asIdeal.map ι
  let cov := exists_localUniformizer_cover A v
  let π₀ := cov.choose; let t₀ := cov.choose_spec.choose
  let a₀ := cov.choose_spec.choose_spec.choose
  have hspec := cov.choose_spec.choose_spec.choose_spec
  have hπ_ne : ι π₀ ≠ 0 := fun h0 ↦ hspec.1 (hι_inj (h0.trans (map_zero ι).symm))
  have hba : ∃ b : R, b * ι t₀ + ι a₀ = 1 := by
    obtain ⟨b₀, hb₀⟩ := hspec.2.2.2.2.1
    exact ⟨ι b₀, by rw [← map_mul, ← map_add, hb₀, map_one]⟩
  have hπu : IsUnit (algebraMap R (Localization.Away (ι t₀ * ι a₀)) (ι π₀)) := by
    have hta : IsUnit ((algebraMap R (Localization.Away (ι t₀ * ι a₀))).comp ι (t₀ * a₀)) := by
      rw [RingHom.comp_apply, map_mul]; exact IsLocalization.Away.algebraMap_isUnit (ι t₀ * ι a₀)
    let liftLoc : Localization.Away (t₀ * a₀) →+* Localization.Away (ι t₀ * ι a₀) :=
      IsLocalization.Away.lift (t₀ * a₀) hta
    have h1 := hspec.2.2.2.2.2.1.map liftLoc
    simpa [liftLoc, IsLocalization.Away.lift_eq, π₀] using h1
  let δ := (exists_glued_div_section R K hπ_ne hba hπu).choose
  have hδspec := (exists_glued_div_section R K hπ_ne hba hπu).choose_spec
  have : Epi (constIntToClosedPoint R Iv) := epi_constIntToClosedPoint_any R Iv
  have hker : kernel.ι (constIntToClosedPoint R Iv) ≫ constIntHomOfSection δ = 0 := by
    apply eq_zero_of_forall_ptGeomHom; intro x
    let Φ := shSitePoint R (ptSepClos R x); let fib := Φ.sheafFiber (A := AddCommGrpCat.{u})
    rw [fib.map_comp]
    by_cases hle : Iv ≤ x.asIdeal
    · have : IsIso (fib.map (constIntToClosedPoint R Iv)) :=
        isIso_stalk_constIntToClosedPoint_any R Iv x hle
      have hι0 : fib.map (kernel.ι (constIntToClosedPoint R Iv)) = 0 := by
        rw [← cancel_mono (fib.map (constIntToClosedPoint R Iv)), zero_comp,
          ← fib.map_comp, kernel.condition, fib.map_zero]
      rw [hι0, zero_comp]
    · have hxv : x.asIdeal.comap ι ≠ v.asIdeal := fun hEq ↦
        hle (Ideal.map_le_iff_le_comap.mpr hEq.symm.le)
      have hδ0 : fib.map (constIntHomOfSection δ) = 0 := by
        let eZ := Φ.sheafFiberConstantSheafIso (AddCommGrpCat.of (ULift.{u} ℤ))
        rw [← cancel_epi eZ.inv, comp_zero]; apply AddCommGrpCat.hom_ext
        refine AddMonoidHom.ext fun n ↦ ?_
        rw [show n = n.down • (⟨1⟩ : ULift.{u} ℤ) by ext; simp, map_zsmul]
        change n.down • ((fib.map (constIntHomOfSection δ)).hom (eZ.inv.hom ⟨1⟩)) = 0
        suffices h1 : (fib.map (constIntHomOfSection δ)).hom (eZ.inv.hom ⟨1⟩) = 0 by
          rw [h1, smul_zero]
        let u₀ : Φ.fiber.obj (etaleId (specScheme R)) :=
          Over.homMk (specHom (algebraMap R _)) (Category.comp_id _)
        rw [constIntHomOfSection_stalk_apply δ Φ u₀]
        by_cases hax : ι a₀ ∈ x.asIdeal
        · obtain ⟨b, hba_eq⟩ := hba
          have htx : ι t₀ ∉ x.asIdeal := fun ht ↦ x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
            (hba_eq ▸ x.asIdeal.add_mem (x.asIdeal.mul_mem_left b ht) hax) isUnit_one)
          have hπx : ι π₀ ∉ x.asIdeal :=
            hspec.2.2.2.2.2.2 ⟨x.asIdeal.comap ι, Ideal.IsPrime.comap _⟩ hxv htx
          have htπu : IsUnit (algebraMap R (ptSepClos R x) (ι t₀ * ι π₀)) :=
            isUnit_iff_ne_zero.mpr fun h0 ↦ x.isPrime.mul_notMem htx hπx
              (ker_algebraMap_ptSepClos R x ▸ RingHom.mem_ker.mpr h0)
          let W := awayEtale (ι t₀ * ι π₀); let uW : Φ.fiber.obj W := awayFiberPt (ι t₀ * ι π₀) htπu
          have hw := ConcreteCategory.congr_hom (Φ.toPresheafFiber_w ((isTerminalEtaleId _).from W)
            uW (cokernel (gmToGenericPushGm R K)).obj) δ
          simp only [ConcreteCategory.comp_apply] at hw
          rw [show Φ.fiber.map ((isTerminalEtaleId _).from W) uW = u₀ from
            Over.OverMorphism.ext (by
              change uW.left ≫ ((isTerminalEtaleId (specScheme R)).from W).left = u₀.left
              rw [from_isTerminalEtaleId_left]; exact Over.w uW)] at hw
          have htπW := awayEtale_isUnit (ι t₀ * ι π₀); rw [map_mul, map_mul] at htπW
          have hδW : ((cokernel (gmToGenericPushGm R K)).obj.map
              ((isTerminalEtaleId _).from W).op).hom δ = 0 :=
            (hδspec.1 W (isUnit_of_mul_isUnit_left htπW)).trans
              (by
                let sπ := ((Scheme.ΓSpecIso (.of R)).inv.hom (ι π₀))
                have huW : IsUnit (W.hom.appTop.hom sπ) := isUnit_of_mul_isUnit_right htπW
                let gm_u : (gmEtaleSheaf (specScheme R)).obj.obj (op W) := Additive.ofMul huW.unit
                have hmap : ((gmToGenericPushGm R K).hom.app (op W)).hom gm_u =
                    genericUnitSec W (Units.mk0 (algebraMap R K (ι π₀))
                      (by rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective R K)]
                          exact hπ_ne)) := by
                  apply Additive.toMul.injective; apply Units.ext
                  change (genericBaseChangeProj R K W).appTop.hom (W.hom.appTop.hom sπ) =
                    (genericBaseChange R K |>.obj W).hom.appTop.hom
                      ((Scheme.ΓSpecIso (.of K)).inv.hom (algebraMap R K (ι π₀)))
                  rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop,
                    genericBaseChangeProj_w, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
                  congr 1
                  exact ConcreteCategory.congr_hom
                    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R K))).symm
                    (ι π₀)
                rw [← hmap]
                change ((gmToGenericPushGm R K ≫ cokernel.π (gmToGenericPushGm R K)).hom.app
                  (op W)).hom gm_u = 0
                rw [cokernel.condition]; rfl)
          exact hw.symm.trans ((congrArg _ hδW).trans (map_zero _))
        · have hau : IsUnit (algebraMap R (ptSepClos R x) (ι a₀)) := isUnit_iff_ne_zero.mpr fun h0 ↦
            hax (ker_algebraMap_ptSepClos R x ▸ RingHom.mem_ker.mpr h0)
          let W := awayEtale (ι a₀); let uW : Φ.fiber.obj W := awayFiberPt (ι a₀) hau
          have hw := ConcreteCategory.congr_hom (Φ.toPresheafFiber_w ((isTerminalEtaleId _).from W)
            uW (cokernel (gmToGenericPushGm R K)).obj) δ
          simp only [ConcreteCategory.comp_apply] at hw
          rw [show Φ.fiber.map ((isTerminalEtaleId _).from W) uW = u₀ from
            Over.OverMorphism.ext (by
              change uW.left ≫ ((isTerminalEtaleId (specScheme R)).from W).left = u₀.left
              rw [from_isTerminalEtaleId_left]; exact Over.w uW)] at hw
          exact hw.symm.trans
            ((congrArg _ (hδspec.2 W (awayEtale_isUnit (ι a₀)))).trans (map_zero _))
      rw [hδ0, comp_zero]
  exact (Abelian.epiIsCokernelOfKernel
    (KernelFork.ofι (kernel.ι (constIntToClosedPoint R Iv))
      (kernel.condition (constIntToClosedPoint R Iv)))
    (kernelIsKernel (constIntToClosedPoint R Iv))).desc
      (CokernelCofork.ofπ (constIntHomOfSection δ) hker)

private theorem isIso_psi_of_dvr_stalk_s {R K : Type u} [CommRing R] [Field K]
    [Algebra R K] {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Algebra R Ω]
    [IsDomain (shRing R Ω)] [IsDiscreteValuationRing (shRing R Ω)]
    (eR : Additive (shRing R Ω)ˣ ≃+
      ((shSitePoint R Ω).sheafFiber (A := AddCommGrpCat.{u})).obj (gmEtaleSheaf (specScheme R)))
    (eK : Additive (FractionRing (shRing R Ω))ˣ ≃+
      ((shSitePoint R Ω).sheafFiber (A := AddCommGrpCat.{u})).obj
        ((genericPushforward R K).obj (gmEtaleSheaf (specScheme K))))
    (hcompat : ∀ u : Additive (shRing R Ω)ˣ,
      (((shSitePoint R Ω).sheafFiber (A := AddCommGrpCat.{u})).map
        (gmToGenericPushGm R K)).hom (eR u) =
      eK (Additive.ofMul (Units.map (algebraMap (shRing R Ω)
        (FractionRing (shRing R Ω))).toMonoidHom u.toMul)))
    {ϖ : shRing R Ω} (hϖ : Irreducible ϖ)
    (ψ : AddCommGrpCat.of (ULift.{u} ℤ) ⟶
      ((shSitePoint R Ω).sheafFiber (A := AddCommGrpCat.{u})).obj
        (cokernel (gmToGenericPushGm R K)))
    (hψ1 : ψ.hom ⟨1⟩ = (((shSitePoint R Ω).sheafFiber (A := AddCommGrpCat.{u})).map
      (cokernel.π (gmToGenericPushGm R K))).hom (eK (Additive.ofMul
      (Units.mk0 (algebraMap (shRing R Ω) (FractionRing (shRing R Ω)) ϖ)
        (by rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact hϖ.ne_zero))))) :
    IsIso ψ := by
  let fib := (shSitePoint R Ω).sheafFiber (A := AddCommGrpCat.{u})
  let V := shRing R Ω; let L := FractionRing V
  let ϖL : Lˣ := Units.mk0 (algebraMap V L ϖ)
    (by rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective V L)]; exact hϖ.ne_zero)
  have hdecomp : ∀ x : Lˣ, ∃ (u : Vˣ) (n : ℤ),
      x = Units.map (algebraMap V L).toMonoidHom u * ϖL ^ n := by
    intro x; obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors V) x.1
    have ha0 : a ≠ 0 := fun h0 ↦ x.ne_zero (by
      have hb0 : algebraMap V L b.1 ≠ 0 := by
        rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective V L)]
        exact nonZeroDivisors.ne_zero b.2
      exact (mul_eq_zero.mp (hab.trans (by rw [h0, map_zero]))).resolve_right hb0)
    have hb0 : b.1 ≠ 0 := nonZeroDivisors.ne_zero b.2
    obtain ⟨na, ua, hua⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha0 hϖ
    obtain ⟨nb, ub, hub⟩ := IsDiscreteValuationRing.associated_pow_irreducible hb0 hϖ
    refine ⟨ua⁻¹ * ub, (na : ℤ) - (nb : ℤ), Units.ext ?_⟩
    have h1 : algebraMap V L b.1 * algebraMap V L ub.1 = algebraMap V L ϖ ^ nb := by
      rw [← map_mul, hub, map_pow]
    have h2 : algebraMap V L a * algebraMap V L ua.1 = algebraMap V L ϖ ^ na := by
      rw [← map_mul, hua, map_pow]
    have hmul : x.1 * (algebraMap V L ϖ ^ nb * algebraMap V L ua.1) =
        algebraMap V L ϖ ^ na * algebraMap V L ub.1 := by
      calc x.1 * (algebraMap V L ϖ ^ nb * algebraMap V L ua.1)
          = (x.1 * algebraMap V L b.1) * algebraMap V L ua.1 * algebraMap V L ub.1 := by
            rw [← h1]; ring
        _ = (algebraMap V L a * algebraMap V L ua.1) * algebraMap V L ub.1 := by rw [hab]
        _ = algebraMap V L ϖ ^ na * algebraMap V L ub.1 := by rw [h2]
    have hϖ0 : algebraMap V L ϖ ≠ 0 := ϖL.ne_zero
    have hua0 : algebraMap V L ua.1 ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective V L)]; exact ua.ne_zero
    have hdiv : x.1 = ((algebraMap V L ua.1)⁻¹ * algebraMap V L ub.1) *
        (algebraMap V L ϖ) ^ ((na : ℤ) - (nb : ℤ)) := by
      rw [zpow_sub₀ hϖ0, zpow_natCast, zpow_natCast]
      apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero nb hϖ0) hua0)
      calc x.1 * (algebraMap V L ϖ ^ nb * algebraMap V L ua.1)
          = algebraMap V L ϖ ^ na * algebraMap V L ub.1 := hmul
        _ = ((algebraMap V L ua.1)⁻¹ * algebraMap V L ub.1) *
            (algebraMap V L ϖ ^ na / algebraMap V L ϖ ^ nb) *
            (algebraMap V L ϖ ^ nb * algebraMap V L ua.1) := by
              field_simp [hϖ0, hua0]
    simpa [ϖL, Units.val_zpow_eq_zpow_val, map_mul, map_inv] using hdiv
  have hhex : Function.Exact (fib.map (gmToGenericPushGm R K)).hom
      (fib.map (cokernel.π (gmToGenericPushGm R K))).hom := by
    let sc := ShortComplex.mk (gmToGenericPushGm R K) (cokernel.π (gmToGenericPushGm R K))
      (cokernel.condition _)
    have he : (sc.map fib).Exact :=
      (ShortComplex.exact_of_g_is_cokernel sc (cokernelIsCokernel _)).map fib
    exact (ShortComplex.ab_exact_iff_function_exact _).mp he
  have : Epi (fib.map (cokernel.π (gmToGenericPushGm R K))) := fib.map_epi _
  have hπ_surj : Function.Surjective (fib.map (cokernel.π (gmToGenericPushGm R K))).hom :=
    (AddCommGrpCat.epi_iff_surjective _).mp inferInstance
  refine isIso_of_bijective_addCommGrp ψ ⟨?_, ?_⟩
  · refine (injective_iff_map_eq_zero ψ.hom).mpr fun n hn ↦ ?_
    have hpow : ψ.hom n = (fib.map (cokernel.π (gmToGenericPushGm R K))).hom
        (eK (Additive.ofMul (ϖL ^ n.down))) := by
      conv_lhs => rw [show n = n.down • (⟨1⟩ : ULift.{u} ℤ) by ext; simp]
      rw [map_zsmul, hψ1, ← map_zsmul, ← map_zsmul]; rfl
    rw [hpow] at hn
    obtain ⟨g, hg⟩ := (hhex _).mp hn
    have hEq := eK.injective (((hcompat (eR.symm g)).symm.trans
      ((congrArg (fib.map (gmToGenericPushGm R K)).hom (eR.apply_symm_apply g)).trans hg)).symm)
    have hU : ϖL ^ n.down = Units.map (algebraMap V L).toMonoidHom (eR.symm g).toMul :=
      Additive.ofMul.injective hEq
    have h0 : n.down = 0 := by
      by_contra hne
      have hpos : ∀ {k : ℕ}, 0 < k → ∀ u : Vˣ,
          ϖL ^ (k : ℤ) ≠ Units.map (algebraMap V L).toMonoidHom u := fun {k} hk u h ↦ by
        have h1 : algebraMap V L (ϖ ^ k) = algebraMap V L u.1 := by
          have := congrArg Units.val h; simpa [ϖL, map_pow] using this
        have h2 : ϖ ^ k = u.1 := IsFractionRing.injective V L h1
        have hu : IsUnit (ϖ ^ k) := h2 ▸ u.isUnit
        exact hϖ.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self ϖ (Nat.ne_of_gt hk)) hu)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hinv := congrArg Inv.inv hU
        rw [← zpow_neg, ← map_inv] at hinv
        have hpos_neg : 0 < (-n.down).toNat := by omega
        have heq_neg : ((-n.down).toNat : ℤ) = -n.down := Int.toNat_of_nonneg (by omega)
        exact hpos hpos_neg (eR.symm g).toMul⁻¹ (heq_neg.symm ▸ hinv)
      · have hpos_n : 0 < n.down.toNat := by omega
        have heq_n : (n.down.toNat : ℤ) = n.down := Int.toNat_of_nonneg (by omega)
        exact hpos hpos_n (eR.symm g).toMul (heq_n.symm ▸ hU)
    exact ULift.ext h0
  · intro y; obtain ⟨k, rfl⟩ := hπ_surj y
    obtain ⟨u, n, hkn⟩ := hdecomp (eK.symm k).toMul
    refine ⟨⟨n⟩, ?_⟩
    have hpow : ψ.hom ⟨n⟩ = (fib.map (cokernel.π (gmToGenericPushGm R K))).hom
        (eK (Additive.ofMul (ϖL ^ n))) := by
      conv_lhs => rw [show (⟨n⟩ : ULift.{u} ℤ) = n • (⟨1⟩ : ULift.{u} ℤ) by ext; simp]
      rw [map_zsmul, hψ1, ← map_zsmul, ← map_zsmul]; rfl
    rw [hpow]
    have hsub : k - eK (Additive.ofMul (ϖL ^ n)) =
        (fib.map (gmToGenericPushGm R K)).hom (eR (Additive.ofMul u)) := by
      rw [hcompat (Additive.ofMul u)]
      apply eK.symm.injective; rw [map_sub, eK.symm_apply_apply, eK.symm_apply_apply]
      apply Additive.toMul.injective
      change (eK.symm k).toMul * (ϖL ^ n)⁻¹ = Units.map (algebraMap V L).toMonoidHom u
      rw [hkn, mul_inv_cancel_right]
    have h0 := (hhex _).mpr ⟨eR (Additive.ofMul u), hsub.symm⟩
    rw [map_sub, sub_eq_zero] at h0; exact h0.symm

private theorem stalk_constIntHomOfSection_eq_unit {R K : Type u} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    [Algebra R Ω] [IsDomain (shRing R Ω)] (hRV : Function.Injective (algebraMap R (shRing R Ω)))
    (eK : Additive (FractionRing (shRing R Ω))ˣ ≃+
      ((shSitePoint R Ω).sheafFiber (A := AddCommGrpCat.{u})).obj
        ((genericPushforward R K).obj (gmEtaleSheaf (specScheme K))))
    (heK_unit : ∀ (U : (specScheme R).Etale) (u : (shSitePoint R Ω).fiber.obj U) (c : Kˣ),
      let _ := shFracAlgebra R Ω K hRV
      eK.symm ((shSitePoint R Ω).toPresheafFiber U u
        ((genericPushforward R K).obj (gmEtaleSheaf (specScheme K))).obj (genericUnitSec U c)) =
      Additive.ofMul (Units.map (algebraMap K (FractionRing (shRing R Ω))).toMonoidHom c))
    {π t : R} (hπ_ne : π ≠ 0) (hϖ_ne : algebraMap R (shRing R Ω) π ≠ 0)
    (htu : IsUnit (algebraMap R Ω t))
    (δ : (cokernel (gmToGenericPushGm R K)).obj.obj (op (etaleId (specScheme R))))
    (hδ_Dt : ((cokernel (gmToGenericPushGm R K)).obj.map
        ((isTerminalEtaleId (specScheme R)).from (awayEtale t)).op).hom δ =
      ((cokernel.π (gmToGenericPushGm R K)).hom.app (op (awayEtale t))).hom
        (genericUnitSec (awayEtale t) (Units.mk0 (algebraMap R K π)
          (by rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective R K)]; exact hπ_ne)))) :
    (((shSitePoint R Ω).sheafFiber (A := AddCommGrpCat.{u})).map (constIntHomOfSection δ)).hom
        (((shSitePoint R Ω).sheafFiberConstantSheafIso
          (AddCommGrpCat.of (ULift.{u} ℤ))).inv.hom ⟨1⟩) =
      (((shSitePoint R Ω).sheafFiber (A := AddCommGrpCat.{u})).map
        (cokernel.π (gmToGenericPushGm R K))).hom (eK (Additive.ofMul
        (Units.mk0 (algebraMap (shRing R Ω) (FractionRing (shRing R Ω))
          (algebraMap R (shRing R Ω) π))
          (by rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact hϖ_ne)))) := by
  let _ := shFracAlgebra R Ω K hRV
  let Φ := shSitePoint R Ω
  let fib := Φ.sheafFiber (A := AddCommGrpCat.{u})
  let u₀ : Φ.fiber.obj (etaleId (specScheme R)) :=
    Over.homMk (specHom (algebraMap R Ω)) (Category.comp_id _)
  rw [constIntHomOfSection_stalk_apply δ Φ u₀]
  let Dt := awayEtale t; let uDt : Φ.fiber.obj Dt := awayFiberPt t htu
  have hw := ConcreteCategory.congr_hom (Φ.toPresheafFiber_w ((isTerminalEtaleId _).from Dt)
    uDt (cokernel (gmToGenericPushGm R K)).obj) δ
  simp only [ConcreteCategory.comp_apply] at hw
  rw [show Φ.fiber.map ((isTerminalEtaleId _).from Dt) uDt = u₀ from
    Over.OverMorphism.ext (by
      change uDt.left ≫ ((isTerminalEtaleId (specScheme R)).from Dt).left = u₀.left
      rw [from_isTerminalEtaleId_left]; exact Over.w uDt)] at hw
  rw [← hw]
  change (Φ.toPresheafFiber Dt uDt (cokernel (gmToGenericPushGm R K)).obj).hom
    (((cokernel (gmToGenericPushGm R K)).obj.map ((isTerminalEtaleId _).from Dt).op).hom δ) = _
  rw [hδ_Dt]
  let πK : Kˣ := Units.mk0 (algebraMap R K π)
    (by rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective R K)]; exact hπ_ne)
  have hnat := ConcreteCategory.congr_hom
    (Φ.toPresheafFiber_naturality (cokernel.π (gmToGenericPushGm R K)).hom Dt uDt)
    (genericUnitSec Dt πK)
  refine hnat.symm.trans (congrArg (fib.map (cokernel.π (gmToGenericPushGm R K))).hom ?_)
  apply eK.symm.injective; rw [eK.symm_apply_apply]
  change eK.symm ((shSitePoint R Ω).toPresheafFiber Dt uDt
    ((genericPushforward R K).obj (gmEtaleSheaf (specScheme K))).obj (genericUnitSec Dt πK)) = _
  rw [heK_unit Dt uDt πK]; apply Additive.toMul.injective; apply Units.ext
  change IsLocalization.lift (M := nonZeroDivisors R)
    (g := (algebraMap (shRing R Ω) (FractionRing (shRing R Ω))).comp
      (algebraMap R (shRing R Ω)))
    _ (algebraMap R K π) = _
  rw [IsLocalization.lift_eq]; rfl

private theorem isIso_stalk_etaleDivisorComparisonAux_bot {A R K : Type u} [CommRing A]
    [IsDedekindDomain A] [CommRing R] [IsDomain R] [Algebra A R]
    [IsLocallyDVR R] [Field K] [Algebra R K] [IsFractionRing R K]
    (hι_inj : Function.Injective (algebraMap A R)) (x : PrimeSpectrum R) (hx0 : x.asIdeal = ⊥) :
    let _ : HasColimitsOfShape (Discrete (HeightOneSpectrum A)) (EtSh R) :=
      CategoryTheory.Sheaf.instHasColimitsOfShape
    IsIso (((shSitePoint R (ptSepClos R x)).sheafFiber (A := AddCommGrpCat.{u})).map
      (Limits.Sigma.desc fun v : HeightOneSpectrum A ↦
        closedPointConstIntToDivQuotAux (K := K) hι_inj v)) := by
  let _ : HasColimitsOfShape (Discrete (HeightOneSpectrum A)) (EtSh R) :=
    CategoryTheory.Sheaf.instHasColimitsOfShape
  let ι : A →+* R := algebraMap A R
  let Iv (v : HeightOneSpectrum A) : Ideal R := v.asIdeal.map ι
  let Fv (v : HeightOneSpectrum A) := (closedPointPushforward R (Iv v)).obj (constInt (R ⧸ Iv v))
  let comp : (∐ Fv) ⟶ cokernel (gmToGenericPushGm R K) :=
    Limits.Sigma.desc fun v ↦ closedPointConstIntToDivQuotAux (K := K) hι_inj v
  let Ω := ptSepClos R x; let Φ := shSitePoint R Ω
  let fib := Φ.sheafFiber (A := AddCommGrpCat.{u})
  have := isScalarTower_ptSepClos R x; have := isLocalHom_ptSepClos R x
  obtain ⟨hDom, hRV⟩ := isDomain_and_injective_shRing_atPrime R x.asIdeal Ω
  let _ : IsDomain (shRing R Ω) := hDom
  let _ := shFracAlgebra R Ω K hRV
  let hc := isColimitOfPreserves fib (coproductIsCoproduct Fv)
  have hne_zero (v : HeightOneSpectrum A) : Limits.IsZero (fib.obj (Fv v)) :=
    isZero_stalk_closedPointPushforward_of_ne R (Iv v) (constInt (R ⧸ Iv v)) Ω (by
      rw [ker_algebraMap_ptSepClos, Ideal.map_le_iff_le_comap, hx0]
      intro hle; exact v.ne_bot
        (le_bot_iff.mp (hle.trans ((RingHom.injective_iff_ker_eq_bot ι).mp hι_inj).le)))
  obtain ⟨eR, eK, hcompat, -, -⟩ := exists_gm_and_genericPushGm_stalkEquivs R Ω K hRV
  have hD0 : Limits.IsZero (fib.obj (∐ Fv)) :=
    (Limits.IsZero.iff_id_eq_zero _).mpr (hc.hom_ext fun ⟨v⟩ ↦ (hne_zero v).eq_of_src _ _)
  have hQ0 : Limits.IsZero (fib.obj (cokernel (gmToGenericPushGm R K))) := by
    let eΩ := shRingEquivPtSepClosOfBot x hx0
    have hsurj_gm : Function.Surjective (fib.map (gmToGenericPushGm R K)).hom := fun y ↦ by
      obtain ⟨u0, hu0_eq⟩ := (algebraMap_bijective_of_ringEquiv_field eΩ).2 (eK.symm y).toMul.1
      have hu0_unit : IsUnit u0 := eΩ.symm_apply_apply u0 ▸ (isUnit_iff_ne_zero.mpr fun h0 ↦
        (eK.symm y).toMul.ne_zero (by
          rw [← hu0_eq, eΩ.injective (h0.trans (map_zero eΩ).symm), map_zero])).map eΩ.symm
      refine ⟨eR (Additive.ofMul hu0_unit.unit), (hcompat _).trans ?_⟩
      exact (congrArg eK (Additive.toMul.injective (Units.ext
        (show ((Units.map (algebraMap (shRing R Ω) (FractionRing (shRing R Ω))).toMonoidHom
          hu0_unit.unit) : FractionRing (shRing R Ω)) = (eK.symm y).toMul.1 from hu0_eq)))).trans
          (eK.apply_symm_apply y)
    have : Epi (fib.map (gmToGenericPushGm R K)) :=
      (AddCommGrpCat.epi_iff_surjective _).mpr hsurj_gm
    exact (Limits.isZero_zero _).of_iso ((PreservesCokernel.iso fib _).trans (cokernel.ofEpi _))
  have : IsIso (Limits.IsZero.iso hD0 hQ0).hom := inferInstance
  change IsIso (fib.map comp)
  rwa [hD0.eq_of_src (fib.map comp) (Limits.IsZero.iso hD0 hQ0).hom]

private theorem isIso_etaleDivisorComparisonAux {A R K : Type u} [CommRing A] [IsDedekindDomain A]
    [CommRing R] [IsDomain R] [Algebra A R] [Algebra.IsIntegral A R] [IsLocallyDVR R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (hι_inj : Function.Injective (algebraMap A R))
    (hπ_irr : ∀ (x : PrimeSpectrum R), x.asIdeal ≠ ⊥ → ∀ (v : HeightOneSpectrum A),
      x.asIdeal.comap (algebraMap A R) = v.asIdeal → ∀ {π : A},
      Irreducible (algebraMap A (Localization.AtPrime v.asIdeal) π) →
      Irreducible (algebraMap R (Localization.AtPrime x.asIdeal) (algebraMap A R π))) :
    let _ : HasColimitsOfShape (Discrete (HeightOneSpectrum A)) (EtSh R) :=
      CategoryTheory.Sheaf.instHasColimitsOfShape
    IsIso (Limits.Sigma.desc fun v : HeightOneSpectrum A ↦
      closedPointConstIntToDivQuotAux (K := K) hι_inj v) := by
  let _ : HasColimitsOfShape (Discrete (HeightOneSpectrum A)) (EtSh R) :=
    CategoryTheory.Sheaf.instHasColimitsOfShape
  have : FaithfulSMul A R := (faithfulSMul_iff_algebraMap_injective A R).mpr hι_inj
  let ι : A →+* R := algebraMap A R
  let Iv (v : HeightOneSpectrum A) : Ideal R := v.asIdeal.map ι
  let Fv (v : HeightOneSpectrum A) := (closedPointPushforward R (Iv v)).obj (constInt (R ⧸ Iv v))
  let comp : (∐ Fv) ⟶ cokernel (gmToGenericPushGm R K) :=
    Limits.Sigma.desc fun v ↦ closedPointConstIntToDivQuotAux (K := K) hι_inj v
  apply isIso_of_forall_ptGeomHom; intro x
  by_cases hx0 : x.asIdeal = ⊥
  · exact isIso_stalk_etaleDivisorComparisonAux_bot (K := K) hι_inj x hx0
  · let Ω := ptSepClos R x; let Φ := shSitePoint R Ω
    let fib := Φ.sheafFiber (A := AddCommGrpCat.{u})
    have := isScalarTower_ptSepClos R x; have := isLocalHom_ptSepClos R x
    obtain ⟨hDom, hRV⟩ := isDomain_and_injective_shRing_atPrime R x.asIdeal Ω
    let _ : IsDomain (shRing R Ω) := hDom
    let _ := shFracAlgebra R Ω K hRV
    let hc := isColimitOfPreserves fib (coproductIsCoproduct Fv)
    have hne_zero (v : HeightOneSpectrum A) (hne : x.asIdeal.comap ι ≠ v.asIdeal) :
        Limits.IsZero (fib.obj (Fv v)) :=
      isZero_stalk_closedPointPushforward_of_ne R (Iv v) (constInt (R ⧸ Iv v)) Ω (by
        rw [ker_algebraMap_ptSepClos, Ideal.map_le_iff_le_comap]
        intro hle; exact hne (v.isMaximal.eq_of_le (Ideal.IsPrime.comap _).ne_top hle).symm)
    obtain ⟨eR, eK, hcompat, -, heK_unit⟩ := exists_gm_and_genericPushGm_stalkEquivs R Ω K hRV
    let eLoc := localizationRingEquiv R Ω x.asIdeal.primeCompl (Localization.AtPrime x.asIdeal)
    let v₀ : HeightOneSpectrum A :=
      ⟨x.asIdeal.comap ι, Ideal.IsPrime.comap _, Ideal.IsIntegral.under_ne_bot (R := A) hx0⟩
    have hle : Iv v₀ ≤ x.asIdeal := Ideal.map_le_iff_le_comap.mpr le_rfl
    have : IsIso (fib.map (constIntToClosedPoint R (Iv v₀))) :=
      isIso_stalk_constIntToClosedPoint_any R (Iv v₀) x hle
    have : IsIso (fib.map (Limits.Sigma.ι Fv v₀)) := by
      classical
      let coc : Cocone (Discrete.functor Fv ⋙ fib) := Cocone.mk (fib.obj (Fv v₀))
        { app := fun ⟨v⟩ ↦ if h : v = v₀ then eqToHom (congrArg (fun w ↦ fib.obj (Fv w)) h) else 0
          naturality := fun ⟨v⟩ ⟨w⟩ f ↦ by
            have hvw : v = w := Discrete.eq_of_hom f; subst hvw
            have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp }
      let invMap : fib.obj (∐ Fv) ⟶ fib.obj (Fv v₀) := hc.desc coc
      refine ⟨⟨invMap, by simpa [coc, invMap] using hc.fac coc ⟨v₀⟩, hc.hom_ext fun ⟨v⟩ ↦ ?_⟩⟩
      by_cases hv : v = v₀
      · subst hv
        have hf' : fib.map (Limits.Sigma.ι Fv v₀) ≫ invMap = 𝟙 _ := by
          simpa [coc, invMap] using hc.fac coc ⟨v₀⟩
        change (fib.map (Limits.Sigma.ι Fv v₀) ≫ invMap) ≫ fib.map (Limits.Sigma.ι Fv v₀) =
          fib.map (Limits.Sigma.ι Fv v₀) ≫ 𝟙 _
        rw [hf', Category.id_comp, Category.comp_id]
      · exact (hne_zero v (fun hEq ↦ hv (HeightOneSpectrum.ext hEq.symm))).eq_of_src _ _
    let eZ := Φ.sheafFiberConstantSheafIso (AddCommGrpCat.of (ULift.{u} ℤ))
    let ψ : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ fib.obj (cokernel (gmToGenericPushGm R K)) :=
      eZ.inv ≫ fib.map (constIntToClosedPoint R (Iv v₀)) ≫
        fib.map (Limits.Sigma.ι Fv v₀) ≫ fib.map comp
    suffices hψ_iso : IsIso ψ by
      have : IsIso (fib.map (constIntToClosedPoint R (Iv v₀)) ≫
          fib.map (Limits.Sigma.ι Fv v₀) ≫ fib.map comp) := IsIso.of_isIso_comp_left eZ.inv _
      have : IsIso (fib.map (Limits.Sigma.ι Fv v₀) ≫ fib.map comp) :=
        IsIso.of_isIso_comp_left (fib.map (constIntToClosedPoint R (Iv v₀))) _
      exact IsIso.of_isIso_comp_left (fib.map (Limits.Sigma.ι Fv v₀)) _
    let cov := exists_localUniformizer_cover A v₀
    let π₀ := cov.choose; let t₀ := cov.choose_spec.choose
    let a₀ := cov.choose_spec.choose_spec.choose
    have hspec := cov.choose_spec.choose_spec.choose_spec
    have hπ_ne : ι π₀ ≠ 0 := fun h0 ↦ hspec.1 (hι_inj (h0.trans (map_zero ι).symm))
    have hba : ∃ b : R, b * ι t₀ + ι a₀ = 1 := by
      obtain ⟨b₀, hb₀⟩ := hspec.2.2.2.2.1
      exact ⟨ι b₀, by rw [← map_mul, ← map_add, hb₀, map_one]⟩
    have hπu : IsUnit (algebraMap R (Localization.Away (ι t₀ * ι a₀)) (ι π₀)) := by
      have hta : IsUnit ((algebraMap R (Localization.Away (ι t₀ * ι a₀))).comp ι (t₀ * a₀)) := by
        rw [RingHom.comp_apply, map_mul]; exact IsLocalization.Away.algebraMap_isUnit (ι t₀ * ι a₀)
      let liftLoc : Localization.Away (t₀ * a₀) →+* Localization.Away (ι t₀ * ι a₀) :=
        IsLocalization.Away.lift (t₀ * a₀) hta
      simpa [liftLoc, IsLocalization.Away.lift_eq, π₀] using hspec.2.2.2.2.2.1.map liftLoc
    let δ := (exists_glued_div_section R K hπ_ne hba hπu).choose
    have hδspec := (exists_glued_div_section R K hπ_ne hba hπu).choose_spec
    have hcomp_ψ : ψ = eZ.inv ≫ fib.map (constIntHomOfSection δ) := by
      have hfac : constIntToClosedPoint R (Iv v₀) ≫ Limits.Sigma.ι Fv v₀ ≫ comp =
          constIntHomOfSection δ := by
        rw [show Limits.Sigma.ι Fv v₀ ≫ comp = closedPointConstIntToDivQuotAux (K := K) hι_inj v₀
          from Limits.colimit.ι_desc (Cofan.mk _ _) ⟨v₀⟩]
        have : Epi (constIntToClosedPoint R (Iv v₀)) := epi_constIntToClosedPoint_any R (Iv v₀)
        exact (Abelian.epiIsCokernelOfKernel
          (KernelFork.ofι (kernel.ι (constIntToClosedPoint R (Iv v₀))) (kernel.condition _))
          (kernelIsKernel _)).fac _ WalkingParallelPair.one
      exact congrArg (eZ.inv ≫ ·)
        ((congrArg (fib.map (constIntToClosedPoint R (Iv v₀)) ≫ ·)
          (fib.map_comp (Limits.Sigma.ι Fv v₀) comp).symm).trans
          ((fib.map_comp _ _).symm.trans (congrArg fib.map hfac)))
    have : IsDiscreteValuationRing (Localization.AtPrime x.asIdeal) :=
      IsLocallyDVR.isDiscreteValuationRing_atPrime x.asIdeal hx0
    have : IsDiscreteValuationRing (shRing (Localization.AtPrime x.asIdeal) Ω) := inferInstance
    have : IsDiscreteValuationRing (shRing R Ω) := isDiscreteValuationRing_of_ringEquiv eLoc
    have hπR_irr : Irreducible (algebraMap R (Localization.AtPrime x.asIdeal) (ι π₀)) :=
      hπ_irr x hx0 v₀ rfl hspec.2.1
    let ϖ : shRing R Ω := algebraMap R (shRing R Ω) (ι π₀)
    have hϖ_irr : Irreducible ϖ := by
      have h1 := StrictHenselization.irreducible_algebraMap
        (R := Localization.AtPrime x.asIdeal) (Ω := Ω) hπR_irr
      have h2 : eLoc ϖ = algebraMap (Localization.AtPrime x.asIdeal)
          (shRing (Localization.AtPrime x.asIdeal) Ω)
          (algebraMap R (Localization.AtPrime x.asIdeal) (ι π₀)) := by
        dsimp only [ϖ, eLoc]; rw [localizationRingEquiv_apply, map_algebraMap]
      refine ⟨fun hu ↦ h1.not_isUnit (h2 ▸ hu.map eLoc), fun a b hab ↦
        (h1.isUnit_or_isUnit (by rw [← h2, hab, map_mul])).imp
          (fun h ↦ eLoc.symm_apply_apply a ▸ h.map eLoc.symm)
          (fun h ↦ eLoc.symm_apply_apply b ▸ h.map eLoc.symm)⟩
    have htu : IsUnit (algebraMap R Ω (ι t₀)) := isUnit_iff_ne_zero.mpr fun h0 ↦
      hspec.2.2.2.1 (show ι t₀ ∈ x.asIdeal from
        ker_algebraMap_ptSepClos R x ▸ RingHom.mem_ker.mpr h0)
    have hψ1 := (congrArg (fun f : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ _ ↦ f.hom ⟨1⟩) hcomp_ψ).trans
      (stalk_constIntHomOfSection_eq_unit hRV eK heK_unit hπ_ne hϖ_irr.ne_zero htu δ
        (hδspec.1 (awayEtale (ι t₀)) (awayEtale_isUnit (ι t₀))))
    exact isIso_psi_of_dvr_stalk_s (Ω := Ω) eR eK hcompat hϖ_irr ψ hψ1

private def constIntToZMod (R : Type u) [CommRing R] (n : ℕ) : constInt R ⟶ constZMod R n :=
  (constantSheaf (specScheme R).smallEtaleTopology AddCommGrpCat.{u}).map
    (AddCommGrpCat.ofHom
      { toFun := fun k ↦ ⟨(k.down : ZMod n)⟩
        map_zero' := by ext; simp
        map_add' := fun _ _ ↦ by ext; simp })

private theorem exists_r1GenericPushMuIsoAux {A R K : Type u} [CommRing A] [IsDedekindDomain A]
    [CommRing R] [IsDomain R] [Algebra A R] [Algebra.IsIntegral A R] [IsLocallyDVR R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (hι_inj : Function.Injective (algebraMap A R)) (n : ℕ) (hn_pos : 0 < n)
    (hℓK : IsUnit ((n : ℕ) : Γ(specScheme K, ⊤)))
    (hℓR : IsUnit ((n : ℕ) : Γ(specScheme R, ⊤)))
    (divComp :
      let _ : HasColimitsOfShape (Discrete (HeightOneSpectrum A)) (EtSh R) :=
        CategoryTheory.Sheaf.instHasColimitsOfShape
      (∐ fun v : HeightOneSpectrum A ↦
        (closedPointPushforward R (v.asIdeal.map (algebraMap A R))).obj
          (constInt (R ⧸ v.asIdeal.map (algebraMap A R)))) ⟶
      cokernel (gmToGenericPushGm R K))
    (hdivComp : IsIso divComp)
    (hnsmul : ∀ (v : HeightOneSpectrum A) (U : (specScheme R).Etale)
      (s : ((closedPointPushforward R (v.asIdeal.map (algebraMap A R))).obj
        (constZMod (R ⧸ v.asIdeal.map (algebraMap A R)) n)).obj.obj (op U)), n • s = 0) :
    let _ : HasColimitsOfShape (Discrete (HeightOneSpectrum A)) (EtSh R) :=
      CategoryTheory.Sheaf.instHasColimitsOfShape
    let divSh : EtSh R := ∐ fun v : HeightOneSpectrum A ↦
      (closedPointPushforward R (v.asIdeal.map (algebraMap A R))).obj
        (constInt (R ⧸ v.asIdeal.map (algebraMap A R)))
    let divMap : (genericPushforward R K).obj (gmEtaleSheaf (specScheme K)) ⟶ divSh :=
      cokernel.π (gmToGenericPushGm R K) ≫ @inv _ _ _ _ divComp hdivComp
    let hKummer := shortExact_etaleKummerSequence (specScheme K) n hℓK
    let δ := genericPushConnectingDelta R K hKummer
    ∃ (q : divSh ⟶ (genericHigherDirectImage R K 1).obj (muEtaleSheaf (specScheme K) n))
      (_ : (∐ fun v : HeightOneSpectrum A ↦
          (closedPointPushforward R (v.asIdeal.map (algebraMap A R))).obj
            (constZMod (R ⧸ v.asIdeal.map (algebraMap A R)) n)) ≅
        (genericHigherDirectImage R K 1).obj (muEtaleSheaf (specScheme K) n))
      (hq0 : (n • 𝟙 divSh) ≫ q = 0),
      Epi q ∧ divMap ≫ q = δ ∧
      ShortComplex.ShortExact (ShortComplex.mk (n • 𝟙 divSh) q hq0) := by
  have : IsIso divComp := hdivComp
  let _ : HasColimitsOfShape (Discrete (HeightOneSpectrum A)) (EtSh R) :=
    CategoryTheory.Sheaf.instHasColimitsOfShape
  have : FaithfulSMul A R := (faithfulSMul_iff_algebraMap_injective A R).mpr hι_inj
  let ι : A →+* R := algebraMap A R
  let Iv (v : HeightOneSpectrum A) : Ideal R := v.asIdeal.map ι
  let FvZ (v : HeightOneSpectrum A) := (closedPointPushforward R (Iv v)).obj (constInt (R ⧸ Iv v))
  let FvM (v : HeightOneSpectrum A) :=
    (closedPointPushforward R (Iv v)).obj (constZMod (R ⧸ Iv v) n)
  let divSh : EtSh R := ∐ FvZ
  let divMap : (genericPushforward R K).obj (gmEtaleSheaf (specScheme K)) ⟶ divSh :=
    cokernel.π (gmToGenericPushGm R K) ≫ inv divComp
  let hKummer := shortExact_etaleKummerSequence (specScheme K) n hℓK
  let δ : (genericPushforward R K).obj (gmEtaleSheaf (specScheme K)) ⟶
      (genericHigherDirectImage R K 1).obj (muEtaleSheaf (specScheme K) n) :=
    genericPushConnectingDelta R K hKummer
  have hR1_ex := shortExact_genericPush_r1 R K hKummer (isZero_r1_genericPush_gm R K)
  have : (genericPushforward R K).Additive := Functor.additive_of_preserves_binary_products _
  have : Epi δ := hR1_ex.2.epi_g
  have hmulδ : (n • 𝟙 ((genericPushforward R K).obj (gmEtaleSheaf (specScheme K)))) ≫ δ = 0 := by
    have h1 := genericPushforward_map_g_comp_connectingDelta R K hKummer
    have hpow : (genericPushforward R K).map (etalePowHom (specScheme K) n) =
        n • 𝟙 ((genericPushforward R K).obj (gmEtaleSheaf (specScheme K))) := by
      rw [etalePowHom_eq_nsmul, Functor.map_nsmul, CategoryTheory.Functor.map_id]
    change (genericPushforward R K).map (etalePowHom (specScheme K) n) ≫ δ = 0 at h1
    rwa [hpow] at h1
  have hgmδ : gmToGenericPushGm R K ≫ δ = 0 := by
    have : Epi (etalePowHom (specScheme R) n) :=
      (shortExact_etaleKummerSequence (specScheme R) n hℓR).epi_g
    have : Epi (n • 𝟙 (gmEtaleSheaf (specScheme R))) := by rwa [← etalePowHom_eq_nsmul]
    have hcomm_n : (n • 𝟙 (gmEtaleSheaf (specScheme R))) ≫ gmToGenericPushGm R K =
        gmToGenericPushGm R K ≫ (n • 𝟙 _) := by
      rw [Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul, Category.comp_id]
    exact (cancel_epi (n • 𝟙 (gmEtaleSheaf (specScheme R)))).mp <| by
      calc (n • 𝟙 (gmEtaleSheaf (specScheme R))) ≫ (gmToGenericPushGm R K ≫ δ)
          = ((n • 𝟙 (gmEtaleSheaf (specScheme R))) ≫ gmToGenericPushGm R K) ≫ δ :=
            (Category.assoc _ _ _).symm
        _ = (gmToGenericPushGm R K ≫ (n • 𝟙 _)) ≫ δ := by rw [hcomm_n]
        _ = gmToGenericPushGm R K ≫ ((n • 𝟙 _) ≫ δ) := Category.assoc _ _ _
        _ = 0 := by rw [hmulδ, comp_zero]
        _ = (n • 𝟙 (gmEtaleSheaf (specScheme R))) ≫ 0 := comp_zero.symm
  let q₀ : cokernel (gmToGenericPushGm R K) ⟶
      (genericHigherDirectImage R K 1).obj (muEtaleSheaf (specScheme K) n) :=
    cokernel.desc (gmToGenericPushGm R K) δ hgmδ
  let q : divSh ⟶ (genericHigherDirectImage R K 1).obj (muEtaleSheaf (specScheme K) n) :=
    divComp ≫ q₀
  have hfac : divMap ≫ q = δ := by
    dsimp only [divMap, q]; rw [Category.assoc, IsIso.inv_hom_id_assoc]
    exact cokernel.π_desc _ _ _
  have : Epi divMap := epi_comp (cokernel.π (gmToGenericPushGm R K)) (inv divComp)
  have hEpi_q : Epi q := by
    have : Epi (divMap ≫ q) := hfac.symm ▸ (inferInstance : Epi δ)
    exact epi_of_epi divMap q
  have hq0 : (n • 𝟙 divSh) ≫ q = 0 := by
    have hcomm_n : divMap ≫ (n • 𝟙 divSh) = (n • 𝟙 _) ≫ divMap := by
      rw [Preadditive.comp_nsmul, Category.comp_id, Preadditive.nsmul_comp, Category.id_comp]
    exact (cancel_epi divMap).mp <| by
      calc divMap ≫ ((n • 𝟙 divSh) ≫ q)
          = (divMap ≫ (n • 𝟙 divSh)) ≫ q := (Category.assoc _ _ _).symm
        _ = ((n • 𝟙 _) ≫ divMap) ≫ q := by rw [hcomm_n]
        _ = (n • 𝟙 _) ≫ (divMap ≫ q) := Category.assoc _ _ _
        _ = 0 := by rw [hfac, hmulδ]
        _ = divMap ≫ 0 := comp_zero.symm
  have hSE : ShortComplex.ShortExact (ShortComplex.mk (n • 𝟙 divSh) q hq0) := by
    rw [shortExact_iff_forall_ptGeomHom]; intro x
    let Ω := ptSepClos R x; let Φ := shSitePoint R Ω
    let fib := Φ.sheafFiber (A := AddCommGrpCat.{u})
    have : fib.Additive := Functor.additive_of_preserves_binary_products _
    have hEpi_q_fib : Epi (fib.map q) := fib.map_epi q
    have hDiv_tf : ∀ z : fib.obj divSh, n • z = 0 → z = 0 := by
      let hc := isColimitOfPreserves fib (coproductIsCoproduct FvZ)
      have hne_z (v : HeightOneSpectrum A) (hne : x.asIdeal.comap ι ≠ v.asIdeal) :
          Limits.IsZero (fib.obj (FvZ v)) :=
        isZero_stalk_closedPointPushforward_of_ne R (Iv v) (constInt (R ⧸ Iv v)) Ω (by
          rw [ker_algebraMap_ptSepClos, Ideal.map_le_iff_le_comap]
          intro hle; exact hne (v.isMaximal.eq_of_le (Ideal.IsPrime.comap _).ne_top hle).symm)
      by_cases hx0 : x.asIdeal = ⊥
      · have h0 : Limits.IsZero (fib.obj divSh) :=
          (Limits.IsZero.iff_id_eq_zero _).mpr (hc.hom_ext fun ⟨v⟩ ↦ (hne_z v (by
            rw [hx0]; intro hbot
            exact v.ne_bot
              (hbot.symm.trans ((RingHom.injective_iff_ker_eq_bot ι).mp hι_inj)))).eq_of_src _ _)
        intro z _; exact (AddCommGrpCat.isZero_iff_subsingleton.mp h0).elim _ _
      · let v₀ : HeightOneSpectrum A :=
          ⟨x.asIdeal.comap ι, Ideal.IsPrime.comap _, Ideal.IsIntegral.under_ne_bot (R := A) hx0⟩
        have hle : Iv v₀ ≤ x.asIdeal := Ideal.map_le_iff_le_comap.mpr le_rfl
        have : IsIso (fib.map (constIntToClosedPoint R (Iv v₀))) :=
          isIso_stalk_constIntToClosedPoint_any R (Iv v₀) x hle
        have : IsIso (fib.map (Limits.Sigma.ι FvZ v₀)) := by
          classical
          let coc : Cocone (Discrete.functor FvZ ⋙ fib) := Cocone.mk (fib.obj (FvZ v₀))
            { app := fun ⟨v⟩ ↦ if h : v = v₀ then eqToHom (congrArg (fun w ↦ fib.obj (FvZ w)) h)
                else 0
              naturality := fun ⟨v⟩ ⟨w⟩ f ↦ by
                have hvw : v = w := Discrete.eq_of_hom f; subst hvw
                have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp }
          let invMap := hc.desc coc
          refine ⟨⟨invMap, by simpa [coc, invMap] using hc.fac coc ⟨v₀⟩, hc.hom_ext fun ⟨v⟩ ↦ ?_⟩⟩
          by_cases hv : v = v₀
          · subst hv; have hf' : fib.map (Limits.Sigma.ι FvZ v₀) ≫ invMap = 𝟙 _ := by
              simpa [coc, invMap] using hc.fac coc ⟨v₀⟩
            change (fib.map (Limits.Sigma.ι FvZ v₀) ≫ invMap) ≫ fib.map (Limits.Sigma.ι FvZ v₀) =
              fib.map (Limits.Sigma.ι FvZ v₀) ≫ 𝟙 _
            rw [hf', Category.id_comp, Category.comp_id]
          · exact (hne_z v (fun hEq ↦ hv (HeightOneSpectrum.ext hEq.symm))).eq_of_src _ _
        let eZ := Φ.sheafFiberConstantSheafIso (AddCommGrpCat.of (ULift.{u} ℤ))
        let isoZ : AddCommGrpCat.of (ULift.{u} ℤ) ≅ fib.obj divSh :=
          eZ.symm ≪≫ asIso (fib.map (constIntToClosedPoint R (Iv v₀))) ≪≫
            asIso (fib.map (Limits.Sigma.ι FvZ v₀))
        intro z hz
        have h1 : n • (isoZ.inv.hom z) = 0 := by rw [← map_nsmul, hz, map_zero]
        have h2 : (n : ℤ) * (isoZ.inv.hom z).down = 0 := by simpa using congrArg ULift.down h1
        have h3 : (isoZ.inv.hom z).down = 0 :=
          (mul_eq_zero.mp h2).resolve_left (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hn_pos))
        have h4 : isoZ.inv.hom z = 0 := ULift.ext h3
        simpa using congrArg isoZ.hom.hom h4
    have hMono : Mono (fib.map (n • 𝟙 divSh)) := by
      rw [AddCommGrpCat.mono_iff_injective, injective_iff_map_eq_zero]
      intro z hz; rw [Functor.map_nsmul, CategoryTheory.Functor.map_id] at hz
      exact hDiv_tf z (by simpa using hz)
    refine { exact := ?_, mono_f := hMono, epi_g := hEpi_q_fib }
    rw [ShortComplex.ab_exact_iff]; intro z hz
    have : Epi (fib.map divMap) := fib.map_epi divMap
    have hpsurj : Function.Surjective (fib.map divMap).hom :=
      (AddCommGrpCat.epi_iff_surjective _).mp inferInstance
    obtain ⟨w, rfl⟩ := hpsurj z
    have hwδ : (fib.map δ).hom w = 0 := by
      rw [← hfac, fib.map_comp, ConcreteCategory.comp_apply]; exact hz
    obtain ⟨c, hc⟩ := (ShortComplex.ab_exact_iff _).mp (hR1_ex.2.exact.map fib) w hwδ
    have : Epi (fib.map (cokernel.π
        ((genericPushforward R K).map (etaleMuToGm (specScheme K) n)))) := fib.map_epi _
    have hCepi : Function.Surjective (fib.map (cokernel.π
        ((genericPushforward R K).map (etaleMuToGm (specScheme K) n)))).hom :=
      (AddCommGrpCat.epi_iff_surjective _).mp inferInstance
    obtain ⟨w', rfl⟩ := hCepi c
    have hnw' : n • w' = w := by
      have hcomp0 : (genericPushforward R K).map (etaleMuToGm (specScheme K) n) ≫
          (genericPushforward R K).map (etalePowHom (specScheme K) n) = 0 := by
        rw [← (genericPushforward R K).map_comp, etaleMuToGm_comp_etalePowHom,
          (genericPushforward R K).map_zero]
      have hfac_k : cokernel.π ((genericPushforward R K).map (etaleMuToGm (specScheme K) n)) ≫
          cokernel.desc _ ((genericPushforward R K).map (etalePowHom (specScheme K) n)) hcomp0 =
          (genericPushforward R K).map (etalePowHom (specScheme K) n) := cokernel.π_desc _ _ _
      change (fib.map (cokernel.desc _ ((genericPushforward R K).map (etalePowHom (specScheme K) n))
        hcomp0)).hom ((fib.map (cokernel.π _)).hom w') = w at hc
      have h1 := ConcreteCategory.congr_hom (congrArg fib.map hfac_k) w'
      rw [fib.map_comp, ConcreteCategory.comp_apply, hc, etalePowHom_eq_nsmul,
        Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_nsmul,
        CategoryTheory.Functor.map_id] at h1
      exact h1.symm
    refine ⟨(fib.map divMap).hom w', ?_⟩
    change (fib.map (n • 𝟙 divSh)).hom ((fib.map divMap).hom w') = (fib.map divMap).hom w
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    change n • (fib.map divMap).hom w' = (fib.map divMap).hom w
    rw [← map_nsmul, hnw']
  let pv (v : HeightOneSpectrum A) : FvZ v ⟶ FvM v :=
    (closedPointPushforward R (Iv v)).map (constIntToZMod (R ⧸ Iv v) n)
  have hSE_v (v : HeightOneSpectrum A) :
      ∃ h0 : (n • 𝟙 (FvZ v)) ≫ pv v = 0,
        ShortComplex.ShortExact (ShortComplex.mk (n • 𝟙 (FvZ v)) (pv v) h0) := by
    have h0 : (n • 𝟙 (FvZ v)) ≫ pv v = 0 := by
      rw [Preadditive.nsmul_comp, Category.id_comp]
      ext U s; change n • ((pv v).hom.app U).hom s = 0; exact hnsmul v U.unop _
    refine ⟨h0, ?_⟩
    rw [shortExact_iff_forall_ptGeomHom]; intro x
    let Ω := ptSepClos R x; let Φ := shSitePoint R Ω
    let fib := Φ.sheafFiber (A := AddCommGrpCat.{u})
    have : fib.Additive := Functor.additive_of_preserves_binary_products _
    by_cases hI : Iv v ≤ x.asIdeal
    · let _ : Algebra (R ⧸ Iv v) Ω := (Ideal.Quotient.lift (Iv v) (algebraMap R Ω) fun _ hr ↦
        RingHom.mem_ker.mp ((ker_algebraMap_ptSepClos R x).symm ▸ hI hr)).toAlgebra
      have : IsScalarTower R (R ⧸ Iv v) Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have : IsIso (closedPointStalkMap R (Iv v) Ω (constInt _)) :=
        isIso_closedPointStalkMap R (Iv v) x hI (constInt _)
      have : IsIso (closedPointStalkMap R (Iv v) Ω (constZMod _ n)) :=
        isIso_closedPointStalkMap R (Iv v) x hI (constZMod _ n)
      let ΦQ := shSitePoint (R ⧸ Iv v) Ω
      let fibQ := ΦQ.sheafFiber (A := AddCommGrpCat.{u})
      let eZ : fibQ.obj (constInt (R ⧸ Iv v)) ≅ AddCommGrpCat.of (ULift.{u} ℤ) :=
        ΦQ.sheafFiberConstantSheafIso (AddCommGrpCat.of (ULift.{u} ℤ))
      let eM : fibQ.obj (constZMod (R ⧸ Iv v) n) ≅ AddCommGrpCat.of (ULift.{u} (ZMod n)) :=
        ΦQ.sheafFiberConstantSheafIso (AddCommGrpCat.of (ULift.{u} (ZMod n)))
      let isoZ : fib.obj (FvZ v) ≅ AddCommGrpCat.of (ULift.{u} ℤ) :=
        asIso (closedPointStalkMap R (Iv v) Ω (constInt _)) ≪≫ eZ
      let isoM : fib.obj (FvM v) ≅ AddCommGrpCat.of (ULift.{u} (ZMod n)) :=
        asIso (closedPointStalkMap R (Iv v) Ω (constZMod _ n)) ≪≫ eM
      have hcomm_p : fib.map (pv v) ≫ isoM.hom = isoZ.hom ≫ AddCommGrpCat.ofHom
          { toFun := fun k ↦ ⟨(k.down : ZMod n)⟩, map_zero' := by ext; simp
            map_add' := fun _ _ ↦ by ext; simp } := by
        apply Φ.presheafFiber_hom_ext; intro U u
        refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s ↦ ?_)
        have hst1 := closedPointStalkMap_toPresheafFiber R (Iv v) Ω (constInt _) U u s
        have hst2 := closedPointStalkMap_toPresheafFiber R (Iv v) Ω (constZMod _ n) U u
          (((pv v).hom.app (op U)).hom s)
        have hnatR := ConcreteCategory.congr_hom (Φ.toPresheafFiber_naturality (pv v).hom U u) s
        have hnatQ := ConcreteCategory.congr_hom (ΦQ.toPresheafFiber_naturality
          (constIntToZMod (R ⧸ Iv v) n).hom ((closedPointBaseChange R (Iv v)).obj U)
          (closedPointFiberPt R (Iv v) Ω U u)) s
        simp only [ConcreteCategory.comp_apply] at hnatR hnatQ
        let fZM : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ AddCommGrpCat.of (ULift.{u} (ZMod n)) :=
          AddCommGrpCat.ofHom { toFun := fun k ↦ ⟨(k.down : ZMod n)⟩, map_zero' := by ext; simp
                                map_add' := fun _ _ ↦ by ext; simp }
        have hsq_inv : eZ.inv ≫ fibQ.map (constIntToZMod (R ⧸ Iv v) n) = fZM ≫ eM.inv := by
          let uQ : ΦQ.fiber.obj (etaleId (specScheme (R ⧸ Iv v))) :=
            Over.homMk (specHom (algebraMap (R ⧸ Iv v) Ω)) (Category.comp_id _)
          let UQ := etaleId (specScheme (R ⧸ Iv v))
          let JQ := (specScheme (R ⧸ Iv v)).smallEtaleTopology
          dsimp only [eZ, eM]
          rw [ΦQ.sheafFiberConstantSheafIso_inv _ UQ uQ,
            ΦQ.sheafFiberConstantSheafIso_inv _ UQ uQ]
          change ((CategoryTheory.toSheafify JQ
                ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u} ℤ)))).app (op UQ) ≫
              ΦQ.toPresheafFiber UQ uQ (constInt (R ⧸ Iv v)).obj) ≫
            ΦQ.presheafFiber.map (constIntToZMod (R ⧸ Iv v) n).hom =
            fZM ≫ ((CategoryTheory.toSheafify JQ
                ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u} (ZMod n))))).app (op UQ) ≫
              ΦQ.toPresheafFiber UQ uQ (constZMod (R ⧸ Iv v) n).obj)
          rw [Category.assoc, ΦQ.toPresheafFiber_naturality, ← Category.assoc]
          have hnat_sh : (CategoryTheory.toSheafify JQ
                ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u} ℤ)))).app (op UQ) ≫
              (constIntToZMod (R ⧸ Iv v) n).hom.app (op UQ) =
            fZM ≫ (CategoryTheory.toSheafify JQ
                ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u} (ZMod n))))).app (op UQ) :=
            (NatTrans.congr_app
              (CategoryTheory.toSheafify_naturality JQ ((Functor.const _).map fZM)) (op UQ)).symm
          exact (congrArg (· ≫ ΦQ.toPresheafFiber UQ uQ (constZMod (R ⧸ Iv v) n).obj)
            hnat_sh).trans (Category.assoc fZM _ _)
        have hsq : fibQ.map (constIntToZMod (R ⧸ Iv v) n) ≫ eM.hom = eZ.hom ≫ fZM := by
          calc fibQ.map (constIntToZMod (R ⧸ Iv v) n) ≫ eM.hom
              = (eZ.hom ≫ eZ.inv) ≫ fibQ.map (constIntToZMod (R ⧸ Iv v) n) ≫ eM.hom := by
                rw [eZ.hom_inv_id, Category.id_comp]
            _ = eZ.hom ≫ (eZ.inv ≫ fibQ.map (constIntToZMod (R ⧸ Iv v) n)) ≫ eM.hom := by
                simp only [Category.assoc]
            _ = eZ.hom ≫ fZM := by rw [hsq_inv, Category.assoc, eM.inv_hom_id, Category.comp_id]
        have hsq' : eM.hom.hom ((ΦQ.presheafFiber.map (constIntToZMod (R ⧸ Iv v) n).hom).hom
            ((ΦQ.toPresheafFiber ((closedPointBaseChange R (Iv v)).obj U)
              (closedPointFiberPt R (Iv v) Ω U u) (constInt (R ⧸ Iv v)).obj).hom s)) =
            fZM.hom (eZ.hom.hom ((ΦQ.toPresheafFiber ((closedPointBaseChange R (Iv v)).obj U)
              (closedPointFiberPt R (Iv v) Ω U u) (constInt (R ⧸ Iv v)).obj).hom s)) :=
          ConcreteCategory.congr_hom hsq
            ((ΦQ.toPresheafFiber ((closedPointBaseChange R (Iv v)).obj U)
              (closedPointFiberPt R (Iv v) Ω U u) (constInt (R ⧸ Iv v)).obj).hom s)
        change eM.hom.hom ((closedPointStalkMap R (Iv v) Ω (constZMod _ n)).hom
          ((Φ.presheafFiber.map (pv v).hom).hom ((Φ.toPresheafFiber U u (FvZ v).obj).hom s))) =
          fZM.hom (eZ.hom.hom ((closedPointStalkMap R (Iv v) Ω (constInt _)).hom
            ((Φ.toPresheafFiber U u (FvZ v).obj).hom s)))
        exact (congrArg (fun z ↦ eM.hom.hom
          ((closedPointStalkMap R (Iv v) Ω (constZMod _ n)).hom z)) hnatR).trans
            ((congrArg eM.hom.hom hst2).trans ((congrArg eM.hom.hom hnatQ.symm).trans
              (hsq'.trans (congrArg (fun z ↦ fZM.hom (eZ.hom.hom z)) hst1.symm))))
      have hMono : Mono (fib.map (n • 𝟙 (FvZ v))) := by
        rw [AddCommGrpCat.mono_iff_injective, injective_iff_map_eq_zero]; intro a ha
        rw [Functor.map_nsmul, CategoryTheory.Functor.map_id] at ha
        have h1 : (n : ℤ) * (isoZ.hom.hom a).down = 0 := by
          have := congrArg (fun z ↦ (isoZ.hom.hom z).down) ha; simpa using this
        have h2 : isoZ.hom.hom a = 0 :=
          ULift.ext ((mul_eq_zero.mp h1).resolve_left
            (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hn_pos)))
        simpa using congrArg isoZ.inv.hom h2
      have hEpi : Epi (fib.map (pv v)) := by
        rw [AddCommGrpCat.epi_iff_surjective]; intro y
        obtain ⟨k, hk⟩ := ZMod.intCast_surjective (isoM.hom.hom y).down
        refine ⟨isoZ.inv.hom ⟨k⟩, ?_⟩
        apply (AddCommGrpCat.mono_iff_injective isoM.hom).mp inferInstance
        have h1 := ConcreteCategory.congr_hom hcomm_p (isoZ.inv.hom ⟨k⟩)
        simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply] at h1
        exact h1.trans (ULift.ext hk)
      refine { exact := ?_, mono_f := hMono, epi_g := hEpi }
      rw [ShortComplex.ab_exact_iff]; intro z hz
      change (fib.map (pv v)).hom z = 0 at hz
      have h1 := ConcreteCategory.congr_hom hcomm_p z
      change isoM.hom.hom ((fib.map (pv v)).hom z) = ⟨(isoZ.hom.hom z).down⟩ at h1
      rw [hz, map_zero] at h1
      have hdvd : ((n : ℕ) : ℤ) ∣ (isoZ.hom.hom z).down :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp (congrArg ULift.down h1.symm)
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨isoZ.inv.hom ⟨k⟩, ?_⟩
      apply (AddCommGrpCat.mono_iff_injective isoZ.hom).mp inferInstance
      change isoZ.hom.hom ((fib.map (n • 𝟙 (FvZ v))).hom (isoZ.inv.hom ⟨k⟩)) = isoZ.hom.hom z
      rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
      change isoZ.hom.hom (n • isoZ.inv.hom ⟨k⟩) = isoZ.hom.hom z
      rw [map_nsmul, Iso.inv_hom_id_apply]
      exact ULift.ext (by simpa [mul_comm] using hk.symm)
    · have hnot : ¬ Iv v ≤ RingHom.ker (algebraMap R Ω) := by rwa [ker_algebraMap_ptSepClos R x]
      have hZ0 := isZero_stalk_closedPointPushforward_of_ne R (Iv v) (constInt (R ⧸ Iv v)) Ω hnot
      have hM0 := isZero_stalk_closedPointPushforward_of_ne R (Iv v) (constZMod (R ⧸ Iv v) n) Ω hnot
      have : Subsingleton (fib.obj (FvZ v)) := AddCommGrpCat.isZero_iff_subsingleton.mp hZ0
      have : Subsingleton (fib.obj (FvM v)) := AddCommGrpCat.isZero_iff_subsingleton.mp hM0
      change (ShortComplex.mk (fib.map (n • 𝟙 (FvZ v))) (fib.map (pv v)) _).ShortExact
      refine { exact := (ShortComplex.ab_exact_iff _).mpr fun _ _ ↦ ⟨0, Subsingleton.elim _ _⟩
               mono_f := (AddCommGrpCat.mono_iff_injective _).mpr fun _ _ _ ↦ Subsingleton.elim _ _
               epi_g := (AddCommGrpCat.epi_iff_surjective _).mpr fun _ ↦
                 ⟨0, Subsingleton.elim _ _⟩ }
  let ψv (v : HeightOneSpectrum A) :
      FvM v ⟶ (genericHigherDirectImage R K 1).obj (muEtaleSheaf (specScheme K) n) :=
    (hSE_v v).choose_spec.gIsCokernel.desc (CokernelCofork.ofπ (Limits.Sigma.ι FvZ v ≫ q) (by
      have hcomm : (n • 𝟙 (FvZ v)) ≫ Limits.Sigma.ι FvZ v =
          Limits.Sigma.ι FvZ v ≫ (n • 𝟙 divSh) := by
        rw [Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul, Category.comp_id]
      rw [← Category.assoc, hcomm, Category.assoc, hq0, comp_zero]))
  let ψ : (∐ FvM) ⟶ (genericHigherDirectImage R K 1).obj (muEtaleSheaf (specScheme K) n) :=
    Limits.Sigma.desc ψv
  have hψ_iso : IsIso ψ := by
    let p_sum : divSh ⟶ ∐ FvM := Limits.Sigma.desc fun v ↦ pv v ≫ Limits.Sigma.ι FvM v
    have hcomp_pq : p_sum ≫ ψ = q := Limits.Sigma.hom_ext _ _ fun v ↦ by
      dsimp only [p_sum, ψ]
      rw [Limits.Sigma.ι_comp_desc_assoc, Category.assoc, Limits.Sigma.ι_comp_desc]
      exact (hSE_v v).choose_spec.gIsCokernel.fac _ WalkingParallelPair.one
    have hp0 : (n • 𝟙 divSh) ≫ p_sum = 0 := Limits.Sigma.hom_ext _ _ fun v ↦ by
      dsimp only [p_sum]
      have hcomm : Limits.Sigma.ι FvZ v ≫ (n • 𝟙 divSh) =
          (n • 𝟙 (FvZ v)) ≫ Limits.Sigma.ι FvZ v := by
        rw [Preadditive.comp_nsmul, Category.comp_id, Preadditive.nsmul_comp, Category.id_comp]
      rw [← Category.assoc, hcomm, Category.assoc, Limits.Sigma.ι_comp_desc, ← Category.assoc,
        (hSE_v v).choose, zero_comp, comp_zero]
    have hSE_p : ShortComplex.ShortExact (ShortComplex.mk (n • 𝟙 divSh) p_sum hp0) := by
      rw [shortExact_iff_forall_ptGeomHom]; intro x
      let fib := (shSitePoint R (ptSepClos R x)).sheafFiber (A := AddCommGrpCat.{u})
      have : fib.Additive := Functor.additive_of_preserves_binary_products _
      let hcZ := isColimitOfPreserves fib (coproductIsCoproduct FvZ)
      let hcM := isColimitOfPreserves fib (coproductIsCoproduct FvM)
      by_cases hx0 : x.asIdeal = ⊥
      · have h0Z : Limits.IsZero (fib.obj divSh) :=
          (Limits.IsZero.iff_id_eq_zero _).mpr (hcZ.hom_ext fun ⟨v⟩ ↦
            (isZero_stalk_closedPointPushforward_of_ne R (Iv v) _ _ (by
              rw [ker_algebraMap_ptSepClos, hx0, Ideal.map_le_iff_le_comap]
              intro hle; exact v.ne_bot (le_bot_iff.mp (hle.trans (le_of_eq
                ((RingHom.injective_iff_ker_eq_bot ι).mp hι_inj)))))).eq_of_src _ _)
        have h0M : Limits.IsZero (fib.obj (∐ FvM)) :=
          (Limits.IsZero.iff_id_eq_zero _).mpr (hcM.hom_ext fun ⟨v⟩ ↦
            (isZero_stalk_closedPointPushforward_of_ne R (Iv v) _ _ (by
              rw [ker_algebraMap_ptSepClos, hx0, Ideal.map_le_iff_le_comap]
              intro hle; exact v.ne_bot (le_bot_iff.mp (hle.trans (le_of_eq
                ((RingHom.injective_iff_ker_eq_bot ι).mp hι_inj)))))).eq_of_src _ _)
        have : Subsingleton (fib.obj divSh) := AddCommGrpCat.isZero_iff_subsingleton.mp h0Z
        have : Subsingleton (fib.obj (∐ FvM)) := AddCommGrpCat.isZero_iff_subsingleton.mp h0M
        change (ShortComplex.mk (fib.map (n • 𝟙 divSh)) (fib.map p_sum) _).ShortExact
        refine { exact := (ShortComplex.ab_exact_iff _).mpr fun _ _ ↦ ⟨0, Subsingleton.elim _ _⟩
                 mono_f := (AddCommGrpCat.mono_iff_injective _).mpr fun _ _ _ ↦
                   Subsingleton.elim _ _
                 epi_g := (AddCommGrpCat.epi_iff_surjective _).mpr fun _ ↦
                   ⟨0, Subsingleton.elim _ _⟩ }
      · let v₀ : HeightOneSpectrum A :=
          ⟨x.asIdeal.comap ι, Ideal.IsPrime.comap _, Ideal.IsIntegral.under_ne_bot (R := A) hx0⟩
        have hIsoZ : IsIso (fib.map (Limits.Sigma.ι FvZ v₀)) := by
          classical
          let coc : Cocone (Discrete.functor FvZ ⋙ fib) := Cocone.mk (fib.obj (FvZ v₀))
            { app := fun ⟨v⟩ ↦ if h : v = v₀ then eqToHom (congrArg (fun w ↦ fib.obj (FvZ w)) h)
                else 0
              naturality := fun ⟨v⟩ ⟨w⟩ f ↦ by
                have hvw : v = w := Discrete.eq_of_hom f; subst hvw
                have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp }
          refine ⟨⟨hcZ.desc coc, by simpa [coc] using hcZ.fac coc ⟨v₀⟩, hcZ.hom_ext fun ⟨v⟩ ↦ ?_⟩⟩
          by_cases hv : v = v₀
          · subst hv; have hf' : fib.map (Limits.Sigma.ι FvZ v₀) ≫ hcZ.desc coc = 𝟙 _ := by
              simpa [coc] using hcZ.fac coc ⟨v₀⟩
            change (fib.map (Limits.Sigma.ι FvZ v₀) ≫ hcZ.desc coc) ≫ _ = _ ≫ 𝟙 _
            rw [hf', Category.id_comp, Category.comp_id]; rfl
          · exact (isZero_stalk_closedPointPushforward_of_ne R (Iv v) _ _ (by
              rw [ker_algebraMap_ptSepClos, Ideal.map_le_iff_le_comap]
              intro hle; exact hv (HeightOneSpectrum.ext
                (v.isMaximal.eq_of_le (Ideal.IsPrime.comap _).ne_top hle)))).eq_of_src _ _
        have hIsoM : IsIso (fib.map (Limits.Sigma.ι FvM v₀)) := by
          classical
          let coc : Cocone (Discrete.functor FvM ⋙ fib) := Cocone.mk (fib.obj (FvM v₀))
            { app := fun ⟨v⟩ ↦ if h : v = v₀ then eqToHom (congrArg (fun w ↦ fib.obj (FvM w)) h)
                else 0
              naturality := fun ⟨v⟩ ⟨w⟩ f ↦ by
                have hvw : v = w := Discrete.eq_of_hom f; subst hvw
                have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp }
          refine ⟨⟨hcM.desc coc, by simpa [coc] using hcM.fac coc ⟨v₀⟩, hcM.hom_ext fun ⟨v⟩ ↦ ?_⟩⟩
          by_cases hv : v = v₀
          · subst hv; have hf' : fib.map (Limits.Sigma.ι FvM v₀) ≫ hcM.desc coc = 𝟙 _ := by
              simpa [coc] using hcM.fac coc ⟨v₀⟩
            change (fib.map (Limits.Sigma.ι FvM v₀) ≫ hcM.desc coc) ≫ _ = _ ≫ 𝟙 _
            rw [hf', Category.id_comp, Category.comp_id]; rfl
          · exact (isZero_stalk_closedPointPushforward_of_ne R (Iv v) _ _ (by
              rw [ker_algebraMap_ptSepClos, Ideal.map_le_iff_le_comap]
              intro hle; exact hv (HeightOneSpectrum.ext
                (v.isMaximal.eq_of_le (Ideal.IsPrime.comap _).ne_top hle)))).eq_of_src _ _
        let eSC : (ShortComplex.mk (n • 𝟙 (FvZ v₀)) (pv v₀) (hSE_v v₀).choose).map fib ≅
            (ShortComplex.mk (n • 𝟙 divSh) p_sum hp0).map fib :=
          ShortComplex.isoMk (asIso (fib.map (Limits.Sigma.ι FvZ v₀)))
            (asIso (fib.map (Limits.Sigma.ι FvZ v₀))) (asIso (fib.map (Limits.Sigma.ι FvM v₀)))
            (by dsimp only [ShortComplex.map, asIso]; rw [Functor.map_nsmul,
              CategoryTheory.Functor.map_id, Functor.map_nsmul, CategoryTheory.Functor.map_id,
              Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id])
            (by dsimp only [ShortComplex.map, asIso]; rw [← Functor.map_comp, ← Functor.map_comp]
                exact congrArg fib.map (by dsimp only [p_sum]; rw [Limits.Sigma.ι_comp_desc]))
        exact ShortComplex.shortExact_of_iso eSC
          ((shortExact_iff_forall_ptGeomHom _).mp (hSE_v v₀).choose_spec x)
    let isoC : (∐ FvM) ≅
        (genericHigherDirectImage R K 1).obj (muEtaleSheaf (specScheme K) n) :=
      IsColimit.coconePointUniqueUpToIso hSE_p.gIsCokernel hSE.gIsCokernel
    have hEq : ψ = isoC.hom := by
      have : Epi p_sum := hSE_p.epi_g
      rw [← cancel_epi p_sum, hcomp_pq]
      exact (IsColimit.comp_coconePointUniqueUpToIso_hom hSE_p.gIsCokernel hSE.gIsCokernel
        WalkingParallelPair.one).symm
    rw [hEq]; infer_instance
  exact ⟨q, asIso ψ, hq0, hEpi_q, hfac, hSE⟩

/-- The divisor sheaf `∐_{v : HeightOneSpectrum (S.integer F)} i_{v,*} ℤ` on
`Spec (sMaximalIntegralClosure F S S)`. -/
@[expose] def etaleDivisorSheafS (S : Set (HeightOneSpectrum (𝓞 F))) :
    EtSh (sMaximalIntegralClosure F S S) :=
  let _ : HasColimitsOfShape (Discrete (HeightOneSpectrum (S.integer F)))
      (EtSh (sMaximalIntegralClosure F S S)) :=
    CategoryTheory.Sheaf.instHasColimitsOfShape
  ∐ fun v : HeightOneSpectrum (S.integer F) ↦
    (closedPointPushforward (sMaximalIntegralClosure F S S) (closedFiberIdeal F S v)).obj
      (constInt (closedFiberRing F S v))

/-- Component morphism `i_{v,*} ℤ ⟶ cokernel (gmToGenericPushGm R_∞ K_S)` for each finite place
`v` of `S.integer F`. -/
def closedPointConstIntToDivQuotS (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) :
    (closedPointPushforward (sMaximalIntegralClosure F S S) (closedFiberIdeal F S v)).obj
      (constInt (closedFiberRing F S v)) ⟶
    cokernel (gmToGenericPushGm (sMaximalIntegralClosure F S S) (maximalUnramifiedSep F S)) :=
  have : IsFractionRing (sMaximalIntegralClosure F S S) (maximalUnramifiedSep F S) :=
    isFractionRing_sMaximalIntegralClosure F S S
  closedPointConstIntToDivQuotAux (A := S.integer F) (R := sMaximalIntegralClosure F S S)
    (K := maximalUnramifiedSep F S)
    (fun _ _ h ↦ Subtype.ext ((algebraMap F (maximalUnramifiedSep F S)).injective
      (congrArg Subtype.val h))) v

/-- Comparison morphism `etaleDivisorSheafS F S ⟶ cokernel (gmToGenericPushGm R_∞ K_S)`. -/
@[expose] def etaleDivisorComparisonS (S : Set (HeightOneSpectrum (𝓞 F))) :
    etaleDivisorSheafS (F := F) S ⟶
      cokernel (gmToGenericPushGm (sMaximalIntegralClosure F S S) (maximalUnramifiedSep F S)) :=
  let _ : HasColimitsOfShape (Discrete (HeightOneSpectrum (S.integer F)))
      (EtSh (sMaximalIntegralClosure F S S)) :=
    CategoryTheory.Sheaf.instHasColimitsOfShape
  Limits.Sigma.desc (closedPointConstIntToDivQuotS (F := F) S)

/-- Precomposing `etaleDivisorComparisonS F S` with the `v`-th coproduct inclusion recovers
`closedPointConstIntToDivQuotS F S v`. -/
@[simp] theorem etaleDivisorComparisonS_iota (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) :
    let _ : HasColimitsOfShape (Discrete (HeightOneSpectrum (S.integer F)))
        (EtSh (sMaximalIntegralClosure F S S)) :=
      CategoryTheory.Sheaf.instHasColimitsOfShape
    Limits.Sigma.ι (fun w : HeightOneSpectrum (S.integer F) ↦
      (closedPointPushforward (sMaximalIntegralClosure F S S) (closedFiberIdeal F S w)).obj
        (constInt (closedFiberRing F S w))) v ≫ etaleDivisorComparisonS (F := F) S =
      closedPointConstIntToDivQuotS (F := F) S v :=
  let _ : HasColimitsOfShape (Discrete (HeightOneSpectrum (S.integer F)))
      (EtSh (sMaximalIntegralClosure F S S)) :=
    CategoryTheory.Sheaf.instHasColimitsOfShape
  Limits.Sigma.ι_comp_desc (closedPointConstIntToDivQuotS (F := F) S) v

/-- **Étale divisor sequence isomorphism on `X_S`**: `etaleDivisorComparisonS F S` is an isomorphism
`∐_{v : HeightOneSpectrum (S.integer F)} i_{v,*} ℤ ≅ cokernel (gmToGenericPushGm R_∞ K_S)`. -/
theorem isIso_etaleDivisorComparisonS (S : Set (HeightOneSpectrum (𝓞 F))) :
    IsIso (etaleDivisorComparisonS (F := F) S) := by
  have : IsFractionRing (sMaximalIntegralClosure F S S) (maximalUnramifiedSep F S) :=
    isFractionRing_sMaximalIntegralClosure F S S
  have : IsLocallyDVR (sMaximalIntegralClosure F S S) := isLocallyDVR_sMaximalIntegralClosure F S
  have : Algebra.IsIntegral (S.integer F) (sMaximalIntegralClosure F S S) :=
    ⟨fun x ↦ (isIntegral_algHom_iff (sMaximalIntegralClosure F S S).val
      Subtype.coe_injective).mp x.property⟩
  have hLayer : ∀ a : sMaximalIntegralClosure F S S, ∃ (L : UnramifiedSepLayer F S),
      let _ : NumberField L.field := instNumberFieldUnramifiedSepLayer L
      let _ : Algebra (S.integer F) (layerSInt F S L) := instAlgebraSIntegerLayerSInt F S L
      ∃ (aL : layerSInt F S L) (incL : layerSInt F S L →+* sMaximalIntegralClosure F S S),
        incL aL = a ∧ ∀ r : S.integer F,
          incL (algebraMap (S.integer F) (layerSInt F S L) r) =
            algebraMap (S.integer F) (sMaximalIntegralClosure F S S) r := fun a ↦ by
    obtain ⟨L, aL0, haL0, haL_eq⟩ :=
      (mem_sMaximalIntegralClosure_iff_exists_layer F S S a.val).mp a.2
    have : NumberField L.field := instNumberFieldUnramifiedSepLayer L
    let _ : Algebra (S.integer F) (layerSInt F S L) := instAlgebraSIntegerLayerSInt F S L
    exact ⟨L, ⟨aL0, haL0⟩, (layerSIntToMax F S L).toRingHom, Subtype.ext (Subtype.ext haL_eq),
      fun r ↦ (layerSIntToMax F S L).commutes r⟩
  exact isIso_etaleDivisorComparisonAux (A := S.integer F) (R := sMaximalIntegralClosure F S S)
    (K := maximalUnramifiedSep F S)
    (fun _ _ h ↦ Subtype.ext ((algebraMap F (maximalUnramifiedSep F S)).injective
      (congrArg Subtype.val h)))
    (irreducible_uniformizer_of_unramified_layer S hLayer)

/-- Divisor map `j_* 𝔾_m ⟶ etaleDivisorSheafS S` on `X_S`, defined as the cokernel projection
followed by the inverse of `etaleDivisorComparisonS S`. -/
@[expose] def etaleDivisorMapS (S : Set (HeightOneSpectrum (𝓞 F))) :
    (genericPushforward (sMaximalIntegralClosure F S S) (maximalUnramifiedSep F S)).obj
        (gmEtaleSheaf (specScheme (maximalUnramifiedSep F S))) ⟶
      etaleDivisorSheafS (F := F) S :=
  have : IsIso (etaleDivisorComparisonS (F := F) S) := isIso_etaleDivisorComparisonS (F := F) S
  cokernel.π (gmToGenericPushGm (sMaximalIntegralClosure F S S) (maximalUnramifiedSep F S)) ≫
    inv (etaleDivisorComparisonS (F := F) S)

/-- The composite `𝔾_m ⟶ j_* 𝔾_m ⟶ etaleDivisorSheafS S` vanishes on `X_S`. -/
theorem gmToGenericPushGm_comp_etaleDivisorMapS (S : Set (HeightOneSpectrum (𝓞 F))) :
    gmToGenericPushGm (sMaximalIntegralClosure F S S) (maximalUnramifiedSep F S) ≫
      etaleDivisorMapS (F := F) S = 0 := by
  have : IsIso (etaleDivisorComparisonS (F := F) S) := isIso_etaleDivisorComparisonS (F := F) S
  rw [etaleDivisorMapS, ← Category.assoc, cokernel.condition, zero_comp]

/-- **Short exact étale divisor sequence on `X_S`**:
`0 → 𝔾_m → j_* 𝔾_m → etaleDivisorSheafS S → 0` is short exact in `EtSh R_∞`. -/
theorem shortExact_etaleDivisorSequenceS (S : Set (HeightOneSpectrum (𝓞 F))) :
    (ShortComplex.mk
      (gmToGenericPushGm (sMaximalIntegralClosure F S S) (maximalUnramifiedSep F S))
      (etaleDivisorMapS (F := F) S)
      (gmToGenericPushGm_comp_etaleDivisorMapS (F := F) S)).ShortExact := by
  let R := sMaximalIntegralClosure F S S
  let K := maximalUnramifiedSep F S
  have : IsFractionRing R K := isFractionRing_sMaximalIntegralClosure F S S
  have : IsLocallyDVR R := isLocallyDVR_sMaximalIntegralClosure F S
  have : Mono (gmToGenericPushGm R K) := mono_gmToGenericPushGm R K
  have : IsIso (etaleDivisorComparisonS (F := F) S) := isIso_etaleDivisorComparisonS (F := F) S
  let scCok := ShortComplex.mk (gmToGenericPushGm R K) (cokernel.π (gmToGenericPushGm R K))
    (cokernel.condition _)
  have hEpiCok : Epi scCok.g := coequalizer.π_epi
  have hCok : scCok.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)) inferInstance hEpiCok
  let e : scCok ≅ ShortComplex.mk (gmToGenericPushGm R K) (etaleDivisorMapS (F := F) S)
      (gmToGenericPushGm_comp_etaleDivisorMapS (F := F) S) :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (asIso (etaleDivisorComparisonS (F := F) S)).symm
      (by simp [scCok]) (by simp [scCok, etaleDivisorMapS, R, K])
  exact ShortComplex.shortExact_of_iso e hCok

/-- Whenever `S` contains all primes above `ℓ`, the natural cast `ℓ` is a unit in
`sMaximalIntegralClosure F S S`. -/
theorem isUnit_natCast_sMaximalIntegralClosure {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hSℓ : primesAboveSet F ℓ ⊆ S) :
    IsUnit ((ℓ : ℕ) : sMaximalIntegralClosure F S S) := by
  have hℓF : ((ℓ : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.out.ne_zero
  have hinv_mem : ((ℓ : ℕ) : F)⁻¹ ∈ S.integer F := fun v hvS ↦ by
    have hnot : (ℓ : 𝓞 F) ∉ v.asIdeal := fun hmem ↦
      hvS (hSℓ (mem_primesAboveSet_iff.mpr hmem))
    have hval1 : v.valuation F ((ℓ : ℕ) : F) = 1 := by
      rw [show ((ℓ : ℕ) : F) = algebraMap (𝓞 F) F (ℓ : 𝓞 F) from (map_natCast _ _).symm]
      exact (v.valuation_eq_one_iff_notMem (K := F)).mpr hnot
    rw [map_inv₀, hval1, inv_one]
  refine isUnit_iff_exists_inv.mpr ⟨algebraMap (S.integer F) (sMaximalIntegralClosure F S S)
    ⟨((ℓ : ℕ) : F)⁻¹, hinv_mem⟩, Subtype.ext ?_⟩
  change ((ℓ : ℕ) : maximalUnramifiedSep F S) * algebraMap F _ ((ℓ : ℕ) : F)⁻¹ = 1
  rw [← map_natCast (algebraMap F (maximalUnramifiedSep F S)), ← map_mul,
    mul_inv_cancel₀ hℓF, map_one]

/-- Canonical isomorphism `∐_v i_{v,*} (ℤ/ℓ^m) ≅ R^1 j_* μ_{ℓ^m}` on `X_S`, together with the
short exact divisor-to-`R^1` sequence `0 → Div_∞ --ℓ^m--> Div_∞ --q--> R^1 j_* μ_{ℓ^m} → 0`. -/
theorem exists_r1GenericPushMuIsoS {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hSℓ : primesAboveSet F ℓ ⊆ S) (m : ℕ) :
    let R := sMaximalIntegralClosure F S S
    let K := maximalUnramifiedSep F S
    let _ : HasColimitsOfShape (Discrete (HeightOneSpectrum (S.integer F))) (EtSh R) :=
      CategoryTheory.Sheaf.instHasColimitsOfShape
    let hℓK : IsUnit ((ℓ ^ m : ℕ) : Γ(specScheme K, ⊤)) :=
      isUnit_pow_natCast_specScheme (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)) m
    let hKummer := shortExact_etaleKummerSequence (specScheme K) (ℓ ^ m) hℓK
    let δ := genericPushConnectingDelta R K hKummer
    ∃ (q : etaleDivisorSheafS (F := F) S ⟶
        (genericHigherDirectImage R K 1).obj (muEtaleSheaf (specScheme K) (ℓ ^ m)))
      (_ : (∐ fun v : HeightOneSpectrum (S.integer F) ↦
          closedPointConstZMod (F := F) S v (ℓ ^ m)) ≅
        (genericHigherDirectImage R K 1).obj (muEtaleSheaf (specScheme K) (ℓ ^ m)))
      (hq0 : ((ℓ ^ m) • 𝟙 (etaleDivisorSheafS (F := F) S)) ≫ q = 0),
      Epi q ∧
      etaleDivisorMapS (F := F) S ≫ q = δ ∧
      ShortComplex.ShortExact (ShortComplex.mk
        ((ℓ ^ m) • 𝟙 (etaleDivisorSheafS (F := F) S)) q hq0) := by
  have : IsFractionRing (sMaximalIntegralClosure F S S) (maximalUnramifiedSep F S) :=
    isFractionRing_sMaximalIntegralClosure F S S
  have : IsLocallyDVR (sMaximalIntegralClosure F S S) := isLocallyDVR_sMaximalIntegralClosure F S
  have : Algebra.IsIntegral (S.integer F) (sMaximalIntegralClosure F S S) :=
    ⟨fun x ↦ (isIntegral_algHom_iff (sMaximalIntegralClosure F S S).val
      Subtype.coe_injective).mp x.property⟩
  have hℓK : IsUnit ((ℓ ^ m : ℕ) : Γ(specScheme (maximalUnramifiedSep F S), ⊤)) :=
    isUnit_pow_natCast_specScheme (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)) m
  have hℓR : IsUnit ((ℓ ^ m : ℕ) : Γ(specScheme (sMaximalIntegralClosure F S S), ⊤)) :=
    isUnit_pow_natCast_specScheme (isUnit_natCast_sMaximalIntegralClosure (F := F) S hSℓ) m
  exact exists_r1GenericPushMuIsoAux (A := S.integer F) (R := sMaximalIntegralClosure F S S)
    (K := maximalUnramifiedSep F S)
    (fun _ _ h ↦ Subtype.ext ((algebraMap F (maximalUnramifiedSep F S)).injective
      (congrArg Subtype.val h)))
    (ℓ ^ m) (pow_pos hℓ.out.pos m) hℓK hℓR (etaleDivisorComparisonS (F := F) S)
    (isIso_etaleDivisorComparisonS (F := F) S)
    (fun v U s ↦ nsmul_closedPointConstZMod (F := F) S v (ℓ ^ m) U s)

end DivisorSequenceS

end PaperLib.NumberTheory.Iwasawa.EtaleDim.UnramifiedDivisorSeq
