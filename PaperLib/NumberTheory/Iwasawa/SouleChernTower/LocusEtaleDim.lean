/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivProjAction
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.SchemeHilbert90
public import PaperLib.AlgebraicGeometry.Picard.Affine
public import PaperLib.NumberTheory.Iwasawa.DedekindEtalePic
public import PaperLib.NumberTheory.Iwasawa.EtaleDim.AffineEtaleCoproduct
public import PaperLib.NumberTheory.Iwasawa.EtaleDim.GenericPointVanishing
public import PaperLib.NumberTheory.Iwasawa.EtaleDim.TwoRowLeray
public import PaperLib.NumberTheory.Iwasawa.EtaleDim.UnramifiedCoverDvr
public import PaperLib.NumberTheory.Iwasawa.EtaleDim.UnramifiedDivisorSeq
public import PaperLib.NumberTheory.Iwasawa.EtaleDim.UnramifiedFiberAcyclicity
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.EtaleYonedaCup
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.ModSheafCohom
public import PaperLib.NumberTheory.Iwasawa.UnramifiedPicVanish

import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import PaperLib.NumberTheory.Iwasawa.UnramifiedUnits

/-!
# Higher Étale Cohomology Vanishing on Maximal Unramified $S$-Integer Closures

Following M. Artin, A. Grothendieck, and J.-L. Verdier (*Théorie des topos et cohomologie étale des
schémas (SGA 4)*, LNM **270**, Springer, 1972), J. S. Milne (*Étale Cohomology*, Princeton Univ.
Press, 1980, Ch. II–III; *Arithmetic Duality Theorems*, 2nd ed., 2006, Ch. II), and C. Soulé
(*Invent. Math.* **55** (1979), 251–295), this module proves unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Prime-Power Invertibility** (`isUnit_prime_sInteger`, `isUnit_primePow_sInteger_ring`,
   `isUnit_primePow_sInteger`, `isUnit_primePow_mvProjSpace_sInteger`): for any number field `F`,
   prime `r`, and locus `S ⊇ primesAboveSet F r`, `r ^ m` is invertible in `S.integer F`,
   `Γ(Spec (S.integer F), ⊤)`, and `Γ(mvProjSpace (S.integer F) N, ⊤)`.
2. **Comparison of Maximal Unramified $S$-Integer Closures** (`sMaximalEquivUnramifiedOutside`,
   `sMaximalEquivSClosureIntegers`, `gmEtaleSheafIsoSmallEtaleGm`): identifies
   `sMaximalIntegralClosure F S S`, `unramifiedOutsideIntegralClosure F S S`, and
   `sClosureIntegers F S`, and deduces unique `r ^ m`-divisibility of `H^1_ét(Spec R_∞, 𝔾_m)` via
   `SchemeHilbert90` and `UnramifiedPicVanish`.
3. **All-Degree Higher Étale Acyclicity of `μ_{r^m}` on `Spec R_∞`**
   (`subsingleton_H_mu_sMaximalIntegralClosure`): for any odd prime `r ≠ 2`,
   `S ⊇ primesAboveSet F r`, `m : ℕ`, and every degree `q ≥ 1`,
   `H^q_ét(Spec (sMaximalIntegralClosure F S S), μ_{r^m}) = 0` (combining degree `1` Kummer
   acyclicity, degree `2` two-row Leray with the étale divisor sequence, and degree `≥ 3` two-row
   Leray with closed-fiber acyclicity).
4. **Trivialization and Acyclicity of All Tate Twists `μ_{r^m}^{⊗ k}` on `Spec R_∞`**
   (`muModIsoUnitSMaximalIntegralClosure`, `tateTwistIsoMuSMaximalIntegralClosure`,
   `subsingleton_H_tateTwist_sMaximalIntegralClosure`): uses the primitive `r ^ m`-th root of unity
   in `R_∞` to trivialize `muModEtaleSheaf` and every `tateTwistEtaleSheaf`, yielding
   `H^q_ét(Spec R_∞, μ_{r^m}^{⊗ k}) = 0` for all `q ≥ 1` and all `k : ℕ`.
-/

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open NumberField Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme
open PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
open PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivProjAction
open PaperLib.NumberTheory.Iwasawa PaperLib.NumberTheory.Iwasawa.DedekindEtalePic
open PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.UnramifiedBrauer
open PaperLib.NumberTheory.Iwasawa.UnramifiedPicVanish
open PaperLib.NumberTheory.Iwasawa.EtaleDim.FieldEtaleGalois
open PaperLib.NumberTheory.Iwasawa.EtaleDim.GenericPointPush
open PaperLib.NumberTheory.Iwasawa.EtaleDim.GenericPointVanishing
open PaperLib.NumberTheory.Iwasawa.EtaleDim.StrictHenselPush
open PaperLib.NumberTheory.Iwasawa.EtaleDim.TwoRowLeray
open PaperLib.NumberTheory.Iwasawa.EtaleDim.UnramifiedCoverDvr
open PaperLib.NumberTheory.Iwasawa.EtaleDim.UnramifiedDivisorSeq
open PaperLib.NumberTheory.Iwasawa.EtaleDim.UnramifiedFiberAcyclicity
open PaperLib.NumberTheory.Iwasawa.EtaleDim.AffineEtaleCoproduct
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.EtaleYonedaCup hiding ZModULift
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ModSheafCohom
open scoped NumberField

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.LocusEtaleDim

universe u

/-! ### 1. Prime-Power Invertibility on `S.integer F`, `Spec`, and `mvProjSpace` -/

section PrimePowerInvertibility

/-- For any number field `F`, prime `r`, and locus `S ⊇ primesAboveSet F r`, `r` is a unit in
`S.integer F` (`\label{thm:sct-led-invertibility}`). -/
theorem isUnit_prime_sInteger (F : Type u) [Field F] [NumberField F] (r : ℕ) [Fact r.Prime]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hSr : primesAboveSet F r ⊆ S) :
    IsUnit (r : S.integer F) := by
  have hr0 : (r : F) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : r.Prime).ne_zero
  have hinv : ((r : F))⁻¹ ∈ S.integer F := fun v hv ↦ by
    have hv' : (r : 𝓞 F) ∉ v.asIdeal := fun hmem ↦ hv (hSr (mem_primesAboveSet_iff.mpr hmem))
    have hval : v.valuation F (r : F) = 1 := by
      rw [← map_natCast (algebraMap (𝓞 F) F) r, HeightOneSpectrum.valuation_of_algebraMap]
      exact HeightOneSpectrum.intValuation_eq_one_iff.mpr hv'
    rw [map_inv₀, hval, inv_one]
  refine ⟨⟨(r : S.integer F), ⟨((r : F))⁻¹, hinv⟩, ?_, ?_⟩, rfl⟩
  · exact Subtype.ext (mul_inv_cancel₀ hr0)
  · exact Subtype.ext (inv_mul_cancel₀ hr0)

/-- For any `S ⊇ primesAboveSet F r` and `m : ℕ`, `r^m` is a unit in `S.integer F`
(`\label{thm:sct-led-invertibility}`). -/
theorem isUnit_primePow_sInteger_ring (F : Type u) [Field F] [NumberField F] (r : ℕ) [Fact r.Prime]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hSr : primesAboveSet F r ⊆ S) (m : ℕ) :
    IsUnit ((r ^ m : ℕ) : S.integer F) := by
  rw [Nat.cast_pow]
  exact (isUnit_prime_sInteger F r S hSr).pow m

/-- For any `S ⊇ primesAboveSet F r` and `m : ℕ`, `r^m` is a unit in
`Γ(Spec (.of (S.integer F)), ⊤)` (`\label{thm:sct-led-invertibility}`). -/
theorem isUnit_primePow_sInteger (F : Type u) [Field F] [NumberField F] (r : ℕ) [Fact r.Prime]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hSr : primesAboveSet F r ⊆ S) (m : ℕ) :
    IsUnit ((r ^ m : ℕ) : Γ(Spec (.of (S.integer F)), ⊤)) :=
  isUnit_natCast_spec (S.integer F) (isUnit_primePow_sInteger_ring F r S hSr m)

/-- For any `S ⊇ primesAboveSet F r` and `N, m : ℕ`, `r^m` is a unit in
`Γ(mvProjSpace (S.integer F) N, ⊤)` (`\label{thm:sct-led-invertibility}`). -/
theorem isUnit_primePow_mvProjSpace_sInteger (F : Type u) [Field F] [NumberField F] (r : ℕ)
    [Fact r.Prime] (S : Set (HeightOneSpectrum (𝓞 F))) (hSr : primesAboveSet F r ⊆ S)
    (N m : ℕ) :
    IsUnit ((r ^ m : ℕ) : Γ(mvProjSpace (S.integer F) N, ⊤)) :=
  isUnit_natCast_mvProjSpace (S.integer F) (isUnit_primePow_sInteger_ring F r S hSr m)

end PrimePowerInvertibility

/-! ### 2. Ring Identifications and Picard Divisibility on `Spec R_∞` -/

section MaximalClosureBridge

variable (F : Type u) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))

/-- Canonical ring isomorphism `sMaximalIntegralClosure F S S ≃+*
unramifiedOutsideIntegralClosure F S S` induced by `maximalUnramifiedSepEquivUnramifiedOutside`
(`\label{def:sct-led-equiv}`). -/
@[expose] def sMaximalEquivUnramifiedOutside :
    sMaximalIntegralClosure F S S ≃+* unramifiedOutsideIntegralClosure F S S :=
  let e := (maximalUnramifiedSepEquivUnramifiedOutside F S).restrictScalars (S.integer F)
  { toFun := fun x ↦ ⟨e x.val, x.property.map e.toAlgHom⟩
    invFun := fun y ↦ ⟨e.symm y.val, y.property.map e.symm.toAlgHom⟩
    left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
    right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
    map_mul' := fun x₁ x₂ ↦ Subtype.ext (map_mul e x₁.val x₂.val)
    map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add e x₁.val x₂.val) }

@[simp]
theorem sMaximalEquivUnramifiedOutside_val (x : sMaximalIntegralClosure F S S) :
    (sMaximalEquivUnramifiedOutside F S x).val =
      maximalUnramifiedSepEquivUnramifiedOutside F S x.val := rfl

/-- Canonical ring isomorphism `unramifiedOutsideIntegralClosure F S S ≃+* sClosureIntegers F S`
(`\label{def:sct-led-equiv}`). -/
@[expose] def unramifiedOutsideEquivSClosureIntegers :
    unramifiedOutsideIntegralClosure F S S ≃+* sClosureIntegers F S where
  toFun x := ⟨x.val, (mem_unramifiedOutsideIntegralClosure_iff_isLocallyIntegralAt x.val).mp
    x.property⟩
  invFun y := ⟨y.val, (mem_unramifiedOutsideIntegralClosure_iff_isLocallyIntegralAt y.val).mpr
    y.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

@[simp]
theorem unramifiedOutsideEquivSClosureIntegers_val (x : unramifiedOutsideIntegralClosure F S S) :
    (unramifiedOutsideEquivSClosureIntegers F S x).val = x.val := rfl

/-- Canonical ring isomorphism `sMaximalIntegralClosure F S S ≃+* sClosureIntegers F S`
(`\label{def:sct-led-equiv}`). -/
@[expose] def sMaximalEquivSClosureIntegers :
    sMaximalIntegralClosure F S S ≃+* sClosureIntegers F S :=
  (sMaximalEquivUnramifiedOutside F S).trans (unramifiedOutsideEquivSClosureIntegers F S)

@[simp]
theorem sMaximalEquivSClosureIntegers_val (x : sMaximalIntegralClosure F S S) :
    (sMaximalEquivSClosureIntegers F S x).val =
      maximalUnramifiedSepEquivUnramifiedOutside F S x.val := rfl

/-- Canonical isomorphism between `gmEtaleSheaf X` and `X.smallEtaleGm` on any scheme `X`
(`\label{def:sct-led-gm-iso}`). -/
@[expose] def gmEtaleSheafIsoSmallEtaleGm (X : Scheme.{u}) :
    gmEtaleSheaf X ≅ X.smallEtaleGm :=
  ObjectProperty.isoMk _ <|
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by ext u; rfl)

/-- Additive isomorphism `H^1_ét(Spec R, 𝔾_m) ≃+ Additive (CommRing.Pic R)` via Hilbert 90 and the
affine Picard comparison (`\label{thm:sct-led-h1-gm}`). -/
@[expose] def h1GmSpecAddEquivPic (R : Type u) [CommRing R] :
    Sheaf.H (gmEtaleSheaf (specScheme R)) 1 ≃+ Additive (CommRing.Pic R) :=
  ((Sheaf.functorH (specScheme R).smallEtaleTopology 1).mapIso
      (gmEtaleSheafIsoSmallEtaleGm (specScheme R))).addCommGroupIsoToAddEquiv.trans <|
    (schemeHilbert90 (Spec (.of R))).trans
      (specPicMulEquiv (CommRingCat.of R)).symm.toAdditive

/-- For any `S ⊇ primesAboveSet F r` and `m : ℕ`, taking `r ^ m`-th powers is surjective on units
of `sMaximalIntegralClosure F S S` (`\label{lem:sct-led-units}`). -/
theorem surjective_pow_sMaximalIntegralClosure_units {r : ℕ} [Fact r.Prime]
    (hSr : primesAboveSet F r ⊆ S) (m : ℕ) :
    Function.Surjective (fun u : (sMaximalIntegralClosure F S S)ˣ ↦ u ^ (r ^ m)) := by
  let eU := Units.mapEquiv (sMaximalEquivSClosureIntegers F S).toMulEquiv
  intro u
  obtain ⟨w, hw⟩ := DedekindEtalePic.surjective_pow_sClosureIntegers_units hSr m (eU u)
  refine ⟨eU.symm w, eU.injective ?_⟩
  rw [map_pow, MulEquiv.apply_symm_apply]
  exact hw

private theorem bijective_nsmul_of_addEquiv_additive {A B : Type*} [AddCommGroup A] [CommGroup B]
    (e : A ≃+ Additive B) (n : ℕ) (hbij : Function.Bijective (fun x : B ↦ x ^ n)) :
    Function.Bijective (fun y : A ↦ n • y) := by
  have hcomm : ∀ y : A, Additive.toMul (e (n • y)) = (Additive.toMul (e y)) ^ n := fun y ↦ by
    rw [map_nsmul, toMul_nsmul]
  refine ⟨fun y₁ y₂ h ↦ e.injective (Additive.toMul.injective (hbij.1 ?_)), fun y ↦ ?_⟩
  · have h' := congrArg (fun z ↦ Additive.toMul (e z)) h
    simpa only [hcomm] using h'
  · obtain ⟨p, hp⟩ := hbij.2 (Additive.toMul (e y))
    refine ⟨e.symm (Additive.ofMul p), e.injective (Additive.toMul.injective ?_)⟩
    rw [hcomm, AddEquiv.apply_symm_apply, toMul_ofMul]
    exact hp

/-- For any `S ⊇ primesAboveSet F r` and `m : ℕ`, multiplication by `r ^ m` is bijective on
`H^1_ét(Spec (sMaximalIntegralClosure F S S), 𝔾_m)` (`\label{lem:sct-led-pic}`). -/
theorem bijective_nsmul_H1_gm_sMaximalIntegralClosure {r : ℕ} [Fact r.Prime]
    (hSr : primesAboveSet F r ⊆ S) (m : ℕ) :
    Function.Bijective
      (fun y : Sheaf.H (gmEtaleSheaf (specScheme (sMaximalIntegralClosure F S S))) 1 ↦
        (r ^ m) • y) :=
  bijective_nsmul_of_addEquiv_additive (h1GmSpecAddEquivPic (sMaximalIntegralClosure F S S))
    (r ^ m) (pow_primePow_bijective_pic_sMaximalIntegralClosure (F := F) (ℓ := r) hSr
      Set.Subset.rfl m)

end MaximalClosureBridge

/-! ### 3. All-Degree Higher Étale Cohomology Vanishing of `μ_{r^m}` on `Spec R_∞` -/

section MuVanishing

variable {F : Type u} [Field F] [NumberField F] {r : ℕ} [hr : Fact r.Prime]

private theorem subsingleton_H1_genericPush_gm_sMaximal (S : Set (HeightOneSpectrum (𝓞 F))) :
    Subsingleton (Sheaf.H ((genericPushforward (sMaximalIntegralClosure F S S)
      (maximalUnramifiedSep F S)).obj
        (gmEtaleSheaf (specScheme (maximalUnramifiedSep F S)))) 1) := by
  let R := sMaximalIntegralClosure F S S
  let K := maximalUnramifiedSep F S
  have : IsFractionRing R K := isFractionRing_sMaximalIntegralClosure F S S
  have hK1Small : Subsingleton (Sheaf.H (specScheme K).smallEtaleGm 1) :=
    subsingleton_H1_smallEtaleGm_spec_of_isLocalRing K
  have hK1 : Subsingleton (Sheaf.H (gmEtaleSheaf (specScheme K)) 1) :=
    ⟨fun x y ↦ ((Sheaf.functorH (specScheme K).smallEtaleTopology 1).mapIso
      (gmEtaleSheafIsoSmallEtaleGm (specScheme K))).addCommGroupIsoToAddEquiv.injective
      (hK1Small.elim _ _)⟩
  have hinj : Function.Injective (Sheaf.H.lerayEdge (genericAdjunction R K)
      (genericConstantComparison R K).inv (gmEtaleSheaf (specScheme K)) 1) :=
    Sheaf.H.lerayEdge_one_injective (genericAdjunction R K)
      (genericConstantComparison R K).inv (gmEtaleSheaf (specScheme K))
  exact ⟨fun x y ↦ hinj (hK1.elim _ _)⟩

/-- **Degree-1 Vanishing**: `H^1_ét(Spec (sMaximalIntegralClosure F S S), μ_{r^m}) = 0` for any
prime `r` and `S ⊇ primesAboveSet F r` (`\label{thm:sct-led-mu-vanish}`). -/
theorem subsingleton_H1_mu_sMaximalIntegralClosure (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSr : primesAboveSet F r ⊆ S) (m : ℕ) :
    Subsingleton (Sheaf.H (muEtaleSheaf (specScheme (sMaximalIntegralClosure F S S)) (r ^ m)) 1) :=
  subsingleton_h1_mu_spec_of_kummerAcyclic (sMaximalIntegralClosure F S S)
    (isUnit_natCast_sMaximalIntegralClosure (F := F) S hSr) m
    (surjective_pow_sMaximalIntegralClosure_units F S hSr m)
    (fun _ hy ↦ (bijective_nsmul_H1_gm_sMaximalIntegralClosure F S hSr m).1
      (hy.trans (nsmul_zero (r ^ m)).symm))

private theorem subsingleton_H1_etaleDivisorSheafS (S : Set (HeightOneSpectrum (𝓞 F))) :
    Subsingleton (Sheaf.H (etaleDivisorSheafS (F := F) S) 1) := by
  let _ : HasColimitsOfShape (Discrete (HeightOneSpectrum (S.integer F)))
      (EtSh (sMaximalIntegralClosure F S S)) :=
    CategoryTheory.Sheaf.instHasColimitsOfShape
  exact subsingleton_H_coproduct_of_forall
    (fun v : HeightOneSpectrum (S.integer F) ↦
      (closedPointPushforward (sMaximalIntegralClosure F S S) (closedFiberIdeal F S v)).obj
        (constInt (closedFiberRing F S v)))
    1 fun v ↦ subsingleton_H1_closedPointPushforward_constInt (F := F) S v

private theorem surjective_comp_H0_of_shortExact {R : Type u} [CommRing R]
    {G₁ G₂ D Q : EtSh R} {i : G₁ ⟶ G₂} {p : G₂ ⟶ D} {q : D ⟶ Q} {δ : G₂ ⟶ Q}
    {hip : i ≫ p = 0} (n : ℕ) {hq0 : (n • 𝟙 D) ≫ q = 0}
    (hDivSE : (ShortComplex.mk i p hip).ShortExact)
    (hqSE : (ShortComplex.mk (n • 𝟙 D) q hq0).ShortExact)
    (hcomp : p ≫ q = δ)
    (hD1 : Subsingleton (Sheaf.H D 1)) (hG2 : Subsingleton (Sheaf.H G₂ 1))
    (hSurjN : Function.Surjective (fun x : Sheaf.H G₁ 1 ↦ n • x)) :
    Function.Surjective (Sheaf.H.map δ 0) := by
  have hqSurj : Function.Surjective (Sheaf.H.map q 0) := fun y ↦
    (Sheaf.H.exact_map_δ hqSE 0 1 rfl y).1 (hD1.elim _ _)
  have hDeltaSurj : Function.Surjective (Sheaf.H.δ hDivSE 0 1 rfl) := fun c ↦
    (Sheaf.H.exact_δ_map hDivSE 0 1 rfl c).1 (hG2.elim _ _)
  intro y
  obtain ⟨d, rfl⟩ := hqSurj y
  obtain ⟨c, hc⟩ := hSurjN (Sheaf.H.δ hDivSE 0 1 rfl d)
  change n • c = Sheaf.H.δ hDivSE 0 1 rfl d at hc
  obtain ⟨d', hd'⟩ := hDeltaSurj c
  have hker : Sheaf.H.δ hDivSE 0 1 rfl (d - n • d') = 0 := by
    rw [map_sub, map_nsmul, hd', hc, sub_self]
  obtain ⟨f, hf⟩ := (Sheaf.H.exact_map_δ hDivSE 0 1 rfl (d - n • d')).1 hker
  refine ⟨f, ?_⟩
  rw [← hcomp, Sheaf.H.map_comp_apply, hf, map_sub]
  have hq_kill : n • q = 0 := by
    rw [Preadditive.nsmul_comp, Category.id_comp] at hq0
    exact hq0
  have hkill : Sheaf.H.map q 0 (n • d') = 0 := by
    apply Abelian.Ext.addEquiv₀.injective
    rw [map_zero, map_nsmul, map_nsmul, Sheaf.H.addEquiv₀_map, ← Preadditive.comp_nsmul, hq_kill,
      comp_zero]
  rw [hkill, sub_zero]

private theorem surjective_genericPushConnectingDelta_sMaximal
    (S : Set (HeightOneSpectrum (𝓞 F))) (hSr : primesAboveSet F r ⊆ S) (m : ℕ) :
    Function.Surjective (Sheaf.H.map (genericPushConnectingDelta (sMaximalIntegralClosure F S S)
      (maximalUnramifiedSep F S) (shortExact_etaleKummerSequence
        (specScheme (maximalUnramifiedSep F S)) (r ^ m)
        (isUnit_pow_natCast_specScheme
          (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hr.out.ne_zero)) m))) 0) :=
  Exists.elim (exists_r1GenericPushMuIsoS (F := F) (ℓ := r) S hSr m) fun _ h1 ↦
    Exists.elim h1 fun _ h2 ↦
      Exists.elim h2 fun _ h3 ↦
        surjective_comp_H0_of_shortExact (R := sMaximalIntegralClosure F S S) (r ^ m)
          (shortExact_etaleDivisorSequenceS (F := F) S) h3.2.2 h3.2.1
          (subsingleton_H1_etaleDivisorSheafS S)
          (subsingleton_H1_genericPush_gm_sMaximal S)
          (bijective_nsmul_H1_gm_sMaximalIntegralClosure F S hSr m).2

/-- **Degree-2 Vanishing**: `H^2_ét(Spec (sMaximalIntegralClosure F S S), μ_{r^m}) = 0` for any odd
prime `r ≠ 2` and `S ⊇ primesAboveSet F r` (`\label{thm:sct-led-mu-vanish}`). -/
theorem subsingleton_H2_mu_sMaximalIntegralClosure (hr2 : r ≠ 2)
    (S : Set (HeightOneSpectrum (𝓞 F))) (hSr : primesAboveSet F r ⊆ S) (m : ℕ) :
    Subsingleton (Sheaf.H (muEtaleSheaf (specScheme (sMaximalIntegralClosure F S S)) (r ^ m)) 2) :=
  by
  let R := sMaximalIntegralClosure F S S
  let K := maximalUnramifiedSep F S
  have : IsFractionRing R K := isFractionRing_sMaximalIntegralClosure F S S
  have : IsLocallyDVR R := isLocallyDVR_sMaximalIntegralClosure F S
  have hℓR : IsUnit ((r : ℕ) : R) := isUnit_natCast_sMaximalIntegralClosure (F := F) S hSr
  have hℓK : IsUnit ((r ^ m : ℕ) : Γ(specScheme K, ⊤)) :=
    isUnit_pow_natCast_specScheme (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hr.out.ne_zero)) m
  have hKummer := shortExact_etaleKummerSequence (specScheme K) (r ^ m) hℓK
  have : IsIso (muToGenericPushMu R K (r ^ m)) :=
    isIso_muToGenericPushMu R K (r ^ m) (pow_ne_zero m hr.out.ne_zero)
  have hSubPush : Subsingleton (Sheaf.H ((genericPushforward R K).obj
      (muEtaleSheaf (specScheme K) (r ^ m))) 2) :=
    subsingleton_H2_genericPushforward_of_surj_connecting R K hKummer
      (fun k hk ↦ isZero_genericHigherDirectImage_mu R K r hℓR m k hk)
      (surjective_genericPushConnectingDelta_sMaximal S hSr m)
      (subsingleton_H_generic_mu_of_two_le hr2 F S hSr m 2 le_rfl)
  exact ⟨fun x y ↦ ((Sheaf.functorH (specScheme R).smallEtaleTopology 2).mapIso
    (asIso (muToGenericPushMu R K (r ^ m)))).addCommGroupIsoToAddEquiv.injective
    (hSubPush.elim _ _)⟩

/-- **Degree `q ≥ 3` Vanishing**: `H^{k+3}_ét(Spec (sMaximalIntegralClosure F S S), μ_{r^m}) = 0`
for any odd prime `r ≠ 2`, `S ⊇ primesAboveSet F r`, and `k : ℕ`
(`\label{thm:sct-led-mu-vanish}`). -/
theorem subsingleton_H_add_three_mu_sMaximalIntegralClosure (hr2 : r ≠ 2)
    (S : Set (HeightOneSpectrum (𝓞 F))) (hSr : primesAboveSet F r ⊆ S) (m k : ℕ) :
    Subsingleton (Sheaf.H (muEtaleSheaf (specScheme (sMaximalIntegralClosure F S S)) (r ^ m))
      (k + 3)) := by
  let R := sMaximalIntegralClosure F S S
  let K := maximalUnramifiedSep F S
  have : IsFractionRing R K := isFractionRing_sMaximalIntegralClosure F S S
  have : IsLocallyDVR R := isLocallyDVR_sMaximalIntegralClosure F S
  have hℓR : IsUnit ((r : ℕ) : R) := isUnit_natCast_sMaximalIntegralClosure (F := F) S hSr
  have hSnot : ∀ p : HeightOneSpectrum (𝓞 F), p ∉ S → (r : 𝓞 F) ∉ p.asIdeal := fun p hp hmem ↦
    hp (hSr (mem_primesAboveSet_iff.mpr hmem))
  have : IsIso (muToGenericPushMu R K (r ^ m)) :=
    isIso_muToGenericPushMu R K (r ^ m) (pow_ne_zero m hr.out.ne_zero)
  let _ : HasColimitsOfShape (Discrete (HeightOneSpectrum (S.integer F))) (EtSh R) :=
    CategoryTheory.Sheaf.instHasColimitsOfShape
  rcases exists_r1GenericPushMuIsoS (F := F) (ℓ := r) S hSr m with ⟨_, eR1, -, -, -, -⟩
  have hR1Cop : Subsingleton (Sheaf.H
      (∐ fun v : HeightOneSpectrum (S.integer F) ↦
        closedPointConstZMod (F := F) S v (r ^ m)) (k + 1)) :=
    subsingleton_H_coproduct_of_forall
      (fun v : HeightOneSpectrum (S.integer F) ↦ closedPointConstZMod (F := F) S v (r ^ m))
      (k + 1) fun v ↦ subsingleton_H_closedPointPushforward_constZMod (F := F) hr2 S hSnot v m k
  have hR1 : Subsingleton (Sheaf.H ((genericHigherDirectImage R K 1).obj
      (muEtaleSheaf (specScheme K) (r ^ m))) (k + 1)) :=
    ⟨fun x y ↦ ((Sheaf.functorH (specScheme R).smallEtaleTopology (k + 1)).mapIso
      eR1.symm).addCommGroupIsoToAddEquiv.injective (hR1Cop.elim _ _)⟩
  have hSubPush : Subsingleton (Sheaf.H ((genericPushforward R K).obj
      (muEtaleSheaf (specScheme K) (r ^ m))) (k + 3)) :=
    subsingleton_H_genericPushforward_of_r_ge_two_zero R K (muEtaleSheaf (specScheme K) (r ^ m))
      (fun j hj ↦ isZero_genericHigherDirectImage_mu R K r hℓR m j hj) k hR1
      (subsingleton_H_generic_mu_of_two_le hr2 F S hSr m (k + 3) (by omega))
  exact ⟨fun x y ↦ ((Sheaf.functorH (specScheme R).smallEtaleTopology (k + 3)).mapIso
    (asIso (muToGenericPushMu R K (r ^ m)))).addCommGroupIsoToAddEquiv.injective
    (hSubPush.elim _ _)⟩

/-- **All-Degree Higher Étale Acyclicity of `μ_{r^m}` on `Spec R_∞`**
(`\label{thm:sct-led-mu-vanish}`): for any number field `F`, odd prime `r ≠ 2`, locus
`S ⊇ primesAboveSet F r`, `m : ℕ`, and `q ≥ 1`,
`H^q_ét(Spec (sMaximalIntegralClosure F S S), μ_{r^m}) = 0`. -/
theorem subsingleton_H_mu_sMaximalIntegralClosure (hr2 : r ≠ 2)
    (S : Set (HeightOneSpectrum (𝓞 F))) (hSr : primesAboveSet F r ⊆ S) (m q : ℕ) (hq : 1 ≤ q) :
    Subsingleton (Sheaf.H (muEtaleSheaf (specScheme (sMaximalIntegralClosure F S S)) (r ^ m)) q) :=
  by
  match q with
  | 0 => omega
  | 1 => exact subsingleton_H1_mu_sMaximalIntegralClosure S hSr m
  | 2 => exact subsingleton_H2_mu_sMaximalIntegralClosure hr2 S hSr m
  | k + 3 => exact subsingleton_H_add_three_mu_sMaximalIntegralClosure hr2 S hSr m k

end MuVanishing

/-! ### 4. Trivialization and Higher Acyclicity of All Tate Twists `μ_{r^m}^{⊗ k}` on `Spec R_∞` -/

section TateTwistVanishing

variable {F : Type u} [Field F] [NumberField F] {r : ℕ} [hr : Fact r.Prime]

/-- Existence of a primitive `r ^ m`-th root of unity in `sMaximalIntegralClosure F S S` whenever
`S ⊇ primesAboveSet F r` (`\label{lem:sct-led-prim-root}`). -/
theorem exists_isPrimitiveRoot_sMaximalIntegralClosure (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSr : primesAboveSet F r ⊆ S) (m : ℕ) :
    ∃ ζ : rootsOfUnity (r ^ m) (sMaximalIntegralClosure F S S),
      IsPrimitiveRoot (ζ.1 : sMaximalIntegralClosure F S S) (r ^ m) := by
  let ζbar : AlgebraicClosure F := (primRootTower r F m).1
  have hζbar : IsPrimitiveRoot ζbar (r ^ m) := (primRootTower r F m).2
  have hζ_mem : ζbar ∈ unramifiedOutsideMaximalField F S :=
    kummer_mem_unramifiedOutsideMaximalField hSr m 1 (by simpa using hζbar.pow_eq_one)
  let ζFS : ↥(unramifiedOutsideMaximalField F S) := ⟨ζbar, hζ_mem⟩
  have hpowFS : ζFS ^ (r ^ m) = 1 := Subtype.ext hζbar.pow_eq_one
  have hintFS : ζFS ∈ unramifiedOutsideIntegralClosure F S S :=
    IsIntegral.of_pow (pow_pos hr.out.pos m) (by rw [hpowFS]; exact isIntegral_one)
  let ζR : sMaximalIntegralClosure F S S :=
    (sMaximalEquivUnramifiedOutside F S).symm ⟨ζFS, hintFS⟩
  have hpowR : ζR ^ (r ^ m) = 1 := (sMaximalEquivUnramifiedOutside F S).injective (by
    rw [map_pow, RingEquiv.apply_symm_apply, map_one]
    exact Subtype.ext hpowFS)
  have hprimR : IsPrimitiveRoot ζR (r ^ m) := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨hpowR, fun d hd ↦ hζbar.dvd_of_pow_eq_one d ?_⟩
    have h1 := congrArg (fun x ↦ ((sMaximalEquivUnramifiedOutside F S x).val : AlgebraicClosure F))
      hd
    simpa [ζR, ζFS] using h1
  exact ⟨rootsOfUnity.mkOfPowEq ζR hpowR, by simpa using hprimR⟩

/-- Pushing a primitive `r ^ m`-th root of unity in an integral domain `A` along a ring
homomorphism `φ : A →+* Ω` to a field preserves primitivity whenever `r` is a unit in `A`
(`\label{lem:sct-led-prim-root}`). -/
theorem isPrimitiveRoot_map_of_isUnit_primePow {A Ω : Type u} [CommRing A] [IsDomain A]
    [Field Ω] (φ : A →+* Ω) (hunit : IsUnit ((r : ℕ) : A))
    {m : ℕ} {ζ : A} (hζ : IsPrimitiveRoot ζ (r ^ m)) :
    IsPrimitiveRoot (φ ζ) (r ^ m) := by
  have hpow : (φ ζ) ^ (r ^ m) = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  cases m with
  | zero =>
    rw [pow_zero] at hpow ⊢
    rw [pow_one] at hpow
    rw [hpow]
    exact IsPrimitiveRoot.one
  | succ m' =>
    have hω_pow : (ζ ^ (r ^ m')) ^ r = 1 := by
      rw [← pow_mul, ← pow_succ, hζ.pow_eq_one]
    have hω_ne : ζ ^ (r ^ m') ≠ 1 := by
      intro h1
      have hdvd := hζ.dvd_of_pow_eq_one (r ^ m') h1
      have hle : r ^ (m' + 1) ≤ r ^ m' := Nat.le_of_dvd (pow_pos hr.out.pos m') hdvd
      have hlt : r ^ m' < r ^ (m' + 1) :=
        Nat.pow_lt_pow_right hr.out.one_lt (Nat.lt_succ_self m')
      omega
    have hgeom : ∑ j ∈ Finset.range r, (ζ ^ (r ^ m')) ^ j = 0 := by
      have hmul : (∑ j ∈ Finset.range r, (ζ ^ (r ^ m')) ^ j) * (ζ ^ (r ^ m') - 1) = 0 := by
        rw [geom_sum_mul, hω_pow, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hω_ne)
    have hφω_ne : (φ ζ) ^ (r ^ m') ≠ 1 := by
      intro h1
      have hsum : φ (∑ j ∈ Finset.range r, (ζ ^ (r ^ m')) ^ j) = (r : Ω) := by
        simp only [map_sum, map_pow, h1, one_pow, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one]
      rw [hgeom, map_zero] at hsum
      have hru : IsUnit ((r : ℕ) : Ω) := by
        simpa only [map_natCast] using hunit.map φ
      exact hru.ne_zero hsum.symm
    refine (IsPrimitiveRoot.iff_def _ _).mpr ⟨hpow, fun d hd ↦ ?_⟩
    have hord_dvd : orderOf (φ ζ) ∣ r ^ (m' + 1) := orderOf_dvd_of_pow_eq_one hpow
    obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hr.out).mp hord_dvd
    have hk_eq' : k = m' + 1 := by
      by_contra hne
      have hkm : k ≤ m' := by omega
      have hpow_m' : (φ ζ) ^ (r ^ m') = 1 := by
        have hdk : orderOf (φ ζ) ∣ r ^ m' := hk_eq ▸ Nat.pow_dvd_pow r hkm
        exact orderOf_dvd_iff_pow_eq_one.mp hdk
      exact hφω_ne hpow_m'
    rw [← hk_eq', ← hk_eq]
    exact orderOf_dvd_of_pow_eq_one hd

/-- Scalar multiplication by `c : ZModULift.{u} n` on `RootsOfUnityZMod Ω n` raises the
underlying element to the `c.down.val`-th power (`\label{lem:sct-led-prim-root}`). -/
lemma rootsOfUnityZMod_smul_val {Ω : Type u} [CommRing Ω] (n : ℕ) [NeZero n]
    (c : ZModULift.{u} n) (u : RootsOfUnityZMod Ω n) :
    ((c • u).toMul.1 : Ω) = (u.toMul.1 : Ω) ^ c.down.val := by
  have hc : c = ((c.down.val : ℕ) : ZModULift.{u} n) :=
    ULift.ext (ZMod.natCast_zmod_val c.down).symm
  have hsmul : c • u = c.down.val • u := by
    calc c • u = (((c.down.val : ℕ) : ZModULift.{u} n)) • u := congrArg (· • u) hc
      _ = c.down.val • u := Nat.cast_smul_eq_nsmul (ZModULift.{u} n) c.down.val u
  rw [hsmul]
  exact congrArg (fun x : rootsOfUnity n Ω ↦ (x.1 : Ω)) (toMul_nsmul c.down.val u)

/-- A primitive `r ^ m`-th root of unity in a domain `A` with `IsUnit (r : A)` induces an
isomorphism `𝟙_ ≅ muModEtaleSheaf (Spec A) (r ^ m)` of étale `ZModULift (r ^ m)`-module sheaves
(`\label{thm:sct-led-tate-triv}`). -/
@[expose] def unitIsoMuModEtaleSheafOfPrimRoot {A : Type u} [CommRing A] [IsDomain A]
    (hunit : IsUnit ((r : ℕ) : A)) (m : ℕ)
    (ζ : rootsOfUnity (r ^ m) A) (hζ : IsPrimitiveRoot (ζ.1 : A) (r ^ m)) :
    𝟙_ (Sheaf (specScheme A).smallEtaleTopology (ModuleCat.{u} (ZModULift.{u} (r ^ m)))) ≅
      muModEtaleSheaf (specScheme A) (r ^ m) := by
  let S := specScheme A
  let Λ := ZModULift.{u} (r ^ m)
  let ζΓ : RootsOfUnityZMod Γ(S, ⊤) (r ^ m) :=
    rootsOfUnityZModMap (r ^ m) (Scheme.ΓSpecIso (.of A)).inv.hom (Additive.ofMul ζ)
  let toPre : 𝟙_ (S.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ) ⟶ (muModEtaleSheaf S (r ^ m)).obj :=
    { app := fun U ↦ ModuleCat.ofHom
        (LinearMap.toSpanSingleton Λ _
          (rootsOfUnityZModMap (r ^ m) U.unop.hom.appTop.hom ζΓ))
      naturality := fun {U V} f ↦ by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro c
        let c' : Λ := c
        change c' • rootsOfUnityZModMap (r ^ m) V.unop.hom.appTop.hom ζΓ =
          rootsOfUnityZModMap (r ^ m) f.unop.left.appTop.hom
            (c' • rootsOfUnityZModMap (r ^ m) U.unop.hom.appTop.hom ζΓ)
        rw [map_smul]
        congr 1
        apply congrArg Additive.ofMul
        apply Subtype.ext
        apply Units.ext
        have hw : f.unop.left ≫ U.unop.hom = V.unop.hom := MorphismProperty.Over.w f.unop
        have happ : (f.unop.left ≫ U.unop.hom).appTop.hom (ζΓ.toMul.1 : Γ(S, ⊤)) =
            V.unop.hom.appTop.hom (ζΓ.toMul.1 : Γ(S, ⊤)) :=
          congrArg (fun θ : V.unop.left ⟶ S ↦ θ.appTop.hom (ζΓ.toMul.1 : Γ(S, ⊤))) hw
        rw [Scheme.Hom.comp_appTop] at happ
        exact happ.symm }
  let φ : 𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) ⟶ muModEtaleSheaf S (r ^ m) :=
    (Functor.Monoidal.εIso (presheafToSheaf S.smallEtaleTopology (ModuleCat.{u} Λ))).hom ≫
      ((sheafificationAdjunction S.smallEtaleTopology (ModuleCat.{u} Λ)).homEquiv _ _).symm toPre
  have hIso : IsIso φ := by
    apply isIso_of_forall_isIso_etaleStalk
    intro Ω _ _ s
    have hpos : 0 < r ^ m := pow_pos hr.out.pos m
    have hUnitS : IsUnit ((r ^ m : ℕ) : Γ(S, ⊤)) :=
      isUnit_natCast_spec A (by rw [Nat.cast_pow]; exact hunit.pow m)
    let eDom := (Functor.Monoidal.εIso (etaleStalk Λ s)).symm
    let eCod := etaleStalkMuModEtaleSheafIsoSelf S (r ^ m) hUnitS s
    let hCardDom : Nat.card ((etaleStalk Λ s).obj (𝟙_ _)) = r ^ m :=
      (Nat.card_congr eDom.toLinearEquiv.toEquiv).trans <|
        (Nat.card_congr Equiv.ulift).trans (Nat.card_zmod (r ^ m))
    let hCardCod : Nat.card ((etaleStalk Λ s).obj (muModEtaleSheaf S (r ^ m))) = r ^ m :=
      (Nat.card_congr eCod.toLinearEquiv.toEquiv).trans <|
        (Nat.card_congr Equiv.ulift).trans (Nat.card_zmod (r ^ m))
    have : _root_.Finite ((etaleStalk Λ s).obj (𝟙_ _)) :=
      Nat.finite_of_card_ne_zero (hCardDom.symm ▸ hpos.ne')
    have : _root_.Finite ((etaleStalk Λ s).obj (muModEtaleSheaf S (r ^ m))) :=
      Nat.finite_of_card_ne_zero (hCardCod.symm ▸ hpos.ne')
    let : Fintype ((etaleStalk Λ s).obj (𝟙_ _)) := Fintype.ofFinite _
    let : Fintype ((etaleStalk Λ s).obj (muModEtaleSheaf S (r ^ m))) := Fintype.ofFinite _
    rw [ConcreteCategory.isIso_iff_bijective, Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hCardDom, hCardCod]⟩
    let φA : A →+* Ω :=
      ((Scheme.ΓSpecIso (.of A)).inv ≫ s.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom).hom
    have hprimΩ : IsPrimitiveRoot (φA (ζ.1 : A)) (r ^ m) :=
      isPrimitiveRoot_map_of_isUnit_primePow φA hunit hζ
    let topS : S.Etale := Etale.mk (𝟙 S)
    let uTop : (pointSmallEtale s).fiber.obj topS := Over.homMk s (Category.comp_id s)
    let Φ := pointSmallEtale s
    let L := presheafToSheaf S.smallEtaleTopology (ModuleCat.{u} Λ)
    let adj := sheafificationAdjunction S.smallEtaleTopology (ModuleCat.{u} Λ)
    have hComp : eDom.inv ≫ (etaleStalk Λ s).map φ =
        toPre.app (op topS) ≫ Φ.toPresheafFiber topS uTop (muModEtaleSheaf S (r ^ m)).obj := by
      have hε : Functor.LaxMonoidal.ε Φ.sheafFiber ≫
          Φ.sheafFiber.map (Functor.LaxMonoidal.ε L) =
          Functor.LaxMonoidal.ε Φ.presheafFiber ≫
            (Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).inv.app (𝟙_ _) :=
        (NatTrans.IsMonoidal.unit
          (τ := (Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).inv)).symm
      have hcounit : (Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).inv.app
            (muModEtaleSheaf S (r ^ m)).obj ≫
          Φ.sheafFiber.map (adj.counit.app (muModEtaleSheaf S (r ^ m))) =
          𝟙 (Φ.presheafFiber.obj (muModEtaleSheaf S (r ^ m)).obj) := by
        change Φ.presheafFiber.map (adj.unit.app (muModEtaleSheaf S (r ^ m)).obj) ≫
          Φ.presheafFiber.map (adj.counit.app (muModEtaleSheaf S (r ^ m))).hom = _
        rw [← Functor.map_comp]
        exact (congrArg Φ.presheafFiber.map
          (adj.right_triangle_components (muModEtaleSheaf S (r ^ m)))).trans
          (Φ.presheafFiber.map_id _)
      have hstep1 : eDom.inv ≫ (etaleStalk Λ s).map φ =
          Functor.LaxMonoidal.ε Φ.sheafFiber ≫
            Φ.sheafFiber.map (Functor.LaxMonoidal.ε L) ≫
            Φ.sheafFiber.map (L.map toPre) ≫
            Φ.sheafFiber.map (adj.counit.app (muModEtaleSheaf S (r ^ m))) := by
        simp only [eDom, Iso.symm_inv, Functor.Monoidal.εIso_hom, φ,
          Adjunction.homEquiv_symm_apply, Functor.map_comp]
        rfl
      let eIso := (Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).inv
      have hstep2 : Functor.LaxMonoidal.ε Φ.sheafFiber ≫
            Φ.sheafFiber.map (Functor.LaxMonoidal.ε L) ≫
            Φ.sheafFiber.map (L.map toPre) ≫
            Φ.sheafFiber.map (adj.counit.app (muModEtaleSheaf S (r ^ m))) =
          Functor.LaxMonoidal.ε Φ.presheafFiber ≫ Φ.presheafFiber.map toPre := by
        have h1 : Functor.LaxMonoidal.ε Φ.sheafFiber ≫
              Φ.sheafFiber.map (Functor.LaxMonoidal.ε L) ≫
              Φ.sheafFiber.map (L.map toPre) ≫
              Φ.sheafFiber.map (adj.counit.app (muModEtaleSheaf S (r ^ m))) =
            Functor.LaxMonoidal.ε Φ.presheafFiber ≫
              (eIso.app (𝟙_ _) ≫ (L ⋙ Φ.sheafFiber).map toPre) ≫
              Φ.sheafFiber.map (adj.counit.app (muModEtaleSheaf S (r ^ m))) := by
          rw [← Category.assoc _ (Φ.sheafFiber.map (Functor.LaxMonoidal.ε L)), hε]
          simp only [Category.assoc, Functor.comp_map]
          rfl
        have h2 : Functor.LaxMonoidal.ε Φ.presheafFiber ≫
              (eIso.app (𝟙_ _) ≫ (L ⋙ Φ.sheafFiber).map toPre) ≫
              Φ.sheafFiber.map (adj.counit.app (muModEtaleSheaf S (r ^ m))) =
            Functor.LaxMonoidal.ε Φ.presheafFiber ≫ Φ.presheafFiber.map toPre ≫
              (eIso.app (muModEtaleSheaf S (r ^ m)).obj ≫
                Φ.sheafFiber.map (adj.counit.app (muModEtaleSheaf S (r ^ m)))) := by
          rw [← eIso.naturality toPre, Category.assoc]
        refine h1.trans (h2.trans ?_)
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        exact congrArg (fun g : Φ.presheafFiber.obj (muModEtaleSheaf S (r ^ m)).obj ⟶
            Φ.presheafFiber.obj (muModEtaleSheaf S (r ^ m)).obj ↦
          g.hom ((Functor.LaxMonoidal.ε Φ.presheafFiber ≫ Φ.presheafFiber.map toPre).hom x))
          hcounit
      have hstep3 : Functor.LaxMonoidal.ε Φ.presheafFiber ≫ Φ.presheafFiber.map toPre =
          toPre.app (op topS) ≫
            Φ.toPresheafFiber topS uTop (muModEtaleSheaf S (r ^ m)).obj := by
        rw [Φ.toPresheafFiber_ε topS uTop, Φ.toPresheafFiber_naturality toPre topS uTop]
      exact hstep1.trans (hstep2.trans hstep3)
    let stalkEval : (etaleStalk Λ s).obj (muModEtaleSheaf S (r ^ m)) ⟶
        ModuleCat.of Λ (RootsOfUnityZMod Ω (r ^ m)) :=
      Φ.presheafFiberDesc
        (fun U u ↦ ModuleCat.ofHom (rootsOfUnityZModMap (r ^ m)
          ((Scheme.ΓSpecIso (.of Ω)).hom.hom.comp u.left.appTop.hom)))
        (fun {U V} f u ↦ by
          ext α
          apply congrArg Additive.ofMul; apply Subtype.ext; apply Units.ext
          let uL : Spec (.of Ω) ⟶ U.left := u.left
          have hcomp : (uL ≫ f.left).appTop = f.left.appTop ≫ uL.appTop :=
            Scheme.Hom.comp_appTop uL f.left
          exact (congrArg (fun θ : Γ(V.left, ⊤) ⟶ Γ(Spec (.of Ω), ⊤) ↦
            (Scheme.ΓSpecIso (.of Ω)).hom.hom (θ.hom (α.toMul.1 : Γ(V.left, ⊤)))) hcomp).symm)
    have hInj : Function.Injective (fun c : Λ ↦ (etaleStalk Λ s).map φ (eDom.inv c)) := by
      intro c₁ c₂ hEq
      have hEvalEq := congrArg stalkEval hEq
      have hTopImg (c : Λ) :
          stalkEval ((etaleStalk Λ s).map φ (eDom.inv c)) =
            c • (rootsOfUnityZModMap (r ^ m) φA (Additive.ofMul ζ)) := by
        have hcEq := ConcreteCategory.congr_hom hComp c
        change stalkEval.hom ((eDom.inv ≫ (etaleStalk Λ s).map φ).hom c) = _
        rw [hcEq]
        let z0 : (muModEtaleSheaf S (r ^ m)).obj.obj (op topS) :=
          rootsOfUnityZModMap (r ^ m) (Scheme.Hom.appTop (𝟙 S)).hom ζΓ
        let fTop : (muModEtaleSheaf S (r ^ m)).obj.obj (op topS) ⟶
            (etaleStalk Λ s).obj (muModEtaleSheaf S (r ^ m)) :=
          Φ.toPresheafFiber topS uTop (muModEtaleSheaf S (r ^ m)).obj
        change stalkEval.hom (fTop.hom (c • z0)) = _
        rw [fTop.hom.map_smul, stalkEval.hom.map_smul]
        congr 1
        apply congrArg Additive.ofMul
        apply Subtype.ext
        apply Units.ext
        have hev : stalkEval (Φ.toPresheafFiber topS uTop (muModEtaleSheaf S (r ^ m)).obj z0) =
            rootsOfUnityZModMap (r ^ m)
              ((Scheme.ΓSpecIso (.of Ω)).hom.hom.comp uTop.left.appTop.hom) z0 :=
          ConcreteCategory.congr_hom
            (Φ.toPresheafFiber_presheafFiberDesc
              (P := (muModEtaleSheaf S (r ^ m)).obj) _ _ topS uTop) z0
        have hval := congrArg (fun z : RootsOfUnityZMod Ω (r ^ m) ↦ (z.toMul.1 : Ω)) hev
        refine hval.trans ?_
        change (Scheme.ΓSpecIso (.of Ω)).hom.hom
            (s.appTop.hom ((Scheme.Hom.appTop (𝟙 S)).hom
              ((Scheme.ΓSpecIso (.of A)).inv.hom (ζ.1 : A)))) =
          φA (ζ.1 : A)
        simp [φA]
      rw [hTopImg c₁, hTopImg c₂] at hEvalEq
      have : NeZero (r ^ m) := ⟨hpos.ne'⟩
      have hpowEq : (φA (ζ.1 : A)) ^ c₁.down.val = (φA (ζ.1 : A)) ^ c₂.down.val := by
        have h1 := rootsOfUnityZMod_smul_val (r ^ m) c₁
          (rootsOfUnityZModMap (r ^ m) φA (Additive.ofMul ζ))
        have h2 := rootsOfUnityZMod_smul_val (r ^ m) c₂
          (rootsOfUnityZModMap (r ^ m) φA (Additive.ofMul ζ))
        exact h1.symm.trans ((congrArg (fun z : RootsOfUnityZMod Ω (r ^ m) ↦ (z.toMul.1 : Ω))
          hEvalEq).trans h2)
      exact ULift.ext (ZMod.val_injective (r ^ m)
        (hprimΩ.pow_inj (ZMod.val_lt c₁.down) (ZMod.val_lt c₂.down) hpowEq))
    intro x y hxy
    have hx : x = eDom.inv (eDom.hom x) := (ConcreteCategory.congr_hom eDom.hom_inv_id x).symm
    have hy : y = eDom.inv (eDom.hom y) := (ConcreteCategory.congr_hom eDom.hom_inv_id y).symm
    rw [hx, hy] at hxy ⊢
    exact congrArg eDom.inv (hInj hxy)
  exact asIso φ

/-- Trivialization `muModEtaleSheaf (Spec R_∞) (r ^ m) ≅ 𝟙_` on `Spec (sMaximalIntegralClosure
F S S)` (`\label{thm:sct-led-tate-triv}`). -/
@[expose] def muModIsoUnitSMaximalIntegralClosure (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSr : primesAboveSet F r ⊆ S) (m : ℕ) :
    muModEtaleSheaf (specScheme (sMaximalIntegralClosure F S S)) (r ^ m) ≅
      𝟙_ (Sheaf (specScheme (sMaximalIntegralClosure F S S)).smallEtaleTopology
        (ModuleCat.{u} (ZModULift.{u} (r ^ m)))) :=
  let h := exists_isPrimitiveRoot_sMaximalIntegralClosure (F := F) (r := r) S hSr m
  (unitIsoMuModEtaleSheafOfPrimRoot (isUnit_natCast_sMaximalIntegralClosure (F := F) S hSr) m
    h.choose h.choose_spec).symm

/-- Trivialization `tateTwistEtaleSheaf (Spec R_∞) (r ^ m) k ≅ muModEtaleSheaf (Spec R_∞) (r ^ m)`
for every twist `k : ℕ` (`\label{thm:sct-led-tate-triv}`). -/
@[expose] def tateTwistIsoMuSMaximalIntegralClosure (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSr : primesAboveSet F r ⊆ S) (m : ℕ) :
    ∀ k : ℕ,
      tateTwistEtaleSheaf (specScheme (sMaximalIntegralClosure F S S)) (r ^ m) k ≅
        muModEtaleSheaf (specScheme (sMaximalIntegralClosure F S S)) (r ^ m)
  | 0 => (muModIsoUnitSMaximalIntegralClosure S hSr m).symm
  | k + 1 =>
    tensorIso (tateTwistIsoMuSMaximalIntegralClosure S hSr m k)
      (muModIsoUnitSMaximalIntegralClosure S hSr m) ≪≫ ρ_ _

/-- **All-Degree Higher Étale Acyclicity of All Tate Twists on `Spec R_∞`**
(`\label{thm:sct-led-tate-vanish}`): for any number field `F`, odd prime `r ≠ 2`, locus
`S ⊇ primesAboveSet F r`, `m k : ℕ`, and `q ≥ 1`,
`H^q_ét(Spec (sMaximalIntegralClosure F S S), μ_{r^m}^{⊗ k}) = 0`. -/
theorem subsingleton_H_tateTwist_sMaximalIntegralClosure (hr2 : r ≠ 2)
    (S : Set (HeightOneSpectrum (𝓞 F))) (hSr : primesAboveSet F r ⊆ S) (m k q : ℕ) (hq : 1 ≤ q) :
    Subsingleton (Sheaf.H
      ((forgetModSheaf (specScheme (sMaximalIntegralClosure F S S)).smallEtaleTopology
        (r ^ m)).obj
        (tateTwistEtaleSheaf (specScheme (sMaximalIntegralClosure F S S)) (r ^ m) k)) q) := by
  let R := sMaximalIntegralClosure F S S
  let eMod := tateTwistIsoMuSMaximalIntegralClosure (F := F) (r := r) S hSr m k
  let eForget : (forgetModSheaf (specScheme R).smallEtaleTopology (r ^ m)).obj
        (muModEtaleSheaf (specScheme R) (r ^ m)) ≅ muEtaleSheaf (specScheme R) (r ^ m) :=
    ObjectProperty.isoMk _ <| NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by ext x; rfl)
  let eAb := (forgetModSheaf (specScheme R).smallEtaleTopology (r ^ m)).mapIso eMod ≪≫ eForget
  have hSub : Subsingleton (Sheaf.H (muEtaleSheaf (specScheme R) (r ^ m)) q) :=
    subsingleton_H_mu_sMaximalIntegralClosure (F := F) (r := r) hr2 S hSr m q hq
  exact ⟨fun x y ↦ ((Sheaf.functorH (specScheme R).smallEtaleTopology q).mapIso
    eAb).addCommGroupIsoToAddEquiv.injective (hSub.elim _ _)⟩

end TateTwistVanishing

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.LocusEtaleDim
