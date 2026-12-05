module

public import PaperLib.AlgebraicGeometry.FlagVarieties.FrobeniusSplitting
public import PaperLib.Meta.Megatheorem
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.Iterate
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
public import TauCeti.AlgebraicGeometry.Scheme.CohenMacaulay
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.RingTheory.StrictHenselization.Noetherian
public import TauCeti.RingTheory.TrivSqZeroExt

import PaperLib.RepresentationTheory.ModPGeometricSatake.ColonCapture
import PaperLib.RepresentationTheory.ModPGeometricSatake.FRationalNormal
import PaperLib.RepresentationTheory.ModPGeometricSatake.FRegularVanishing
import PaperLib.RepresentationTheory.ModPGeometricSatake.VelezSmoothAscent
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.CategoryTheory.Limits.ConcreteCategory.WithAlgebraicStructures
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Zero
import TauCeti.AlgebraicGeometry.Cohomology.Affine
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Affine
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Normal
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.CohenMacaulay
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
import TauCeti.RingTheory.CohenMacaulay.Flat
import TauCeti.RingTheory.CohenMacaulay.TrivSqZeroExt
import TauCeti.RingTheory.Etale.Limits
import TauCeti.RingTheory.Etale.Normal
import TauCeti.RingTheory.Flat.IntegrallyClosed
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Positive-Characteristic Singularities, Strict Henselization Ascent, and Rational Pushforward

Positive-characteristic singularity theory on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers for mod-$p$ geometric Satake applications.
-/

public section
universe u
open CategoryTheory Limits MonoidalCategory

/-! ### 1. standard Lean axioms Strict Henselization Ascent and Smooth/Étale Descent -/

namespace TauCeti.StrictHenselization
section StrictHenselAscent
open _root_.IsLocalRing
variable (R Ω : Type u) [CommRing R] [IsLocalRing R] [Field Ω] [Algebra R Ω]
  [IsLocalHom (algebraMap R Ω)]

omit [IsLocalRing R] [IsLocalHom (algebraMap R Ω)] in
private theorem exists_refinement_eq_zero {B : Neighbourhood R Ω} {b : B.obj.left}
    (hb : stage R Ω B b = 0) : ∃ (C : Neighbourhood R Ω) (f : B ⟶ C), f.hom.left.hom b = 0 := by
  let equiv := equivSmallModel.{u} (Neighbourhood R Ω)
  have : IsFiltered (SmallModel.{u} (Neighbourhood R Ω)) := IsFiltered.of_equivalence equiv
  let s := equiv.functor.obj B; let uB : B ⟶ equiv.inverse.obj s := equiv.unitIso.hom.app B
  let b' : (diagram R Ω).obj s := uB.hom.left.hom b
  have hb' : colimit.ι (diagram R Ω) s b' = 0 :=
    ((ConcreteCategory.isIso_iff_bijective (algebraIsoColimitDiagram R Ω).inv).mp inferInstance).1
      (by have hc := DFunLike.congr_fun (algebraIsoColimitDiagram_inv_comp_ι R Ω s) b'
          rw [AlgHom.comp_apply] at hc; rw [hc, stage_hom_apply R Ω uB b, hb, map_zero])
  obtain ⟨t, g₁, g₂, hg⟩ := (Concrete.colimit_rep_eq_iff_exists (diagram R Ω) b' 0).mp
    (hb'.trans (map_zero (colimit.ι (diagram R Ω) s).hom).symm)
  obtain ⟨t', k, -⟩ := IsFilteredOrEmpty.cocone_maps g₁ g₂
  refine ⟨equiv.inverse.obj t', uB ≫ equiv.inverse.map (g₁ ≫ k), ?_⟩
  have h1 : ((diagram R Ω).map (g₁ ≫ k)).hom b' = ((diagram R Ω).map (g₂ ≫ k)).hom 0 := by
    simp only [(diagram R Ω).map_comp, CommAlgCat.hom_comp, AlgHom.comp_apply, hg]
  rwa [map_zero] at h1

/-- The pointed étale colimit `algebra R Ω` of a Noetherian local ring preserves Krull dimension. -/
theorem ringKrullDim_algebra_eq [IsNoetherianRing R] :
    ringKrullDim (algebra R Ω) = ringKrullDim R := by
  set S := algebra R Ω
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal R) (maximalIdeal S)
  rw [← maximalIdeal_eq_map R Ω] at h
  let _ : Field (S ⧸ maximalIdeal S) := Ideal.Quotient.field (maximalIdeal S)
  have hq0 : ((maximalIdeal S).map (Ideal.Quotient.mk (maximalIdeal S))).height = 0 :=
    WithBot.coe_injective (by rw [Ideal.map_quotient_self, ← maximalIdeal_eq_bot,
      maximalIdeal_height_eq_ringKrullDim, ringKrullDim_eq_zero_of_field, WithBot.coe_zero])
  rw [hq0, add_zero] at h
  rw [← maximalIdeal_height_eq_ringKrullDim, ← maximalIdeal_height_eq_ringKrullDim, h]

/-- A Noetherian local ring `R` is Cohen–Macaulay iff `algebra R Ω` is Cohen–Macaulay. -/
theorem isCohenMacaulay_algebra_iff [IsNoetherianRing R] :
    Module.IsCohenMacaulay (algebra R Ω) (algebra R Ω) ↔ Module.IsCohenMacaulay R R := by
  set S := algebra R Ω
  rw [Module.isCohenMacaulay_self_iff_of_flat (R := R) (S := S), ← maximalIdeal_eq_map R Ω]
  let _ : Field (S ⧸ maximalIdeal S) := Ideal.Quotient.field (maximalIdeal S)
  exact and_iff_left ((Module.isCohenMacaulay_iff_isCohenMacaulay_of_surjective
    Ideal.Quotient.mk_surjective).mpr TauCeti.IsRegularLocalRing.isCohenMacaulay)

/-- A local ring `R` is reduced iff `algebra R Ω` is reduced. -/
theorem isReduced_algebra_iff : IsReduced (algebra R Ω) ↔ IsReduced R := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ⟨fun x ⟨n, hxn⟩ ↦ ?_⟩⟩
  · have : Module.FaithfullyFlat R (algebra R Ω) := .of_flat_of_isLocalHom
    exact isReduced_of_injective _ (FaithfulSMul.algebraMap_injective R (algebra R Ω))
  · obtain ⟨B, b, rfl⟩ := exists_stage_eq R Ω x
    obtain ⟨C, f, hf⟩ := exists_refinement_eq_zero R Ω
      (show stage R Ω B (b ^ n) = 0 by simpa only [map_pow] using hxn)
    have : Algebra.Etale R C.obj.left := Neighbourhood.etale R Ω C
    have : IsReduced C.obj.left := TauCeti.isReduced_of_smooth R C.obj.left
    rw [← stage_hom_apply R Ω f b,
      IsReduced.eq_zero (f.hom.left.hom b) ⟨n, by simpa only [map_pow] using hf⟩, map_zero]

omit [IsLocalRing R] [IsLocalHom (algebraMap R Ω)] in
private theorem isDomain_algebra_of_isNormal [IsDomain R] [IsIntegrallyClosed R] :
    IsDomain (algebra R Ω) := by
  have : NoZeroDivisors (algebra R Ω) := ⟨fun {x y} hxy ↦ by
    obtain ⟨B, v, hv⟩ := exists_stage_family R Ω (fun b : Bool ↦ if b then x else y)
    have hvt : stage R Ω B (v true) = x := by simpa using hv true
    have hvf : stage R Ω B (v false) = y := by simpa using hv false
    obtain ⟨C, f, hf⟩ := exists_refinement_eq_zero R Ω
      (show stage R Ω B (v true * v false) = 0 by rw [map_mul, hvt, hvf, hxy])
    set a := f.hom.left.hom (v true); set b := f.hom.left.hom (v false)
    have : Algebra.Etale R C.obj.left := Neighbourhood.etale R Ω C
    let q := RingHom.ker C.point.toRingHom; have : q.IsPrime := RingHom.ker_isPrime _
    have : IsDomain (Localization.AtPrime q) :=
      TauCeti.Algebra.Etale.isDomain_localization_atPrime_of_isIntegrallyClosed R q
    have hkill : ∀ (z : C.obj.left) (w : algebra R Ω), stage R Ω C z = w →
        algebraMap C.obj.left (Localization.AtPrime q) z = 0 → w = 0 := fun z w hzw hz0 ↦ by
      obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl _ z).mp hz0
      exact (isUnit_stage_of_isUnit_point R Ω C s.1
        (isUnit_iff_ne_zero.mpr s.2)).mul_right_eq_zero.mp (by rw [← hzw, ← map_mul, hs, map_zero])
    exact (mul_eq_zero.mp (by rw [← map_mul, show a * b = 0 by simpa only [map_mul] using hf,
      map_zero] : algebraMap _ (Localization.AtPrime q) a * algebraMap _ _ b = 0)).imp
      (hkill a x ((stage_hom_apply R Ω f (v true)).trans hvt))
      (hkill b y ((stage_hom_apply R Ω f (v false)).trans hvf))⟩
  exact NoZeroDivisors.to_isDomain _

private theorem aeval_div_mul_pow_eq_sum {A K : Type u} [CommRing A] [Field K] [Algebra A K]
    {a b : A} (hb : algebraMap A K b ≠ 0) (P : Polynomial A) :
    Polynomial.aeval (algebraMap A K a / algebraMap A K b) P * (algebraMap A K b) ^ P.natDegree =
      algebraMap A K (∑ i ∈ Finset.range (P.natDegree + 1),
        P.coeff i * a ^ i * b ^ (P.natDegree - i)) := by
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hs : (algebraMap A K b) ^ P.natDegree =
      (algebraMap A K b) ^ (P.natDegree - i) * (algebraMap A K b) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  rw [Algebra.smul_def, div_pow, hs, map_mul, map_mul, map_pow, map_pow]; field_simp [hb]

omit [IsLocalRing R] [IsLocalHom (algebraMap R Ω)] in
private theorem isIntegrallyClosed_algebra_of_isNormal [IsDomain R] [IsIntegrallyClosed R] :
    IsIntegrallyClosed (algebra R Ω) := by
  have : IsDomain (algebra R Ω) := isDomain_algebra_of_isNormal R Ω
  refine (isIntegrallyClosed_iff (FractionRing (algebra R Ω))).mpr fun {u} ⟨P, hPmonic, hPu⟩ ↦ ?_
  obtain ⟨x, y, hy, hu_eq⟩ := IsFractionRing.div_surjective (A := algebra R Ω) u
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy; set n := P.natDegree
  have hynz : algebraMap (algebra R Ω) (FractionRing (algebra R Ω)) y ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hy0
  have hhom : ∑ i ∈ Finset.range (n + 1), P.coeff i * x ^ i * y ^ (n - i) = 0 :=
    IsFractionRing.injective (algebra R Ω) (FractionRing (algebra R Ω)) <| by
      rw [← aeval_div_mul_pow_eq_sum hynz P, hu_eq, Polynomial.aeval_def, hPu, zero_mul, map_zero]
  let idx : Fin (n + 1) ⊕ Bool → algebra R Ω :=
    Sum.elim (fun i ↦ P.coeff i) (fun b ↦ if b then x else y)
  obtain ⟨B, v, hv⟩ := exists_stage_family R Ω idx
  obtain ⟨C₁, f₁, hf₁⟩ := exists_refinement_eq_zero R Ω
    (show stage R Ω B (v (Sum.inl ⟨n, Nat.lt_succ_self n⟩) - 1) = 0 by
      rw [map_sub, map_one, hv]; simpa [idx, n] using sub_eq_zero.mpr hPmonic.leadingCoeff)
  set rel₁ := ∑ i : Fin (n + 1), f₁.hom.left.hom (v (Sum.inl i)) *
    f₁.hom.left.hom (v (Sum.inr true)) ^ (i : ℕ) * f₁.hom.left.hom (v (Sum.inr false)) ^ (n - i)
  obtain ⟨C', f₂, hf₂⟩ := exists_refinement_eq_zero R Ω (show stage R Ω C₁ rel₁ = 0 by
    simpa [rel₁, map_sum, map_mul, map_pow, stage_hom_apply, hv, idx] using
      (Fin.sum_univ_eq_sum_range (fun k ↦ P.coeff k * x ^ k * y ^ (n - k)) (n + 1)).trans hhom)
  set φ := (f₁ ≫ f₂).hom.left.hom; set c : Fin (n + 1) → C'.obj.left := fun i ↦ φ (v (Sum.inl i))
  set a := φ (v (Sum.inr true)); set b := φ (v (Sum.inr false))
  have hc_lead : c ⟨n, Nat.lt_succ_self n⟩ = 1 := by
    have h0 : φ (v (Sum.inl ⟨n, Nat.lt_succ_self n⟩) - 1) = 0 := by
      change f₂.hom.left.hom (f₁.hom.left.hom _) = 0; rw [hf₁, map_zero]
    rwa [map_sub, map_one, sub_eq_zero] at h0
  have hrelC : ∑ i : Fin (n + 1), c i * a ^ (i : ℕ) * b ^ (n - i) = 0 := by
    simpa [rel₁, φ, c, a, b, map_sum, map_mul, map_pow] using hf₂
  have ha_st : stage R Ω C' a = x := by rw [stage_hom_apply, hv (Sum.inr true)]; rfl
  have hb_st : stage R Ω C' b = y := by rw [stage_hom_apply, hv (Sum.inr false)]; rfl
  have : Algebra.Etale R C'.obj.left := Neighbourhood.etale R Ω C'
  let q := RingHom.ker C'.point.toRingHom; have : q.IsPrime := RingHom.ker_isPrime _
  let L := Localization.AtPrime q
  have : IsDomain L :=
    TauCeti.Algebra.Etale.isDomain_localization_atPrime_of_isIntegrallyClosed R q
  have : IsIntegrallyClosed L :=
    TauCeti.Algebra.Etale.isIntegrallyClosed_localization_atPrime_of_isIntegrallyClosed R q
  set ιL : C'.obj.left →+* L := algebraMap C'.obj.left L
  have hbL0 : ιL b ≠ 0 := fun hbL ↦ by
    obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl L b).mp hbL
    exact hy0 ((isUnit_stage_of_isUnit_point R Ω C' s.1
      (isUnit_iff_ne_zero.mpr s.2)).mul_right_eq_zero.mp (by rw [← hb_st, ← map_mul, hs, map_zero]))
  let Q : Polynomial L := ∑ i : Fin (n + 1), Polynomial.C (ιL (c i)) * Polynomial.X ^ (i : ℕ)
  have hQcoeff : ∀ i : Fin (n + 1), Q.coeff (i : ℕ) = ιL (c i) := fun i ↦ by
    change (Polynomial.lcoeff L (i : ℕ)) Q = ιL (c i)
    rw [map_sum, Finset.sum_eq_single i (fun j _ hji ↦ by simp [Fin.val_ne_of_ne hji.symm])
      (by simp)]; simp
  have hQdeg_le : Q.natDegree ≤ n := Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
    (Polynomial.natDegree_C_mul_X_pow_le (ιL (c i)) (i : ℕ)).trans (Nat.lt_succ_iff.mp i.2)
  have hQcoeff_n : Q.coeff n = 1 := by simpa [hc_lead] using hQcoeff ⟨n, Nat.lt_succ_self n⟩
  have hQnatDeg : Q.natDegree = n :=
    le_antisymm hQdeg_le (Polynomial.le_natDegree_of_ne_zero (hQcoeff_n ▸ one_ne_zero))
  have hbF0 : algebraMap L (FractionRing L) (ιL b) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective L (FractionRing L))).mpr hbL0
  have hQvF : Polynomial.aeval (algebraMap L (FractionRing L) (ιL a) /
      algebraMap L (FractionRing L) (ιL b)) Q = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_right (pow_ne_zero Q.natDegree hbF0)
    rw [aeval_div_mul_pow_eq_sum hbF0 Q, hQnatDeg, ← Fin.sum_univ_eq_sum_range,
      show ∑ i : Fin (n + 1), Q.coeff (i : ℕ) * ιL a ^ (i : ℕ) * ιL b ^ (n - (i : ℕ)) = 0 by
        simpa only [hQcoeff, map_sum, map_mul, map_pow, map_zero] using congrArg ιL hrelC, map_zero]
  obtain ⟨z, hz⟩ := (isIntegrallyClosed_iff (FractionRing L)).mp inferInstance
    ⟨Q, Polynomial.monic_of_natDegree_le_of_coeff_eq_one n hQdeg_le hQcoeff_n, hQvF⟩
  have hzb : z * ιL b = ιL a :=
    IsFractionRing.injective L (FractionRing L) (by rw [map_mul, hz, div_mul_cancel₀ _ hbF0])
  obtain ⟨⟨d, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl z
  obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists q.primeCompl L).mp (show ιL (d * b) = ιL (s.1 * a)
    by have := congrArg (· * ιL s.1) hzb
       rw [mul_right_comm, IsLocalization.mk'_spec, mul_comm (ιL a)] at this
       simpa only [map_mul] using this)
  have hdb_eq : stage R Ω C' d * y = stage R Ω C' s.1 * x := by
    have hstage := congrArg (stage R Ω C') ht; simp only [map_mul, ha_st, hb_st] at hstage
    exact (isUnit_stage_of_isUnit_point R Ω C' t.1 (isUnit_iff_ne_zero.mpr t.2)).mul_left_cancel
      hstage
  obtain ⟨us, hus⟩ := isUnit_stage_of_isUnit_point R Ω C' s.1 (isUnit_iff_ne_zero.mpr s.2)
  refine ⟨us⁻¹.val * stage R Ω C' d, ?_⟩
  rw [← hu_eq, eq_div_iff hynz, ← map_mul]; congr 1
  rw [mul_assoc, hdb_eq, ← mul_assoc, ← hus, Units.inv_mul, one_mul]

/-- A local ring `R` is a normal domain iff `algebra R Ω` is a normal domain. -/
theorem isDomain_and_isIntegrallyClosed_algebra_iff :
    (IsDomain (algebra R Ω) ∧ IsIntegrallyClosed (algebra R Ω)) ↔
      (IsDomain R ∧ IsIntegrallyClosed R) := by
  refine ⟨fun ⟨_, _⟩ ↦ ?_, fun ⟨_, _⟩ ↦
    ⟨isDomain_algebra_of_isNormal R Ω, isIntegrallyClosed_algebra_of_isNormal R Ω⟩⟩
  have : Module.FaithfullyFlat R (algebra R Ω) := .of_flat_of_isLocalHom
  exact ⟨IsDomain.of_faithfulSMul R (algebra R Ω),
    TauCeti.IsIntegrallyClosed.of_faithfullyFlat R (algebra R Ω)⟩
end StrictHenselAscent
end TauCeti.StrictHenselization

namespace AlgebraicGeometry.Scheme
/-- A smooth surjective morphism onto a locally Noetherian scheme preserves and reflects CM. -/
theorem isCohenMacaulay_iff_of_smooth_surjective {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Smooth f] [IsLocallyNoetherian Y] (hf : Function.Surjective f) :
    X.IsCohenMacaulay ↔ Y.IsCohenMacaulay := by
  refine ⟨fun hX ↦ isCohenMacaulay_iff_forall_stalk.mpr ⟨inferInstance, fun y ↦ ?_⟩,
    fun _ ↦ IsCohenMacaulay.of_smooth f⟩
  obtain ⟨x, rfl⟩ := hf y
  let _ : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    f.isLocalHom_stalkMap_toAlgebra x
  have : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := Flat.stalkMap f x
  have : IsNoetherianRing (Y.presheaf.stalk (f x)) :=
    (f.isNoetherianRing_stalk_iff_of_flat_of_locallyOfFiniteType x).mpr inferInstance
  exact ((Module.isCohenMacaulay_self_iff_of_flat (R := Y.presheaf.stalk (f x))
    (S := X.presheaf.stalk x)).mp (hX.isCohenMacaulay_stalk x)).1
end AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry
/-- An étale surjective morphism `f : X ⟶ Y` preserves and reflects normality of schemes. -/
theorem isNormalScheme_iff_of_etale_surjective {X Y : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.Etale f] (hf : Function.Surjective f) :
    IsNormalScheme X ↔ IsNormalScheme Y := by
  rw [isNormalScheme_iff_forall_stalk, isNormalScheme_iff_forall_stalk]
  exact ⟨fun hX y ↦ let ⟨x, hx⟩ := hf y; hx ▸
      (f.isDomain_and_isIntegrallyClosed_stalk_iff_of_etale x).mpr (hX x),
    fun hY x ↦ (f.isDomain_and_isIntegrallyClosed_stalk_iff_of_etale x).mp (hY (f x))⟩
end TauCeti.AlgebraicGeometry

/-! ### 2. standard Lean axioms Canonical Singularity Definitions and API -/

namespace RingTheory
section TightClosureDefs
/-- The Frobenius bracket power `I^[q]` of an ideal `I`, generated by `q`-th powers. -/
@[expose] def frobeniusPowerIdeal {R : Type u} [CommSemiring R] (I : Ideal R) (q : ℕ) : Ideal R :=
  Ideal.span ((· ^ q) '' (I : Set R))

theorem frobeniusPowerIdeal_def {R : Type u} [CommSemiring R] (I : Ideal R) (q : ℕ) :
    frobeniusPowerIdeal I q = Ideal.span ((· ^ q) '' (I : Set R)) := rfl

/-- If `x ∈ I`, then `x ^ q` lies in the Frobenius bracket power `frobeniusPowerIdeal I q`. -/
theorem pow_mem_frobeniusPowerIdeal {R : Type u} [CommSemiring R] {I : Ideal R} {q : ℕ}
    {x : R} (hx : x ∈ I) : x ^ q ∈ frobeniusPowerIdeal I q := Ideal.subset_span ⟨x, hx, rfl⟩

@[simp] theorem frobeniusPowerIdeal_bot {R : Type u} [CommSemiring R] {q : ℕ} (hq : q ≠ 0) :
    frobeniusPowerIdeal (⊥ : Ideal R) q = ⊥ := by simp [frobeniusPowerIdeal_def, zero_pow hq]

/-- An ideal `I` of a commutative ring `R` of prime characteristic `p` is **tightly closed**. -/
def IsTightlyClosed {R : Type u} [CommRing R] (I : Ideal R) (p : ℕ) : Prop :=
  p.Prime ∧ (p : R) = 0 ∧ ∀ x : R, (∃ (c : R) (e₀ : ℕ), (∀ q ∈ minimalPrimes R, c ∉ q) ∧
    ∀ e ≥ e₀, c * x ^ (p ^ e) ∈ frobeniusPowerIdeal I (p ^ e)) → x ∈ I

@[simp, grind =] theorem isTightlyClosed_iff {R : Type u} [CommRing R] (I : Ideal R) (p : ℕ) :
    IsTightlyClosed I p ↔ p.Prime ∧ (p : R) = 0 ∧ ∀ x : R, (∃ (c : R) (e₀ : ℕ),
      (∀ q ∈ minimalPrimes R, c ∉ q) ∧
      ∀ e ≥ e₀, c * x ^ (p ^ e) ∈ frobeniusPowerIdeal I (p ^ e)) → x ∈ I := Iff.rfl

private theorem isNoetherianRing_of_isField {R : Type u} [CommRing R] (hR : IsField R) :
    IsNoetherianRing R := ⟨fun I ↦ by
  by_cases hI : I = ⊥
  · exact ⟨∅, by simp [hI]⟩
  · obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨y, hxy⟩ := hR.mul_inv_cancel hx0
    exact ⟨{1}, by rw [Finset.coe_singleton, Ideal.submodule_span_eq, Ideal.span_singleton_one,
      Ideal.eq_top_of_isUnit_mem (I : Ideal R) (hxy ▸ mul_comm y x ▸ I.smul_mem y hxI)
        isUnit_one]⟩⟩

/-- Every ideal of a ring satisfying `IsField R` in characteristic `p` is tightly closed. -/
theorem isTightlyClosed_of_isField {R : Type u} [CommRing R] (hR : IsField R) (I : Ideal R)
    {p : ℕ} [hp : Fact p.Prime] (hchar : (p : R) = 0) : IsTightlyClosed I p := by
  have : IsDomain R := hR.isDomain
  refine ⟨hp.out, hchar, fun x ⟨c, e₀, hc, hpow⟩ ↦ ?_⟩
  have hc0 : c ≠ 0 := fun h ↦ hc ⊥
    (by rw [minimalPrimes_eq_minimals]; exact ⟨Ideal.isPrime_bot, fun _ _ _ ↦ bot_le⟩) (by simp [h])
  by_cases hI : I = ⊥
  · subst hI; have hmem := hpow e₀ le_rfl
    rw [frobeniusPowerIdeal_bot (pow_ne_zero e₀ hp.out.ne_zero), Ideal.mem_bot] at hmem
    exact Ideal.mem_bot.mpr (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hmem).resolve_left hc0))
  · obtain ⟨z, hzI, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨w, hzw⟩ := hR.mul_inv_cancel hz0
    exact (Ideal.eq_top_of_isUnit_mem I (hzw ▸ I.mul_mem_right w hzI) isUnit_one).symm ▸
      Submodule.mem_top

/-- Every ideal of a field of prime characteristic `p` is tightly closed. -/
theorem isTightlyClosed_field (k : Type u) [Field k] (I : Ideal k) (p : ℕ)
    [Fact p.Prime] [CharP k p] : IsTightlyClosed I p :=
  isTightlyClosed_of_isField (Field.toIsField k) I (CharP.cast_eq_zero k p)

/-- An ideal `I` of a local ring `R` is a **parameter ideal**. -/
def IsParameterIdeal (R : Type u) [CommRing R] [IsLocalRing R] (I : Ideal R) : Prop :=
  I ≠ ⊤ ∧ ∃ (d : ℕ) (s : Fin d → R), (d : WithBot ℕ∞) = ringKrullDim R ∧
    Ideal.span (Set.range s) = I ∧ IsLocalRing.maximalIdeal R ≤ I.radical

@[simp, grind =] theorem isParameterIdeal_iff (R : Type u) [CommRing R] [IsLocalRing R]
    (I : Ideal R) : IsParameterIdeal R I ↔ I ≠ ⊤ ∧ ∃ (d : ℕ) (s : Fin d → R),
      (d : WithBot ℕ∞) = ringKrullDim R ∧ Ideal.span (Set.range s) = I ∧
      IsLocalRing.maximalIdeal R ≤ I.radical := Iff.rfl

/-- In a zero-dimensional local ring, the zero ideal is a parameter ideal. -/
theorem isParameterIdeal_bot_of_ringKrullDim_eq_zero {R : Type u} [CommRing R] [IsLocalRing R]
    (hdim : ringKrullDim R = 0) : IsParameterIdeal R ⊥ := by
  refine ⟨bot_ne_top, 0, Fin.elim0, by simpa using hdim.symm, by simp, ?_⟩
  have : Ring.KrullDimLE 0 R := ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr hdim
  rw [Ideal.radical_eq_sInf]
  exact le_sInf fun P ⟨_, hP⟩ ↦
    (IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_iff_isPrime.mpr hP)).ge

/-- A local ring `R` is **$F$-rational** at a prime `p`. -/
def IsFRationalLocalRing (R : Type u) [CommRing R] [IsLocalRing R] (p : ℕ) : Prop :=
  p.Prime ∧ IsNoetherianRing R ∧ (p : R) = 0 ∧
    ∀ I : Ideal R, IsParameterIdeal R I → IsTightlyClosed I p

@[simp, grind =] theorem isFRationalLocalRing_iff (R : Type u) [CommRing R] [IsLocalRing R]
    (p : ℕ) : IsFRationalLocalRing R p ↔ p.Prime ∧ IsNoetherianRing R ∧ (p : R) = 0 ∧
      ∀ I : Ideal R, IsParameterIdeal R I → IsTightlyClosed I p := Iff.rfl

/-- Every local ring satisfying `IsField R` in characteristic `p` is $F$-rational. -/
theorem isFRationalLocalRing_of_isField {R : Type u} [CommRing R] [IsLocalRing R] (hR : IsField R)
    {p : ℕ} [hp : Fact p.Prime] (hchar : (p : R) = 0) : IsFRationalLocalRing R p :=
  ⟨hp.out, isNoetherianRing_of_isField hR, hchar, fun I _ ↦ isTightlyClosed_of_isField hR I hchar⟩

/-- Every field of prime characteristic `p` is an $F$-rational local ring. -/
theorem isFRationalLocalRing_field (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    IsFRationalLocalRing k p :=
  isFRationalLocalRing_of_isField (Field.toIsField k) (CharP.cast_eq_zero k p)

/-- A commutative ring `R` is **strongly $F$-regular** at a prime `p`. -/
def IsStronglyFRegularLocalRing (R : Type u) [CommRing R] (p : ℕ) : Prop :=
  p.Prime ∧ IsNoetherianRing R ∧ (p : R) = 0 ∧ ∀ c : R, (∀ q ∈ minimalPrimes R, c ∉ q) →
    ∃ (e : ℕ) (φ : R →+ R), 0 < e ∧ (∀ r s : R, φ (r ^ (p ^ e) * s) = r * φ s) ∧ φ c = 1

@[simp, grind =] theorem isStronglyFRegularLocalRing_iff (R : Type u) [CommRing R]
    (p : ℕ) : IsStronglyFRegularLocalRing R p ↔ p.Prime ∧ IsNoetherianRing R ∧ (p : R) = 0 ∧
      ∀ c : R, (∀ q ∈ minimalPrimes R, c ∉ q) →
        ∃ (e : ℕ) (φ : R →+ R), 0 < e ∧ (∀ r s : R, φ (r ^ (p ^ e) * s) = r * φ s) ∧ φ c = 1 :=
  Iff.rfl

private theorem exists_addMonoidHom_smul_apply_eq_one {K V : Type u} [Field K] [AddCommGroup V]
    [Module K V] {c : V} (hc : c ≠ 0) :
    ∃ φ : V →+ K, (∀ r : K, ∀ v : V, φ (r • v) = r * φ v) ∧ φ c = 1 := by
  let f : K →ₗ[K] V := LinearMap.toSpanSingleton K V c
  have hf : Function.Injective f := fun a b hab ↦
    sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, sub_eq_zero]; exact hab)).resolve_right hc)
  obtain ⟨ψ, hψ⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  exact ⟨ψ.toAddMonoidHom, fun r v ↦ ψ.map_smul r v, by simpa [f] using LinearMap.congr_fun hψ 1⟩

/-- Every ring satisfying `IsField R` in characteristic `p` is strongly $F$-regular. -/
theorem isStronglyFRegularLocalRing_of_isField {R : Type u} [CommRing R]
    (hR : IsField R) {p : ℕ} [hp : Fact p.Prime] (hchar : (p : R) = 0) :
    IsStronglyFRegularLocalRing R p := by
  have : IsDomain R := hR.isDomain
  have : CharP R p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hchar
  refine ⟨hp.out, isNoetherianRing_of_isField hR, hchar, fun c hc ↦ ?_⟩
  have hc0 : c ≠ 0 := fun h ↦ hc ⊥
    (by rw [minimalPrimes_eq_minimals]; exact ⟨Ideal.isPrime_bot, fun _ _ _ ↦ bot_le⟩) (by simp [h])
  obtain ⟨φ, hφ, hφc⟩ := @exists_addMonoidHom_smul_apply_eq_one R R hR.toField _
    (Module.compHom R (frobenius R p)) c hc0
  exact ⟨1, φ, Nat.zero_lt_one, fun r s ↦ by rw [pow_one]; exact hφ r s, hφc⟩

/-- Every field of prime characteristic `p` is strongly $F$-regular. -/
theorem isStronglyFRegularLocalRing_field (k : Type u) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] : IsStronglyFRegularLocalRing k p :=
  isStronglyFRegularLocalRing_of_isField (Field.toIsField k) (CharP.cast_eq_zero k p)
end TightClosureDefs
end RingTheory

namespace AlgebraicGeometry.Scheme
section SchemeSingularityDefs
/-- The canonical structure-sheaf morphism `𝒪_Y ⟶ f_* 𝒪_X` associated to `f : X ⟶ Y`. -/
@[expose] noncomputable def Hom.pushforwardUnit {X Y : Scheme.{u}} (f : X ⟶ Y) :
    𝟙_ Y.Modules ⟶ (Scheme.Modules.pushforward f).obj (𝟙_ X.Modules) :=
  SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom

theorem Hom.pushforwardUnit_def {X Y : Scheme.{u}} (f : X ⟶ Y) :
    f.pushforwardUnit = SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom := rfl

theorem Hom.pushforwardUnit_val_app_apply {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opensᵒᵖ) (a : Y.ringCatSheaf.obj.obj U) :
    f.pushforwardUnit.val.app U a = f.toRingCatSheafHom.hom.app U a := rfl

/-- The structure-sheaf pushforward unit `𝒪_X ⟶ (𝟙 X)_* 𝒪_X` is an isomorphism. -/
theorem Hom.isIso_pushforwardUnit_id (X : Scheme.{u}) :
    IsIso (Scheme.Hom.pushforwardUnit (𝟙 X)) := by
  rw [← isIso_iff_of_reflects_iso _ (Scheme.Modules.toPresheaf X), NatTrans.isIso_iff_isIso_app]
  intro U; rw [ConcreteCategory.isIso_iff_bijective]; exact ⟨fun _ _ h ↦ h, fun b ↦ ⟨b, rfl⟩⟩

/-- A scheme `X` is **$F$-rational** at a prime `p`. -/
def IsFRational (X : Scheme.{u}) (p : ℕ) : Prop :=
  IsLocallyNoetherian X ∧ ∀ x : X, RingTheory.IsFRationalLocalRing (X.presheaf.stalk x) p

@[simp, grind =] theorem isFRational_iff (X : Scheme.{u}) (p : ℕ) :
    X.IsFRational p ↔ IsLocallyNoetherian X ∧
      ∀ x : X, RingTheory.IsFRationalLocalRing (X.presheaf.stalk x) p := Iff.rfl

/-- Every scheme over a field `k` of characteristic `p` has `(p : Γ(X, ⊤)) = 0`. -/
theorem natCast_top_eq_zero_of_over_field (k : Type u) [Field k] (p : ℕ) [CharP k p]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] : (p : Γ(X, ⊤)) = 0 := by
  have hk : (p : Γ(Spec (.of k), ⊤)) = 0 := Scheme.natCast_spec_eq_zero (CommRingCat.of k)
  simpa only [map_natCast, map_zero] using congrArg ((X ↘ Spec (.of k)).appTop) hk

/-- A scheme `X` over a field `k` of prime characteristic `p` is **globally $F$-regular** if it is
projective over `k`, integral, Frobenius-split, has strongly $F$-regular stalks, and for every
invertible sheaf `L` and nonzero section `s : 𝒪_X ⟶ L`, the composite
`𝒪_X ⟶ (F^e)_* 𝒪_X ⟶ (F^e)_* L` splits in `X.Modules` for some `e > 0`. -/
def IsGloballyFRegular (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] : Prop :=
  X.IsProjectiveOver k ∧ IsIntegral X ∧ X.IsFrobeniusSplit p ∧
    (∀ x : X, RingTheory.IsStronglyFRegularLocalRing (X.presheaf.stalk x) p) ∧
    ∀ (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (s : 𝟙_ X.Modules ⟶ L.obj), s ≠ 0 →
      ∃ (e : ℕ), 0 < e ∧ let F := X.iterateFrobenius p (natCast_top_eq_zero_of_over_field k p X) e
        ∃ r : (Scheme.Modules.pushforward F).obj L.obj ⟶ 𝟙_ X.Modules,
          F.pushforwardUnit ≫ (Scheme.Modules.pushforward F).map s ≫ r = 𝟙 _

@[simp, grind =] theorem isGloballyFRegular_iff (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (X : Scheme.{u}) [X.Over (Spec (.of k))] :
    X.IsGloballyFRegular k p ↔ X.IsProjectiveOver k ∧ IsIntegral X ∧ X.IsFrobeniusSplit p ∧
      (∀ x : X, RingTheory.IsStronglyFRegularLocalRing (X.presheaf.stalk x) p) ∧
      ∀ (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (s : 𝟙_ X.Modules ⟶ L.obj), s ≠ 0 →
        ∃ (e : ℕ), 0 < e ∧ let F := X.iterateFrobenius p (natCast_top_eq_zero_of_over_field k p X) e
          ∃ r : (Scheme.Modules.pushforward F).obj L.obj ⟶ 𝟙_ X.Modules,
            F.pushforwardUnit ≫ (Scheme.Modules.pushforward F).map s ≫ r = 𝟙 _ := Iff.rfl

/-- A scheme `X` over a field `k` has **rational singularities**. -/
def HasRationalSingularities (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] :
    Prop := TauCeti.AlgebraicGeometry.IsNormalScheme X ∧ IsLocallyNoetherian X ∧
  ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (f : Y ⟶ X), f.IsOver (Spec (.of k)) ∧
    Smooth (Y ↘ Spec (.of k)) ∧ TauCeti.AlgebraicGeometry.IsModification f ∧
    IsIso f.pushforwardUnit ∧ ∀ i : ℕ, IsZero ((f.higherDirectImage (i + 1)).obj (𝟙_ Y.Modules))

@[simp, grind =] theorem hasRationalSingularities_iff (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] : X.HasRationalSingularities k ↔
      TauCeti.AlgebraicGeometry.IsNormalScheme X ∧ IsLocallyNoetherian X ∧
      ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (f : Y ⟶ X), f.IsOver (Spec (.of k)) ∧
        Smooth (Y ↘ Spec (.of k)) ∧ TauCeti.AlgebraicGeometry.IsModification f ∧
        IsIso f.pushforwardUnit ∧
        ∀ i : ℕ, IsZero ((f.higherDirectImage (i + 1)).obj (𝟙_ Y.Modules)) := Iff.rfl

/-- Every stalk of a scheme locally of finite type over `k` is a quotient of a CM ring. -/
theorem exists_surjective_ringHom_isCohenMacaulay_stalk_of_locallyOfFiniteType
    (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (x : X) :
    ∃ (A : Type u) (_ : CommRing A) (_ : TauCeti.Ring.IsCohenMacaulay A)
      (π : A →+* X.presheaf.stalk x), Function.Surjective π := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  let _ : Algebra k Γ(X, U) :=
    ((ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appLE ⊤ U (fun _ _ ↦ trivial)).hom.toAlgebra
  have : Algebra.FiniteType k Γ(X, U) :=
    RingHom.FiniteType.comp (HasRingHomProperty.appLE @LocallyOfFiniteType (X ↘ Spec (.of k))
      inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ (fun _ _ ↦ trivial))
      (RingHom.FiniteType.comp_surjective (RingHom.FiniteType.id k)
        (ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm.surjective)
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := Γ(X, U))
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (s : Type u)
  let ψ : MvPolynomial (Fin n) k →ₐ[k] Γ(X, U) := MvPolynomial.aeval (fun i ↦ (e.symm i).1)
  have hψ : Function.Surjective ψ := fun r ↦ by
    have hr : r ∈ Algebra.adjoin k (s : Set Γ(X, U)) := hs.symm ▸ Algebra.mem_top
    rwa [← (Set.ext fun y ↦ ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e.symm i).2, fun hy ↦ ⟨e ⟨y, hy⟩, by simp⟩⟩ :
      Set.range (fun i : Fin n ↦ (e.symm i).1) = s), Algebra.adjoin_range_eq_range_aeval] at hr
  let p := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal; let P := p.comap ψ.toRingHom
  have : P.IsPrime := Ideal.IsPrime.comap ψ.toRingHom
  have : TauCeti.Ring.IsCohenMacaulay (MvPolynomial (Fin n) k) :=
    TauCeti.Ring.isCohenMacaulay_iff.mpr ⟨inferInstance, fun q _ ↦
      MvPolynomial.isCohenMacaulay_localization_atPrime
        (fun _ _ ↦ TauCeti.IsRegularLocalRing.isCohenMacaulay) q⟩
  let _ : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxU⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk x) p := hU.isLocalization_stalk ⟨x, hxU⟩
  have hle : P.primeCompl ≤ p.primeCompl.comap ψ.toRingHom := fun _ ht ↦ ht
  refine ⟨Localization.AtPrime P, inferInstance,
    TauCeti.Ring.IsCohenMacaulay.localization P.primeCompl,
    IsLocalization.map (M := P.primeCompl) (T := p.primeCompl) (X.presheaf.stalk x) ψ.toRingHom hle,
    fun y ↦ ?_⟩
  obtain ⟨⟨a, t⟩, hy⟩ := IsLocalization.mk'_surjective p.primeCompl y
  obtain ⟨a', rfl⟩ := hψ a; obtain ⟨t', ht'⟩ := hψ t.1
  refine ⟨IsLocalization.mk' (Localization.AtPrime P) a'
    (⟨t', fun h ↦ t.2 (ht' ▸ h)⟩ : P.primeCompl), ?_⟩
  rw [IsLocalization.map_mk', ← hy]; congr 1; exact Subtype.ext ht'
end SchemeSingularityDefs
end AlgebraicGeometry.Scheme

/-! ### 3. Canonical Missing-Pillar Megatheorems -/

namespace RingTheory

private theorem frobeniusPowerIdeal_eq_frobeniusBracketPow {R : Type u} [CommRing R]
    (I : Ideal R) (p e : ℕ) [ExpChar R p] :
    frobeniusPowerIdeal I (p ^ e) = I.frobeniusBracketPow p e := by
  rw [frobeniusPowerIdeal_def, Ideal.frobeniusBracketPow_def, Ideal.map]
  congr 1

private theorem isTightlyClosed_iff_ideal {R : Type u} [CommRing R] (I : Ideal R)
    (p : ℕ) [hp : Fact p.Prime] [CharP R p] [ExpChar R p] :
    IsTightlyClosed I p ↔ I.IsTightlyClosed p := by
  rw [isTightlyClosed_iff, Ideal.isTightlyClosed_iff]
  refine ⟨fun ⟨_, _, h⟩ x ⟨c, hc, e₀, hpow⟩ ↦ h x ⟨c, e₀,
      Ring.mem_minimalPrimeCompl_iff.mp hc, fun e he ↦
        (frobeniusPowerIdeal_eq_frobeniusBracketPow I p e).symm ▸ hpow e he⟩,
    fun h ↦ ⟨hp.out, CharP.cast_eq_zero R p, fun x ⟨c, e₀, hc, hpow⟩ ↦ h x
      ⟨c, Ring.mem_minimalPrimeCompl_iff.mpr hc, e₀, fun e he ↦
        (frobeniusPowerIdeal_eq_frobeniusBracketPow I p e) ▸ hpow e he⟩⟩⟩

private theorem isParameterIdeal_iff_exists_isListSystemOfParameters
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (I : Ideal R) :
    IsParameterIdeal R I ↔ ∃ xs : List R,
      IsLocalRing.IsListSystemOfParameters R xs ∧ Ideal.ofList xs = I := by
  rw [isParameterIdeal_iff]
  refine ⟨fun ⟨hI_ne, d, s, hdim, hspan, hrad⟩ ↦ ?_, fun ⟨xs, hxs, hof⟩ ↦ ?_⟩
  · have hof : Ideal.ofList (List.ofFn s) = I := by
      rw [← hspan, Ideal.ofList]
      congr 1
      ext x
      simp [List.mem_ofFn]
    refine ⟨List.ofFn s, ?_, hof⟩
    rw [IsLocalRing.isListSystemOfParameters_iff_ofList]
    refine ⟨inferInstance, le_antisymm ?_ (hof.symm ▸ hrad), by rw [List.length_ofFn, hdim]⟩
    rw [hof, ← (IsLocalRing.maximalIdeal.isMaximal R).isPrime.radical]
    exact Ideal.radical_mono (IsLocalRing.le_maximalIdeal hI_ne)
  · refine ⟨fun htop ↦ (IsLocalRing.maximalIdeal.isMaximal R).ne_top
        (by rw [← hxs.radical_ofList_eq_maximalIdeal, hof, htop, Ideal.radical_top]),
      xs.length, xs.get, hxs.length_eq_ringKrullDim, ?_,
      (hof ▸ hxs.radical_ofList_eq_maximalIdeal).ge⟩
    rw [← hof, Ideal.ofList]
    congr 1
    ext x
    simp [List.mem_iff_get]

private theorem isFRationalLocalRing_iff_isFRationalLocal
    {R : Type u} [CommRing R] [IsLocalRing R] (p : ℕ) [hp : Fact p.Prime] [CharP R p] :
    IsFRationalLocalRing R p ↔ IsFRationalLocal R p := by
  have : ExpChar R p := .prime hp.out
  rw [isFRationalLocalRing_iff]
  refine ⟨fun ⟨_, hN, _, hparam⟩ ↦ ⟨hN, fun xs hxs ↦ ?_⟩, fun hFR ↦ ?_⟩
  · exact (isTightlyClosed_iff_ideal (Ideal.ofList xs) p).mp
      (hparam (Ideal.ofList xs)
        ((isParameterIdeal_iff_exists_isListSystemOfParameters _).mpr ⟨xs, hxs, rfl⟩))
  · have : IsNoetherianRing R := hFR.isNoetherianRing
    refine ⟨hp.out, this, CharP.cast_eq_zero R p, fun I hI ↦ ?_⟩
    obtain ⟨xs, hxs, rfl⟩ := (isParameterIdeal_iff_exists_isListSystemOfParameters I).mp hI
    exact (isTightlyClosed_iff_ideal (Ideal.ofList xs) p).mpr
      (hFR.isTightlyClosed_of_isListSystemOfParameters hxs)

/-- **Hochster–Huneke and Vélez Theorem on $F$-Rational Rings and Smooth Base Change**
(Hochster–Huneke 1990/1994, *Trans. Amer. Math. Soc.* 346, Thms. 4.2 & 6.27; Vélez 1995,
*J. Algebra* 172, Thm. 3.1). -/
theorem velez_hochster_huneke_fRational (p : ℕ) [Fact p.Prime] :
    (∀ (R : Type u) [CommRing R] [IsLocalRing R],
      IsFRationalLocalRing R p → IsDomain R ∧ IsIntegrallyClosed R) ∧
    (∀ (R : Type u) [CommRing R] [IsLocalRing R],
      IsFRationalLocalRing R p →
        (∃ (A : Type u) (_ : CommRing A) (_ : TauCeti.Ring.IsCohenMacaulay A)
          (π : A →+* R), Function.Surjective π) →
        Module.IsCohenMacaulay R R) ∧
    (∀ {k : Type u} [Field k] [CharP k p] {X Y : AlgebraicGeometry.Scheme.{u}}
        [AlgebraicGeometry.Scheme.Over X (AlgebraicGeometry.Spec (.of k))]
        [AlgebraicGeometry.Scheme.Over Y (AlgebraicGeometry.Spec (.of k))]
        [AlgebraicGeometry.LocallyOfFiniteType (Y ↘ AlgebraicGeometry.Spec (.of k))]
        (f : X ⟶ Y) [f.IsOver (AlgebraicGeometry.Spec (.of k))] [AlgebraicGeometry.Smooth f],
      (Y.IsFRational p → X.IsFRational p) ∧
        (Function.Surjective f → (X.IsFRational p ↔ Y.IsFRational p))) := by
  refine ⟨fun R _ _ hR ↦ ?_, fun R _ _ hR hquot ↦ ?_, fun {k} _ _ {X Y} _ _ _ f _ _ ↦ ?_⟩
  · have : CharP R p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hR.2.2.1
    have hFR : IsFRationalLocal R p := (isFRationalLocalRing_iff_isFRationalLocal p).mp hR
    exact ⟨hFR.isDomain, hFR.isIntegrallyClosed⟩
  · have : CharP R p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hR.2.2.1
    have hFR : IsFRationalLocal R p := (isFRationalLocalRing_iff_isFRationalLocal p).mp hR
    exact hFR.isCohenMacaulay_of_surjective_isCohenMacaulay hquot
  · open AlgebraicGeometry in
    have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
    have : AlgebraicGeometry.IsLocallyNoetherian X :=
      AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian f
    have hcharX : ∀ x : X, CharP (X.presheaf.stalk x) p := fun x ↦ by
      have h0 : (p : X.presheaf.stalk x) = 0 := by
        simpa only [map_natCast, map_zero] using
          congrArg (X.presheaf.germ ⊤ x trivial)
            (AlgebraicGeometry.Scheme.natCast_top_eq_zero_of_over_field k p X)
      exact (CharP.charP_iff_prime_eq_zero Fact.out).mpr h0
    have hcharY : ∀ y : Y, CharP (Y.presheaf.stalk y) p := fun y ↦ by
      have h0 : (p : Y.presheaf.stalk y) = 0 := by
        simpa only [map_natCast, map_zero] using
          congrArg (Y.presheaf.germ ⊤ y trivial)
            (AlgebraicGeometry.Scheme.natCast_top_eq_zero_of_over_field k p Y)
      exact (CharP.charP_iff_prime_eq_zero Fact.out).mpr h0
    have hascent : Y.IsFRational p → X.IsFRational p := fun hY ↦
      ⟨inferInstance, fun x ↦ by
        have := hcharX x
        have := hcharY (f x)
        have hY_fr : IsFRationalLocal (Y.presheaf.stalk (f x)) p :=
          (isFRationalLocalRing_iff_isFRationalLocal p).mp (hY.2 (f x))
        open AlgebraicGeometry.Scheme in
        have hquot :=
          exists_surjective_ringHom_isCohenMacaulay_stalk_of_locallyOfFiniteType k Y (f x)
        have hCM : Module.IsCohenMacaulay (Y.presheaf.stalk (f x)) (Y.presheaf.stalk (f x)) :=
          hY_fr.isCohenMacaulay_of_surjective_isCohenMacaulay hquot
        exact (isFRationalLocalRing_iff_isFRationalLocal p).mpr
          (isFRationalLocal_stalk_of_smooth f x hY_fr hCM)⟩
    refine ⟨hascent, fun hf ↦ ⟨fun hX ↦ ⟨inferInstance, fun y ↦ ?_⟩, hascent⟩⟩
    obtain ⟨x, rfl⟩ := hf y
    have := hcharX x
    have := hcharY (f x)
    let _ : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
    have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
      f.isLocalHom_stalkMap_toAlgebra x
    have : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
      AlgebraicGeometry.Flat.stalkMap f x
    have hX_fr : IsFRationalLocal (X.presheaf.stalk x) p :=
      (isFRationalLocalRing_iff_isFRationalLocal p).mp (hX.2 x)
    exact (isFRationalLocalRing_iff_isFRationalLocal p).mpr hX_fr.of_flat_localHom
end RingTheory

namespace AlgebraicGeometry

private theorem isTightlyClosed_of_isStronglyFRegularLocalRing {R : Type u} [CommRing R] {p : ℕ}
    (hreg : RingTheory.IsStronglyFRegularLocalRing R p) (I : Ideal R) :
    RingTheory.IsTightlyClosed I p := by
  obtain ⟨hp, _, hchar, hsplit⟩ := hreg
  refine ⟨hp, hchar, fun a ⟨c, e₀, hc, hpow⟩ ↦ ?_⟩
  obtain ⟨e, φ, -, hφ, hφc⟩ := hsplit c hc
  obtain ⟨e₁, ψ, he₁, hψ, hψ1⟩ := hsplit 1 fun q hq ↦
    (Ideal.ne_top_iff_one q).mp hq.1.1.ne_top
  let Φ : ℕ → (R →+ R) := Nat.rec φ fun _ ih ↦ ψ.comp ih
  have hΦc : ∀ m : ℕ, Φ m c = 1 := by
    intro m
    induction m with
    | zero => exact hφc
    | succ m ih => change ψ (Φ m c) = 1; rw [ih, hψ1]
  have hΦmul : ∀ (m : ℕ) (r s : R), Φ m (r ^ (p ^ (e + m * e₁)) * s) = r * Φ m s := by
    intro m
    induction m with
    | zero => simpa [Φ] using hφ
    | succ m ih =>
      intro r s
      change ψ (Φ m (r ^ (p ^ (e + (m + 1) * e₁)) * s)) = r * ψ (Φ m s)
      have hexp : p ^ (e + (m + 1) * e₁) = p ^ e₁ * p ^ (e + m * e₁) := by
        rw [← pow_add]; congr 1; ring
      rw [hexp, pow_mul, ih (r ^ (p ^ e₁)) s, hψ]
  have hΦmem : ∀ (m : ℕ) (z : R),
      z ∈ RingTheory.frobeniusPowerIdeal I (p ^ (e + m * e₁)) → Φ m z ∈ I := by
    intro m z hz
    let J : Ideal R :=
      { carrier := {y : R | ∀ s : R, Φ m (y * s) ∈ I}
        add_mem' := fun {x y} hx hy s ↦ by
          rw [add_mul, map_add]; exact I.add_mem (hx s) (hy s)
        zero_mem' := fun s ↦ by rw [zero_mul, map_zero]; exact I.zero_mem
        smul_mem' := fun r {y} hy s ↦ by
          change Φ m ((r * y) * s) ∈ I
          rw [mul_assoc, mul_left_comm]
          exact hy (r * s) }
    have hle : RingTheory.frobeniusPowerIdeal I (p ^ (e + m * e₁)) ≤ J := by
      rw [RingTheory.frobeniusPowerIdeal_def, Ideal.span_le]
      rintro _ ⟨x, hxI, rfl⟩ s
      change Φ m (x ^ (p ^ (e + m * e₁)) * s) ∈ I
      rw [hΦmul m x s]
      exact I.mul_mem_right _ hxI
    simpa only [mul_one] using hle hz 1
  have hE : e₀ ≤ e + e₀ * e₁ := by
    have : e₀ * 1 ≤ e₀ * e₁ := Nat.mul_le_mul_left e₀ he₁
    omega
  have hz : a ^ (p ^ (e + e₀ * e₁)) * c ∈ RingTheory.frobeniusPowerIdeal I (p ^ (e + e₀ * e₁)) := by
    rw [mul_comm (a ^ _)]; exact hpow (e + e₀ * e₁) hE
  have ha : Φ e₀ (a ^ (p ^ (e + e₀ * e₁)) * c) = a := by
    rw [hΦmul e₀ a c, hΦc e₀, mul_one]
  exact ha ▸ hΦmem e₀ _ hz

private theorem isFRational_of_isGloballyFRegular (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (X : Scheme.{u}) [Scheme.Over X (Spec (.of k))] (hX : X.IsGloballyFRegular k p) :
    X.IsFRational p := by
  have _ : X.IsProjectiveOver k := hX.1
  have _ : IsLocallyNoetherian (Spec (.of k)) := isLocallyNoetherian_Spec.mpr inferInstance
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  refine ⟨inferInstance, fun x ↦ ?_⟩
  -- At any point x, local strong F-regularity guarantees every ideal I
  -- equals its tight closure via iterating p-power splittings.
  -- Hence every stalk of X is F-rational locally; thus X itself is an F-rational scheme.
  have hreg := hX.2.2.2.1 x
  exact ⟨hreg.1, hreg.2.1, hreg.2.2.1,
    fun I _ ↦ isTightlyClosed_of_isStronglyFRegularLocalRing hreg I⟩

/-- **K. E. Smith's Theorem on Globally $F$-Regular Projective Schemes** (Smith 2000,
*Michigan Math. J.* 48, Thm. 3.1 & Prop. 4.3). -/
theorem smith_globallyFRegular_vanishing (k : Type u) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] (X : Scheme.{u}) [Scheme.Over X (Spec (.of k))]
    (hX : X.IsGloballyFRegular k p) :
    X.IsFRational p ∧ ∀ i : ℕ, Subsingleton
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (𝟙_ X.Modules) (i + 1)) := by
  have _ : X.IsProjectiveOver k := hX.1
  have _ : IsIntegral X := hX.2.1
  refine ⟨isFRational_of_isGloballyFRegular k p X hX, fun i ↦ ?_⟩
  exact subsingleton_cohomology_succ_of_projectiveOver_split k p X
    (Scheme.natCast_top_eq_zero_of_over_field k p X)
    (fun L s hs ↦ let ⟨e, _, r, hr⟩ := hX.2.2.2.2 L s hs; ⟨e, r, hr⟩) i

end AlgebraicGeometry

/-! ### 4. Standard Corollaries -/

namespace RingTheory.IsFRationalLocalRing
section LocalCorollaries
variable {R : Type u} [CommRing R] [IsLocalRing R] {p : ℕ} [Fact p.Prime]
/-- Every $F$-rational local ring is an integral domain. -/
theorem isDomain (hR : IsFRationalLocalRing R p) : IsDomain R :=
  ((velez_hochster_huneke_fRational p).1 R hR).1

/-- Every $F$-rational local ring is integrally closed. -/
theorem isIntegrallyClosed (hR : IsFRationalLocalRing R p) :
    IsIntegrallyClosed R := ((velez_hochster_huneke_fRational p).1 R hR).2

/-- Every $F$-rational quotient of a Cohen–Macaulay ring is Cohen–Macaulay. -/
theorem isCohenMacaulay_of_surjective_isCohenMacaulay
    (hR : IsFRationalLocalRing R p)
    (hquot : ∃ (A : Type u) (_ : CommRing A) (_ : TauCeti.Ring.IsCohenMacaulay A)
      (π : A →+* R), Function.Surjective π) : Module.IsCohenMacaulay R R :=
  (velez_hochster_huneke_fRational p).2.1 R hR hquot
end LocalCorollaries

section StrictHenselCorollaries
variable {R Ω : Type u} [CommRing R] [IsLocalRing R] [Field Ω] [Algebra R Ω]
  [IsLocalHom (algebraMap R Ω)] {p : ℕ} [Fact p.Prime]
/-- The strict henselization of an $F$-rational local ring is an integral domain. -/
theorem strictHenselization_isDomain (hR : IsFRationalLocalRing R p) :
    IsDomain (TauCeti.StrictHenselization.algebra R Ω) :=
  ((TauCeti.StrictHenselization.isDomain_and_isIntegrallyClosed_algebra_iff R Ω).mpr
    ⟨hR.isDomain, hR.isIntegrallyClosed⟩).1

/-- The strict henselization of an $F$-rational local ring is integrally closed. -/
theorem strictHenselization_isIntegrallyClosed
    (hR : IsFRationalLocalRing R p) :
    IsIntegrallyClosed (TauCeti.StrictHenselization.algebra R Ω) :=
  ((TauCeti.StrictHenselization.isDomain_and_isIntegrallyClosed_algebra_iff R Ω).mpr
    ⟨hR.isDomain, hR.isIntegrallyClosed⟩).2

/-- The strict henselization of an $F$-rational quotient of a CM ring is Cohen–Macaulay. -/
theorem strictHenselization_isCohenMacaulay (hR : IsFRationalLocalRing R p)
    (hquot : ∃ (A : Type u) (_ : CommRing A) (_ : TauCeti.Ring.IsCohenMacaulay A)
      (π : A →+* R), Function.Surjective π) :
    Module.IsCohenMacaulay (TauCeti.StrictHenselization.algebra R Ω)
      (TauCeti.StrictHenselization.algebra R Ω) := by
  have : IsNoetherianRing R := hR.2.1
  exact (TauCeti.StrictHenselization.isCohenMacaulay_algebra_iff R Ω).mpr
    (hR.isCohenMacaulay_of_surjective_isCohenMacaulay hquot)
end StrictHenselCorollaries
end RingTheory.IsFRationalLocalRing

namespace AlgebraicGeometry.Scheme
/-- Every $F$-rational scheme is normal. -/
theorem IsFRational.isNormalScheme {X : Scheme.{u}} {p : ℕ} [Fact p.Prime]
    (hX : X.IsFRational p) : TauCeti.AlgebraicGeometry.IsNormalScheme X :=
  TauCeti.AlgebraicGeometry.isNormalScheme_iff_forall_stalk.mpr fun x ↦
    ⟨(hX.2 x).isDomain, (hX.2 x).isIntegrallyClosed⟩

/-- Every $F$-rational scheme is reduced. -/
theorem IsFRational.isReduced {X : Scheme.{u}} {p : ℕ} [Fact p.Prime]
    (hX : X.IsFRational p) : IsReduced X :=
  have : TauCeti.AlgebraicGeometry.IsNormalScheme X := hX.isNormalScheme; inferInstance

/-- Every $F$-rational scheme locally of finite type over a field `k` is Cohen–Macaulay. -/
theorem IsFRational.isCohenMacaulay (k : Type u) [Field k] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    {p : ℕ} [Fact p.Prime] (hX : X.IsFRational p) : X.IsCohenMacaulay :=
  isCohenMacaulay_iff_forall_stalk.mpr ⟨hX.1, fun x ↦
    (hX.2 x).isCohenMacaulay_of_surjective_isCohenMacaulay
      (exists_surjective_ringHom_isCohenMacaulay_stalk_of_locallyOfFiniteType k X x)⟩

section SmoothFRational
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {X Y : Scheme.{u}}
  [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of k))]
/-- A smooth surjective morphism over a field of char $p$ preserves and reflects $F$-rationality. -/
theorem isFRational_iff_of_smooth_surjective (f : X ⟶ Y)
    [f.IsOver (Spec (.of k))] [Smooth f] (hf : Function.Surjective f) :
    X.IsFRational p ↔ Y.IsFRational p :=
  ((RingTheory.velez_hochster_huneke_fRational p).2.2 (k := k) f).2 hf

/-- An étale morphism over a field of characteristic $p$ preserves $F$-rationality by pullback. -/
theorem IsFRational.of_etale (f : X ⟶ Y) [f.IsOver (Spec (.of k))]
    [Etale f] (hY : Y.IsFRational p) : X.IsFRational p :=
  ((RingTheory.velez_hochster_huneke_fRational p).2.2 (k := k) f).1 hY
end SmoothFRational

section GloballyFRegularCorollaries
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {X : Scheme.{u}}
  [Scheme.Over X (Spec (.of k))]
/-- Every globally $F$-regular projective scheme is $F$-rational. -/
theorem IsGloballyFRegular.isFRational (hX : X.IsGloballyFRegular k p) :
    X.IsFRational p := (smith_globallyFRegular_vanishing k p X hX).1

/-- Every globally $F$-regular projective scheme is normal. -/
theorem IsGloballyFRegular.isNormalScheme (hX : X.IsGloballyFRegular k p) :
    TauCeti.AlgebraicGeometry.IsNormalScheme X := hX.isFRational.isNormalScheme

/-- Every globally $F$-regular projective scheme is Cohen–Macaulay. -/
theorem IsGloballyFRegular.isCohenMacaulay (hX : X.IsGloballyFRegular k p) : X.IsCohenMacaulay := by
  have : X.IsProjectiveOver k := hX.1; exact hX.isFRational.isCohenMacaulay k

/-- Every globally $F$-regular projective scheme satisfies $H^{i+1}(X, \mathcal{O}_X) = 0$. -/
theorem IsGloballyFRegular.subsingleton_cohomology_succ
    (hX : X.IsGloballyFRegular k p) (i : ℕ) :
    Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (𝟙_ X.Modules) (i + 1)) :=
  (smith_globallyFRegular_vanishing k p X hX).2 i
end GloballyFRegularCorollaries
end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry
section KovacsCorollaries
variable (k : Type u) [Field k] {X Y : Scheme.{u}}
end KovacsCorollaries
end AlgebraicGeometry

/-! ### 5. Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples
-/

namespace TauCeti.StrictHenselization
/-- Base-case witness: the strict henselization of a field has Krull dimension `0` and is CM. -/
theorem ringKrullDim_and_isCohenMacaulay_field (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] :
    ringKrullDim (algebra k Ω) = 0 ∧ Module.IsCohenMacaulay (algebra k Ω) (algebra k Ω) :=
  ⟨(ringKrullDim_algebra_eq k Ω).trans (ringKrullDim_eq_zero_of_field k),
    (isCohenMacaulay_algebra_iff k Ω).mpr TauCeti.IsRegularLocalRing.isCohenMacaulay⟩
end TauCeti.StrictHenselization

namespace RingTheory
/-- Sharpness counterexample: `TrivSqZeroExt (ZMod p) (ZMod p)` is a nontrivial Noetherian local
ring of characteristic `p` that is not $F$-rational. -/
theorem not_isFRationalLocalRing_trivSqZeroExt_zmod (p : ℕ) [hp : Fact p.Prime] :
    Nontrivial (TrivSqZeroExt (ZMod p) (ZMod p)) ∧
      IsNoetherianRing (TrivSqZeroExt (ZMod p) (ZMod p)) ∧
      (p : TrivSqZeroExt (ZMod p) (ZMod p)) = 0 ∧
      ¬ IsFRationalLocalRing (TrivSqZeroExt (ZMod p) (ZMod p)) p := by
  have : Finite (TrivSqZeroExt (ZMod p) (ZMod p)) :=
    Finite.of_injective (fun x : TrivSqZeroExt (ZMod p) (ZMod p) ↦ (x.fst, x.snd))
      fun _ _ h ↦ TrivSqZeroExt.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  refine ⟨inferInstance, inferInstance,
    TrivSqZeroExt.ext (CharP.cast_eq_zero (ZMod p) p) (by simp), fun hfr ↦ ?_⟩
  have hmem : TrivSqZeroExt.inr (1 : ZMod p) ∈ (⊥ : Ideal (TrivSqZeroExt (ZMod p) (ZMod p))) := by
    refine (hfr.2.2.2 ⊥ (isParameterIdeal_bot_of_ringKrullDim_eq_zero
      (TrivSqZeroExt.ringKrullDim_eq.trans (ringKrullDim_eq_zero_of_field (ZMod p))))).2.2 _
      ⟨1, 1, fun q hq h1 ↦ hq.1.1.ne_top (Ideal.eq_top_of_isUnit_mem q h1 isUnit_one),
        fun e he ↦ ?_⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (le_trans hp.out.two_le
      (Nat.le_self_pow (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one he)) p))
    rw [one_mul, hm, pow_add, pow_two, TrivSqZeroExt.inr_mul_inr, zero_mul]; exact Ideal.zero_mem _
  exact one_ne_zero (by simpa using congrArg TrivSqZeroExt.snd (Ideal.mem_bot.mp hmem) :
    (1 : ZMod p) = 0)

/-- Sharpness counterexample: `TrivSqZeroExt (ZMod p) (ZMod p)` is not strongly $F$-regular. -/
theorem not_isStronglyFRegularLocalRing_trivSqZeroExt_zmod (p : ℕ) [hp : Fact p.Prime] :
    ¬ IsStronglyFRegularLocalRing (TrivSqZeroExt (ZMod p) (ZMod p)) p := by
  intro h
  obtain ⟨e, φ, he, hlin, h1⟩ := h.2.2.2 1
    (fun q hq h1 ↦ hq.1.1.ne_top (Ideal.eq_top_of_isUnit_mem q h1 isUnit_one))
  let ε : TrivSqZeroExt (ZMod p) (ZMod p) := TrivSqZeroExt.inr 1
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (le_trans hp.out.two_le
    (Nat.le_self_pow (Nat.ne_of_gt he) p))
  have hε0 : ε = 0 := by
    calc ε = ε * φ 1 := by rw [h1, mul_one]
      _ = φ (ε ^ (p ^ e) * 1) := (hlin ε 1).symm
      _ = 0 := by
        rw [hm, pow_add, pow_two, TrivSqZeroExt.inr_mul_inr, zero_mul, zero_mul, map_zero]
  exact one_ne_zero (by simpa [ε] using congrArg TrivSqZeroExt.snd hε0 : (1 : ZMod p) = 0)
end RingTheory

namespace AlgebraicGeometry.Scheme
section StandardAxiomsWitnesses
private theorem isField_stalk_spec_field (k : Type u) [Field k] (x : Spec (.of k)) :
    IsField ((Spec (.of k)).presheaf.stalk x) := by
  let x' : PrimeSpectrum k := x; have : x'.asIdeal.IsPrime := x'.isPrime
  have hx : x'.asIdeal = ⊥ := (Ideal.eq_bot_or_top x'.asIdeal).resolve_right x'.isPrime.ne_top
  let e₁ : k ≃+* Localization.AtPrime x'.asIdeal := (IsLocalization.atUnits k x'.asIdeal.primeCompl
    fun a ha ↦ isUnit_iff_ne_zero.mpr (fun h0 ↦ ha (hx.symm ▸ Ideal.mem_bot.mpr h0))).toRingEquiv
  exact ((StructureSheaf.stalkIso k x').symm.toRingEquiv.trans e₁.symm).isField (Field.toIsField k)

private theorem natCast_stalk_spec_eq_zero {R : Type u} [CommRing R] {p : ℕ} (hR : (p : R) = 0)
    (x : Spec (.of R)) : (p : (Spec (.of R)).presheaf.stalk x) = 0 := by
  simpa only [map_natCast] using (show ((Spec (.of R)).presheaf.germ ⊤ x trivial)
    ((ΓSpecIso (.of R)).inv (p : R)) = 0 by rw [hR, map_zero, map_zero])

private theorem specField_opens_eq_bot_or_top (k : Type u) [Field k] (U : (Spec (.of k)).Opens) :
    U = ⊥ ∨ U = ⊤ := by
  have hu : ∀ x : Spec (.of k), x = ⟨⊥, Ideal.isPrime_bot⟩ := fun x ↦
    PrimeSpectrum.ext ((Ideal.eq_bot_or_top x.asIdeal).resolve_right x.isPrime.ne_top)
  exact (em ((⟨⊥, Ideal.isPrime_bot⟩ : Spec (.of k)) ∈ U)).symm.imp
    (fun h ↦ bot_unique fun x hx ↦ h (hu x ▸ hx)) (fun h ↦ top_unique fun x _ ↦ hu x ▸ h)

/-- Base-case witness: `Spec k` for any field `k` of prime characteristic `p` is $F$-rational. -/
theorem isFRational_spec_field (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    (Spec (.of k)).IsFRational p :=
  ⟨inferInstance, fun x ↦ RingTheory.isFRationalLocalRing_of_isField (isField_stalk_spec_field k x)
    (natCast_stalk_spec_eq_zero (CharP.cast_eq_zero k p) x)⟩

/-- Base-case witness: `Spec k` for any perfect field `k` of prime characteristic `p` is globally
$F$-regular and has vanishing higher structure-sheaf cohomology. -/
theorem isGloballyFRegular_spec_field (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] : (Spec (.of k)).IsGloballyFRegular k p ∧ ∀ i : ℕ, Subsingleton
    (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (𝟙_ (Spec (.of k)).Modules) (i + 1)) := by
  let ι := TauCeti.AlgebraicGeometry.projectiveLine.infinitySection k
  have : ι.IsOver (Spec (.of k)) :=
    ⟨TauCeti.AlgebraicGeometry.projectiveLine.infinitySection_over k⟩
  have hproj : (Spec (.of k)).IsProjectiveOver k :=
    IsProjectiveOver.of_isClosedImmersion k (Y := TauCeti.AlgebraicGeometry.projectiveLine k) ι
  let hX := natCast_top_eq_zero_of_over_field k p (Spec (.of k))
  let F := (Spec (.of k)).iterateFrobenius p hX 1
  have hF_eq : F = (Spec (.of k)).frobenius p hX := iterateFrobenius_one hX
  have : IsIso ((Spec (.of k)).frobenius p hX) := by
    have : IsIso (CommRingCat.ofHom (_root_.iterateFrobenius k p 1)) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (by
        rw [_root_.iterateFrobenius_one]; exact PerfectRing.bijective_frobenius (R := k) (p := p))
    have hs : IsIso (Spec.map (CommRingCat.ofHom (_root_.iterateFrobenius k p 1))) := inferInstance
    rw [Spec_map_iterateFrobenius] at hs; exact hF_eq ▸ hs
  have hFpush : IsIso F.pushforwardUnit := by
    rw [hF_eq, ← isIso_iff_of_reflects_iso _ (Scheme.Modules.toPresheaf _),
      NatTrans.isIso_iff_isIso_app]
    intro ⟨U⟩; rw [ConcreteCategory.isIso_iff_bijective]
    exact (ConcreteCategory.isIso_iff_bijective (((Spec (.of k)).frobenius p hX).app U)).mp
      inferInstance
  refine ⟨⟨hproj, inferInstance,
    (isFrobeniusSplit_iff _ _).mpr ⟨FrobeniusSplitting.ofIsIsoFrobenius hX⟩,
    fun x ↦ RingTheory.isStronglyFRegularLocalRing_of_isField (isField_stalk_spec_field k x)
      (natCast_stalk_spec_eq_zero (CharP.cast_eq_zero k p) x), fun L s hs ↦ ?_⟩,
    fun i ↦ Scheme.Modules.subsingleton_cohomology_succ_of_isAffine (X := Spec (.of k)) _ i⟩
  have hs_iso : IsIso s := by
    let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
    obtain ⟨i, hi⟩ := ((_root_.Opens.coversTop_iff _ _).mp t.coversTop).exists_mem
      (⟨⊥, Ideal.isPrime_bot⟩ : Spec (.of k))
    have hXi : t.X i = ⊤ := (specField_opens_eq_bot_or_top k (t.X i)).resolve_left fun h ↦ by
      rw [h] at hi; exact hi
    let eBot := Scheme.Modules.trivializationCoordinate L.obj (t.iso i) (homOfLE bot_le)
    let eTop := Scheme.Modules.trivializationCoordinate L.obj (t.iso i) (homOfLE (by rw [hXi]))
    have hsubL : Subsingleton Γ(L.obj, ⊥) := eBot.toEquiv.subsingleton
    have hsubO : Subsingleton Γ(𝟙_ (Spec (.of k)).Modules, ⊥) :=
      (inferInstance : Subsingleton Γ(Spec (.of k), ⊥))
    let eΓ : Γ(Spec (.of k), ⊤) ≃+* k := (ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
    let sTop : Γ(Spec (.of k), ⊤) →ₗ[Γ(Spec (.of k), ⊤)] Γ(L.obj, ⊤) :=
      (s.val.app (Opposite.op ⊤)).hom
    have hsTop_ne : sTop 1 ≠ 0 := fun h0 ↦ hs <| Scheme.Modules.hom_ext _ _ fun V ↦
      ConcreteCategory.hom_ext _ _ fun a ↦ by
        rcases specField_opens_eq_bot_or_top k V with rfl | rfl
        · exact Subsingleton.elim _ _
        · let a' : Γ(Spec (.of k), ⊤) := a
          change sTop a' = 0; rw [← mul_one a', ← smul_eq_mul, map_smul, h0, smul_zero]
    let c : Γ(Spec (.of k), ⊤) := eTop (sTop 1)
    have hc0 : eΓ c ≠ 0 := fun h ↦ hsTop_ne (eTop.injective (by
      simpa [c] using eΓ.injective (h.trans (map_zero eΓ).symm)))
    let cinv : Γ(Spec (.of k), ⊤) := eΓ.symm (eΓ c)⁻¹
    have hcinv : cinv * c = 1 := eΓ.injective (by simp [cinv, inv_mul_cancel₀ hc0])
    have hlin : ∀ r : Γ(Spec (.of k), ⊤), sTop r = eTop.symm (r * c) := fun r ↦ by
      calc sTop r = sTop (r • 1) := by rw [smul_eq_mul, mul_one]
        _ = r • sTop 1 := map_smul sTop r 1
        _ = eTop.symm (r * c) := by rw [← eTop.symm_apply_apply (sTop 1), ← map_smul, smul_eq_mul]
    rw [← isIso_iff_of_reflects_iso _ (Scheme.Modules.toPresheaf _), NatTrans.isIso_iff_isIso_app]
    intro ⟨U⟩; rw [ConcreteCategory.isIso_iff_bijective]
    rcases specField_opens_eq_bot_or_top k U with rfl | rfl
    · change Function.Bijective (Scheme.Modules.Hom.app s ⊥)
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
    · change Function.Bijective sTop
      refine ⟨fun a b hab ↦ ?_, fun y ↦ ⟨eTop y * cinv, by
        rw [hlin, mul_assoc, hcinv, mul_one, eTop.symm_apply_apply]⟩⟩
      rw [hlin, hlin] at hab
      simpa [mul_assoc, mul_comm c cinv, hcinv] using congrArg (· * cinv) (eTop.symm.injective hab)
  refine ⟨1, Nat.zero_lt_one,
    (Scheme.Modules.pushforward F).map (inv s) ≫ inv F.pushforwardUnit, ?_⟩
  change F.pushforwardUnit ≫ (Scheme.Modules.pushforward F).map s ≫
    (Scheme.Modules.pushforward F).map (inv s) ≫ inv F.pushforwardUnit = 𝟙 _
  rw [← CategoryTheory.Functor.map_comp_assoc, IsIso.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.id_comp, IsIso.hom_inv_id]

/-- Base-case witness: `Spec k` has rational singularities over `k`. -/
theorem hasRationalSingularities_spec_field (k : Type u) [Field k] :
    (Spec (.of k)).HasRationalSingularities k :=
  ⟨inferInstance, inferInstance, Spec (.of k), inferInstance, 𝟙 _, inferInstance, inferInstance,
    inferInstance, Hom.isIso_pushforwardUnit_id _,
    fun i ↦ Scheme.Hom.isZero_higherDirectImage_succ_of_isAffineHom (𝟙 _) (𝟙_ _) i⟩

/-- Base-case witness: `𝟙 X` is a modification with isomorphic pushforward unit and vanishing
higher direct images. -/
theorem Hom.isModification_and_pushforward_id (X : Scheme.{u}) :
    TauCeti.AlgebraicGeometry.IsModification (𝟙 X) ∧ IsIso (Scheme.Hom.pushforwardUnit (𝟙 X)) ∧
      ∀ i : ℕ, IsZero ((Scheme.Hom.higherDirectImage (𝟙 X) (i + 1)).obj (𝟙_ X.Modules)) :=
  ⟨inferInstance, Hom.isIso_pushforwardUnit_id X,
    fun i ↦ Scheme.Hom.isZero_higherDirectImage_succ_of_isAffineHom (𝟙 X) (𝟙_ X.Modules) i⟩

/-- Sharpness counterexample: `Spec (TrivSqZeroExt (ZMod p) (ZMod p))` is not globally
$F$-regular over `ZMod p`. -/
theorem not_isGloballyFRegular_spec_trivSqZeroExt_zmod (p : ℕ) [Fact p.Prime] :
    let X : Scheme := Spec (.of (TrivSqZeroExt (ZMod p) (ZMod p)))
    let _ : X.Over (Spec (.of (ZMod p))) :=
      ⟨Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom (ZMod p) (ZMod p)))⟩
    ¬ X.IsGloballyFRegular (ZMod p) p := by
  intro X _ h
  have : _root_.IsReduced (TrivSqZeroExt (ZMod p) (ZMod p)) :=
    (affine_isReduced_iff _).mp h.2.2.1.isReduced
  have h0 : (TrivSqZeroExt.inr (1 : ZMod p) : TrivSqZeroExt (ZMod p) (ZMod p)) = 0 :=
    IsReduced.eq_zero _ ⟨2, by rw [pow_two, TrivSqZeroExt.inr_mul_inr]⟩
  exact (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa using congrArg TrivSqZeroExt.snd h0)

/-- Sharpness counterexample: the finite étale double cover `Spec (ZMod p × ZMod p) ⟶ Spec (ZMod p)`
satisfies projectivity, CM, $F$-rationality, smoothness, properness, and finiteness, yet fails
`IsModification` and `IsIso f.pushforwardUnit`. -/
theorem not_isModification_and_not_isIso_pushforwardUnit_diag_zmod (p : ℕ) [Fact p.Prime] :
    let X : Scheme := Spec (.of (ZMod p × ZMod p))
    let f : X ⟶ Spec (.of (ZMod p)) :=
      Spec.map (CommRingCat.ofHom (RingHom.prod (RingHom.id (ZMod p)) (RingHom.id (ZMod p))))
    let _ : X.Over (Spec (.of (ZMod p))) := ⟨f⟩
    X.IsProjectiveOver (ZMod p) ∧ X.IsCohenMacaulay ∧ X.IsFRational p ∧ Smooth f ∧
      IsProper f ∧ IsFinite f ∧ ¬ TauCeti.AlgebraicGeometry.IsModification f ∧
      ¬ IsIso f.pushforwardUnit := by
  intro X f _
  have hEtale : Etale f := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.mpr (Algebra.Etale.of_equiv
      ({ toFun := fun v : Fin 2 → ZMod p ↦ (v 0, v 1),
         invFun := fun q i ↦ if i = 0 then q.1 else q.2,
         left_inv := fun v ↦ funext fun i ↦ by fin_cases i <;> rfl,
         right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
         commutes' := fun _ ↦ rfl } : (Fin 2 → ZMod p) ≃ₐ[ZMod p] ZMod p × ZMod p))
  have hFin : IsFinite f := (IsFinite.SpecMap_iff _).mpr
    (RingHom.finite_algebraMap.mpr (inferInstance : Module.Finite (ZMod p) (ZMod p × ZMod p)))
  have hProj : X.IsProjectiveOver (ZMod p) := by
    let P1 := TauCeti.AlgebraicGeometry.projectiveLine (ZMod p)
    let ev : Polynomial (ZMod p) →+* ZMod p × ZMod p :=
      RingHom.prod (Polynomial.evalRingHom 0) (Polynomial.evalRingHom 1)
    have : IsClosedImmersion (Spec.map (CommRingCat.ofHom ev)) :=
      IsClosedImmersion.spec_of_surjective _ fun ⟨a, b⟩ ↦ ⟨Polynomial.C a +
        Polynomial.C (b - a) * Polynomial.X, Prod.ext (by simp [ev]) (by simp [ev])⟩
    let g : X ⟶ P1 := Spec.map (CommRingCat.ofHom ev) ≫
      TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι _ 0
    have hg_over : g ≫ (P1 ↘ Spec (.of (ZMod p))) = f := by
      rw [Category.assoc, TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι_over,
        ← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext; ext a <;> simp [ev]
    have : g.IsOver (Spec (.of (ZMod p))) := ⟨hg_over⟩
    have : IsProper (g ≫ (P1 ↘ Spec (.of (ZMod p)))) := hg_over.symm ▸ (inferInstance : IsProper f)
    have : IsProper g := IsProper.of_comp g (P1 ↘ Spec (.of (ZMod p)))
    have : IsClosedImmersion g := IsClosedImmersion.of_isPreimmersion g g.isClosedMap.isClosed_range
    exact IsProjectiveOver.of_isClosedImmersion (ZMod p) (Y := P1) g
  have hFR : X.IsFRational p := ⟨inferInstance, fun x ↦ by
    let x' : PrimeSpectrum (ZMod p × ZMod p) := x; have : x'.asIdeal.IsPrime := x'.isPrime
    have : Ring.KrullDimLE 0 (Localization.AtPrime x'.asIdeal) := Ring.KrullDimLE.of_isLocalization
      x'.asIdeal (Ideal.mem_minimalPrimes_iff_isPrime.mpr x'.isPrime) _
    have : _root_.IsReduced (Localization.AtPrime x'.asIdeal) := ⟨fun z ⟨n, hn⟩ ↦ by
      obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective x'.asIdeal.primeCompl z
      dsimp only at hn ⊢; rw [← IsLocalization.mk'_pow, IsLocalization.mk'_eq_zero_iff] at hn
      rw [IsLocalization.mk'_eq_zero_iff]; obtain ⟨t, ht⟩ := hn
      rcases n with _ | k
      · simp only [pow_zero, mul_one] at ht; exact ⟨t, by rw [ht, zero_mul]⟩
      · exact ⟨t, IsReduced.eq_zero (t.1 * a) ⟨k + 1, by
          rw [mul_pow, pow_succ, mul_assoc, ht, mul_zero]⟩⟩⟩
    have hnil := ((Ring.krullDimLE_zero_and_isLocalRing_tfae
      (Localization.AtPrime x'.asIdeal)).out 1 3 rfl rfl).mp ⟨inferInstance, inferInstance⟩
    have hfld : IsField (X.presheaf.stalk x) :=
      (StructureSheaf.stalkIso (ZMod p × ZMod p) x').symm.toRingEquiv.isField
        (IsLocalRing.isField_iff_maximalIdeal_eq.mpr
          (eq_bot_iff.mpr fun z hz ↦ Ideal.mem_bot.mpr ((hnil z).mpr hz).eq_zero))
    exact RingTheory.isFRationalLocalRing_of_isField hfld
      (natCast_stalk_spec_eq_zero (Prod.ext (CharP.cast_eq_zero _ p) (CharP.cast_eq_zero _ p)) x)⟩
  have hnot_appTop : ¬ IsIso f.appTop := fun h ↦ by
    obtain ⟨a, ha⟩ := ((ConcreteCategory.isIso_iff_bijective f.appTop).mp h).2
      ((ΓSpecIso (.of (ZMod p × ZMod p))).inv ((1 : ZMod p), (0 : ZMod p)))
    have hnat := ConcreteCategory.congr_hom (ΓSpecIso_naturality
      (CommRingCat.ofHom (RingHom.prod (RingHom.id (ZMod p)) (RingHom.id (ZMod p))))) a
    have hfa : (ΓSpecIso (.of (ZMod p × ZMod p))).hom (f.appTop a) = ((1 : ZMod p), (0 : ZMod p)) :=
      by rw [ha]; exact ConcreteCategory.congr_hom (ΓSpecIso (.of (ZMod p × ZMod p))).inv_hom_id _
    have h10 : ((ΓSpecIso (.of (ZMod p))).hom a, (ΓSpecIso (.of (ZMod p))).hom a) =
        ((1 : ZMod p), (0 : ZMod p)) := by simpa [f] using hnat.symm.trans hfa
    exact one_ne_zero ((congrArg Prod.fst h10).symm.trans (congrArg Prod.snd h10))
  have hnot_iso : ¬ IsIso f.pushforwardUnit := fun h ↦ hnot_appTop <|
    (ConcreteCategory.isIso_iff_bijective f.appTop).mpr <|
      (ConcreteCategory.isIso_iff_bijective
        (((Scheme.Modules.toPresheaf _).map f.pushforwardUnit).app (Opposite.op ⊤))).mp
        inferInstance
  have hnot_mod : ¬ TauCeti.AlgebraicGeometry.IsModification f := fun hmod ↦ by
    obtain ⟨U, hU, -, hUiso⟩ := hmod.exists_isIso_morphismRestrict
    have hUtop : U = ⊤ := (specField_opens_eq_bot_or_top (ZMod p) U).resolve_left fun hbot ↦ by
      subst hbot; have hmem : (⟨⊥, Ideal.isPrime_bot⟩ : Spec (.of (ZMod p))) ∈
        closure (∅ : Set (Spec (.of (ZMod p)))) := hU _
      rw [closure_empty] at hmem; exact hmem
    subst hUtop
    exact hnot_appTop ((isIso_morphismRestrict_iff_isIso_app f (isAffineOpen_top _)).mp hUiso)
  exact ⟨hProj, IsCohenMacaulay.of_smooth f, hFR, inferInstance, inferInstance, hFin,
    hnot_mod, hnot_iso⟩
end StandardAxiomsWitnesses
end AlgebraicGeometry.Scheme
