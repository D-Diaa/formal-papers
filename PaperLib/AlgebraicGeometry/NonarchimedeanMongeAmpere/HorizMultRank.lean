module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.BerkovichAnalytification
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveHorizontalMult
public import PaperLib.RingTheory.Henselian.LocalAlgebra.Decomposition
public import TauCeti.RingTheory.Henselization.Local

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import PaperLib.RingTheory.Henselian.CompleteValuation
import PaperLib.RingTheory.Henselization.Normal.Basic
import PaperLib.RingTheory.Valuation.TorsionFreeModule
import TauCeti.RingTheory.Henselization.IndEtale
import TauCeti.RingTheory.Henselization.Noetherian
import TauCeti.RingTheory.Localization.PrincipalIdealRing

/-!
# Rank Equality for Henselian Connected-Component Decomposition

Given `f : R[X]` with `IsUnit (f.coeff 0)` and a finite torsion-free domain `D` over
`C = R[X]_f`, decomposes `D_H = A_H ⊗_C D` into connected components over the Henselian local ring
`A_H = HenselianPolyOrigin (NormedField.valuationSubring K)`, proves freeness of each component over
`B_t = (A_H)_{(X)}` and `B_m = (A_H)_{m_R A_H}`, and equates their ranks with those over `K` and
`κ(ξ₀)`.
-/

public section

noncomputable section

universe u

open IsLocalRing TensorProduct TauCeti.HenselianLocalRing PaperLib.RingTheory

namespace AlgebraicGeometry.CurveHorizontalMult

section RankHelpers

instance isPrime_henselianPolyOriginIdealX (K : Type u) [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] :
    (henselianPolyOriginIdealX (NormedField.valuationSubring K)).IsPrime :=
  have _ : HenselianLocalRing (NormedField.valuationSubring K) :=
    PaperLib.NormedField.henselianLocalRing_of_mem_iff_norm_le_one (NormedField.valuationSubring K)
      fun _ ↦ NormedField.mem_valuationSubring_iff
  isDomain_henselianPolyOrigin_mod_X (NormedField.valuationSubring K)

instance instIsPrimeHenselianPolyOriginIdealMax (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] :
    (henselianPolyOriginIdealMax (NormedField.valuationSubring K)).IsPrime :=
  isPrime_henselianPolyOriginIdealMax (NormedField.valuationSubring K)

/-- Canonical `RingHom` from `R[X]` to `HenselianPolyOrigin (NormedField.valuationSubring K)`. -/
@[expose] noncomputable def polyToHenselianPolyOrigin (K : Type u) [NormedField K]
    [IsUltrametricDist K] :
    Polynomial (NormedField.valuationSubring K) →+*
      HenselianPolyOrigin (NormedField.valuationSubring K) :=
  (algebraMap (LocalPolyOrigin (NormedField.valuationSubring K))
      (HenselianPolyOrigin (NormedField.valuationSubring K))).comp
    (algebraMap (Polynomial (NormedField.valuationSubring K))
      (LocalPolyOrigin (NormedField.valuationSubring K)))

lemma polyToHenselianPolyOrigin_def (K : Type u) [NormedField K] [IsUltrametricDist K] :
    polyToHenselianPolyOrigin K =
      (algebraMap (LocalPolyOrigin (NormedField.valuationSubring K))
          (HenselianPolyOrigin (NormedField.valuationSubring K))).comp
        (algebraMap (Polynomial (NormedField.valuationSubring K))
          (LocalPolyOrigin (NormedField.valuationSubring K))) :=
  rfl

@[simp] lemma polyToHenselianPolyOrigin_apply (K : Type u) [NormedField K] [IsUltrametricDist K]
    (p : Polynomial (NormedField.valuationSubring K)) :
    polyToHenselianPolyOrigin K p =
      algebraMap (LocalPolyOrigin (NormedField.valuationSubring K))
          (HenselianPolyOrigin (NormedField.valuationSubring K))
        (algebraMap (Polynomial (NormedField.valuationSubring K))
          (LocalPolyOrigin (NormedField.valuationSubring K)) p) :=
  rfl

/-- Canonical unit property of `f` in `HenselianPolyOrigin (NormedField.valuationSubring K)` when
`IsUnit (f.coeff 0)`. -/
lemma henselianPolyOrigin_isUnit_of_coeff_zero {K : Type u} [NormedField K]
    [IsUltrametricDist K] {f : Polynomial (NormedField.valuationSubring K)}
    (hf0 : IsUnit (f.coeff 0)) :
    IsUnit (polyToHenselianPolyOrigin K f) := by
  let R := NormedField.valuationSubring K
  have hnot : f ∉ originMaximalIdeal R := (notMem_originMaximalIdeal_iff_isUnit f).mpr hf0
  have huA : IsUnit (algebraMap (Polynomial R) (LocalPolyOrigin R) f) :=
    IsLocalization.map_units (LocalPolyOrigin R) (⟨f, hnot⟩ : (originMaximalIdeal R).primeCompl)
  exact huA.map (algebraMap (LocalPolyOrigin R) (HenselianPolyOrigin R))

/-- Canonical `RingHom` from `Localization.Away f` to
`HenselianPolyOrigin (NormedField.valuationSubring K)` when `IsUnit (f.coeff 0)`. -/
@[expose] noncomputable def awayToHenselianPolyOrigin {K : Type u} [NormedField K]
    [IsUltrametricDist K] {f : Polynomial (NormedField.valuationSubring K)}
    (hf0 : IsUnit (f.coeff 0)) :
    Localization.Away f →+* HenselianPolyOrigin (NormedField.valuationSubring K) :=
  IsLocalization.Away.lift f (henselianPolyOrigin_isUnit_of_coeff_zero hf0)

lemma awayToHenselianPolyOrigin_def {K : Type u} [NormedField K] [IsUltrametricDist K]
    {f : Polynomial (NormedField.valuationSubring K)} (hf0 : IsUnit (f.coeff 0)) :
    awayToHenselianPolyOrigin hf0 =
      IsLocalization.Away.lift f (henselianPolyOrigin_isUnit_of_coeff_zero hf0) :=
  rfl

@[simp] lemma awayToHenselianPolyOrigin_algebraMap {K : Type u} [NormedField K]
    [IsUltrametricDist K] {f : Polynomial (NormedField.valuationSubring K)}
    (hf0 : IsUnit (f.coeff 0)) (P : Polynomial (NormedField.valuationSubring K)) :
    awayToHenselianPolyOrigin hf0 (algebraMap (Polynomial (NormedField.valuationSubring K))
        (Localization.Away f) P) =
      polyToHenselianPolyOrigin K P := by
  unfold awayToHenselianPolyOrigin
  exact IsLocalization.Away.lift_eq (S := Localization.Away f) (x := f)
    (henselianPolyOrigin_isUnit_of_coeff_zero hf0) P

lemma awayToField_isUnit {K : Type u} [NormedField K] [IsUltrametricDist K]
    {f : Polynomial (NormedField.valuationSubring K)} (hf0 : IsUnit (f.coeff 0)) :
    IsUnit (((Polynomial.evalRingHom (0 : K)).comp
      (Polynomial.mapRingHom (NormedField.valuationSubring K).subtype)) f) := by
  have h0 : ((Polynomial.evalRingHom (0 : K)).comp
      (Polynomial.mapRingHom (NormedField.valuationSubring K).subtype)) f = (f.coeff 0 : K) := by
    change Polynomial.eval 0 (f.map (NormedField.valuationSubring K).subtype) = _
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
    rfl
  have hne : (f.coeff 0 : K) ≠ 0 := fun hzero ↦
    not_isUnit_zero ((Subtype.ext hzero : f.coeff 0 = 0) ▸ hf0)
  rw [h0]
  exact IsUnit.mk0 (f.coeff 0 : K) hne

/-- Evaluation at `0 : K` lifts from `Localization.Away f` to `K` when `IsUnit (f.coeff 0)`. -/
@[expose] noncomputable def awayToField {K : Type u} [NormedField K] [IsUltrametricDist K]
    {f : Polynomial (NormedField.valuationSubring K)} (hf0 : IsUnit (f.coeff 0)) :
    Localization.Away f →+* K :=
  IsLocalization.Away.lift f (awayToField_isUnit hf0)

lemma awayToField_def {K : Type u} [NormedField K] [IsUltrametricDist K]
    {f : Polynomial (NormedField.valuationSubring K)} (hf0 : IsUnit (f.coeff 0)) :
    ∃ hu : IsUnit (((Polynomial.evalRingHom (0 : K)).comp
        (Polynomial.mapRingHom (NormedField.valuationSubring K).subtype)) f),
      awayToField (K := K) hf0 = IsLocalization.Away.lift f hu :=
  ⟨awayToField_isUnit hf0, by unfold awayToField; rfl⟩

@[simp] lemma awayToField_algebraMap {K : Type u} [NormedField K] [IsUltrametricDist K]
    {f : Polynomial (NormedField.valuationSubring K)} (hf0 : IsUnit (f.coeff 0))
    (P : Polynomial (NormedField.valuationSubring K)) :
    awayToField hf0 (algebraMap (Polynomial (NormedField.valuationSubring K))
        (Localization.Away f) P) =
      (P.coeff 0 : K) := by
  unfold awayToField
  rw [IsLocalization.Away.lift_eq (S := Localization.Away f) (x := f) (awayToField_isUnit hf0) P]
  change Polynomial.eval 0 (P.map (NormedField.valuationSubring K).subtype) = _
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
  rfl

lemma awayToPolyGauss_isUnit {K : Type u} [NormedField K] [IsUltrametricDist K]
    {f : Polynomial (NormedField.valuationSubring K)} (hf0 : IsUnit (f.coeff 0)) :
    IsUnit (algebraMap (Polynomial (NormedField.valuationSubring K))
      (Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K))) f) := by
  let R := NormedField.valuationSubring K
  have hf_not : f ∉ polyGaussPrime R := fun hmem ↦ by
    have h0 := (mem_polyGaussPrime_iff f).mp hmem 0
    exact (IsLocalRing.mem_maximalIdeal _).mp h0 hf0
  exact IsLocalization.map_units (Localization.AtPrime (polyGaussPrime R))
    (⟨f, hf_not⟩ : (polyGaussPrime R).primeCompl)

/-- Inclusion
`Localization.Away f →+* Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K))`
when `IsUnit (f.coeff 0)`. -/
@[expose] noncomputable def awayToPolyGauss {K : Type u} [NormedField K] [IsUltrametricDist K]
    {f : Polynomial (NormedField.valuationSubring K)} (hf0 : IsUnit (f.coeff 0)) :
    Localization.Away f →+*
      Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K)) :=
  IsLocalization.Away.lift f (awayToPolyGauss_isUnit hf0)

lemma awayToPolyGauss_def {K : Type u} [NormedField K] [IsUltrametricDist K]
    {f : Polynomial (NormedField.valuationSubring K)} (hf0 : IsUnit (f.coeff 0)) :
    ∃ hu : IsUnit (algebraMap (Polynomial (NormedField.valuationSubring K))
        (Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K))) f),
      awayToPolyGauss (K := K) hf0 = IsLocalization.Away.lift f hu :=
  ⟨awayToPolyGauss_isUnit hf0, by unfold awayToPolyGauss; rfl⟩

@[simp] lemma awayToPolyGauss_algebraMap {K : Type u} [NormedField K] [IsUltrametricDist K]
    {f : Polynomial (NormedField.valuationSubring K)} (hf0 : IsUnit (f.coeff 0))
    (P : Polynomial (NormedField.valuationSubring K)) :
    awayToPolyGauss hf0 (algebraMap (Polynomial (NormedField.valuationSubring K))
        (Localization.Away f) P) =
      algebraMap (Polynomial (NormedField.valuationSubring K))
        (Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K))) P := by
  unfold awayToPolyGauss
  exact IsLocalization.Away.lift_eq (S := Localization.Away f) (x := f)
    (awayToPolyGauss_isUnit hf0) P

lemma faithfullyFlat_localPolyOrigin_henselianPolyOrigin (K : Type u) [NormedField K]
    [IsUltrametricDist K] :
    Module.FaithfullyFlat (LocalPolyOrigin (NormedField.valuationSubring K))
      (HenselianPolyOrigin (NormedField.valuationSubring K)) :=
  TauCeti.Henselization.faithfullyFlat_of_le_jacobson
    (IsLocalRing.maximalIdeal (LocalPolyOrigin (NormedField.valuationSubring K)))
    (IsLocalRing.maximalIdeal_le_jacobson _)

/-- Contraction of `localPolyOriginIdealMax (NormedField.valuationSubring K)` to `R[X]` equals
`polyGaussPrime (NormedField.valuationSubring K)`. -/
lemma localPolyOriginIdealMax_comap_poly (K : Type u) [NormedField K] [IsUltrametricDist K] :
    (localPolyOriginIdealMax (NormedField.valuationSubring K)).comap
      (algebraMap (Polynomial (NormedField.valuationSubring K))
        (LocalPolyOrigin (NormedField.valuationSubring K))) =
      polyGaussPrime (NormedField.valuationSubring K) := by
  let R := NormedField.valuationSubring K
  have hmap_eq : localPolyOriginIdealMax R =
      (polyGaussPrime R).map (algebraMap (Polynomial R) (LocalPolyOrigin R)) :=
    (Ideal.map_map _ _).symm
  have hdisj : Disjoint ((originMaximalIdeal R).primeCompl : Set (Polynomial R))
      (polyGaussPrime R) := by
    rw [Set.disjoint_left]
    intro p hp_not hp_gauss
    apply hp_not
    change p ∈ originMaximalIdeal R
    rw [mem_originMaximalIdeal_iff]
    exact (mem_polyGaussPrime_iff p).mp hp_gauss 0
  rw [hmap_eq]
  exact IsLocalization.under_map_of_isPrime_disjoint (originMaximalIdeal R).primeCompl
    (LocalPolyOrigin R) (isPrime_polyGaussPrime R) hdisj

/-- Contraction of `henselianPolyOriginIdealMax (NormedField.valuationSubring K)` to `R[X]` equals
`polyGaussPrime (NormedField.valuationSubring K)`. -/
lemma henselianPolyOriginIdealMax_comap_poly (K : Type u) [NormedField K] [IsUltrametricDist K] :
    (henselianPolyOriginIdealMax (NormedField.valuationSubring K)).comap
        (polyToHenselianPolyOrigin K) =
      polyGaussPrime (NormedField.valuationSubring K) := by
  let R := NormedField.valuationSubring K
  have _ : Module.FaithfullyFlat (LocalPolyOrigin R) (HenselianPolyOrigin R) :=
    faithfullyFlat_localPolyOrigin_henselianPolyOrigin K
  have hmap_eq : henselianPolyOriginIdealMax R =
      (localPolyOriginIdealMax R).map (algebraMap (LocalPolyOrigin R) (HenselianPolyOrigin R)) :=
    (Ideal.map_map _ _).symm
  rw [polyToHenselianPolyOrigin, ← Ideal.comap_comap, hmap_eq,
    Ideal.comap_map_eq_self_of_faithfullyFlat]
  exact localPolyOriginIdealMax_comap_poly K

/-- Every nonzero `r : K°` avoids `henselianPolyOriginIdealX (NormedField.valuationSubring K)`. -/
lemma algebraMap_notMem_henselianPolyOriginIdealX (K : Type u) [NormedField K]
    [IsUltrametricDist K] {r : NormedField.valuationSubring K} (hr : r ≠ 0) :
    polyToHenselianPolyOrigin K (Polynomial.C r) ∉
      henselianPolyOriginIdealX (NormedField.valuationSubring K) := by
  let R := NormedField.valuationSubring K
  have _ : Module.FaithfullyFlat (LocalPolyOrigin R) (HenselianPolyOrigin R) :=
    faithfullyFlat_localPolyOrigin_henselianPolyOrigin K
  let IX : Ideal (Polynomial R) := Ideal.span {Polynomial.X}
  have hIX_ker : RingHom.ker (Polynomial.evalRingHom (0 : R)) = IX := by
    apply le_antisymm
    · intro p hp
      have hp0 : p.coeff 0 = 0 := by
        change Polynomial.eval 0 p = 0 at hp
        rwa [← Polynomial.coeff_zero_eq_eval_zero p] at hp
      have hdiv : p = p.divX * Polynomial.X := by
        have h := Polynomial.divX_mul_X_add p
        rw [hp0, map_zero, add_zero] at h
        exact h.symm
      rw [hdiv]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    · rw [Ideal.span_le]
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      simp [RingHom.mem_ker]
  have hIX_prime : IX.IsPrime := by
    rw [← hIX_ker]
    exact RingHom.ker_isPrime _
  have hdisj : Disjoint ((originMaximalIdeal R).primeCompl : Set (Polynomial R)) IX := by
    rw [Set.disjoint_left]
    intro p hp_not hpX
    apply hp_not
    change p ∈ IX at hpX
    rw [← hIX_ker, RingHom.mem_ker] at hpX
    have hp0 : p.coeff 0 = 0 := by
      change Polynomial.eval 0 p = 0 at hpX
      rwa [Polynomial.coeff_zero_eq_eval_zero]
    change p ∈ originMaximalIdeal R
    rw [mem_originMaximalIdeal_iff, hp0]
    exact Ideal.zero_mem _
  have hJt_map : localPolyOriginIdealX R =
      IX.map (algebraMap (Polynomial R) (LocalPolyOrigin R)) := by
    change Ideal.span _ = (Ideal.span _).map _
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  have hJtH_map : henselianPolyOriginIdealX R =
      (localPolyOriginIdealX R).map (algebraMap (LocalPolyOrigin R) (HenselianPolyOrigin R)) := by
    change Ideal.span (Set.singleton _) = (Ideal.span (Set.singleton _)).map _
    rw [Ideal.map_span]
    exact congrArg Ideal.span Set.image_singleton.symm
  have hcomap : (henselianPolyOriginIdealX R).comap (polyToHenselianPolyOrigin K) = IX := by
    rw [polyToHenselianPolyOrigin, ← Ideal.comap_comap, hJtH_map,
      Ideal.comap_map_eq_self_of_faithfullyFlat, hJt_map]
    exact IsLocalization.under_map_of_isPrime_disjoint (originMaximalIdeal R).primeCompl
      (LocalPolyOrigin R) hIX_prime hdisj
  intro hmem
  have hC : Polynomial.C r ∈ (henselianPolyOriginIdealX R).comap (polyToHenselianPolyOrigin K) :=
    hmem
  rw [hcomap, ← hIX_ker, RingHom.mem_ker] at hC
  exact hr (by simpa using hC)

lemma free_and_finrank_baseChange {B E M : Type*} [CommRing B] [Nontrivial B]
    [CommRing E] [Nontrivial E] [Algebra B E] [AddCommGroup M] [Module B M]
    [Module.Free B M] [Module.Finite B M] :
    Module.Free E (E ⊗[B] M) ∧ Module.finrank E (E ⊗[B] M) = Module.finrank B M := by
  let b := Module.Free.chooseBasis B M
  have _ : Fintype (Module.Free.ChooseBasisIndex B M) := inferInstance
  let bE := b.baseChange E
  refine ⟨Module.Free.of_basis bE, ?_⟩
  rw [Module.finrank_eq_card_basis bE, Module.finrank_eq_card_basis b]

private lemma injective_algebraMap_away_of_ne_zero {R₀ : Type*} [CommRing R₀] [IsDomain R₀]
    (f : R₀) (hf : f ≠ 0) :
    Function.Injective (algebraMap R₀ (Localization.Away f)) :=
  IsLocalization.injective (Localization.Away f)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hf))

lemma isDomain_localization_away_of_ne_zero {R₀ : Type*} [CommRing R₀] [IsDomain R₀]
    (f : R₀) (hf : f ≠ 0) :
    IsDomain (Localization.Away f) := by
  have _ : NoZeroDivisors (Localization.Away f) := ⟨fun {x y} hxy ↦ by
    induction x using Localization.induction_on with | H x₁ =>
    induction y using Localization.induction_on with | H y₁ =>
    rcases x₁ with ⟨a, s⟩; rcases y₁ with ⟨b, t⟩
    have hxy' : Localization.mk (a * b) (s * t) = Localization.mk 0 (1 : Submonoid.powers f) := by
      simpa [Localization.mk_mul, Localization.mk_zero] using hxy
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hxy'
    obtain ⟨u, hu⟩ := hxy'
    have hu0 : (u : R₀) * (a * b) = 0 := by simpa using hu
    rcases mul_eq_zero.mp hu0 with hu0' | hab
    · obtain ⟨n, hn⟩ := u.2
      exact False.elim (pow_ne_zero n hf (hn.trans hu0'))
    · rcases mul_eq_zero.mp hab with ha | hb
      · exact .inl (by rw [ha]; exact Localization.mk_zero s)
      · exact .inr (by rw [hb]; exact Localization.mk_zero t)⟩
  have _ : Nontrivial (Localization.Away f) := ⟨⟨1, 0, fun h10 ↦ by
    have h' : algebraMap R₀ (Localization.Away f) 1 = 0 := by simpa using h10
    exact one_ne_zero (injective_algebraMap_away_of_ne_zero f hf (h'.trans (map_zero _).symm))⟩⟩
  exact NoZeroDivisors.to_isDomain _

private lemma localization_equiv_away_field {K : Type u} [NormedField K] [IsUltrametricDist K]
    (f : Polynomial (NormedField.valuationSubring K)) (_hf0 : IsUnit (f.coeff 0)) :
    let R := NormedField.valuationSubring K
    let C := Localization.Away f
    let SR : Submonoid C :=
      { carrier := {x : C | ∃ r : R, r ≠ 0 ∧ algebraMap R C r = x}
        mul_mem' := fun ⟨r₁, hr₁, h₁⟩ ⟨r₂, hr₂, h₂⟩ ↦
          ⟨r₁ * r₂, mul_ne_zero hr₁ hr₂, by rw [map_mul, h₁, h₂]⟩
        one_mem' := ⟨1, one_ne_zero, map_one _⟩ }
    Nonempty (Localization SR ≃+*
      Localization.Away (f.map (NormedField.valuationSubring K).subtype : Polynomial K)) := by
  let R := NormedField.valuationSubring K
  let C := Localization.Away f
  let SR : Submonoid C :=
    { carrier := {x : C | ∃ r : R, r ≠ 0 ∧ algebraMap R C r = x}
      mul_mem' := fun ⟨r₁, hr₁, h₁⟩ ⟨r₂, hr₂, h₂⟩ ↦
        ⟨r₁ * r₂, mul_ne_zero hr₁ hr₂, by rw [map_mul, h₁, h₂]⟩
      one_mem' := ⟨1, one_ne_zero, map_one _⟩ }
  let CK := Localization SR
  let fK : Polynomial K := f.map R.subtype
  let CK' := Localization.Away fK
  let gPoly : Polynomial R →+* CK' :=
    (algebraMap (Polynomial K) CK').comp (Polynomial.mapRingHom R.subtype)
  have hu_f : IsUnit (gPoly f) := IsLocalization.Away.algebraMap_isUnit fK
  let toCK' : C →+* CK' := IsLocalization.Away.lift f hu_f
  have hunit_SR : ∀ x : SR, IsUnit (toCK' x.1) := by
    rintro ⟨x, r, hr, rfl⟩
    have hrK : (r : K) ≠ 0 := fun h0 ↦ hr (Subtype.ext h0)
    have hval : toCK' (algebraMap R C r) =
        algebraMap (Polynomial K) CK' (Polynomial.C (r : K)) := by
      change toCK' (algebraMap (Polynomial R) C (Polynomial.C r)) = _
      rw [IsLocalization.Away.lift_eq]
      simp [gPoly]
    rw [hval]
    exact ((IsUnit.mk0 (r : K) hrK).map Polynomial.C).map (algebraMap (Polynomial K) CK')
  let φ : CK →+* CK' := IsLocalization.lift hunit_SR
  let toK_CK : R →+* CK := (algebraMap C CK).comp (algebraMap R C)
  have hunit_R : ∀ r : nonZeroDivisors R, IsUnit (toK_CK r.1) := fun r ↦ by
    have hr0 : r.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp r.2
    exact IsLocalization.map_units CK (⟨algebraMap R C r.1, ⟨r.1, hr0, rfl⟩⟩ : SR)
  let KtoCK : K →+* CK := IsLocalization.lift hunit_R
  let polyKtoCK : Polynomial K →+* CK :=
    Polynomial.eval₂RingHom KtoCK (algebraMap (Polynomial R) CK Polynomial.X)
  have hcomp_R : polyKtoCK.comp (Polynomial.mapRingHom R.subtype) =
      algebraMap (Polynomial R) CK := by
    apply Polynomial.ringHom_ext
    · intro r
      change polyKtoCK (Polynomial.map R.subtype (Polynomial.C r)) =
        algebraMap (Polynomial R) CK (Polynomial.C r)
      rw [Polynomial.map_C]
      have h1 : polyKtoCK (Polynomial.C (R.subtype r)) = KtoCK (R.subtype r) := by
        simp [polyKtoCK]
      rw [h1]
      change KtoCK (algebraMap R K r) = algebraMap R CK r
      rw [IsLocalization.lift_eq]
      rfl
    · simp [polyKtoCK]
  have hu_fK : IsUnit (polyKtoCK fK) := by
    have heq : polyKtoCK fK = algebraMap (Polynomial R) CK f := RingHom.congr_fun hcomp_R f
    rw [heq]
    have hfC : IsUnit (algebraMap (Polynomial R) C f) := IsLocalization.Away.algebraMap_isUnit f
    have hcomp_C : algebraMap (Polynomial R) CK =
        (algebraMap C CK).comp (algebraMap (Polynomial R) C) := rfl
    rw [hcomp_C, RingHom.comp_apply]
    exact hfC.map _
  let ψ : CK' →+* CK := IsLocalization.Away.lift fK hu_fK
  have hleft : φ.comp ψ = RingHom.id CK' := by
    apply IsLocalization.ringHom_ext (Submonoid.powers fK)
    apply Polynomial.ringHom_ext
    · intro a
      obtain ⟨r, s, hs, ha⟩ := IsFractionRing.div_surjective (A := R) a
      rw [← ha]
      have hs0 : s ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs
      have heq_a : ∀ (g : Polynomial K →+* CK'),
          g (Polynomial.C (algebraMap R K r / algebraMap R K s)) *
            g (Polynomial.C (algebraMap R K s)) =
          g (Polynomial.C (algebraMap R K r)) := fun g ↦ by
        rw [← map_mul, ← Polynomial.C_mul, div_mul_cancel₀ _ (by
          intro h0
          exact hs0 (IsFractionRing.injective R K (h0.trans (map_zero _).symm)))]
      have hunit_s : IsUnit (algebraMap (Polynomial K) CK'
          (Polynomial.C (algebraMap R K s))) :=
        ((IsUnit.mk0 (s : K) (fun h0 ↦ hs0 (Subtype.ext h0))).map Polynomial.C).map _
      apply hunit_s.mul_left_injective
      have hLHS := heq_a ((φ.comp ψ).comp (algebraMap (Polynomial K) CK'))
      have hRHS := heq_a ((RingHom.id CK').comp (algebraMap (Polynomial K) CK'))
      have hbase : ∀ t : R, (φ.comp ψ) (algebraMap (Polynomial K) CK'
          (Polynomial.C (algebraMap R K t))) =
          algebraMap (Polynomial K) CK' (Polynomial.C (algebraMap R K t)) := fun t ↦ by
        change φ (ψ (algebraMap (Polynomial K) CK' (Polynomial.C (algebraMap R K t)))) = _
        rw [IsLocalization.Away.lift_eq]
        have h1 : polyKtoCK (Polynomial.C (algebraMap R K t)) = KtoCK (algebraMap R K t) := by
          simp [polyKtoCK]
        rw [h1]
        rw [IsLocalization.lift_eq]
        change φ (algebraMap C CK (algebraMap R C t)) = _
        rw [IsLocalization.lift_eq]
        change toCK' (algebraMap (Polynomial R) C (Polynomial.C t)) = _
        rw [IsLocalization.Away.lift_eq]
        simp [gPoly]
      calc (φ.comp ψ) (algebraMap (Polynomial K) CK'
              (Polynomial.C (algebraMap R K r / algebraMap R K s))) *
            algebraMap (Polynomial K) CK' (Polynomial.C (algebraMap R K s))
          = (φ.comp ψ) (algebraMap (Polynomial K) CK'
              (Polynomial.C (algebraMap R K r / algebraMap R K s))) *
            (φ.comp ψ) (algebraMap (Polynomial K) CK' (Polynomial.C (algebraMap R K s))) := by
              rw [hbase s]
        _ = (φ.comp ψ) (algebraMap (Polynomial K) CK' (Polynomial.C (algebraMap R K r))) := by
              simpa [RingHom.comp_apply] using hLHS
        _ = algebraMap (Polynomial K) CK' (Polynomial.C (algebraMap R K r)) := hbase r
        _ = algebraMap (Polynomial K) CK'
              (Polynomial.C (algebraMap R K r / algebraMap R K s)) *
            algebraMap (Polynomial K) CK' (Polynomial.C (algebraMap R K s)) := by
              simpa using hRHS.symm
    · change φ (ψ (algebraMap (Polynomial K) CK' Polynomial.X)) =
        algebraMap (Polynomial K) CK' Polynomial.X
      rw [IsLocalization.Away.lift_eq]
      have h1 : polyKtoCK Polynomial.X = algebraMap (Polynomial R) CK Polynomial.X := by
        simp [polyKtoCK]
      rw [h1]
      change φ (algebraMap C CK (algebraMap (Polynomial R) C Polynomial.X)) = _
      rw [IsLocalization.lift_eq]
      change toCK' (algebraMap (Polynomial R) C Polynomial.X) = _
      rw [IsLocalization.Away.lift_eq]
      simp [gPoly]
  have hright : ψ.comp φ = RingHom.id CK := by
    apply IsLocalization.ringHom_ext SR
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    apply Polynomial.ringHom_ext
    · intro r
      change ψ (φ (algebraMap C CK (algebraMap (Polynomial R) C (Polynomial.C r)))) =
        algebraMap C CK (algebraMap (Polynomial R) C (Polynomial.C r))
      rw [IsLocalization.lift_eq]
      change ψ (toCK' (algebraMap (Polynomial R) C (Polynomial.C r))) = _
      rw [IsLocalization.Away.lift_eq]
      have h1 : gPoly (Polynomial.C r) =
          algebraMap (Polynomial K) CK' (Polynomial.C (r : K)) := by
        simp [gPoly]
      rw [h1, IsLocalization.Away.lift_eq]
      have h2 : polyKtoCK (Polynomial.C (r : K)) = KtoCK (r : K) := by
        simp [polyKtoCK]
      rw [h2]
      change KtoCK (algebraMap R K r) = _
      rw [IsLocalization.lift_eq]
      rfl
    · change ψ (φ (algebraMap C CK (algebraMap (Polynomial R) C Polynomial.X))) =
        algebraMap C CK (algebraMap (Polynomial R) C Polynomial.X)
      rw [IsLocalization.lift_eq]
      change ψ (toCK' (algebraMap (Polynomial R) C Polynomial.X)) = _
      rw [IsLocalization.Away.lift_eq]
      have h1 : gPoly Polynomial.X = algebraMap (Polynomial K) CK' Polynomial.X := by
        simp [gPoly]
      rw [h1, IsLocalization.Away.lift_eq]
      simp [polyKtoCK]
      rfl
  exact ⟨RingEquiv.ofRingHom φ ψ hleft hright⟩

private lemma polyGauss_equiv_localization_away {K : Type u} [NormedField K] [IsUltrametricDist K]
    (f : Polynomial (NormedField.valuationSubring K)) (hf0 : IsUnit (f.coeff 0)) :
    let R := NormedField.valuationSubring K
    let C := Localization.Away f
    let Sm : Submonoid C :=
      Submonoid.map (algebraMap (Polynomial R) C) (polyGaussPrime R).primeCompl
    ∃ e : Localization Sm ≃+* Localization.AtPrime (polyGaussPrime R),
      ∀ c, e (algebraMap C (Localization Sm) c) = awayToPolyGauss hf0 c := by
  let R := NormedField.valuationSubring K
  let C := Localization.Away f
  let Sm : Submonoid C :=
    Submonoid.map (algebraMap (Polynomial R) C) (polyGaussPrime R).primeCompl
  let Vm := Localization.AtPrime (polyGaussPrime R)
  let LV := Localization Sm
  have hunit_Sm : ∀ x : Sm, IsUnit (awayToPolyGauss hf0 x.1) := by
    rintro ⟨_, p, hp, rfl⟩
    rw [awayToPolyGauss_algebraMap]
    exact IsLocalization.map_units Vm (⟨p, hp⟩ : (polyGaussPrime R).primeCompl)
  let φ : LV →+* Vm := IsLocalization.lift hunit_Sm
  have hunit_Vm : ∀ s : (polyGaussPrime R).primeCompl,
      IsUnit (algebraMap (Polynomial R) LV s.1) := fun s ↦ by
    have hs : algebraMap (Polynomial R) C s.1 ∈ Sm := ⟨s.1, s.2, rfl⟩
    exact IsLocalization.map_units LV (⟨algebraMap (Polynomial R) C s.1, hs⟩ : Sm)
  let ψ : Vm →+* LV := IsLocalization.lift hunit_Vm
  have hleft : φ.comp ψ = RingHom.id Vm := by
    apply IsLocalization.ringHom_ext (polyGaussPrime R).primeCompl
    apply Polynomial.ringHom_ext
    · intro r
      change φ (ψ (algebraMap (Polynomial R) Vm (Polynomial.C r))) =
        algebraMap (Polynomial R) Vm (Polynomial.C r)
      rw [IsLocalization.lift_eq]
      change φ (algebraMap C LV (algebraMap (Polynomial R) C (Polynomial.C r))) = _
      rw [IsLocalization.lift_eq]
      exact awayToPolyGauss_algebraMap hf0 (Polynomial.C r)
    · change φ (ψ (algebraMap (Polynomial R) Vm Polynomial.X)) =
        algebraMap (Polynomial R) Vm Polynomial.X
      rw [IsLocalization.lift_eq]
      change φ (algebraMap C LV (algebraMap (Polynomial R) C Polynomial.X)) = _
      rw [IsLocalization.lift_eq]
      exact awayToPolyGauss_algebraMap hf0 Polynomial.X
  have hright : ψ.comp φ = RingHom.id LV := by
    apply IsLocalization.ringHom_ext Sm
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    apply Polynomial.ringHom_ext
    · intro r
      change ψ (φ (algebraMap C LV (algebraMap (Polynomial R) C (Polynomial.C r)))) =
        algebraMap C LV (algebraMap (Polynomial R) C (Polynomial.C r))
      rw [IsLocalization.lift_eq]
      change ψ (awayToPolyGauss hf0 (algebraMap (Polynomial R) C (Polynomial.C r))) = _
      unfold awayToPolyGauss
      rw [IsLocalization.Away.lift_eq, IsLocalization.lift_eq]
      rfl
    · change ψ (φ (algebraMap C LV (algebraMap (Polynomial R) C Polynomial.X))) =
        algebraMap C LV (algebraMap (Polynomial R) C Polynomial.X)
      rw [IsLocalization.lift_eq]
      change ψ (awayToPolyGauss hf0 (algebraMap (Polynomial R) C Polynomial.X)) = _
      unfold awayToPolyGauss
      rw [IsLocalization.Away.lift_eq, IsLocalization.lift_eq]
      rfl
  exact ⟨RingEquiv.ofRingHom φ ψ hleft hright, fun c ↦ IsLocalization.lift_eq hunit_Sm c⟩

end RankHelpers

section MainRankTheorem

private lemma free_and_finrank_bt_and_K {K : Type u} [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K]
    (f : Polynomial (NormedField.valuationSubring K)) (hf0 : IsUnit (f.coeff 0))
    (D : Type u) [CommRing D] [IsDomain D]
    [Algebra (Localization.Away f) D] [Module.Finite (Localization.Away f) D]
    [FaithfulSMul (Localization.Away f) D]
    [Algebra (Localization.Away f) (HenselianPolyOrigin (NormedField.valuationSubring K))]
    (hH_map : algebraMap (Localization.Away f)
        (HenselianPolyOrigin (NormedField.valuationSubring K)) =
      awayToHenselianPolyOrigin hf0)
    [Algebra (Localization.Away f) K]
    (hK_map : algebraMap (Localization.Away f) K = awayToField hf0) :
    Module.Free (Localization.AtPrime (henselianPolyOriginIdealX (NormedField.valuationSubring K)))
      (Localization.AtPrime (henselianPolyOriginIdealX (NormedField.valuationSubring K))
        ⊗[HenselianPolyOrigin (NormedField.valuationSubring K)]
        (HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[Localization.Away f] D)) ∧
    Module.Finite
      (Localization.AtPrime (henselianPolyOriginIdealX (NormedField.valuationSubring K)))
      (Localization.AtPrime (henselianPolyOriginIdealX (NormedField.valuationSubring K))
        ⊗[HenselianPolyOrigin (NormedField.valuationSubring K)]
        (HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[Localization.Away f] D)) ∧
    Module.finrank K (K ⊗[Localization.Away f] D) =
      Module.finrank
        (Localization.AtPrime (henselianPolyOriginIdealX (NormedField.valuationSubring K)))
        (Localization.AtPrime (henselianPolyOriginIdealX (NormedField.valuationSubring K))
          ⊗[HenselianPolyOrigin (NormedField.valuationSubring K)]
          (HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[Localization.Away f] D)) := by
  classical
  let R := NormedField.valuationSubring K
  let C := Localization.Away f
  let A_H := HenselianPolyOrigin R
  let D_H := A_H ⊗[C] D
  let Bt := Localization.AtPrime (henselianPolyOriginIdealX R)
  have hf_ne : f ≠ 0 := fun h0 ↦ not_isUnit_zero (by
    rw [h0, Polynomial.coeff_zero] at hf0
    exact hf0)
  have _ : IsDomain C := isDomain_localization_away_of_ne_zero f hf_ne
  have _ : Module.IsTorsionFree C D := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro c d hcd
    by_cases hd : d = 0
    · exact .inr hd
    · left
      rw [Algebra.smul_def] at hcd
      have hc0 : algebraMap C D c = 0 := (mul_eq_zero.mp hcd).resolve_right hd
      exact (FaithfulSMul.algebraMap_injective C D) (hc0.trans (map_zero _).symm)
  let SR : Submonoid C :=
    { carrier := {x : C | ∃ r : R, r ≠ 0 ∧ algebraMap R C r = x}
      mul_mem' := fun ⟨r₁, hr₁, h₁⟩ ⟨r₂, hr₂, h₂⟩ ↦
        ⟨r₁ * r₂, mul_ne_zero hr₁ hr₂, by rw [map_mul, h₁, h₂]⟩
      one_mem' := ⟨1, one_ne_zero, map_one _⟩ }
  let CK := Localization SR
  obtain ⟨eCK⟩ := localization_equiv_away_field f hf0
  let fK : Polynomial K := f.map R.subtype
  have hfK_ne : fK ≠ 0 := fun h0 ↦ hf_ne (AddMonoidAlgebra.ext (Finsupp.ext fun i ↦
    Subtype.ext (by
      have hc := congrArg (fun P : Polynomial K ↦ P.coeff i) h0
      simpa [fK] using hc)))
  have _ : IsDomain (Localization.Away fK) := isDomain_localization_away_of_ne_zero fK hfK_ne
  have _ : IsPrincipalIdealRing (Localization.Away fK) :=
    IsLocalization.isPrincipalIdealRing (Submonoid.powers fK) _
  have _ : IsDomain CK := Function.Injective.isDomain eCK.toRingHom eCK.injective
  have _ : IsPrincipalIdealRing CK := IsPrincipalIdealRing.of_surjective eCK.symm.toRingHom
    eCK.symm.surjective
  let _ : Module.IsTorsionFree CK (LocalizedModule SR D) := inferInstance
  let eCK_D : LocalizedModule SR D ≃ₗ[CK] (CK ⊗[C] D) :=
    LocalizedModule.equivTensorProduct SR D
  have _ : Module.IsTorsionFree CK (CK ⊗[C] D) :=
    Module.isTorsionFree_iff_smul_eq_zero.mpr fun r m hrm ↦ by
      have h0 : r • eCK_D.symm m = 0 := by
        rw [← LinearEquiv.map_smul, hrm, map_zero]
      rcases smul_eq_zero.mp h0 with hr | hm
      · exact .inl hr
      · exact .inr (eCK_D.symm.injective (hm.trans (map_zero _).symm))
  have _ : Module.Finite CK (CK ⊗[C] D) := Module.Finite.base_change C CK D
  have _ : Module.Free CK (CK ⊗[C] D) :=
    Module.free_of_finite_type_torsion_free' (R := CK) (M := CK ⊗[C] D)
  have hSR_Bt : ∀ x : SR,
      IsUnit ((algebraMap A_H Bt).comp (algebraMap C A_H) x.1) := by
    rintro ⟨_, r, hr, rfl⟩
    have halg : algebraMap C A_H (algebraMap R C r) =
        polyToHenselianPolyOrigin K (Polynomial.C r) := by
      rw [hH_map]
      change awayToHenselianPolyOrigin hf0 (algebraMap (Polynomial R) C (Polynomial.C r)) = _
      dsimp only [awayToHenselianPolyOrigin]
      rw [IsLocalization.Away.lift_eq]
    rw [RingHom.comp_apply, halg]
    exact IsLocalization.map_units Bt
      (⟨polyToHenselianPolyOrigin K (Polynomial.C r),
        algebraMap_notMem_henselianPolyOriginIdealX K hr⟩ :
        (henselianPolyOriginIdealX R).primeCompl)
  let CKtoBt : CK →+* Bt := IsLocalization.lift hSR_Bt
  let _ : Algebra CK Bt := CKtoBt.toAlgebra
  let _ : Algebra C Bt :=
    { smul := (· • ·)
      algebraMap := (algebraMap A_H Bt).comp (algebraMap C A_H)
      commutes' := fun _ _ ↦ mul_comm _ _
      smul_def' := fun c b ↦ by
        induction b using Localization.induction_on with | H x =>
        rcases x with ⟨y, s⟩
        change (c • Localization.mk y s) =
          algebraMap A_H Bt (algebraMap C A_H c) * Localization.mk y s
        rw [Localization.smul_mk, Algebra.smul_def]
        change Localization.mk (algebraMap C A_H c * y) s =
          Localization.mk (algebraMap C A_H c) 1 * Localization.mk y s
        rw [Localization.mk_mul, one_mul] }
  have _ : IsScalarTower C CK Bt := ⟨fun c k b ↦ by
    have h1 : (c • k) • b = CKtoBt (algebraMap C CK c * k) * b := by
      change CKtoBt (c • k) * b = _
      rw [Algebra.smul_def]
    have h2 : c • (k • b) =
        ((algebraMap A_H Bt).comp (algebraMap C A_H)) c * (CKtoBt k * b) := by
      rw [Algebra.smul_def]
      rfl
    rw [h1, h2, map_mul, mul_assoc, IsLocalization.lift_eq hSR_Bt c]⟩
  let eBt_DH : (Bt ⊗[A_H] D_H) ≃ₗ[Bt] (Bt ⊗[CK] (CK ⊗[C] D)) :=
    (AlgebraTensorModule.cancelBaseChange C A_H Bt Bt D).trans
      (AlgebraTensorModule.cancelBaseChange C CK Bt Bt D).symm
  have hBt_DH_free_rank := free_and_finrank_baseChange (B := CK) (E := Bt) (M := CK ⊗[C] D)
  have _ : Module.Free Bt (Bt ⊗[A_H] D_H) := Module.Free.of_equiv eBt_DH.symm
  have _ : Module.Finite Bt (Bt ⊗[A_H] D_H) := Module.Finite.equiv eBt_DH.symm
  have hBt_rank : Module.finrank Bt (Bt ⊗[A_H] D_H) = Module.finrank CK (CK ⊗[C] D) := by
    rw [eBt_DH.finrank_eq, hBt_DH_free_rank.2]
  have hK_eq : Module.finrank K (K ⊗[C] D) = Module.finrank CK (CK ⊗[C] D) := by
    have hSR_K : ∀ x : SR, IsUnit (algebraMap C K x.1) := by
      rintro ⟨_, r, hr, rfl⟩
      rw [hK_map]
      change IsUnit (awayToField hf0 (algebraMap (Polynomial R) C (Polynomial.C r)))
      rw [awayToField_algebraMap, Polynomial.coeff_C_zero]
      exact IsUnit.mk0 (r : K) (fun h0 ↦ hr (Subtype.ext h0))
    let CKtoK : CK →+* K := IsLocalization.lift hSR_K
    let _ : Algebra CK K := CKtoK.toAlgebra
    have _ : IsScalarTower C CK K := IsScalarTower.of_algebraMap_eq fun c ↦
      (IsLocalization.lift_eq hSR_K c).symm
    have heK : (K ⊗[CK] (CK ⊗[C] D)) ≃ₗ[K] (K ⊗[C] D) :=
      AlgebraTensorModule.cancelBaseChange C CK K K D
    rw [← heK.finrank_eq]
    exact (free_and_finrank_baseChange (B := CK) (E := K) (M := CK ⊗[C] D)).2
  exact ⟨inferInstance, inferInstance, hK_eq.trans hBt_rank.symm⟩

private lemma vm_tensor_free_of_faithful {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K]
    (f : Polynomial (NormedField.valuationSubring K)) (hf0 : IsUnit (f.coeff 0))
    (D : Type u) [CommRing D] [IsDomain D]
    [Algebra (Localization.Away f) D] [Module.Finite (Localization.Away f) D]
    [FaithfulSMul (Localization.Away f) D]
    [Algebra (Localization.Away f)
      (Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K)))]
    (hVm_map : algebraMap (Localization.Away f)
        (Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K))) =
      awayToPolyGauss hf0) :
    Module.Free (Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K)))
      (Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K))
        ⊗[Localization.Away f] D) := by
  classical
  let R := NormedField.valuationSubring K
  let C := Localization.Away f
  let Vm := Localization.AtPrime (polyGaussPrime R)
  have hf_ne : f ≠ 0 := fun h0 ↦ not_isUnit_zero (by
    rw [h0, Polynomial.coeff_zero] at hf0
    exact hf0)
  have _ : IsDomain C := isDomain_localization_away_of_ne_zero f hf_ne
  have _ : Module.IsTorsionFree C D := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro c d hcd
    by_cases hd : d = 0
    · exact .inr hd
    · left
      rw [Algebra.smul_def] at hcd
      have hc0 : algebraMap C D c = 0 := (mul_eq_zero.mp hcd).resolve_right hd
      exact (FaithfulSMul.algebraMap_injective C D) (hc0.trans (map_zero _).symm)
  let Sm : Submonoid C :=
    Submonoid.map (algebraMap (Polynomial R) C) (polyGaussPrime R).primeCompl
  let LV := Localization Sm
  obtain ⟨eVm, heVm⟩ := polyGauss_equiv_localization_away f hf0
  let _ : Module.IsTorsionFree LV (LocalizedModule Sm D) := inferInstance
  let eLV_D : LocalizedModule Sm D ≃ₗ[LV] (LV ⊗[C] D) :=
    LocalizedModule.equivTensorProduct Sm D
  let _ : IsDomain Vm :=
    IsLocalization.isDomain_localization (polyGaussPrime R).primeCompl_le_nonZeroDivisors
  have _ : ValuationRing Vm := valuationRing_localization_polyGaussPrime R
  let _ : Algebra LV Vm := eVm.toRingHom.toAlgebra
  have _ : IsScalarTower C LV Vm := ⟨fun c l v ↦ by
    simp only [Algebra.smul_def, map_mul, mul_assoc]
    rw [show algebraMap LV Vm (algebraMap C LV c) = algebraMap C Vm c from
      (heVm c).trans (congrArg (fun φ : C →+* Vm ↦ φ c) hVm_map.symm)]⟩
  let eVm_alg : LV ≃ₐ[C] Vm :=
    { __ := eVm
      commutes' := fun c ↦ (heVm c).trans (congrArg (fun φ : C →+* Vm ↦ φ c) hVm_map.symm) }
  let eLV_Vm : (LV ⊗[C] D) ≃ₗ[C] (Vm ⊗[C] D) :=
    AlgebraTensorModule.congr eVm_alg.toLinearEquiv (LinearEquiv.refl C D)
  have heLV_smul : ∀ (l : LV) (y : LV ⊗[C] D), eLV_Vm (l • y) = (eVm l) • eLV_Vm y := by
    intro l y
    induction y using TensorProduct.inductionOn with
    | tmul a d =>
      change eLV_Vm ((l * a) ⊗ₜ[C] d) = (eVm l) • ((eVm a) ⊗ₜ[C] d)
      simp [eLV_Vm, eVm_alg, TensorProduct.smul_tmul']
    | add x y hx hy => simp [smul_add, map_add, hx, hy]
  have _ : Module.IsTorsionFree Vm (Vm ⊗[C] D) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro r m hrm
    have hr' : eVm.symm r • eLV_D.symm (eLV_Vm.symm m) = 0 := by
      apply eLV_D.injective
      apply eLV_Vm.injective
      rw [map_zero, map_zero, LinearEquiv.map_smul, eLV_D.apply_symm_apply, heLV_smul,
        eVm.apply_symm_apply, eLV_Vm.apply_symm_apply, hrm]
    rcases smul_eq_zero.mp hr' with hr0 | hm0
    · exact .inl (eVm.symm.injective (hr0.trans (map_zero _).symm))
    · exact .inr (eLV_Vm.symm.injective (eLV_D.symm.injective (hm0.trans (map_zero _).symm)))
  have _ : Module.Finite Vm (Vm ⊗[C] D) := Module.Finite.base_change C Vm D
  exact PaperLib.ValuationRing.free_of_fg_torsionFree_valuationRing Vm (Vm ⊗[C] D)

private lemma polyToBm_isUnit_of_notMem_polyGauss {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] (s : (polyGaussPrime (NormedField.valuationSubring K)).primeCompl) :
    IsUnit (algebraMap (HenselianPolyOrigin (NormedField.valuationSubring K))
      (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K)))
      (polyToHenselianPolyOrigin K s.1)) := by
  let R := NormedField.valuationSubring K
  have hnot : polyToHenselianPolyOrigin K s.1 ∉ henselianPolyOriginIdealMax R := by
    intro hmem
    have hmem' : s.1 ∈ (henselianPolyOriginIdealMax R).comap (polyToHenselianPolyOrigin K) :=
      hmem
    rw [henselianPolyOriginIdealMax_comap_poly] at hmem'
    exact s.2 hmem'
  exact IsLocalization.map_units (Localization.AtPrime (henselianPolyOriginIdealMax R))
    (⟨polyToHenselianPolyOrigin K s.1, hnot⟩ : (henselianPolyOriginIdealMax R).primeCompl)

private noncomputable def vmToBmHom (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] :
    Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K)) →+*
      Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K)) :=
  IsLocalization.lift
    (g := (algebraMap (HenselianPolyOrigin (NormedField.valuationSubring K))
      (Localization.AtPrime
        (henselianPolyOriginIdealMax (NormedField.valuationSubring K)))).comp
      (polyToHenselianPolyOrigin K))
    (polyToBm_isUnit_of_notMem_polyGauss (K := K))

private lemma vmToBmHom_algebraMap_eq {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K]
    (f : Polynomial (NormedField.valuationSubring K)) (hf0 : IsUnit (f.coeff 0))
    [Algebra (Localization.Away f) (HenselianPolyOrigin (NormedField.valuationSubring K))]
    (hH_map : algebraMap (Localization.Away f)
        (HenselianPolyOrigin (NormedField.valuationSubring K)) =
      awayToHenselianPolyOrigin hf0)
    [Algebra (Localization.Away f)
      (Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K)))]
    (hVm_map : algebraMap (Localization.Away f)
        (Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K))) =
      awayToPolyGauss hf0) (c : Localization.Away f) :
    algebraMap (HenselianPolyOrigin (NormedField.valuationSubring K))
        (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K)))
        (algebraMap (Localization.Away f)
          (HenselianPolyOrigin (NormedField.valuationSubring K)) c) =
      vmToBmHom K
        (algebraMap (Localization.Away f)
          (Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K))) c) := by
  let R := NormedField.valuationSubring K
  let C := Localization.Away f
  let A_H := HenselianPolyOrigin R
  let Vm := Localization.AtPrime (polyGaussPrime R)
  let Bm := Localization.AtPrime (henselianPolyOriginIdealMax R)
  rw [hH_map, hVm_map]
  induction c using Localization.induction_on with | H x =>
  rcases x with ⟨p, s⟩
  change algebraMap A_H Bm (awayToHenselianPolyOrigin hf0 (Localization.mk p s)) =
    vmToBmHom K (awayToPolyGauss hf0 (Localization.mk p s))
  obtain ⟨n, hn⟩ := s.2
  have hmul : algebraMap (Polynomial R) C s.1 * Localization.mk p s =
      algebraMap (Polynomial R) C p := by
    change Localization.mk s.1 1 * Localization.mk p s = Localization.mk p 1
    rw [Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp⟩
  have hunit_s : IsUnit (algebraMap A_H Bm
      (awayToHenselianPolyOrigin hf0 (algebraMap (Polynomial R) C s.1))) := by
    rw [awayToHenselianPolyOrigin_algebraMap]
    have hs_not : s.1 ∉ polyGaussPrime R := by
      intro hmem
      rw [← hn] at hmem
      have hfmem := (isPrime_polyGaussPrime R).mem_of_pow_mem n hmem
      exact (IsLocalRing.mem_maximalIdeal _).mp ((mem_polyGaussPrime_iff f).mp hfmem 0) hf0
    exact polyToBm_isUnit_of_notMem_polyGauss ⟨s.1, hs_not⟩
  apply hunit_s.mul_left_injective
  have hs_eq : vmToBmHom K (awayToPolyGauss hf0 (algebraMap (Polynomial R) C s.1)) =
      algebraMap A_H Bm (awayToHenselianPolyOrigin hf0 (algebraMap (Polynomial R) C s.1)) := by
    rw [awayToPolyGauss_algebraMap, awayToHenselianPolyOrigin_algebraMap]
    exact IsLocalization.lift_eq (polyToBm_isUnit_of_notMem_polyGauss (K := K)) s.1
  have hp_eq : vmToBmHom K (awayToPolyGauss hf0 (algebraMap (Polynomial R) C p)) =
      algebraMap A_H Bm (awayToHenselianPolyOrigin hf0 (algebraMap (Polynomial R) C p)) := by
    rw [awayToPolyGauss_algebraMap, awayToHenselianPolyOrigin_algebraMap]
    exact IsLocalization.lift_eq (polyToBm_isUnit_of_notMem_polyGauss (K := K)) p
  have h1 : algebraMap A_H Bm (awayToHenselianPolyOrigin hf0 (algebraMap (Polynomial R) C s.1)) *
      algebraMap A_H Bm (awayToHenselianPolyOrigin hf0 (Localization.mk p s)) =
      algebraMap A_H Bm (awayToHenselianPolyOrigin hf0 (algebraMap (Polynomial R) C p)) := by
    rw [← map_mul, ← map_mul, hmul]
  have h2 : algebraMap A_H Bm (awayToHenselianPolyOrigin hf0 (algebraMap (Polynomial R) C s.1)) *
      vmToBmHom K (awayToPolyGauss hf0 (Localization.mk p s)) =
      vmToBmHom K (awayToPolyGauss hf0 (algebraMap (Polynomial R) C p)) := by
    rw [← hs_eq, ← map_mul, ← map_mul, hmul]
  have h12 := h1.trans (hp_eq.symm.trans h2.symm)
  dsimp only
  rw [mul_comm (algebraMap A_H Bm _) _, mul_comm (algebraMap A_H Bm _) (vmToBmHom K _)] at h12
  exact h12

private lemma free_and_finrank_bm_and_resVm {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K]
    (f : Polynomial (NormedField.valuationSubring K)) (hf0 : IsUnit (f.coeff 0))
    (D : Type u) [CommRing D] [IsDomain D]
    [Algebra (Localization.Away f) D] [Module.Finite (Localization.Away f) D]
    [FaithfulSMul (Localization.Away f) D]
    [Algebra (Localization.Away f) (HenselianPolyOrigin (NormedField.valuationSubring K))]
    (hH_map : algebraMap (Localization.Away f)
        (HenselianPolyOrigin (NormedField.valuationSubring K)) =
      awayToHenselianPolyOrigin hf0)
    [Algebra (Localization.Away f)
      (Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K)))]
    (hVm_map : algebraMap (Localization.Away f)
        (Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K))) =
      awayToPolyGauss hf0) :
    Module.Free
      (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K)))
      (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K))
        ⊗[HenselianPolyOrigin (NormedField.valuationSubring K)]
        (HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[Localization.Away f] D)) ∧
    Module.Finite
      (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K)))
      (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K))
        ⊗[HenselianPolyOrigin (NormedField.valuationSubring K)]
        (HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[Localization.Away f] D)) ∧
    Module.finrank
      (IsLocalRing.ResidueField
        (Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K))))
      ((IsLocalRing.ResidueField
          (Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K))))
        ⊗[Localization.Away f] D) =
      Module.finrank
        (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K)))
        (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K))
          ⊗[HenselianPolyOrigin (NormedField.valuationSubring K)]
          (HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[Localization.Away f] D)) := by
  classical
  let R := NormedField.valuationSubring K
  let C := Localization.Away f
  let A_H := HenselianPolyOrigin R
  let D_H := A_H ⊗[C] D
  let Bm := Localization.AtPrime (henselianPolyOriginIdealMax R)
  let Vm := Localization.AtPrime (polyGaussPrime R)
  have _ : Module.Finite Vm (Vm ⊗[C] D) := Module.Finite.base_change C Vm D
  have _ : Module.Free Vm (Vm ⊗[C] D) := vm_tensor_free_of_faithful f hf0 D hVm_map
  let _ : Algebra Vm Bm := (vmToBmHom K).toAlgebra
  let _ : Algebra C Bm :=
    { smul := (· • ·)
      algebraMap := (algebraMap A_H Bm).comp (algebraMap C A_H)
      commutes' := fun _ _ ↦ mul_comm _ _
      smul_def' := fun c b ↦ by
        induction b using Localization.induction_on with | H x =>
        rcases x with ⟨y, s⟩
        change (c • Localization.mk y s) =
          algebraMap A_H Bm (algebraMap C A_H c) * Localization.mk y s
        rw [Localization.smul_mk, Algebra.smul_def]
        change Localization.mk (algebraMap C A_H c * y) s =
          Localization.mk (algebraMap C A_H c) 1 * Localization.mk y s
        rw [Localization.mk_mul, one_mul] }
  have _ : IsScalarTower C A_H Bm := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower C Vm Bm :=
    IsScalarTower.of_algebraMap_eq fun c ↦ vmToBmHom_algebraMap_eq f hf0 hH_map hVm_map c
  let eBm_DH : (Bm ⊗[A_H] D_H) ≃ₗ[Bm] (Bm ⊗[Vm] (Vm ⊗[C] D)) :=
    (AlgebraTensorModule.cancelBaseChange C A_H Bm Bm D).trans
      (AlgebraTensorModule.cancelBaseChange C Vm Bm Bm D).symm
  have hBm_DH_free_rank := free_and_finrank_baseChange (B := Vm) (E := Bm) (M := Vm ⊗[C] D)
  have _ : Module.Free Bm (Bm ⊗[A_H] D_H) := Module.Free.of_equiv eBm_DH.symm
  have _ : Module.Finite Bm (Bm ⊗[A_H] D_H) := Module.Finite.equiv eBm_DH.symm
  have hBm_rank : Module.finrank Bm (Bm ⊗[A_H] D_H) = Module.finrank Vm (Vm ⊗[C] D) := by
    rw [eBm_DH.finrank_eq, hBm_DH_free_rank.2]
  have hκVm_eq : Module.finrank (IsLocalRing.ResidueField Vm)
      ((IsLocalRing.ResidueField Vm) ⊗[C] D) = Module.finrank Vm (Vm ⊗[C] D) := by
    let κVm := IsLocalRing.ResidueField Vm
    have heκ : (κVm ⊗[Vm] (Vm ⊗[C] D)) ≃ₗ[κVm] (κVm ⊗[C] D) :=
      AlgebraTensorModule.cancelBaseChange C Vm κVm κVm D
    rw [← heκ.finrank_eq]
    exact (free_and_finrank_baseChange (B := Vm) (E := κVm) (M := Vm ⊗[C] D)).2
  exact ⟨inferInstance, inferInstance, hκVm_eq.trans hBm_rank.symm⟩

private lemma connectedComponent_split_finrank {K : Type u} [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K]
    (D_H : Type u) [CommRing D_H]
    [Algebra (HenselianPolyOrigin (NormedField.valuationSubring K)) D_H]
    [Module.Finite (HenselianPolyOrigin (NormedField.valuationSubring K)) D_H]
    [Fintype (ConnectedComponents (PrimeSpectrum D_H))]
    (hBt_free :
      Module.Free
        (Localization.AtPrime (henselianPolyOriginIdealX (NormedField.valuationSubring K)))
        (Localization.AtPrime (henselianPolyOriginIdealX (NormedField.valuationSubring K))
          ⊗[HenselianPolyOrigin (NormedField.valuationSubring K)] D_H))
    (hBm_free :
      Module.Free
        (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K)))
        (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K))
          ⊗[HenselianPolyOrigin (NormedField.valuationSubring K)] D_H)) :
    (∀ c : ConnectedComponents (PrimeSpectrum D_H),
      Module.Free
        (Localization.AtPrime (henselianPolyOriginIdealX (NormedField.valuationSubring K)))
        (Localization.AtPrime (henselianPolyOriginIdealX (NormedField.valuationSubring K))
          ⊗[HenselianPolyOrigin (NormedField.valuationSubring K)]
          (D_H ⧸ PrimeSpectrum.connectedComponentsIdeal c)) ∧
      Module.Free
        (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K)))
        (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K))
          ⊗[HenselianPolyOrigin (NormedField.valuationSubring K)]
          (D_H ⧸ PrimeSpectrum.connectedComponentsIdeal c)) ∧
      Module.finrank
          (Localization.AtPrime (henselianPolyOriginIdealX (NormedField.valuationSubring K)))
          (Localization.AtPrime (henselianPolyOriginIdealX (NormedField.valuationSubring K))
            ⊗[HenselianPolyOrigin (NormedField.valuationSubring K)]
            (D_H ⧸ PrimeSpectrum.connectedComponentsIdeal c)) =
        Module.finrank
          (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K)))
          (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K))
            ⊗[HenselianPolyOrigin (NormedField.valuationSubring K)]
            (D_H ⧸ PrimeSpectrum.connectedComponentsIdeal c))) ∧
    Module.finrank
        (Localization.AtPrime (henselianPolyOriginIdealX (NormedField.valuationSubring K)))
        (Localization.AtPrime (henselianPolyOriginIdealX (NormedField.valuationSubring K))
          ⊗[HenselianPolyOrigin (NormedField.valuationSubring K)] D_H) =
      ∑ c : ConnectedComponents (PrimeSpectrum D_H),
        Module.finrank
          (Localization.AtPrime (henselianPolyOriginIdealX (NormedField.valuationSubring K)))
          (Localization.AtPrime (henselianPolyOriginIdealX (NormedField.valuationSubring K))
            ⊗[HenselianPolyOrigin (NormedField.valuationSubring K)]
            (D_H ⧸ PrimeSpectrum.connectedComponentsIdeal c)) ∧
    Module.finrank
        (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K)))
        (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K))
          ⊗[HenselianPolyOrigin (NormedField.valuationSubring K)] D_H) =
      ∑ c : ConnectedComponents (PrimeSpectrum D_H),
        Module.finrank
          (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K)))
          (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K))
            ⊗[HenselianPolyOrigin (NormedField.valuationSubring K)]
            (D_H ⧸ PrimeSpectrum.connectedComponentsIdeal c)) := by
  classical
  let R := NormedField.valuationSubring K
  let A_H := HenselianPolyOrigin R
  let Bt := Localization.AtPrime (henselianPolyOriginIdealX R)
  let Bm := Localization.AtPrime (henselianPolyOriginIdealMax R)
  have _ : DiscreteTopology (ConnectedComponents (PrimeSpectrum D_H)) :=
    discreteTopology_connectedComponents_primeSpectrum_of_finite A_H D_H
  let Dc (c : ConnectedComponents (PrimeSpectrum D_H)) :=
    D_H ⧸ PrimeSpectrum.connectedComponentsIdeal c
  let eDec : D_H ≃ₗ[A_H] ∀ c, Dc c :=
    (algEquivPiQuotientConnectedComponentsIdeal (R := A_H) (S := D_H)).toLinearEquiv
  let eBt_pi : (Bt ⊗[A_H] D_H) ≃ₗ[Bt] ∀ c, (Bt ⊗[A_H] Dc c) :=
    (AlgebraTensorModule.congr (LinearEquiv.refl Bt Bt) eDec).trans
      (TensorProduct.piRight A_H Bt Bt Dc)
  let eBm_pi : (Bm ⊗[A_H] D_H) ≃ₗ[Bm] ∀ c, (Bm ⊗[A_H] Dc c) :=
    (AlgebraTensorModule.congr (LinearEquiv.refl Bm Bm) eDec).trans
      (TensorProduct.piRight A_H Bm Bm Dc)
  have _ : Module.Free Bt (Bt ⊗[A_H] D_H) := hBt_free
  have _ : Module.Free Bm (Bm ⊗[A_H] D_H) := hBm_free
  have _ : Module.Projective Bt (Bt ⊗[A_H] D_H) := Module.Projective.of_free
  have _ : Module.Projective Bm (Bm ⊗[A_H] D_H) := Module.Projective.of_free
  have _ : IsLocalRing Bt := IsLocalization.AtPrime.isLocalRing Bt (henselianPolyOriginIdealX R)
  have _ : IsLocalRing Bm := IsLocalization.AtPrime.isLocalRing Bm (henselianPolyOriginIdealMax R)
  have hBt_comp_free : ∀ c, Module.Free Bt (Bt ⊗[A_H] Dc c) := fun c ↦ by
    have _ : Module.Finite A_H (Dc c) := Module.Finite.quotient A_H _
    have _ : Module.Finite Bt (Bt ⊗[A_H] Dc c) := Module.Finite.base_change A_H Bt (Dc c)
    have _ : Module.Projective Bt (Bt ⊗[A_H] Dc c) := by
      let i : (Bt ⊗[A_H] Dc c) →ₗ[Bt] (Bt ⊗[A_H] D_H) :=
        eBt_pi.symm.toLinearMap.comp (LinearMap.single Bt (fun j ↦ Bt ⊗[A_H] Dc j) c)
      let p : (Bt ⊗[A_H] D_H) →ₗ[Bt] (Bt ⊗[A_H] Dc c) :=
        (LinearMap.proj c).comp eBt_pi.toLinearMap
      refine Module.Projective.of_split i p ?_
      apply LinearMap.ext
      intro x
      change (eBt_pi (eBt_pi.symm (Pi.single c x))) c = x
      rw [eBt_pi.apply_symm_apply, Pi.single_eq_same]
    have _ : Module.Flat Bt (Bt ⊗[A_H] Dc c) := Module.Flat.of_projective
    exact Module.free_of_flat_of_isLocalRing
  have hBm_comp_free : ∀ c, Module.Free Bm (Bm ⊗[A_H] Dc c) := fun c ↦ by
    have _ : Module.Finite A_H (Dc c) := Module.Finite.quotient A_H _
    have _ : Module.Finite Bm (Bm ⊗[A_H] Dc c) := Module.Finite.base_change A_H Bm (Dc c)
    have _ : Module.Projective Bm (Bm ⊗[A_H] Dc c) := by
      let i : (Bm ⊗[A_H] Dc c) →ₗ[Bm] (Bm ⊗[A_H] D_H) :=
        eBm_pi.symm.toLinearMap.comp (LinearMap.single Bm (fun j ↦ Bm ⊗[A_H] Dc j) c)
      let p : (Bm ⊗[A_H] D_H) →ₗ[Bm] (Bm ⊗[A_H] Dc c) :=
        (LinearMap.proj c).comp eBm_pi.toLinearMap
      refine Module.Projective.of_split i p ?_
      apply LinearMap.ext
      intro x
      change (eBm_pi (eBm_pi.symm (Pi.single c x))) c = x
      rw [eBm_pi.apply_symm_apply, Pi.single_eq_same]
    have _ : Module.Flat Bm (Bm ⊗[A_H] Dc c) := Module.Flat.of_projective
    exact Module.free_of_flat_of_isLocalRing
  let L := FractionRing A_H
  have hBt_L : ∀ s : (henselianPolyOriginIdealX R).primeCompl, IsUnit (algebraMap A_H L s.1) :=
    fun s ↦ IsUnit.mk0 _ (fun h0 ↦
      s.2 ((IsFractionRing.injective A_H L (h0.trans (map_zero _).symm)).symm ▸
        (henselianPolyOriginIdealX R).zero_mem))
  have hBm_L : ∀ s : (henselianPolyOriginIdealMax R).primeCompl, IsUnit (algebraMap A_H L s.1) :=
    fun s ↦ IsUnit.mk0 _ (fun h0 ↦
      s.2 ((IsFractionRing.injective A_H L (h0.trans (map_zero _).symm)).symm ▸
        (henselianPolyOriginIdealMax R).zero_mem))
  let BtToL : Bt →+* L := IsLocalization.lift hBt_L
  let BmToL : Bm →+* L := IsLocalization.lift hBm_L
  have hrank_comp : ∀ c,
      Module.finrank Bt (Bt ⊗[A_H] Dc c) = Module.finrank Bm (Bm ⊗[A_H] Dc c) := by
    intro c
    have _ : Module.Free Bt (Bt ⊗[A_H] Dc c) := hBt_comp_free c
    have _ : Module.Free Bm (Bm ⊗[A_H] Dc c) := hBm_comp_free c
    have _ : Module.Finite A_H (Dc c) := Module.Finite.quotient A_H _
    have _ : Module.Finite Bt (Bt ⊗[A_H] Dc c) := Module.Finite.base_change A_H Bt (Dc c)
    have _ : Module.Finite Bm (Bm ⊗[A_H] Dc c) := Module.Finite.base_change A_H Bm (Dc c)
    have hBt_eq : Module.finrank Bt (Bt ⊗[A_H] Dc c) = Module.finrank L (L ⊗[A_H] Dc c) := by
      let _ : Algebra Bt L := BtToL.toAlgebra
      have _ : IsScalarTower A_H Bt L := IsScalarTower.of_algebraMap_eq fun a ↦
        (IsLocalization.lift_eq hBt_L a).symm
      have hr := (free_and_finrank_baseChange (B := Bt) (E := L) (M := Bt ⊗[A_H] Dc c)).2
      have he : (L ⊗[Bt] (Bt ⊗[A_H] Dc c)) ≃ₗ[L] (L ⊗[A_H] Dc c) :=
        AlgebraTensorModule.cancelBaseChange A_H Bt L L (Dc c)
      rw [← hr]
      exact he.finrank_eq
    have hBm_eq : Module.finrank Bm (Bm ⊗[A_H] Dc c) = Module.finrank L (L ⊗[A_H] Dc c) := by
      let _ : Algebra Bm L := BmToL.toAlgebra
      have _ : IsScalarTower A_H Bm L := IsScalarTower.of_algebraMap_eq fun a ↦
        (IsLocalization.lift_eq hBm_L a).symm
      have hr := (free_and_finrank_baseChange (B := Bm) (E := L) (M := Bm ⊗[A_H] Dc c)).2
      have he : (L ⊗[Bm] (Bm ⊗[A_H] Dc c)) ≃ₗ[L] (L ⊗[A_H] Dc c) :=
        AlgebraTensorModule.cancelBaseChange A_H Bm L L (Dc c)
      rw [← hr]
      exact he.finrank_eq
    exact hBt_eq.trans hBm_eq.symm
  have hBt_sum : Module.finrank Bt (Bt ⊗[A_H] D_H) =
      ∑ c, Module.finrank Bt (Bt ⊗[A_H] Dc c) := by
    have _ : ∀ c, Module.Free Bt (Bt ⊗[A_H] Dc c) := hBt_comp_free
    have _ : ∀ c, Module.Finite Bt (Bt ⊗[A_H] Dc c) := fun c ↦ by
      have _ : Module.Finite A_H (Dc c) := Module.Finite.quotient A_H _
      exact Module.Finite.base_change A_H Bt (Dc c)
    have _ : Module.Finite Bt (Bt ⊗[A_H] D_H) := Module.Finite.base_change A_H Bt D_H
    let _ : Algebra Bt L := BtToL.toAlgebra
    have _ : IsScalarTower A_H Bt L := IsScalarTower.of_algebraMap_eq fun a ↦
      (IsLocalization.lift_eq hBt_L a).symm
    have htot := (free_and_finrank_baseChange (B := Bt) (E := L) (M := Bt ⊗[A_H] D_H)).2
    have hpi : (L ⊗[Bt] (Bt ⊗[A_H] D_H)) ≃ₗ[L] ∀ c, (L ⊗[Bt] (Bt ⊗[A_H] Dc c)) :=
      (AlgebraTensorModule.congr (LinearEquiv.refl L L) eBt_pi).trans
        (TensorProduct.piRight Bt L L (fun c ↦ Bt ⊗[A_H] Dc c))
    rw [← htot, hpi.finrank_eq, Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    exact (free_and_finrank_baseChange (B := Bt) (E := L) (M := Bt ⊗[A_H] Dc c)).2
  have hBm_sum : Module.finrank Bm (Bm ⊗[A_H] D_H) =
      ∑ c, Module.finrank Bm (Bm ⊗[A_H] Dc c) := by
    have _ : ∀ c, Module.Free Bm (Bm ⊗[A_H] Dc c) := hBm_comp_free
    have _ : ∀ c, Module.Finite Bm (Bm ⊗[A_H] Dc c) := fun c ↦ by
      have _ : Module.Finite A_H (Dc c) := Module.Finite.quotient A_H _
      exact Module.Finite.base_change A_H Bm (Dc c)
    have _ : Module.Finite Bm (Bm ⊗[A_H] D_H) := Module.Finite.base_change A_H Bm D_H
    let _ : Algebra Bm L := BmToL.toAlgebra
    have _ : IsScalarTower A_H Bm L := IsScalarTower.of_algebraMap_eq fun a ↦
      (IsLocalization.lift_eq hBm_L a).symm
    have htot := (free_and_finrank_baseChange (B := Bm) (E := L) (M := Bm ⊗[A_H] D_H)).2
    have hpi : (L ⊗[Bm] (Bm ⊗[A_H] D_H)) ≃ₗ[L] ∀ c, (L ⊗[Bm] (Bm ⊗[A_H] Dc c)) :=
      (AlgebraTensorModule.congr (LinearEquiv.refl L L) eBm_pi).trans
        (TensorProduct.piRight Bm L L (fun c ↦ Bm ⊗[A_H] Dc c))
    rw [← htot, hpi.finrank_eq, Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    exact (free_and_finrank_baseChange (B := Bm) (E := L) (M := Bm ⊗[A_H] Dc c)).2
  exact ⟨fun c ↦ ⟨hBt_comp_free c, hBm_comp_free c, hrank_comp c⟩, hBt_sum, hBm_sum⟩

private lemma finiteDomainDecomposition_rank_eq_of_alg {K : Type u} [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K]
    (f : Polynomial (NormedField.valuationSubring K)) (hf0 : IsUnit (f.coeff 0))
    (D : Type u) [CommRing D] [IsDomain D]
    [Algebra (Localization.Away f) D] [Module.Finite (Localization.Away f) D]
    [FaithfulSMul (Localization.Away f) D]
    [Algebra (Localization.Away f) (HenselianPolyOrigin (NormedField.valuationSubring K))]
    (hH_map : algebraMap (Localization.Away f)
        (HenselianPolyOrigin (NormedField.valuationSubring K)) =
      awayToHenselianPolyOrigin hf0)
    [Algebra (Localization.Away f) K]
    (hK_map : algebraMap (Localization.Away f) K = awayToField hf0)
    [Algebra (Localization.Away f)
      (Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K)))]
    (hVm_map : algebraMap (Localization.Away f)
        (Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K))) =
      awayToPolyGauss hf0)
    [Module.Finite (HenselianPolyOrigin (NormedField.valuationSubring K))
      (HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[Localization.Away f] D)]
    [Fintype (ConnectedComponents (PrimeSpectrum
      (HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[Localization.Away f] D)))] :
    (∀ c : ConnectedComponents (PrimeSpectrum
        (HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[Localization.Away f] D)),
      Module.Free
        (Localization.AtPrime (henselianPolyOriginIdealX (NormedField.valuationSubring K)))
        (Localization.AtPrime (henselianPolyOriginIdealX (NormedField.valuationSubring K))
          ⊗[HenselianPolyOrigin (NormedField.valuationSubring K)]
          ((HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[Localization.Away f] D) ⧸
            PrimeSpectrum.connectedComponentsIdeal c)) ∧
      Module.Free
        (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K)))
        (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K))
          ⊗[HenselianPolyOrigin (NormedField.valuationSubring K)]
          ((HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[Localization.Away f] D) ⧸
            PrimeSpectrum.connectedComponentsIdeal c)) ∧
      Module.finrank
          (Localization.AtPrime (henselianPolyOriginIdealX (NormedField.valuationSubring K)))
          (Localization.AtPrime (henselianPolyOriginIdealX (NormedField.valuationSubring K))
            ⊗[HenselianPolyOrigin (NormedField.valuationSubring K)]
            ((HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[Localization.Away f] D) ⧸
              PrimeSpectrum.connectedComponentsIdeal c)) =
        Module.finrank
          (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K)))
          (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K))
            ⊗[HenselianPolyOrigin (NormedField.valuationSubring K)]
            ((HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[Localization.Away f] D) ⧸
              PrimeSpectrum.connectedComponentsIdeal c))) ∧
    Module.finrank K (K ⊗[Localization.Away f] D) =
      ∑ c : ConnectedComponents (PrimeSpectrum
          (HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[Localization.Away f] D)),
        Module.finrank
          (Localization.AtPrime (henselianPolyOriginIdealX (NormedField.valuationSubring K)))
          (Localization.AtPrime (henselianPolyOriginIdealX (NormedField.valuationSubring K))
            ⊗[HenselianPolyOrigin (NormedField.valuationSubring K)]
            ((HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[Localization.Away f] D) ⧸
              PrimeSpectrum.connectedComponentsIdeal c)) ∧
    Module.finrank
        (IsLocalRing.ResidueField
          (Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K))))
        ((IsLocalRing.ResidueField
            (Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K))))
          ⊗[Localization.Away f] D) =
      ∑ c : ConnectedComponents (PrimeSpectrum
          (HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[Localization.Away f] D)),
        Module.finrank
          (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K)))
          (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K))
            ⊗[HenselianPolyOrigin (NormedField.valuationSubring K)]
            ((HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[Localization.Away f] D) ⧸
              PrimeSpectrum.connectedComponentsIdeal c)) := by
  have h1 := free_and_finrank_bt_and_K f hf0 D hH_map hK_map
  have h2 := free_and_finrank_bm_and_resVm f hf0 D hH_map hVm_map
  have h3 := connectedComponent_split_finrank
    (HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[Localization.Away f] D)
    h1.1 h2.1
  exact ⟨h3.1, h1.2.2.trans h3.2.1, h2.2.2.trans h3.2.2⟩

-- Unifying Algebra.TensorProduct instances across HenselianPolyOrigin and Bt/Bm localizations
/-- Rank equality across the Henselian connected-component decomposition of `A_H ⊗_C D`:
for a finite torsion-free domain `D` over `C = K°[X]_f` (`IsUnit (f.coeff 0)`), each connected
component `D_{H,c}` is free over both `B_t = (A_H)_{(X)}` and `B_m = (A_H)_{m_R A_H}` of the
same rank, and the sum of these ranks equals both the generic `0`-fiber degree over `K` and the
Gauss residue degree over `κ(ξ₀)`. -/
theorem finiteDomainDecomposition_rank_eq {K : Type u} [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K]
    (f : Polynomial (NormedField.valuationSubring K)) (hf0 : IsUnit (f.coeff 0))
    (D : Type u) [CommRing D] [IsDomain D]
    [Algebra (Localization.Away f) D] [Module.Finite (Localization.Away f) D]
    [FaithfulSMul (Localization.Away f) D] :
    let _ : Algebra (Localization.Away f)
        (HenselianPolyOrigin (NormedField.valuationSubring K)) :=
      (awayToHenselianPolyOrigin hf0).toAlgebra
    let _ : Algebra (Localization.Away f) K := (awayToField hf0).toAlgebra
    let _ : Algebra (Localization.Away f)
        (Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K))) :=
      (awayToPolyGauss hf0).toAlgebra
    have _ : Module.Finite (HenselianPolyOrigin (NormedField.valuationSubring K))
        (HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[Localization.Away f] D) :=
      Module.Finite.base_change (Localization.Away f)
        (HenselianPolyOrigin (NormedField.valuationSubring K)) D
    have _ : Finite (ConnectedComponents (PrimeSpectrum
        (HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[Localization.Away f] D))) :=
      finite_connectedComponents_primeSpectrum_of_finite
        (HenselianPolyOrigin (NormedField.valuationSubring K))
        (HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[Localization.Away f] D)
    have _ : DiscreteTopology (ConnectedComponents (PrimeSpectrum
        (HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[Localization.Away f] D))) :=
      discreteTopology_connectedComponents_primeSpectrum_of_finite
        (HenselianPolyOrigin (NormedField.valuationSubring K))
        (HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[Localization.Away f] D)
    ∃ _ : Fintype (ConnectedComponents (PrimeSpectrum
        (HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[Localization.Away f] D))),
      (∀ c : ConnectedComponents (PrimeSpectrum
          (HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[Localization.Away f] D)),
        Module.Free
          (Localization.AtPrime (henselianPolyOriginIdealX (NormedField.valuationSubring K)))
          (Localization.AtPrime (henselianPolyOriginIdealX (NormedField.valuationSubring K))
            ⊗[HenselianPolyOrigin (NormedField.valuationSubring K)]
            ((HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[Localization.Away f] D) ⧸
              PrimeSpectrum.connectedComponentsIdeal c)) ∧
        Module.Free
          (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K)))
          (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K))
            ⊗[HenselianPolyOrigin (NormedField.valuationSubring K)]
            ((HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[Localization.Away f] D) ⧸
              PrimeSpectrum.connectedComponentsIdeal c)) ∧
        Module.finrank
            (Localization.AtPrime (henselianPolyOriginIdealX (NormedField.valuationSubring K)))
            (Localization.AtPrime (henselianPolyOriginIdealX (NormedField.valuationSubring K))
              ⊗[HenselianPolyOrigin (NormedField.valuationSubring K)]
              ((HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[Localization.Away f] D) ⧸
                PrimeSpectrum.connectedComponentsIdeal c)) =
          Module.finrank
            (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K)))
            (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K))
              ⊗[HenselianPolyOrigin (NormedField.valuationSubring K)]
              ((HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[Localization.Away f] D) ⧸
                PrimeSpectrum.connectedComponentsIdeal c))) ∧
      Module.finrank K (K ⊗[Localization.Away f] D) =
        ∑ c : ConnectedComponents (PrimeSpectrum
            (HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[Localization.Away f] D)),
          Module.finrank
            (Localization.AtPrime (henselianPolyOriginIdealX (NormedField.valuationSubring K)))
            (Localization.AtPrime (henselianPolyOriginIdealX (NormedField.valuationSubring K))
              ⊗[HenselianPolyOrigin (NormedField.valuationSubring K)]
              ((HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[Localization.Away f] D) ⧸
                PrimeSpectrum.connectedComponentsIdeal c)) ∧
      Module.finrank
          (IsLocalRing.ResidueField
            (Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K))))
          ((IsLocalRing.ResidueField
              (Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K))))
            ⊗[Localization.Away f] D) =
        ∑ c : ConnectedComponents (PrimeSpectrum
            (HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[Localization.Away f] D)),
          Module.finrank
            (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K)))
            (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K))
              ⊗[HenselianPolyOrigin (NormedField.valuationSubring K)]
              ((HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[Localization.Away f] D) ⧸
                PrimeSpectrum.connectedComponentsIdeal c)) := by
  intro _ _ _ _ _ _
  let instFin : Fintype (ConnectedComponents (PrimeSpectrum
      (HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[Localization.Away f] D))) :=
    Fintype.ofFinite _
  exact ⟨instFin, finiteDomainDecomposition_rank_eq_of_alg f hf0 D rfl rfl rfl⟩

end MainRankTheorem

end AlgebraicGeometry.CurveHorizontalMult
