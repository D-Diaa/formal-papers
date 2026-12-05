/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.LogResolutionFormula
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SkodaMultiplier

import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.MvPolynomial.Tower
import PaperLib.AlgebraicGeometry.Birational.MaximalContactBlowup.FlatBlowupPullback
import PaperLib.AlgebraicGeometry.Cohomology.AlgebraSpreading
import PaperLib.AlgebraicGeometry.Cohomology.DifferentialsBaseChange
import PaperLib.AlgebraicGeometry.DegenerationsUnobstructedFano.SmoothFano
import PaperLib.AlgebraicGeometry.Descent.MorphismProperties
import PaperLib.AlgebraicGeometry.Divisor.Pullback.Cartier
import PaperLib.AlgebraicGeometry.Divisor.VarietyDivisor.CanonicalDivisor
import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Comparison
import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.Comparison
import PaperLib.AlgebraicGeometry.MinimalModelProgram.BirationalRoof
import PaperLib.AlgebraicGeometry.MinimalModelProgram.CrepantModification
import PaperLib.AlgebraicGeometry.RegularLocus.Smooth
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.ChartDivisorOrder
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.FiberRegularitySpreading
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Hironaka
import PaperLib.Meta.Megatheorem
import PaperLib.RingTheory.RegularLocalRing.UniqueFactorization
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Cartier.Inverse
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Field Base Change of Valuative Multiplier Ideals and Integral Model Descent

This module establishes field-extension descent and base change for quasi-coherent ideal sheaves
and valuative multiplier ideals in characteristic zero, together with the descent of a smooth
integral model `M : X.ModelOver K A` over `A ⊆ K` to a smooth model `M_F : X_F.ModelOver F A_F`
over the fraction field `F = FractionRing A`.

## Main results

- `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.ideal_comap_map_includeRight_eq_self`:
  faithfully flat contraction identity `(L.map inc).comap inc = L` for `R → K ⊗[F] R`.
- `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.idealSheaf_map_comap_fieldBaseChange`:
  scheme-theoretic pushforward identity `(J_F.comap π).map π = J_F` along `Spec K ⟶ Spec F`.
- `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.idealSheaf_map_comap_baseChange`:
  flat base change `(J_Y.comap π_Y).map f_K = (J_Y.map f_F).comap π` along `Spec K ⟶ Spec F`.
- `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.universallyOpen_specMap_field`:
  universal openness of `Spec K ⟶ Spec F` for a perfect field `F`.

## References

- Heisuke Hironaka, *Resolution of singularities of an algebraic variety over a field of
  characteristic zero. I, II*, Ann. of Math. (2) **79** (1964), 109–203 and 205–326,
  DOI `10.2307/1970486` / `10.2307/1970547`.
- Robert Lazarsfeld, *Positivity in Algebraic Geometry. II*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3), vol. 49, Springer-Verlag, Berlin, 2004, ISBN `3-540-22534-X`, §9.2–§9.5.
- Nobuo Hara and Ken-ichi Yoshida, *A generalization of tight closure and multiplier ideals*,
  Trans. Amer. Math. Soc. **355** (2003), no. 8, 3143–3174,
  DOI `10.1090/S0002-9947-03-03285-9`.
-/

public section

universe u

namespace PaperLib.AlgebraicGeometry.ResolutionOfSingularities

open _root_.AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.SmoothPair
open PaperLib.AlgebraicGeometry.ResolutionOfSingularities.ChartDivisorOrder
open scoped TensorProduct

/-! ### 1. Field-Extension Linear Algebra, Descent, and Flat Base Change -/

section FieldExtensionAlgebra

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- Coordinate equivalence `K ⊗[F] M ≃ₗ[F] (ι →₀ M)` induced by an `F`-basis `b : Basis ι F K`. -/
private noncomputable def basisTensorEquiv {ι : Type*} [DecidableEq ι] (b : Module.Basis ι F K)
    (M : Type*) [AddCommGroup M] [Module F M] : K ⊗[F] M ≃ₗ[F] (ι →₀ M) :=
  (TensorProduct.congr b.repr (LinearEquiv.refl F M)).trans
    ((TensorProduct.finsuppLeft F F F M ι).trans
      (Finsupp.mapRange.linearEquiv (TensorProduct.lid F M)))

private lemma basisTensorEquiv_tmul_apply {ι : Type*} [DecidableEq ι] (b : Module.Basis ι F K)
    {M : Type*} [AddCommGroup M] [Module F M] (c : K) (m : M) (i : ι) :
    basisTensorEquiv b M (c ⊗ₜ[F] m) i = (b.repr c i) • m := by
  simp only [basisTensorEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_apply,
    TensorProduct.finsuppLeft_apply_tmul_apply, TensorProduct.lid_tmul]

private lemma basisTensorEquiv_lTensor_apply {ι : Type*} [DecidableEq ι] (b : Module.Basis ι F K)
    {M N : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    (f : M →ₗ[F] N) (x : K ⊗[F] M) (i : ι) :
    basisTensorEquiv b N (f.lTensor K x) i = f (basisTensorEquiv b M x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul c m =>
    rw [LinearMap.lTensor_tmul, basisTensorEquiv_tmul_apply, basisTensorEquiv_tmul_apply, map_smul]
  | add x₁ x₂ h₁ h₂ => simp [map_add, h₁, h₂]

private lemma basisTensorEquiv_sum_eq {ι : Type*} [DecidableEq ι] (b : Module.Basis ι F K)
    {M : Type*} [AddCommGroup M] [Module F M] (x : K ⊗[F] M) :
    x = ∑ i ∈ (basisTensorEquiv b M x).support, b i ⊗ₜ[F] (basisTensorEquiv b M x i) := by
  apply (basisTensorEquiv b M).injective
  ext i
  rw [map_sum]
  change _ = (∑ j ∈ (basisTensorEquiv b M x).support,
      basisTensorEquiv b M (b j ⊗ₜ[F] basisTensorEquiv b M x j)) i
  rw [show ∀ (s : Finset ι) (f : ι → ι →₀ M), (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i from
    fun s f ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => simp]
  have hterm : ∀ j : ι,
      basisTensorEquiv b M (b j ⊗ₜ[F] basisTensorEquiv b M x j) i =
        if j = i then basisTensorEquiv b M x i else 0 := fun j ↦ by
    rw [basisTensorEquiv_tmul_apply, b.repr_self, Finsupp.single_apply]
    split_ifs with hji
    · subst hji; rw [one_smul]
    · rw [zero_smul]
  simp_rw [hterm]
  by_cases hi : i ∈ (basisTensorEquiv b M x).support
  · simp [Finset.sum_ite_eq', hi]
  · simp [Finsupp.notMem_support_iff.mp hi]

private lemma basisTensorEquiv_mem_of_lTensor_mem {ι : Type*} [DecidableEq ι]
    (b : Module.Basis ι F K) {R S : Type u} [CommRing R] [Algebra F R] [CommRing S] [Algebra F S]
    (φ : R →ₐ[F] S) (J : Ideal S) (s : K ⊗[F] R)
    (hs : (φ.toLinearMap.lTensor K) s ∈
      J.map (Algebra.TensorProduct.includeRight (R := F) (A := K) (B := S)).toRingHom)
    (i : ι) :
    φ (basisTensorEquiv b R s i) ∈ J := by
  let q : S →ₐ[F] S ⧸ J := Ideal.Quotient.mkₐ F J
  let qK : K ⊗[F] S →ₐ[K] K ⊗[F] (S ⧸ J) := Algebra.TensorProduct.map (.id K K) q
  have hker : (φ.toLinearMap.lTensor K) s ∈ RingHom.ker qK.toRingHom := by
    refine Ideal.map_le_iff_le_comap.mpr (fun r hr ↦ ?_) hs
    change qK (1 ⊗ₜ[F] r) = 0
    simp only [qK, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq]
    have hr0 : q r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hr
    rw [hr0, TensorProduct.tmul_zero]
  have hq0 : (q.toLinearMap.lTensor K) ((φ.toLinearMap.lTensor K) s) = 0 := hker
  have hcoord :
      basisTensorEquiv b (S ⧸ J) ((q.toLinearMap.comp φ.toLinearMap).lTensor K s) i = 0 := by
    rw [LinearMap.lTensor_comp, LinearMap.comp_apply, hq0, map_zero, Finsupp.zero_apply]
  rw [basisTensorEquiv_lTensor_apply] at hcoord
  exact Ideal.Quotient.eq_zero_iff_mem.mp hcoord

private lemma basisTensorEquiv_mul_includeRight {ι : Type*} [DecidableEq ι]
    (b : Module.Basis ι F K) {R : Type u} [CommRing R] [Algebra F R]
    (x : K ⊗[F] R) (r : R) (i : ι) :
    basisTensorEquiv b R (x * ((1 : K) ⊗ₜ[F] r)) i = (basisTensorEquiv b R x i) * r := by
  induction x using TensorProduct.inductionOn with
  | tmul c s =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, basisTensorEquiv_tmul_apply,
      basisTensorEquiv_tmul_apply, smul_mul_assoc]
  | add x₁ x₂ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]

/-- For a field extension `F ↪ K` and any `F`-algebra `R`, extending an ideal `L ⊆ R` to
`K ⊗[F] R` and contracting back recovers `L`. -/
theorem ideal_comap_map_includeRight_eq_self {R : Type u} [CommRing R] [Algebra F R]
    (L : Ideal R) :
    (L.map (Algebra.TensorProduct.includeRight (R := F) (A := K) (B := R)).toRingHom).comap
      (Algebra.TensorProduct.includeRight (R := F) (A := K) (B := R)).toRingHom = L := by
  let inc : R →+* K ⊗[F] R :=
    (Algebra.TensorProduct.includeRight (R := F) (A := K) (B := R)).toRingHom
  refine le_antisymm ?_ Ideal.le_comap_map
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap F K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F K).injective)
  have hφ1 : φ 1 = 1 := by
    have h := LinearMap.congr_fun hφ 1
    change φ (algebraMap F K 1) = 1 at h
    rwa [map_one] at h
  let ψ : K ⊗[F] R →ₗ[F] R := (TensorProduct.lid F R).toLinearMap.comp (φ.rTensor R)
  have hψ_tmul : ∀ (c : K) (r : R), ψ (c ⊗ₜ[F] r) = φ c • r := fun c r ↦ by
    change TensorProduct.lid F R (φ c ⊗ₜ[F] r) = φ c • r
    exact TensorProduct.lid_tmul _ _
  have hψ_mul_inc : ∀ (z : K ⊗[F] R) (r : R), ψ (z * inc r) = ψ z * r := fun z r ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul c s =>
      change ψ ((c ⊗ₜ[F] s) * ((1 : K) ⊗ₜ[F] r)) = ψ (c ⊗ₜ[F] s) * r
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, hψ_tmul, hψ_tmul, smul_mul_assoc]
    | add z₁ z₂ h₁ h₂ => rw [add_mul, map_add, map_add, h₁, h₂, add_mul]
  have hψ_mem : ∀ x ∈ L.map inc, ∀ z : K ⊗[F] R, ψ (z * x) ∈ L := fun x hx ↦ by
    refine Submodule.span_induction ?_ (fun z ↦ by simp)
      (fun u v _ _ hu hv z ↦ by rw [mul_add, map_add]; exact L.add_mem (hu z) (hv z))
      (fun a u _ hu z ↦ by
        have hau : a • u = a * u := rfl
        rw [hau, ← mul_assoc]
        exact hu (z * a)) hx
    rintro _ ⟨r, hr, rfl⟩ z
    rw [hψ_mul_inc]
    exact L.mul_mem_left _ hr
  intro r hr
  have h1 : ψ (1 * inc r) ∈ L := hψ_mem (inc r) hr 1
  rw [one_mul] at h1
  change ψ ((1 : K) ⊗ₜ[F] r) ∈ L at h1
  rwa [hψ_tmul, hφ1, one_smul] at h1

/-- For an `F`-linear map `f : R →ₗ[F] M` whose kernel is an ideal `I : Ideal R`, any element of
`K ⊗[F] R` in `ker (f.lTensor K)` lies in the extended ideal `I.map includeRight`. -/
theorem ker_lTensor_eq_map_ker {R M : Type u} [CommRing R] [Algebra F R]
    [AddCommGroup M] [Module F M] (f : R →ₗ[F] M) {I : Ideal R}
    (hI : ∀ r : R, r ∈ I ↔ f r = 0) :
    ∀ x : K ⊗[F] R, f.lTensor K x = 0 →
      x ∈ I.map (Algebra.TensorProduct.includeRight (R := F) (A := K) (B := R)).toRingHom := by
  classical
  let b := Module.Free.chooseBasis F K
  intro x hx
  rw [basisTensorEquiv_sum_eq b x]
  refine Ideal.sum_mem _ fun i _ ↦ ?_
  have hfi : f (basisTensorEquiv b R x i) = 0 := by
    rw [← basisTensorEquiv_lTensor_apply b f x i, hx, map_zero, Finsupp.zero_apply]
  have hmem : basisTensorEquiv b R x i ∈ I := (hI _).mpr hfi
  have hrew : b i ⊗ₜ[F] basisTensorEquiv b R x i =
      (b i ⊗ₜ[F] (1 : R)) * ((1 : K) ⊗ₜ[F] basisTensorEquiv b R x i) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hrew]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hmem)

/-- If `r ∈ R` is a non-zerodivisor in an `F`-algebra `R`, then `1 ⊗ₜ r` is a non-zerodivisor in
`K ⊗[F] R`. -/
theorem one_tmul_mem_nonZeroDivisors {R : Type u} [CommRing R] [Algebra F R]
    {r : R} (hr : r ∈ nonZeroDivisors R) :
    ((1 : K) ⊗ₜ[F] r) ∈ nonZeroDivisors (K ⊗[F] R) := by
  classical
  let b := Module.Free.chooseBasis F K
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  apply (basisTensorEquiv b R).injective
  rw [map_zero]
  ext i
  have hi : basisTensorEquiv b R x i * r = 0 := by
    rw [← basisTensorEquiv_mul_includeRight b x r i, hx, map_zero, Finsupp.zero_apply]
  exact (mem_nonZeroDivisors_iff_right.mp hr) _ hi

/-- For a perfect field `F`, `Spec (K ⊗[F] R) ⟶ Spec R` is an open map: the image of a basic open
`D(g)` is the union of `D(c_i)` over the `F`-basis coordinates `c_i` of `g`. -/
theorem isOpenMap_specMap_includeRight [PerfectField F] {R : Type u} [CommRing R] [Algebra F R] :
    IsOpenMap (PrimeSpectrum.comap
      (Algebra.TensorProduct.includeRight (R := F) (A := K) (B := R)).toRingHom) := by
  classical
  let inc : R →+* K ⊗[F] R :=
    (Algebra.TensorProduct.includeRight (R := F) (A := K) (B := R)).toRingHom
  let b := Module.Free.chooseBasis F K
  refine PrimeSpectrum.isTopologicalBasis_basic_opens.isOpenMap_iff.mpr ?_
  rintro _ ⟨g, rfl⟩
  let c := basisTensorEquiv b R g
  have himg : PrimeSpectrum.comap inc ''
        (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum (K ⊗[F] R)))
      = ⋃ i ∈ c.support, (PrimeSpectrum.basicOpen (c i) : Set (PrimeSpectrum R)) := by
    ext 𝔭
    simp only [Set.mem_image, Set.mem_iUnion, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
    constructor
    · rintro ⟨𝔮, hg𝔮, rfl⟩
      by_contra h
      push Not at h
      apply hg𝔮
      rw [basisTensorEquiv_sum_eq b g]
      refine Ideal.sum_mem _ fun i hi ↦ ?_
      have hci : inc (c i) ∈ 𝔮.asIdeal := h i hi
      have hrew : b i ⊗ₜ[F] c i = (b i ⊗ₜ[F] (1 : R)) * inc (c i) := by
        change b i ⊗ₜ[F] c i = (b i ⊗ₜ[F] (1 : R)) * ((1 : K) ⊗ₜ[F] c i)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hrew]
      exact Ideal.mul_mem_left _ _ hci
    · rintro ⟨i, hi, hci⟩
      let _ : 𝔭.asIdeal.IsPrime := 𝔭.isPrime
      let κ := 𝔭.asIdeal.ResidueField
      have hker : RingHom.ker (algebraMap R κ) = 𝔭.asIdeal :=
        Ideal.ker_algebraMap_residueField 𝔭.asIdeal
      let φ : R →ₐ[F] κ := IsScalarTower.toAlgHom F R κ
      let ψ : K ⊗[F] R →ₐ[F] K ⊗[F] κ := Algebra.TensorProduct.map (AlgHom.id F K) φ
      have hψ_ne : ψ g ≠ 0 := by
        intro h0
        have hcoord : basisTensorEquiv b κ (ψ g) i = 0 := by rw [h0, map_zero]; rfl
        have hψ_eq : ψ.toLinearMap = φ.toLinearMap.lTensor K :=
          TensorProduct.ext' fun k r ↦ Algebra.TensorProduct.map_tmul (AlgHom.id F K) φ k r
        have hcoord' : basisTensorEquiv b κ (ψ g) i = φ (c i) := by
          change basisTensorEquiv b κ (ψ.toLinearMap g) i = _
          rw [hψ_eq, basisTensorEquiv_lTensor_apply]
          rfl
        rw [hcoord'] at hcoord
        have hmem : c i ∈ RingHom.ker (algebraMap R κ) := hcoord
        rw [hker] at hmem
        exact hci hmem
      have _ : IsReduced (K ⊗[F] κ) := TauCeti.instIsReducedTensorProductOfPerfectField F K κ
      have hnot_nil : ψ g ∉ nilradical (K ⊗[F] κ) := fun hnil ↦
        hψ_ne (IsReduced.eq_zero _ hnil)
      rw [nilradical_eq_sInf, Ideal.mem_sInf] at hnot_nil
      push Not at hnot_nil
      obtain ⟨P, hP_prime, hgP⟩ := hnot_nil
      have _ : P.IsPrime := hP_prime
      let 𝔮 : PrimeSpectrum (K ⊗[F] R) := ⟨P.comap ψ.toRingHom, Ideal.IsPrime.comap ψ.toRingHom⟩
      refine ⟨𝔮, hgP, ?_⟩
      ext r
      change r ∈ (P.comap ψ.toRingHom).comap inc ↔ r ∈ 𝔭.asIdeal
      rw [Ideal.comap_comap]
      have hcomp : ψ.toRingHom.comp inc =
          (Algebra.TensorProduct.includeRight (R := F) (A := K) (B := κ)).toRingHom.comp
            (algebraMap R κ) := by
        ext x
        exact Algebra.TensorProduct.map_tmul (AlgHom.id F K) φ 1 x
      rw [hcomp, ← Ideal.comap_comap]
      have hP_comap : P.comap
          (Algebra.TensorProduct.includeRight (R := F) (A := K) (B := κ)).toRingHom = ⊥ :=
        (Ideal.eq_bot_or_top _).resolve_right fun htop ↦
          (Ideal.IsPrime.comap _).ne_top htop
      rw [hP_comap]
      change r ∈ RingHom.ker (algebraMap R κ) ↔ r ∈ 𝔭.asIdeal
      rw [hker]
  rw [himg]
  exact isOpen_biUnion fun i _ ↦ (PrimeSpectrum.basicOpen (c i)).isOpen

/-- For a perfect field `F`, `Spec.map (algebraMap F K) : Spec K ⟶ Spec F` is universally open. -/
theorem universallyOpen_specMap_field [PerfectField F] :
    UniversallyOpen (Spec.map (CommRingCat.ofHom (algebraMap F K))) := by
  rw [universallyOpen_iff]
  intro X' Y' g₁ g₂ f' hpb
  have _ : IsAffineHom f' := MorphismProperty.of_isPullback hpb.flip inferInstance
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨x, hxU, rfl⟩
  obtain ⟨_, ⟨V, hVaff, rfl⟩, hVx, -⟩ := Y'.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f' x)) isOpen_univ
  let V' : Y'.affineOpens := ⟨V, hVaff⟩
  have hpre_aff : IsAffineOpen (f' ⁻¹ᵁ V'.1) := IsAffineHom.isAffine_preimage V'.1 V'.2
  let _ : Algebra F Γ(Y', V'.1) :=
    ((Scheme.ΓSpecIso (.of F)).inv ≫ g₂.appLE ⊤ V'.1 le_top).hom.toAlgebra
  obtain ⟨e, he⟩ := pullbackAffineOpenTensorEquiv hpb V'
  let inc : Γ(Y', V'.1) →+* K ⊗[F] Γ(Y', V'.1) :=
    (Algebra.TensorProduct.includeRight (R := F) (A := K) (B := Γ(Y', V'.1))).toRingHom
  have hf'_eq : (f'.app V'.1).hom = e.toRingHom.comp inc := by ext r; exact (he r).symm
  have hopen_sub : IsOpen (f' '' (U ∩ (f' ⁻¹ᵁ V'.1 : Set X'))) := by
    let eV := V'.2.isoSpec
    let ePV := hpre_aff.isoSpec
    have hcomm : (f' ∣_ V'.1) ≫ eV.hom = ePV.hom ≫ Spec.map (f'.app V'.1) := by
      have hres : V'.1.topIso.inv ≫ (f' ∣_ V'.1).appTop =
          f'.app V'.1 ≫ (f' ⁻¹ᵁ V'.1).topIso.inv := by
        have h1 : (f'.resLE V'.1 (f' ⁻¹ᵁ V'.1) le_rfl).appTop =
            V'.1.topIso.hom ≫ f'.appLE V'.1 (f' ⁻¹ᵁ V'.1) le_rfl ≫
              (f' ⁻¹ᵁ V'.1).topIso.inv :=
          f'.resLE_app_top (U := V'.1) (V := f' ⁻¹ᵁ V'.1) le_rfl
        have heq := f'.resLE_eq_morphismRestrict (U := V'.1)
        rw [heq] at h1
        have h2 : V'.1.topIso.inv ≫ (f' ∣_ V'.1).appTop =
            f'.appLE V'.1 (f' ⁻¹ᵁ V'.1) le_rfl ≫ (f' ⁻¹ᵁ V'.1).topIso.inv := by
          rw [h1, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        rwa [Scheme.Hom.appLE_eq_app] at h2
      change (f' ∣_ V'.1) ≫ V'.1.toScheme.toSpecΓ ≫ Spec.map V'.1.topIso.inv =
        (f' ⁻¹ᵁ V'.1).toScheme.toSpecΓ ≫ Spec.map (f' ⁻¹ᵁ V'.1).topIso.inv ≫
          Spec.map (f'.app V'.1)
      rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, ← Spec.map_comp, hres,
        Spec.map_comp, ← Category.assoc]
    have hopen_spec : IsOpenMap (Spec.map (f'.app V'.1)).base := by
      have heq : Spec.map (f'.app V'.1) =
          Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map (CommRingCat.ofHom inc) := by
        rw [← Spec.map_comp]; congr 1; exact CommRingCat.hom_ext hf'_eq
      have _ : IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) := by
        change IsIso (Spec.map e.toCommRingCatIso.hom)
        infer_instance
      rw [heq, Scheme.Hom.comp_base]
      exact (isOpenMap_specMap_includeRight (F := F) (K := K)).comp
        (Spec.map (CommRingCat.ofHom e.toRingHom)).isOpenEmbedding.isOpenMap
    have hopen_res : IsOpenMap (f' ∣_ V'.1).base := by
      have hfac : (f' ∣_ V'.1) = ePV.hom ≫ Spec.map (f'.app V'.1) ≫ eV.inv := by
        rw [← Category.assoc, ← hcomm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [hfac, Scheme.Hom.comp_base, Scheme.Hom.comp_base]
      exact (eV.inv.isOpenEmbedding.isOpenMap.comp hopen_spec).comp
        ePV.hom.isOpenEmbedding.isOpenMap
    let W : Set (f' ⁻¹ᵁ V'.1 : Scheme.{u}) := (f' ⁻¹ᵁ V'.1).ι ⁻¹' U
    have hW_open : IsOpen W := hU.preimage (f' ⁻¹ᵁ V'.1).ι.continuous
    have hval : ∀ z : (f' ⁻¹ᵁ V'.1 : Scheme.{u}),
        V'.1.ι ((f' ∣_ V'.1) z) = f' ((f' ⁻¹ᵁ V'.1).ι z) :=
      fun z ↦ congrArg (fun g : (f' ⁻¹ᵁ V'.1).toScheme ⟶ Y' ↦ g z) (morphismRestrict_ι f' V'.1)
    have himg_eq : f' '' (U ∩ (f' ⁻¹ᵁ V'.1 : Set X')) = V'.1.ι '' ((f' ∣_ V'.1) '' W) := by
      ext y
      simp only [Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe, W, Set.mem_preimage]
      constructor
      · rintro ⟨x', ⟨hx'U, hx'V⟩, rfl⟩
        exact ⟨(f' ∣_ V'.1) ⟨x', hx'V⟩, ⟨⟨x', hx'V⟩, hx'U, rfl⟩, hval ⟨x', hx'V⟩⟩
      · rintro ⟨y', ⟨⟨x', hx'V⟩, hx'U, rfl⟩, rfl⟩
        exact ⟨x', ⟨hx'U, hx'V⟩, (hval ⟨x', hx'V⟩).symm⟩
    rw [himg_eq]
    exact V'.1.ι.isOpenEmbedding.isOpenMap _ (hopen_res W hW_open)
  exact ⟨f' '' (U ∩ (f' ⁻¹ᵁ V'.1 : Set X')),
    Set.image_mono Set.inter_subset_left, hopen_sub, ⟨x, ⟨hxU, hVx⟩, rfl⟩⟩

end FieldExtensionAlgebra

/-! ### 2. Scheme-Theoretic Ideal Sheaf Descent and Flat Base Change -/

section SchemeIdealBaseChange

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- Faithfully flat pushforward identity along field base change `Spec K ⟶ Spec F`:
for any quasi-coherent ideal sheaf `J_F` on `X_F`, `(J_F.comap π).map π = J_F`. -/
theorem idealSheaf_map_comap_fieldBaseChange {X X_F : Scheme.{u}}
    [X.Over (Spec (.of K))] [X_F.Over (Spec (.of F))]
    (π : X ⟶ X_F)
    (H : IsPullback π (X ↘ Spec (.of K)) (X_F ↘ Spec (.of F))
      (Spec.map (CommRingCat.ofHom (algebraMap F K))))
    (J_F : X_F.IdealSheafData) :
    have _ : IsAffineHom π := MorphismProperty.of_isPullback H.flip inferInstance
    (J_F.comap π).map π = J_F := by
  have _ : IsAffineHom π := MorphismProperty.of_isPullback H.flip inferInstance
  ext U : 2
  have hpre : IsAffineOpen (π ⁻¹ᵁ U.1) := IsAffineHom.isAffine_preimage U.1 U.2
  rw [(J_F.comap π).ideal_map π U hpre,
    Scheme.IdealSheafData.ideal_comap_of_le J_F π U ⟨π ⁻¹ᵁ U.1, hpre⟩ le_rfl]
  let _ : Algebra F Γ(X_F, U.1) :=
    ((Scheme.ΓSpecIso (.of F)).inv ≫ (X_F ↘ Spec (.of F)).appLE ⊤ U.1 le_top).hom.toAlgebra
  obtain ⟨e, he⟩ := pullbackAffineOpenTensorEquiv H U
  let inc : Γ(X_F, U.1) →+* K ⊗[F] Γ(X_F, U.1) :=
    (Algebra.TensorProduct.includeRight (R := F) (A := K) (B := Γ(X_F, U.1))).toRingHom
  have hhom : (π.app U.1).hom = e.toRingHom.comp inc := by ext r; exact (he r).symm
  have hmap_eq : (J_F.ideal U).map (π.appLE U.1 (π ⁻¹ᵁ U.1) le_rfl).hom =
      ((J_F.ideal U).map inc).map e.toRingHom := by
    rw [Scheme.Hom.appLE_eq_app, hhom, ← Ideal.map_map]
  rw [hmap_eq, hhom, ← Ideal.comap_comap, Ideal.comap_map_of_bijective e.toRingHom e.bijective]
  exact ideal_comap_map_includeRight_eq_self (F := F) (K := K) (J_F.ideal U)

/-- Strengthened version of `pullbackAffineOpenTensorEquiv` recording compatibility with both
projections of `P = Y ×_{Spec A} Spec B`. -/
noncomputable def pullbackAffineOpenTensorEquiv₂ {P Y : Scheme.{u}} {A B : Type u}
    [CommRing A] [CommRing B] [Algebra A B] {fst : P ⟶ Y} {snd : P ⟶ Spec (.of B)}
    {g : Y ⟶ Spec (.of A)}
    (hpb : IsPullback fst snd g (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    (U : Y.affineOpens) :
    let _ : Algebra A Γ(Y, U.1) :=
      ((Scheme.ΓSpecIso (.of A)).inv ≫ g.appLE ⊤ U.1 (g.preimage_top ▸ le_top)).hom.toAlgebra
    { e : (B ⊗[A] Γ(Y, U.1)) ≃+* Γ(P, fst ⁻¹ᵁ U.1) //
      (∀ d : Γ(Y, U.1), e (1 ⊗ₜ[A] d) = (fst.app U.1).hom d) ∧
      (∀ b : B, e (b ⊗ₜ[A] 1) =
        ((Scheme.ΓSpecIso (.of B)).inv ≫ snd.appLE ⊤ (fst ⁻¹ᵁ U.1) le_top).hom b) } := by
  intro _
  let D := Γ(Y, U.1)
  have hpb_res : IsPullback (fst ∣_ U.1) ((fst ⁻¹ᵁ U.1).ι ≫ snd) (U.1.ι ≫ g)
      (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
    (isPullback_morphismRestrict fst U.1).paste_vert hpb
  have hφD : Spec.map (CommRingCat.ofHom (algebraMap A D)) = U.2.isoSpec.inv ≫ U.1.ι ≫ g := by
    have h1 := U.2.fromSpec_comp_eq_SpecMap g
    have h2 : U.2.fromSpec = U.2.isoSpec.inv ≫ U.1.ι := U.2.isoSpec_inv_ι
    exact h1.symm.trans (by rw [h2, Category.assoc])
  have hU_pb : IsPullback ((fst ∣_ U.1) ≫ U.2.isoSpec.hom) ((fst ⁻¹ᵁ U.1).ι ≫ snd)
      (Spec.map (CommRingCat.ofHom (algebraMap A D)))
      (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
    refine hpb_res.of_iso (Iso.refl _) U.2.isoSpec (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) ?_ (by simp)
    rw [Iso.refl_hom, Category.comp_id, hφD, Iso.hom_inv_id_assoc]
  let eU : (fst ⁻¹ᵁ U.1).toScheme ≅ Spec (.of (D ⊗[A] B)) :=
    hU_pb.isoPullback ≪≫ pullbackSpecIso A D B
  let eΓ : Γ(P, fst ⁻¹ᵁ U.1) ≃+* (D ⊗[A] B) :=
    (fst ⁻¹ᵁ U.1).topIso.symm.commRingCatIsoToRingEquiv.trans
      ((Scheme.Γ.mapIso eU.op).symm.commRingCatIsoToRingEquiv.trans
        (Scheme.ΓSpecIso (.of (D ⊗[A] B))).commRingCatIsoToRingEquiv)
  let incL : CommRingCat.of D ⟶ CommRingCat.of (D ⊗[A] B) :=
    CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
  let incR : CommRingCat.of B ⟶ CommRingCat.of (D ⊗[A] B) :=
    CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := A) (A := D) (B := B)).toRingHom
  have hcompL : eU.hom ≫ Spec.map incL = (fst ∣_ U.1) ≫ U.2.isoSpec.hom := by
    dsimp only [eU, incL]
    rw [Iso.trans_hom, Category.assoc, pullbackSpecIso_hom_fst]
    exact hU_pb.isoPullback_hom_fst
  have hcompR : eU.hom ≫ Spec.map incR = (fst ⁻¹ᵁ U.1).ι ≫ snd := by
    dsimp only [eU, incR]
    rw [Iso.trans_hom, Category.assoc]
    have hpb_snd : (pullbackSpecIso A D B).hom ≫
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := A) (A := D) (B := B)).toRingHom) =
        pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A D)))
          (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
      pullbackSpecIso_hom_snd A D B
    rw [hpb_snd]
    exact hU_pb.isoPullback_hom_snd
  have hmorL := congrArg
    (fun h : (fst ⁻¹ᵁ U.1).toScheme ⟶ Spec (.of D) ↦
      (Scheme.ΓSpecIso (.of D)).inv ≫ h.appTop ≫ (fst ⁻¹ᵁ U.1).topIso.hom)
    hcompL
  have hmorR := congrArg
    (fun h : (fst ⁻¹ᵁ U.1).toScheme ⟶ Spec (.of B) ↦
      (Scheme.ΓSpecIso (.of B)).inv ≫ h.appTop ≫ (fst ⁻¹ᵁ U.1).topIso.hom)
    hcompR
  have hLHS_L : (Scheme.ΓSpecIso (.of D)).inv ≫ (eU.hom ≫ Spec.map incL).appTop ≫
      (fst ⁻¹ᵁ U.1).topIso.hom =
      incL ≫ (Scheme.ΓSpecIso (.of (D ⊗[A] B))).inv ≫
        eU.hom.appTop ≫ (fst ⁻¹ᵁ U.1).topIso.hom := by
    rw [Scheme.Hom.comp_appTop]
    simp only [← Category.assoc]
    rw [← Scheme.ΓSpecIso_inv_naturality]
  have hLHS_R : (Scheme.ΓSpecIso (.of B)).inv ≫ (eU.hom ≫ Spec.map incR).appTop ≫
      (fst ⁻¹ᵁ U.1).topIso.hom =
      incR ≫ (Scheme.ΓSpecIso (.of (D ⊗[A] B))).inv ≫
        eU.hom.appTop ≫ (fst ⁻¹ᵁ U.1).topIso.hom := by
    rw [Scheme.Hom.comp_appTop]
    simp only [← Category.assoc]
    rw [← Scheme.ΓSpecIso_inv_naturality]
  have hres_eq : U.1.topIso.inv ≫ (fst ∣_ U.1).appTop =
      fst.appLE U.1 (fst ⁻¹ᵁ U.1) le_rfl ≫ (fst ⁻¹ᵁ U.1).topIso.inv := by
    have h1 : (fst.resLE U.1 (fst ⁻¹ᵁ U.1) le_rfl).appTop =
        U.1.topIso.hom ≫ fst.appLE U.1 (fst ⁻¹ᵁ U.1) le_rfl ≫
          (fst ⁻¹ᵁ U.1).topIso.inv :=
      fst.resLE_app_top (U := U.1) (V := fst ⁻¹ᵁ U.1) le_rfl
    have heq := fst.resLE_eq_morphismRestrict (U := U.1)
    have hcongr : ∀ {g₁ g₂ : (fst ⁻¹ᵁ U.1).toScheme ⟶ U.1.toScheme},
        g₁ = g₂ → g₁.appTop = g₂.appTop := by rintro g _ rfl; rfl
    rw [← hcongr heq, h1]
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hRHS_L : (Scheme.ΓSpecIso (.of D)).inv ≫ ((fst ∣_ U.1) ≫ U.2.isoSpec.hom).appTop ≫
      (fst ⁻¹ᵁ U.1).topIso.hom = fst.app U.1 := by
    rw [Scheme.Hom.comp_appTop, U.2.isoSpec_hom_appTop]
    simp only [← Category.assoc]
    rw [show (Scheme.ΓSpecIso (.of D)).inv ≫ (Scheme.ΓSpecIso Γ(Y, U.1)).hom = 𝟙 _ from
      Iso.inv_hom_id _, Category.id_comp, hres_eq, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Scheme.Hom.appLE_eq_app]
  have hRHS_R : (Scheme.ΓSpecIso (.of B)).inv ≫ ((fst ⁻¹ᵁ U.1).ι ≫ snd).appTop ≫
      (fst ⁻¹ᵁ U.1).topIso.hom =
      (Scheme.ΓSpecIso (.of B)).inv ≫ snd.appLE ⊤ (fst ⁻¹ᵁ U.1) le_top := by
    congr 1
    have hcomp : ((fst ⁻¹ᵁ U.1).ι ≫ snd).appTop =
        snd.appLE ⊤ (fst ⁻¹ᵁ U.1) le_top ≫ (fst ⁻¹ᵁ U.1).topIso.inv := by
      have h0 : ((fst ⁻¹ᵁ U.1).ι ≫ snd).appTop =
          ((fst ⁻¹ᵁ U.1).ι ≫ snd).appLE ⊤ ⊤ (by simp) :=
        (Scheme.Hom.appLE_eq_app ((fst ⁻¹ᵁ U.1).ι ≫ snd) (U := ⊤)).symm
      rw [h0, ← Scheme.Hom.appLE_comp_appLE (fst ⁻¹ᵁ U.1).ι snd ⊤ (fst ⁻¹ᵁ U.1) ⊤ le_top
        (by simp), Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
      rfl
    rw [hcomp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let eRing : (B ⊗[A] D) ≃+* Γ(P, fst ⁻¹ᵁ U.1) :=
    (Algebra.TensorProduct.comm A B D).toRingEquiv.trans eΓ.symm
  refine ⟨eRing, fun d ↦ ?_, fun b ↦ ?_⟩
  · apply eΓ.injective
    have h1 : eΓ (eRing ((1 : B) ⊗ₜ[A] d)) = d ⊗ₜ[A] (1 : B) := eΓ.apply_symm_apply _
    have heΓ_D : eΓ ((fst.app U.1).hom d) = d ⊗ₜ[A] (1 : B) := by
      apply eΓ.symm.injective
      rw [eΓ.symm_apply_apply]
      exact (ConcreteCategory.congr_hom (hLHS_L.symm.trans (hmorL.trans hRHS_L)) d).symm
    exact h1.trans heΓ_D.symm
  · apply eΓ.injective
    have h1 : eΓ (eRing (b ⊗ₜ[A] (1 : D))) = (1 : D) ⊗ₜ[A] b := eΓ.apply_symm_apply _
    have heΓ_B : eΓ (((Scheme.ΓSpecIso (.of B)).inv ≫
        snd.appLE ⊤ (fst ⁻¹ᵁ U.1) le_top).hom b) = (1 : D) ⊗ₜ[A] b := by
      apply eΓ.symm.injective
      rw [eΓ.symm_apply_apply]
      exact (ConcreteCategory.congr_hom (hLHS_R.symm.trans (hmorR.trans hRHS_R)) b).symm
    exact h1.trans heΓ_B.symm

private lemma appLE_congr_hom {X Y : Scheme.{u}} {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂)
    {U : Y.Opens} {V : X.Opens} {h₁ : V ≤ f₁ ⁻¹ᵁ U} {h₂ : V ≤ f₂ ⁻¹ᵁ U} :
    f₁.appLE U V h₁ = f₂.appLE U V h₂ := by
  subst h; rfl

/-- Flat base change of ideal-sheaf pushforward along a field extension `F ↪ K`: for any
quasi-compact `f_F : Y_F ⟶ X_F`, `(J_Y.comap π_Y).map f_K = (J_Y.map f_F).comap π`. -/
theorem idealSheaf_map_comap_baseChange {X X_F Y_K Y_F : Scheme.{u}}
    [X.Over (Spec (.of K))] [X_F.Over (Spec (.of F))]
    (π : X ⟶ X_F)
    (HX : IsPullback π (X ↘ Spec (.of K)) (X_F ↘ Spec (.of F))
      (Spec.map (CommRingCat.ofHom (algebraMap F K))))
    (f_F : Y_F ⟶ X_F) [QuasiCompact f_F]
    (π_Y : Y_K ⟶ Y_F) (f_K : Y_K ⟶ X)
    (HY : IsPullback π_Y f_K f_F π)
    (J_Y : Y_F.IdealSheafData) :
    have _ : QuasiCompact f_K := MorphismProperty.of_isPullback HY inferInstance
    (J_Y.comap π_Y).map f_K = (J_Y.map f_F).comap π := by
  classical
  have _ : IsAffineHom π := MorphismProperty.of_isPullback HX.flip inferInstance
  have _ : IsAffineHom π_Y := MorphismProperty.of_isPullback HY.flip inferInstance
  have _ : QuasiCompact f_K := MorphismProperty.of_isPullback HY inferInstance
  let _ : Y_F.Over (Spec (.of F)) := ⟨f_F ≫ (X_F ↘ Spec (.of F))⟩
  let _ : Y_K.Over (Spec (.of K)) := ⟨f_K ≫ (X ↘ Spec (.of K))⟩
  have HY_spec : IsPullback π_Y (Y_K ↘ Spec (.of K)) (Y_F ↘ Spec (.of F))
      (Spec.map (CommRingCat.ofHom (algebraMap F K))) := HY.paste_vert HX
  refine le_antisymm ?_ ?_
  · refine Scheme.IdealSheafData.le_of_iSup_eq_top
      (fun U : X_F.affineOpens ↦ ⟨π ⁻¹ᵁ U.1, IsAffineHom.isAffine_preimage U.1 U.2⟩) ?_ fun U ↦ ?_
    · change (⨆ U : X_F.affineOpens, π ⁻¹ᵁ U.1) = ⊤
      rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top, Scheme.Hom.preimage_top]
    · have hU_pre : IsAffineOpen (π ⁻¹ᵁ U.1) := IsAffineHom.isAffine_preimage U.1 U.2
      let U_K : X.affineOpens := ⟨π ⁻¹ᵁ U.1, hU_pre⟩
      have hqc : IsCompact (f_F ⁻¹ᵁ U.1 : Set Y_F) := f_F.isCompact_preimage U.2.isCompact
      have hcov_all : (f_F ⁻¹ᵁ U.1 : Set Y_F) ⊆
          ⋃ (V : { V : Y_F.affineOpens // V.1 ≤ f_F ⁻¹ᵁ U.1 }), (V.1.1 : Set Y_F) := by
        intro y hy
        obtain ⟨_, ⟨W, hW_aff, rfl⟩, hyW, hW_le⟩ :=
          Y_F.isBasis_affineOpens.exists_subset_of_mem_open hy (f_F ⁻¹ᵁ U.1).isOpen
        exact Set.mem_iUnion.mpr ⟨⟨⟨W, hW_aff⟩, hW_le⟩, hyW⟩
      obtain ⟨𝒯, h𝒯⟩ := hqc.elim_finite_subcover
        (fun V : { V : Y_F.affineOpens // V.1 ≤ f_F ⁻¹ᵁ U.1 } ↦ (V.1.1 : Set Y_F))
        (fun V ↦ V.1.1.isOpen) hcov_all
      let _ : Algebra F Γ(X_F, U.1) :=
        ((Scheme.ΓSpecIso (.of F)).inv ≫ (X_F ↘ Spec (.of F)).appLE ⊤ U.1 le_top).hom.toAlgebra
      obtain ⟨eX, heX, heX_c⟩ := pullbackAffineOpenTensorEquiv₂ HX U
      let incX : Γ(X_F, U.1) →+* K ⊗[F] Γ(X_F, U.1) :=
        (Algebra.TensorProduct.includeRight (R := F) (A := K) (B := Γ(X_F, U.1))).toRingHom
      have hπ_hom : (π.app U.1).hom = eX.toRingHom.comp incX := by ext r; exact (heX r).symm
      have hcov_Y : (⨆ V : 𝒯, (f_F ⁻¹ᵁ U.1).ι ⁻¹ᵁ V.1.1.1) = ⊤ := by
        rw [eq_top_iff]
        rintro ⟨y, hy⟩ _
        have hmem := h𝒯 hy
        rw [Set.mem_iUnion₂] at hmem
        obtain ⟨V, hVT, hyV⟩ := hmem
        exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V, hVT⟩, hyV⟩
      have hres_map : (J_Y.map f_F).comap U.1.ι = (J_Y.comap (f_F ⁻¹ᵁ U.1).ι).map (f_F ∣_ U.1) := by
        have hsq := Scheme.IdealSheafData.isPullback_subschemeMap_comap J_Y f_F
          (isPullback_morphismRestrict f_F U.1).flip
        have hker :=
          Scheme.IdealSheafData.ker_eq_comap_of_isPullback_of_isOpenImmersion U.1.ι hsq.flip
        simpa only [Scheme.IdealSheafData.map] using hker.symm
      have hmem_map : ∀ r : Γ(X_F, U.1),
          (∀ V : 𝒯, (f_F.appLE U.1 V.1.1.1 V.1.2).hom r ∈ J_Y.ideal V.1.1) →
            r ∈ (J_Y.map f_F).ideal U := fun r hrV ↦ by
        have hU_aff : IsAffine U.1.toScheme := U.2
        have hle_top_U : (⊤ : U.1.toScheme.Opens) ≤ U.1.ι ⁻¹ᵁ U.1 := by simp
        let r' : Γ(U.1.toScheme, ⊤) := (U.1.ι.appLE U.1 ⊤ hle_top_U).hom r
        have hV_pre_aff : ∀ V : 𝒯, IsAffineOpen ((f_F ⁻¹ᵁ U.1).ι ⁻¹ᵁ V.1.1.1) := fun V ↦
          V.1.1.2.preimage_of_isOpenImmersion (f_F ⁻¹ᵁ U.1).ι
            (by simpa [Scheme.Opens.opensRange_ι] using V.1.2)
        have hle_top : Scheme.IdealSheafData.ofIdealTop (Ideal.span {r'}) ≤
            (J_Y.map f_F).comap U.1.ι := by
          rw [hres_map, Scheme.IdealSheafData.le_map_iff_comap_le]
          refine Scheme.IdealSheafData.le_of_iSup_eq_top
            (fun V : 𝒯 ↦ ⟨(f_F ⁻¹ᵁ U.1).ι ⁻¹ᵁ V.1.1.1, hV_pre_aff V⟩) hcov_Y fun V ↦ ?_
          rw [ChartDivisorOrder.ideal_comap_ofIdealTop_span, Ideal.span_le,
            Set.singleton_subset_iff]
          rw [Scheme.IdealSheafData.ideal_comap_of_le J_Y (f_F ⁻¹ᵁ U.1).ι V.1.1
            ⟨(f_F ⁻¹ᵁ U.1).ι ⁻¹ᵁ V.1.1.1, hV_pre_aff V⟩ le_rfl]
          have hle_res : (f_F ⁻¹ᵁ U.1).ι ⁻¹ᵁ V.1.1.1 ≤ (f_F ∣_ U.1) ⁻¹ᵁ ⊤ := by
            rw [Scheme.Hom.preimage_top]; exact le_top
          have heq_app : (((f_F ∣_ U.1).appLE ⊤ ((f_F ⁻¹ᵁ U.1).ι ⁻¹ᵁ V.1.1.1) hle_res).hom r') =
              ((f_F ⁻¹ᵁ U.1).ι.appLE V.1.1.1 ((f_F ⁻¹ᵁ U.1).ι ⁻¹ᵁ V.1.1.1) le_rfl).hom
                ((f_F.appLE U.1 V.1.1.1 V.1.2).hom r) := by
            have h1 : (U.1.ι.appLE U.1 ⊤ hle_top_U ≫
                (f_F ∣_ U.1).appLE ⊤ ((f_F ⁻¹ᵁ U.1).ι ⁻¹ᵁ V.1.1.1) hle_res) =
                f_F.appLE U.1 V.1.1.1 V.1.2 ≫
                  (f_F ⁻¹ᵁ U.1).ι.appLE V.1.1.1 ((f_F ⁻¹ᵁ U.1).ι ⁻¹ᵁ V.1.1.1) le_rfl := by
              rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
              exact appLE_congr_hom (morphismRestrict_ι f_F U.1)
            exact congrArg (fun g ↦ g.hom r) h1
          rw [heq_app]
          exact Ideal.mem_map_of_mem _ (hrV V)
        have htop_mem : r' ∈ ((J_Y.map f_F).comap U.1.ι).ideal ⟨⊤, isAffineOpen_top _⟩ :=
          hle_top ⟨⊤, isAffineOpen_top _⟩ (by
            rw [Scheme.IdealSheafData.ofIdealTop_ideal]
            have hid : U.1.toScheme.presheaf.map
                (homOfLE (le_top : (⊤ : U.1.toScheme.Opens) ≤ ⊤)).op = 𝟙 _ :=
              U.1.toScheme.presheaf.map_id _
            rw [hid, CommRingCat.hom_id, Ideal.map_id]
            exact Ideal.subset_span rfl)
        rw [Scheme.IdealSheafData.ideal_comap_of_le (J_Y.map f_F) U.1.ι U ⟨⊤, isAffineOpen_top _⟩
          hle_top_U] at htop_mem
        have hiso_app : IsIso (U.1.ι.appLE U.1 ⊤ hle_top_U) := by
          have : U.1.ι.appLE U.1 ⊤ hle_top_U = U.1.topIso.inv := by
            rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]; rfl
          rw [this]; infer_instance
        have hbi : Function.Bijective (U.1.ι.appLE U.1 ⊤ hle_top_U).hom :=
          (ConcreteCategory.isIso_iff_bijective _).mp hiso_app
        have hmem_c : r ∈ Ideal.comap (U.1.ι.appLE U.1 ⊤ hle_top_U).hom
            (Ideal.map (U.1.ι.appLE U.1 ⊤ hle_top_U).hom ((J_Y.map f_F).ideal U)) :=
          Ideal.mem_comap.mpr htop_mem
        rwa [Ideal.comap_map_of_bijective _ hbi] at hmem_c
      let b := Module.Free.chooseBasis F K
      intro x hx
      rw [Scheme.IdealSheafData.ideal_comap_of_le (J_Y.map f_F) π U U_K le_rfl,
        Scheme.Hom.appLE_eq_app, hπ_hom, ← Ideal.map_map]
      have hx_eq : x = eX (eX.symm x) := (eX.apply_symm_apply x).symm
      rw [hx_eq]
      refine Ideal.mem_map_of_mem eX.toRingHom ?_
      let s : K ⊗[F] Γ(X_F, U.1) := eX.symm x
      change s ∈ Ideal.map incX ((J_Y.map f_F).ideal U)
      rw [basisTensorEquiv_sum_eq b s]
      refine Ideal.sum_mem _ fun i _ ↦ ?_
      have hrew : b i ⊗ₜ[F] basisTensorEquiv b Γ(X_F, U.1) s i =
          (b i ⊗ₜ[F] (1 : Γ(X_F, U.1))) * incX (basisTensorEquiv b Γ(X_F, U.1) s i) := by
        change b i ⊗ₜ[F] _ = (b i ⊗ₜ[F] (1 : Γ(X_F, U.1))) * ((1 : K) ⊗ₜ[F] _)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hrew]
      refine Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem incX (hmem_map _ fun V ↦ ?_))
      let _ : Algebra F Γ(Y_F, V.1.1.1) :=
        ((Scheme.ΓSpecIso (.of F)).inv ≫ (Y_F ↘ Spec (.of F)).appLE ⊤ V.1.1.1 le_top).hom.toAlgebra
      obtain ⟨eV, heV, heV_c⟩ := pullbackAffineOpenTensorEquiv₂ HY_spec V.1.1
      let incV : Γ(Y_F, V.1.1.1) →+* K ⊗[F] Γ(Y_F, V.1.1.1) :=
        (Algebra.TensorProduct.includeRight (R := F) (A := K) (B := Γ(Y_F, V.1.1.1))).toRingHom
      have hπY_hom : (π_Y.app V.1.1.1).hom = eV.toRingHom.comp incV := by
        ext r; exact (heV r).symm
      have hV_pre_aff : IsAffineOpen (π_Y ⁻¹ᵁ V.1.1.1) :=
        IsAffineHom.isAffine_preimage V.1.1.1 V.1.1.2
      let V_K : Y_K.affineOpens := ⟨π_Y ⁻¹ᵁ V.1.1.1, hV_pre_aff⟩
      have hVK_le : V_K.1 ≤ f_K ⁻¹ᵁ U_K.1 := by
        change π_Y ⁻¹ᵁ V.1.1.1 ≤ f_K ⁻¹ᵁ (π ⁻¹ᵁ U.1)
        rw [← Scheme.Hom.comp_preimage, ← HY.w, Scheme.Hom.comp_preimage]
        exact Scheme.Hom.preimage_mono π_Y V.1.2
      have hxV : (f_K.appLE U_K.1 V_K.1 hVK_le).hom x ∈ (J_Y.comap π_Y).ideal V_K := by
        have hle := (Scheme.IdealSheafData.comap_map_le (J_Y.comap π_Y) f_K) V_K
        apply hle
        rw [Scheme.IdealSheafData.ideal_comap_of_le ((J_Y.comap π_Y).map f_K) f_K U_K V_K hVK_le]
        exact Ideal.mem_map_of_mem _ hx
      rw [Scheme.IdealSheafData.ideal_comap_of_le J_Y π_Y V.1.1 V_K le_rfl,
        Scheme.Hom.appLE_eq_app, hπY_hom, ← Ideal.map_map] at hxV
      let φV : Γ(X_F, U.1) →ₐ[F] Γ(Y_F, V.1.1.1) :=
        { (f_F.appLE U.1 V.1.1.1 V.1.2).hom with
          commutes' := fun c ↦ by
            have hleU : U.1 ≤ (X_F ↘ Spec (.of F)) ⁻¹ᵁ ⊤ := by
              rw [Scheme.Hom.preimage_top]; exact le_top
            have hleV : V.1.1.1 ≤ (Y_F ↘ Spec (.of F)) ⁻¹ᵁ ⊤ := by
              rw [Scheme.Hom.preimage_top]; exact le_top
            have hcomp : (X_F ↘ Spec (.of F)).appLE ⊤ U.1 hleU ≫
                f_F.appLE U.1 V.1.1.1 V.1.2 = (Y_F ↘ Spec (.of F)).appLE ⊤ V.1.1.1 hleV := by
              rw [Scheme.Hom.appLE_comp_appLE]; rfl
            change (((Scheme.ΓSpecIso (.of F)).inv ≫
              (X_F ↘ Spec (.of F)).appLE ⊤ U.1 hleU) ≫
                f_F.appLE U.1 V.1.1.1 V.1.2).hom c = _
            rw [Category.assoc, hcomp]; rfl }
      have hcomm_e : eV.symm ((f_K.appLE U_K.1 V_K.1 hVK_le).hom x) =
          (φV.toLinearMap.lTensor K) s := by
        apply eV.injective
        rw [eV.apply_symm_apply, hx_eq]
        suffices ∀ z : K ⊗[F] Γ(X_F, U.1),
            (f_K.appLE U_K.1 V_K.1 hVK_le).hom (eX z) = eV ((φV.toLinearMap.lTensor K) z) from
          this s
        intro z
        induction z using TensorProduct.inductionOn with
        | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
        | tmul c r =>
          have hsplit : c ⊗ₜ[F] r = (c ⊗ₜ[F] (1 : Γ(X_F, U.1))) * incX r := by
            change c ⊗ₜ[F] r = (c ⊗ₜ[F] (1 : Γ(X_F, U.1))) * ((1 : K) ⊗ₜ[F] r)
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          have h1 : (f_K.appLE U_K.1 V_K.1 hVK_le).hom (eX (incX r)) =
              eV (incV (φV r)) := by
            rw [show eX (incX r) = (π.app U.1).hom r from heX r,
              show eV (incV (φV r)) = (π_Y.app V.1.1.1).hom (φV r) from heV (φV r)]
            change (π.app U.1 ≫ f_K.appLE U_K.1 V_K.1 hVK_le).hom r =
              (f_F.appLE U.1 V.1.1.1 V.1.2 ≫ π_Y.app V.1.1.1).hom r
            congr 1
            rw [← Scheme.Hom.appLE_eq_app, ← Scheme.Hom.appLE_eq_app,
              Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
            exact congrArg CommRingCat.Hom.hom (appLE_congr_hom HY.w.symm)
          have h2 : (f_K.appLE U_K.1 V_K.1 hVK_le).hom (eX (c ⊗ₜ[F] (1 : Γ(X_F, U.1)))) =
              eV (c ⊗ₜ[F] (1 : Γ(Y_F, V.1.1.1))) := by
            rw [heX_c c, heV_c c]
            have hleU : U_K.1 ≤ (X ↘ Spec (.of K)) ⁻¹ᵁ ⊤ := by
              rw [Scheme.Hom.preimage_top]; exact le_top
            have hleV : V_K.1 ≤ (Y_K ↘ Spec (.of K)) ⁻¹ᵁ ⊤ := by
              rw [Scheme.Hom.preimage_top]; exact le_top
            have hcomp : (X ↘ Spec (.of K)).appLE ⊤ U_K.1 hleU ≫
                f_K.appLE U_K.1 V_K.1 hVK_le = (Y_K ↘ Spec (.of K)).appLE ⊤ V_K.1 hleV := by
              rw [Scheme.Hom.appLE_comp_appLE]; rfl
            change (((Scheme.ΓSpecIso (.of K)).inv ≫
              (X ↘ Spec (.of K)).appLE ⊤ U_K.1 hleU) ≫
                f_K.appLE U_K.1 V_K.1 hVK_le).hom c = _
            rw [Category.assoc, hcomp]
          rw [LinearMap.lTensor_tmul, hsplit, map_mul, map_mul, h1, h2, ← map_mul]
          congr 1
          change (c ⊗ₜ[F] (1 : Γ(Y_F, V.1.1.1))) * ((1 : K) ⊗ₜ[F] φV r) = c ⊗ₜ[F] φV r
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      have hs_mem : (φV.toLinearMap.lTensor K) s ∈ (J_Y.ideal V.1.1).map incV := by
        rw [← hcomm_e]
        have hmem_eV : eV (eV.symm ((f_K.appLE U_K.1 V_K.1 hVK_le).hom x)) ∈
            Ideal.map eV.toRingHom ((J_Y.ideal V.1.1).map incV) := by
          rwa [eV.apply_symm_apply]
        have hmem_comap : eV.symm ((f_K.appLE U_K.1 V_K.1 hVK_le).hom x) ∈
            (Ideal.map eV.toRingHom ((J_Y.ideal V.1.1).map incV)).comap eV.toRingHom :=
          Ideal.mem_comap.mpr hmem_eV
        rwa [Ideal.comap_map_of_bijective eV.toRingHom eV.bijective] at hmem_comap
      exact basisTensorEquiv_mem_of_lTensor_mem b φV (J_Y.ideal V.1.1) s hs_mem i
  · rw [Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.IdealSheafData.comap_comp,
      ← HY.w, Scheme.IdealSheafData.comap_comp]
    exact Scheme.IdealSheafData.comap_mono π_Y (Scheme.IdealSheafData.comap_map_le J_Y f_F)

end SchemeIdealBaseChange

end PaperLib.AlgebraicGeometry.ResolutionOfSingularities
