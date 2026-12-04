/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.MvPolynomial.ProjectiveHomogenization
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.MvPolynomial.Homogenization

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Affine Ideal Homogenization API, Primality, and Krull Dimension Shift

This module extends TauCeti's canonical ideal homogenization `Ideal.homogenization` from
`R[X₀, …, X_{n-1}]` into the standard `ℕ`-graded polynomial ring `R[X₀, …, X_n]`:

1. **Product homogeneous components and homogenization lattice/degree properties**:
   `AlgebraicGeometry.homogeneousComponent_mul_eq_sum`,
   `AlgebraicGeometry.projHomogenize_mem_homogenization_iff`,
   `AlgebraicGeometry.X_notMem_homogenization`, `AlgebraicGeometry.homogenization_mono`,
   `AlgebraicGeometry.homogenization_strictMono`, `AlgebraicGeometry.homogenization_top`,
   `AlgebraicGeometry.homogenization_bot`,
   `AlgebraicGeometry.homogenization_sup_span_projHomogenize_le`, and
   `AlgebraicGeometry.homogenization_biInf`.
2. **Primality, Krull dimension shift, and principal-slice dimension drop**:
   `AlgebraicGeometry.isPrime_homogenization`,
   `AlgebraicGeometry.ringKrullDim_quotient_homogenization_eq`,
   `AlgebraicGeometry.ringKrullDim_quotient_eq_natCast`, and
   `AlgebraicGeometry.ringKrullDim_quotient_sup_span_singleton`.

## Main declarations

- `AlgebraicGeometry.homogeneousComponent_mul_eq_sum`,
  `AlgebraicGeometry.projHomogenize_mem_homogenization_iff`,
  `AlgebraicGeometry.X_notMem_homogenization`, `AlgebraicGeometry.homogenization_mono`,
  `AlgebraicGeometry.homogenization_strictMono`, `AlgebraicGeometry.homogenization_top`,
  `AlgebraicGeometry.homogenization_bot`,
  `AlgebraicGeometry.homogenization_sup_span_projHomogenize_le`,
  `AlgebraicGeometry.homogenization_biInf`.
- `AlgebraicGeometry.isPrime_homogenization`,
  `AlgebraicGeometry.ringKrullDim_quotient_homogenization_eq`,
  `AlgebraicGeometry.ringKrullDim_quotient_eq_natCast`,
  `AlgebraicGeometry.ringKrullDim_quotient_sup_span_singleton`.
-/

public section

open MvPolynomial
open scoped DirectSum

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry

section HomogenizationProps

variable {R : Type*} [CommRing R]

/-- Homogeneous component of degree `d` of a product `F * G` in `MvPolynomial σ R`. -/
theorem homogeneousComponent_mul_eq_sum {σ : Type*} (d : ℕ) (F G : MvPolynomial σ R) :
    homogeneousComponent d (F * G) =
      ∑ a ∈ Finset.range (d + 1),
        homogeneousComponent a F * homogeneousComponent (d - a) G := by
  have hF : F = ∑ a ∈ Finset.range (F.totalDegree + d + 1), homogeneousComponent a F := by
    conv_lhs => rw [← sum_homogeneousComponent F]
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun n _ hn ↦ ?_
    exact homogeneousComponent_eq_zero _ _ (by simp only [Finset.mem_range, not_lt] at hn; omega)
  have hG : G = ∑ b ∈ Finset.range (G.totalDegree + d + 1), homogeneousComponent b G := by
    conv_lhs => rw [← sum_homogeneousComponent G]
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun n _ hn ↦ ?_
    exact homogeneousComponent_eq_zero _ _ (by simp only [Finset.mem_range, not_lt] at hn; omega)
  conv_lhs => rw [hF, hG, Finset.sum_mul]
  rw [map_sum]
  trans ∑ a ∈ Finset.range (F.totalDegree + d + 1),
      if a ≤ d then homogeneousComponent a F * homogeneousComponent (d - a) G else 0
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, map_sum]
    by_cases had : a ≤ d
    · simp only [had, ↓reduceIte]
      rw [Finset.sum_eq_single (d - a)]
      · have hhom := (homogeneousComponent_isHomogeneous a F).mul
          (homogeneousComponent_isHomogeneous (d - a) G)
        rw [Nat.add_sub_of_le had] at hhom
        exact homogeneousComponent_eq_self hhom
      · intro b _ hne
        have hhom := (homogeneousComponent_isHomogeneous a F).mul
          (homogeneousComponent_isHomogeneous b G)
        rw [homogeneousComponent_of_mem hhom]
        simp [show d ≠ a + b by omega]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · simp only [had, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hhom := (homogeneousComponent_isHomogeneous a F).mul
        (homogeneousComponent_isHomogeneous b G)
      rw [homogeneousComponent_of_mem hhom]
      simp [show d ≠ a + b by omega]
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    omega

/-- For `d ≥ f.totalDegree`, the degree-`d` homogenization `projHomogenize n d f` lies in
`I.homogenization 0` if and only if `f ∈ I`. -/
theorem projHomogenize_mem_homogenization_iff {n : ℕ} (I : Ideal (MvPolynomial (Fin n) R))
    {f : MvPolynomial (Fin n) R} {d : ℕ} (hd : f.totalDegree ≤ d) :
    projHomogenize n d f ∈ I.homogenization 0 ↔ f ∈ I := by
  rw [Ideal.mem_homogenization_iff_of_isHomogeneous (isHomogeneous_projHomogenize n d f),
    dehomogenize_zero_projHomogenize hd]

/-- For any proper affine ideal `I ≠ ⊤`, the homogenizing variable `X i` does not belong to
`I.homogenization i`. -/
theorem X_notMem_homogenization {n : ℕ} {I : Ideal (MvPolynomial (Fin n) R)} (hI : I ≠ ⊤)
    (i : Fin (n + 1)) :
    X (R := R) i ∉ I.homogenization i := by
  rw [Ideal.mem_homogenization_iff_of_isHomogeneous (isHomogeneous_X R i)]
  simpa using mt (Ideal.eq_top_iff_one I).mpr hI

/-- Homogenization of affine ideals is monotone. -/
theorem homogenization_mono {n : ℕ} {I J : Ideal (MvPolynomial (Fin n) R)} (hIJ : I ≤ J)
    (i : Fin (n + 1)) :
    (I.homogenization i).toIdeal ≤ (J.homogenization i).toIdeal := by
  intro F hF
  exact (Ideal.mem_homogenization_iff).mpr fun d ↦ hIJ (Ideal.mem_homogenization_iff.mp hF d)

/-- Homogenization of affine ideals is strictly monotone. -/
theorem homogenization_strictMono (n : ℕ) (i : Fin (n + 1)) :
    StrictMono (fun I : Ideal (MvPolynomial (Fin n) R) ↦ (I.homogenization i).toIdeal) := by
  intro I J hIJ
  refine lt_of_le_of_ne (homogenization_mono hIJ.le i) fun heq ↦ hIJ.ne ?_
  have hmap := congrArg (Ideal.map (TauCeti.dehomogenize i)) heq
  simpa only [Ideal.map_dehomogenize_homogenization] using hmap

/-- Homogenizing `⊤` yields `⊤`. -/
theorem homogenization_top (n : ℕ) (i : Fin (n + 1)) :
    ((⊤ : Ideal (MvPolynomial (Fin n) R)).homogenization i).toIdeal = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ Ideal.mem_homogenization_iff.mpr fun _ ↦ Submodule.mem_top

/-- Homogenizing `⊥` yields `⊥`. -/
theorem homogenization_bot (n : ℕ) (i : Fin (n + 1)) :
    ((⊥ : Ideal (MvPolynomial (Fin n) R)).homogenization i).toIdeal = ⊥ := by
  refine le_antisymm (fun F hF ↦ sum_homogeneousComponent F ▸ Finset.sum_eq_zero fun d _ ↦ ?_)
    bot_le
  have hd0 := Ideal.mem_bot.mp (Ideal.mem_homogenization_iff.mp hF d)
  exact TauCeti.dehomogenize_injOn i d (homogeneousComponent_isHomogeneous d F)
    (isHomogeneous_zero (Fin (n + 1)) R d) (by simpa using hd0)

/-- Adjoining `projHomogenize n d f` (`d ≥ f.totalDegree`) to `I.homogenization 0` is contained in
`(I ⊔ Ideal.span {f}).homogenization 0`. -/
theorem homogenization_sup_span_projHomogenize_le {n : ℕ} (I : Ideal (MvPolynomial (Fin n) R))
    {f : MvPolynomial (Fin n) R} {d : ℕ} (hd : f.totalDegree ≤ d) :
    (I.homogenization 0).toIdeal ⊔ Ideal.span {projHomogenize n d f} ≤
      ((I ⊔ Ideal.span {f}).homogenization 0).toIdeal := by
  refine sup_le (homogenization_mono le_sup_left 0) ?_
  rw [Ideal.span_singleton_le_iff_mem]
  exact (projHomogenize_mem_homogenization_iff (I ⊔ Ideal.span {f}) hd).mpr
    (Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))

/-- Homogenization commutes with indexed infima of ideals over a finite index set. -/
theorem homogenization_biInf {n : ℕ} {ι : Type*} (S : Finset ι)
    (I : ι → Ideal (MvPolynomial (Fin n) R)) (i : Fin (n + 1)) :
    ((⨅ a ∈ S, I a).homogenization i).toIdeal = ⨅ a ∈ S, ((I a).homogenization i).toIdeal := by
  ext F
  simp only [HomogeneousIdeal.mem_iff, Ideal.mem_homogenization_iff, Ideal.mem_iInf]
  exact ⟨fun h a ha d ↦ h d a ha, fun h d a ha ↦ h a ha d⟩

/-- Homogenization preserves prime ideals. -/
theorem isPrime_homogenization {n : ℕ} (P : Ideal (MvPolynomial (Fin n) R)) [hP : P.IsPrime]
    (i : Fin (n + 1)) :
    (P.homogenization i).toIdeal.IsPrime := by
  classical
  refine ⟨fun htop ↦ X_notMem_homogenization hP.ne_top i ?_, fun {F G} hFG ↦ ?_⟩
  · change X (R := R) i ∈ (P.homogenization i).toIdeal
    rw [htop]
    exact Submodule.mem_top
  · by_contra hnot
    push Not at hnot
    obtain ⟨hF, hG⟩ := hnot
    change F ∉ P.homogenization i at hF
    change G ∉ P.homogenization i at hG
    rw [Ideal.mem_homogenization_iff] at hF hG
    push Not at hF hG
    set a := Nat.find hF
    set b := Nat.find hG
    have ha : TauCeti.dehomogenize i (homogeneousComponent a F) ∉ P := Nat.find_spec hF
    have hb : TauCeti.dehomogenize i (homogeneousComponent b G) ∉ P := Nat.find_spec hG
    have ha_min : ∀ c < a, TauCeti.dehomogenize i (homogeneousComponent c F) ∈ P := fun c hc ↦
      by_contra (Nat.find_min hF hc)
    have hb_min : ∀ e < b, TauCeti.dehomogenize i (homogeneousComponent e G) ∈ P := fun e he ↦
      by_contra (Nat.find_min hG he)
    have hsum : TauCeti.dehomogenize i (homogeneousComponent (a + b) (F * G)) ∈ P :=
      Ideal.mem_homogenization_iff.mp hFG (a + b)
    rw [homogeneousComponent_mul_eq_sum, map_sum] at hsum
    have hrest : ∑ c ∈ (Finset.range (a + b + 1)).erase a,
        TauCeti.dehomogenize i
          (homogeneousComponent c F * homogeneousComponent (a + b - c) G) ∈ P := by
      refine P.sum_mem fun c hc ↦ ?_
      rw [map_mul]
      have hne : c ≠ a := (Finset.mem_erase.mp hc).1
      have hc_lt : c < a + b + 1 := Finset.mem_range.mp (Finset.mem_erase.mp hc).2
      by_cases hlt : c < a
      · exact P.mul_mem_right _ (ha_min c hlt)
      · have hsub_lt : a + b - c < b := by omega
        exact P.mul_mem_left _ (hb_min (a + b - c) hsub_lt)
    have ha_lt : a ∈ Finset.range (a + b + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ ha_lt, Nat.add_sub_cancel_left a b] at hsum
    have hprod : TauCeti.dehomogenize i (homogeneousComponent a F) *
        TauCeti.dehomogenize i (homogeneousComponent b G) ∈ P := by
      rw [← map_mul]
      simpa using P.sub_mem hsum hrest
    exact (hP.mem_or_mem hprod).elim ha hb

end HomogenizationProps

section KrullDim

variable {K : Type*} [Field K]

private theorem map_C_eq_ker_mapRingHom {A : Type*} [CommRing A] (r : Ideal A) :
    r.map Polynomial.C = RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk r)) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker, Polynomial.coe_mapRingHom, Polynomial.map_C,
      Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  · intro f hf
    rw [RingHom.mem_ker, Polynomial.coe_mapRingHom] at hf
    rw [f.as_sum_support_C_mul_X_pow]
    refine Ideal.sum_mem _ fun n _ ↦ Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
    have hcoeff := congrArg (fun p : Polynomial _ ↦ p.coeff n) hf
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hcoeff
    exact Ideal.Quotient.eq_zero_iff_mem.mp hcoeff

/-- Homogenizing a prime ideal `P` raises the Krull dimension of the coordinate ring by `1`. -/
theorem ringKrullDim_quotient_homogenization_eq {n : ℕ} (P : Ideal (MvPolynomial (Fin n) K))
    [hP : P.IsPrime] (i : Fin (n + 1)) :
    ringKrullDim (MvPolynomial (Fin (n + 1)) K ⧸ (P.homogenization i).toIdeal) =
      ringKrullDim (MvPolynomial (Fin n) K ⧸ P) + 1 := by
  let H := P.homogenization i
  let A := MvPolynomial (Fin n) K ⧸ P
  let S := MvPolynomial (Fin (n + 1)) K ⧸ H.toIdeal
  let L := Localization.Away (Polynomial.X : Polynomial A)
  let T : Polynomial A := Polynomial.X
  let a0 : Fin n → Polynomial A := fun j ↦ Polynomial.C (Ideal.Quotient.mk P (X j))
  let v : Fin (n + 1) → Polynomial A := Fin.insertNth i 1 a0
  let ψ : MvPolynomial (Fin (n + 1)) K →ₐ[K] Polynomial A :=
    aeval (fun l ↦ T * v l)
  have hψ_hom : ∀ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) K), F.IsHomogeneous d →
      ψ F = Polynomial.C (Ideal.Quotient.mk P (TauCeti.dehomogenize i F)) * T ^ d := by
    intro d F hF
    have hcomp : aeval v F =
        Polynomial.C (Ideal.Quotient.mk P (TauCeti.dehomogenize i F)) := by
      dsimp only [v]
      rw [← TauCeti.aeval_dehomogenize]
      have heq : (aeval a0) =
          (Polynomial.CAlgHom (R := K) (A := A)).comp (Ideal.Quotient.mkₐ K P) := by
        ext j; simp [a0]; rfl
      exact AlgHom.congr_fun heq (TauCeti.dehomogenize i F)
    dsimp only [ψ]
    rw [← hcomp, mul_comm _ (T ^ d)]
    simpa [aeval_def] using hF.eval₂_const_mul (algebraMap K (Polynomial A)) v T
  have hψ_ker : RingHom.ker ψ.toRingHom = H.toIdeal := by
    ext F
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, HomogeneousIdeal.mem_iff,
      Ideal.mem_homogenization_iff]
    have hF_sum : ψ F = ∑ d ∈ Finset.range (F.totalDegree + 1),
        Polynomial.C (Ideal.Quotient.mk P (TauCeti.dehomogenize i (homogeneousComponent d F))) *
          T ^ d := by
      conv_lhs => rw [← sum_homogeneousComponent F, map_sum]
      refine Finset.sum_congr rfl fun d _ ↦
        hψ_hom d _ (homogeneousComponent_isHomogeneous d F)
    rw [hF_sum]
    constructor
    · intro h0 d
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      by_cases hd : d ≤ F.totalDegree
      · have hc := congrArg (Polynomial.lcoeff A d) h0
        rw [map_sum, map_zero] at hc
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, T] at hc
        rw [Finset.sum_eq_single d] at hc
        · simpa using hc
        · intro e _ hed
          simp [Ne.symm hed]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hd)) hnot
      · have hcomp0 : homogeneousComponent d F = 0 :=
          homogeneousComponent_eq_zero d F (Nat.not_le.mp hd)
        simp [hcomp0]
    · intro hF
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hF d), map_zero, zero_mul]
  let ι : S →ₐ[K] Polynomial A :=
    Ideal.Quotient.liftₐ H.toIdeal ψ (fun _ hp ↦ RingHom.mem_ker.mp (hψ_ker.symm ▸ hp))
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hψ_ker ▸ hx)
  have _ : H.toIdeal.IsPrime := isPrime_homogenization P i
  have _ : IsDomain S := Ideal.Quotient.isDomain H.toIdeal
  have _ : IsDomain A := Ideal.Quotient.isDomain P
  have _ : Algebra.FiniteType K S :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K H.toIdeal) Ideal.Quotient.mk_surjective
  have _ : Algebra.FiniteType K A :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K P) Ideal.Quotient.mk_surjective
  have hS_trdeg : (Algebra.trdeg K S).toNat = (Algebra.trdeg K A).toNat + 1 := by
    have hle_trdeg : Cardinal.lift (Algebra.trdeg K S) ≤
        Cardinal.lift (Algebra.trdeg K (Polynomial A)) :=
      lift_trdeg_le_of_injective ι hι_inj
    have htoNat : (Algebra.trdeg K (Polynomial A)).toNat = (Algebra.trdeg K A).toNat + 1 := by
      have hdim_poly : ringKrullDim (Polynomial A) = ringKrullDim A + 1 := by
        have _ : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
        exact Polynomial.ringKrullDim_of_isNoetherianRing
      have hdim_eq1 := TauCeti.ringKrullDim_eq_toNat_trdeg K (Polynomial A)
      have hdim_eq2 := TauCeti.ringKrullDim_eq_toNat_trdeg K A
      rw [hdim_eq1, hdim_eq2] at hdim_poly
      have h1 : ((Algebra.trdeg K (Polynomial A)).toNat : WithBot ℕ∞) =
          (((Algebra.trdeg K A).toNat + 1 : ℕ) : WithBot ℕ∞) := by
        simpa [Nat.cast_add, Nat.cast_one] using hdim_poly
      exact_mod_cast h1
    have hlt_poly : Algebra.trdeg K (Polynomial A) < Cardinal.aleph0 :=
      trdeg_lt_aleph0_of_finiteType (R := K) (S := Polynomial A)
    have hle_nat : (Algebra.trdeg K S).toNat ≤ (Algebra.trdeg K A).toNat + 1 := by
      have hto := Cardinal.toNat_le_toNat hle_trdeg (Cardinal.lift_lt_aleph0.mpr hlt_poly)
      simp only [Cardinal.toNat_lift] at hto
      omega
    have hL_le : ringKrullDim L ≤ ringKrullDim S := by
      let x₀ : S := Ideal.Quotient.mk H.toIdeal (X i)
      have hx₀_ne : x₀ ≠ 0 := by
        intro h0
        exact X_notMem_homogenization hP.ne_top i (Ideal.Quotient.eq_zero_iff_mem.mp h0)
      have hloc_S : ringKrullDim (Localization.Away x₀) = ringKrullDim S :=
        TauCeti.ringKrullDim_localization_away K hx₀_ne (Localization.Away x₀)
      rw [← hloc_S]
      have hι_x₀ : IsUnit (algebraMap (Polynomial A) L (ι x₀)) := by
        have heq : ι x₀ = T := by
          change ψ (X i) = T
          simp [ψ, v]
        rw [heq]
        exact IsLocalization.Away.algebraMap_isUnit T
      let gL : S →+* L := (algebraMap (Polynomial A) L).comp ι.toRingHom
      have hgL_u : ∀ y : Submonoid.powers x₀, IsUnit (gL y) := by
        rintro ⟨_, m, rfl⟩
        rw [map_pow]
        exact hι_x₀.pow m
      let φL : Localization.Away x₀ →+* L := IsLocalization.lift hgL_u
      have _ : Nontrivial L := nontrivial_of_ne (1 : L) 0 fun h ↦ one_ne_zero <|
        (IsLocalization.injective L (Submonoid.powers_le.mpr
          (mem_nonZeroDivisors_of_ne_zero (Polynomial.X_ne_zero (R := A)))))
          (by rw [map_one, map_zero, h])
      have hφL_inj : Function.Injective φL := by
        rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
        intro y hy
        obtain ⟨⟨s, m, hm⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers x₀) y
        rw [IsLocalization.lift_mk'] at hy
        rcases mul_eq_zero.mp hy with hgs | hu
        · have hzero : ι s = 0 :=
            (IsLocalization.injective L (Submonoid.powers_le.mpr
              (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero)))
              (by simpa [gL] using hgs)
          simp [hι_inj (hzero.trans (map_zero ι).symm)]
        · exact absurd hu (Units.ne_zero _)
      have hφL_surj : Function.Surjective φL := by
        intro z
        obtain ⟨⟨p, k0, hk⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers T) z
        obtain ⟨k, rfl⟩ := hk
        let rep : A → MvPolynomial (Fin n) K := fun a ↦
          Classical.choose (Ideal.Quotient.mk_surjective a)
        have hrep : ∀ a : A, Ideal.Quotient.mk P (rep a) = a := fun a ↦
          Classical.choose_spec (Ideal.Quotient.mk_surjective a)
        set D := p.natDegree
        set M := max D (∑ j ∈ Finset.range (D + 1), (rep (p.coeff j)).totalDegree)
        have hdeg_le : ∀ j ∈ Finset.range (D + 1),
            (rep (p.coeff j)).totalDegree ≤ M + j := fun j hj ↦ by
          have h1 : (rep (p.coeff j)).totalDegree ≤
              ∑ m ∈ Finset.range (D + 1), (rep (p.coeff m)).totalDegree :=
            Finset.single_le_sum (f := fun m ↦ (rep (p.coeff m)).totalDegree)
              (fun _ _ ↦ Nat.zero_le _) hj
          omega
        let liftPoly : ℕ → MvPolynomial (Fin (n + 1)) K := fun j ↦
          if hj : j ∈ Finset.range (D + 1) then
            Classical.choose
              (TauCeti.exists_isHomogeneous_dehomogenize_eq (R := K) i (hdeg_le j hj))
          else 0
        have hlift_spec (j : ℕ) (hj : j ∈ Finset.range (D + 1)) :
            (liftPoly j).IsHomogeneous (M + j) ∧
              TauCeti.dehomogenize i (liftPoly j) = rep (p.coeff j) := by
          simp only [liftPoly, hj, ↓reduceDIte]
          exact Classical.choose_spec
            (TauCeti.exists_isHomogeneous_dehomogenize_eq (R := K) i (hdeg_le j hj))
        let G : MvPolynomial (Fin (n + 1)) K :=
          ∑ j ∈ Finset.range (D + 1), liftPoly j
        have hιG : ι (Ideal.Quotient.mk H.toIdeal G) = T ^ M * p := by
          change ψ G = T ^ M * p
          simp only [G, map_sum]
          have hterm : ∀ j ∈ Finset.range (D + 1),
              ψ (liftPoly j) = Polynomial.C (p.coeff j) * T ^ (M + j) := fun j hj ↦ by
            obtain ⟨hhom, hdeh⟩ := hlift_spec j hj
            rw [hψ_hom (M + j) _ hhom, hdeh, hrep]
          rw [Finset.sum_congr rfl hterm]
          conv_rhs => rw [p.as_sum_range' (D + 1) (Nat.lt_succ_self D), Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [pow_add, ← mul_assoc, mul_comm (Polynomial.C (p.coeff j)) (T ^ M), mul_assoc,
            Polynomial.C_mul_X_pow_eq_monomial]
        have hx0_eq : ι x₀ = T := by change ψ (X i) = T; simp [ψ, v]
        let m₀ : Submonoid.powers x₀ := ⟨x₀ ^ (M + k), M + k, rfl⟩
        let u : Lˣ := IsUnit.liftRight ((gL : S →* L).domRestrict (Submonoid.powers x₀)) hgL_u m₀
        have hu_eq : (u : L) = algebraMap (Polynomial A) L (T ^ (M + k)) := by
          have hu_coe : (u : L) = ((gL : S →* L).domRestrict (Submonoid.powers x₀)) m₀ :=
            IsUnit.coe_liftRight ((gL : S →* L).domRestrict (Submonoid.powers x₀)) hgL_u m₀
          rw [hu_coe]
          change gL (x₀ ^ (M + k)) = algebraMap (Polynomial A) L (T ^ (M + k))
          simp [gL, map_pow, hx0_eq]
        refine ⟨IsLocalization.mk' (Localization.Away x₀) (Ideal.Quotient.mk H.toIdeal G) m₀, ?_⟩
        rw [IsLocalization.lift_mk']
        change gL (Ideal.Quotient.mk H.toIdeal G) * ↑u⁻¹ =
          IsLocalization.mk' L p (Submonoid.pow T k)
        have hspec : IsLocalization.mk' L p (Submonoid.pow T k) *
            algebraMap (Polynomial A) L (T ^ k) = algebraMap (Polynomial A) L p :=
          IsLocalization.mk'_spec L p (Submonoid.pow T k)
        have hmul : IsLocalization.mk' L p (Submonoid.pow T k) * (u : L) =
            gL (Ideal.Quotient.mk H.toIdeal G) := by
          rw [hu_eq, pow_add, mul_comm (T ^ M) (T ^ k), map_mul, ← mul_assoc, hspec,
            ← map_mul, mul_comm p (T ^ M), ← hιG]
          rfl
        rw [← hmul, Units.mul_inv_cancel_right]
      exact le_of_eq
        (ringKrullDim_eq_of_ringEquiv (RingEquiv.ofBijective φL ⟨hφL_inj, hφL_surj⟩).symm)
    have hA_le_L : ringKrullDim A + 1 ≤ ringKrullDim L := by
      change Order.krullDim (PrimeSpectrum A) + 1 ≤ Order.krullDim (PrimeSpectrum L)
      have hchain : ∀ l : LTSeries (PrimeSpectrum A),
          ((l.length + 1 : ℕ) : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum L) := by
        intro l
        let q : Fin (l.length + 2) → Ideal (Polynomial A) := fun idx ↦
          if h : idx.1 < l.length + 1 then
            (l ⟨idx.1, h⟩).asIdeal.map Polynomial.C
          else
            RingHom.ker ((Ideal.Quotient.mk l.last.asIdeal).comp (Polynomial.evalRingHom (1 : A)))
        have hq_prime : ∀ idx, (q idx).IsPrime := fun idx ↦ by
          dsimp only [q]
          split_ifs with h
          · have _ : (l ⟨idx.1, h⟩).asIdeal.IsPrime := (l ⟨idx.1, h⟩).isPrime
            rw [map_C_eq_ker_mapRingHom]
            exact RingHom.ker_isPrime _
          · have _ : l.last.asIdeal.IsPrime := l.last.isPrime
            exact RingHom.ker_isPrime _
        have hq_notX : ∀ idx, Polynomial.X ∉ q idx := fun idx ↦ by
          dsimp only [q]
          split_ifs with h
          · rw [map_C_eq_ker_mapRingHom, RingHom.mem_ker, Polynomial.coe_mapRingHom,
              Polynomial.map_X]
            intro h0
            have hc := congrArg (fun p : Polynomial _ ↦ p.coeff 1) h0
            simp only [Polynomial.coeff_X_one, Polynomial.coeff_zero] at hc
            exact (l ⟨idx.1, h⟩).isPrime.ne_top
              ((Ideal.eq_top_iff_one _).mpr (Ideal.Quotient.eq_zero_iff_mem.mp hc))
          · rw [RingHom.mem_ker, RingHom.comp_apply, Polynomial.coe_evalRingHom,
              Polynomial.eval_X]
            intro h1
            exact l.last.isPrime.ne_top
              ((Ideal.eq_top_iff_one _).mpr (Ideal.Quotient.eq_zero_iff_mem.mp h1))
        have hq_strict : StrictMono q := by
          intro a b hab
          have hlt_a : a.1 < l.length + 1 := by omega
          by_cases hlt_b : b.1 < l.length + 1
          · dsimp only [q]
            simp only [hlt_a, hlt_b, ↓reduceDIte]
            have hlab : (l ⟨a.1, hlt_a⟩).asIdeal < (l ⟨b.1, hlt_b⟩).asIdeal :=
              l.strictMono (show (⟨a.1, hlt_a⟩ : Fin (l.length + 1)) < ⟨b.1, hlt_b⟩ from hab)
            refine lt_of_le_of_ne (Ideal.map_mono hlab.le) fun heq ↦ hlab.ne ?_
            ext x
            have hx := congrArg (fun I : Ideal (Polynomial A) ↦ Polynomial.C x ∈ I) heq
            simpa [map_C_eq_ker_mapRingHom, Polynomial.coe_mapRingHom,
              Ideal.Quotient.eq_zero_iff_mem] using hx
          · dsimp only [q]
            simp only [hlt_a, hlt_b, ↓reduceDIte]
            have hle_last : (l ⟨a.1, hlt_a⟩).asIdeal ≤ l.last.asIdeal := by
              by_cases hae : a.1 = l.length
              · have heq_fin : (⟨a.1, hlt_a⟩ : Fin (l.length + 1)) = Fin.last l.length :=
                  Fin.ext hae
                rw [heq_fin]
                exact le_rfl
              · exact (l.strictMono
                  (show (⟨a.1, hlt_a⟩ : Fin (l.length + 1)) < Fin.last l.length by
                    exact Fin.mk_lt_mk.mpr (by omega))).le
            have hle_map : (l ⟨a.1, hlt_a⟩).asIdeal.map Polynomial.C ≤
                RingHom.ker ((Ideal.Quotient.mk l.last.asIdeal).comp
                  (Polynomial.evalRingHom (1 : A))) := by
              rw [Ideal.map_le_iff_le_comap]
              intro x hx
              rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, Polynomial.coe_evalRingHom,
                Polynomial.eval_C, Ideal.Quotient.eq_zero_iff_mem]
              exact hle_last hx
            refine lt_of_le_of_ne hle_map fun heq ↦ ?_
            have hX1 : Polynomial.X - 1 ∈ RingHom.ker
                ((Ideal.Quotient.mk l.last.asIdeal).comp (Polynomial.evalRingHom (1 : A))) := by
              simp
            rw [← heq, map_C_eq_ker_mapRingHom, RingHom.mem_ker, Polynomial.coe_mapRingHom,
              Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one] at hX1
            have hc := congrArg (fun p : Polynomial _ ↦ p.coeff 1) hX1
            simp only [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_one,
              show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at hc
            exact (l ⟨a.1, hlt_a⟩).isPrime.ne_top
              ((Ideal.eq_top_iff_one _).mpr (Ideal.Quotient.eq_zero_iff_mem.mp hc))
        let lL : LTSeries (PrimeSpectrum L) :=
          { length := l.length + 1
            toFun := fun idx ↦
              ⟨(q idx).map (algebraMap (Polynomial A) L),
                IsLocalization.isPrime_of_isPrime_disjoint (.powers Polynomial.X) L (q idx)
                  (hq_prime idx)
                  ((Ideal.disjoint_powers_iff_notMem Polynomial.X (hq_prime idx).isRadical).mpr
                    (hq_notX idx))⟩
            step := fun i ↦ by
              have hlt : q i.castSucc < q i.succ := hq_strict i.castSucc_lt_succ
              have hle : (q i.castSucc).map (algebraMap (Polynomial A) L) ≤
                  (q i.succ).map (algebraMap (Polynomial A) L) := Ideal.map_mono hlt.le
              refine lt_of_le_of_ne hle fun heq ↦ hlt.ne ?_
              have h1 := IsLocalization.under_map_of_isPrime_disjoint (.powers Polynomial.X) L
                (hq_prime i.castSucc)
                ((Ideal.disjoint_powers_iff_notMem Polynomial.X
                  (hq_prime i.castSucc).isRadical).mpr (hq_notX i.castSucc))
              have h2 := IsLocalization.under_map_of_isPrime_disjoint (.powers Polynomial.X) L
                (hq_prime i.succ)
                ((Ideal.disjoint_powers_iff_notMem Polynomial.X
                  (hq_prime i.succ).isRadical).mpr (hq_notX i.succ))
              rw [← h1, ← h2, heq] }
        exact Order.LTSeries.length_le_krullDim lL
      rcases isEmpty_or_nonempty (LTSeries (PrimeSpectrum A)) with hE | ⟨⟨l₀⟩⟩
      · rw [Order.krullDim, ciSup_of_empty]
        exact bot_le
      · cases hL : Order.krullDim (PrimeSpectrum L) with
        | bot => exact absurd (hL ▸ hchain l₀) (by simp)
        | coe v =>
          cases v with
          | top => exact le_top
          | coe m =>
            have hm : ∀ l : LTSeries (PrimeSpectrum A), l.length + 1 ≤ m := fun l ↦ by
              have h := hchain l
              rw [hL] at h
              exact_mod_cast h
            have hpos : 1 ≤ m := by have := hm l₀; omega
            have hle : Order.krullDim (PrimeSpectrum A) ≤ ((m - 1 : ℕ) : WithBot ℕ∞) := by
              rw [Order.krullDim]
              refine iSup_le fun l ↦ ?_
              have hl1 : l.length + 1 ≤ m := hm l
              exact_mod_cast (show l.length ≤ m - 1 by omega)
            calc Order.krullDim (PrimeSpectrum A) + 1
                ≤ ((m - 1 : ℕ) : WithBot ℕ∞) + 1 := add_le_add hle le_rfl
              _ = ((m : ℕ) : WithBot ℕ∞) := by
                  have : (m - 1) + 1 = m := Nat.sub_add_cancel hpos
                  exact_mod_cast this
    have hge_nat : (Algebra.trdeg K A).toNat + 1 ≤ (Algebra.trdeg K S).toNat := by
      have hcomb := hA_le_L.trans hL_le
      rw [TauCeti.ringKrullDim_eq_toNat_trdeg K A, TauCeti.ringKrullDim_eq_toNat_trdeg K S] at hcomb
      exact_mod_cast hcomb
    omega
  rw [TauCeti.ringKrullDim_eq_toNat_trdeg K S, TauCeti.ringKrullDim_eq_toNat_trdeg K A, hS_trdeg,
    Nat.cast_add, Nat.cast_one]

/-- Every proper ideal `I ≠ ⊤` in a finitely generated `K`-algebra has a finite natural-number
quotient Krull dimension. -/
theorem ringKrullDim_quotient_eq_natCast {R : Type*} [CommRing R] [Algebra K R]
    [Algebra.FiniteType K R] {I : Ideal R} (hI : I ≠ ⊤) :
    ∃ r : ℕ, ringKrullDim (R ⧸ I) = (r : WithBot ℕ∞) := by
  have _ : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have _ : Algebra.FiniteType K (R ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K I) Ideal.Quotient.mk_surjective
  have _ : FiniteRingKrullDim (R ⧸ I) := TauCeti.finiteRingKrullDim_of_finiteType K (R ⧸ I)
  have htop : ringKrullDim (R ⧸ I) ≠ ⊤ := ringKrullDim_ne_top
  lift ringKrullDim (R ⧸ I) to ℕ∞ using ringKrullDim_ne_bot with d
  have hd_ne : d ≠ ⊤ := fun h ↦ htop (by rw [h]; rfl)
  lift d to ℕ using hd_ne with r
  exact ⟨r, rfl⟩

/-- Slicing a prime ideal `P ⊆ K[X₀, …, X_{N-1}]` by `f ∉ P` with `P ⊔ Ideal.span {f} ≠ ⊤` drops
the Krull dimension of both `P ⊔ Ideal.span {f}` and each of its minimal primes by `1`. -/
theorem ringKrullDim_quotient_sup_span_singleton {N : ℕ}
    (P : Ideal (MvPolynomial (Fin N) K)) [hP : P.IsPrime]
    {f : MvPolynomial (Fin N) K} (hfP : f ∉ P) (htop : P ⊔ Ideal.span {f} ≠ ⊤) :
    ringKrullDim (MvPolynomial (Fin N) K ⧸ (P ⊔ Ideal.span {f})) + 1 =
      ringKrullDim (MvPolynomial (Fin N) K ⧸ P) ∧
      ∀ Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes,
        ringKrullDim (MvPolynomial (Fin N) K ⧸ Q) + 1 =
          ringKrullDim (MvPolynomial (Fin N) K ⧸ P) := by
  let S := MvPolynomial (Fin N) K ⧸ P
  have _ : IsDomain S := Ideal.Quotient.isDomain P
  have _ : Algebra.FiniteType K S :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K P) Ideal.Quotient.mk_surjective
  have _ : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing K S
  let x : S := Ideal.Quotient.mk P f
  have hx0 : x ≠ 0 := fun h0 ↦ hfP (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hSx_ne_top : Ideal.span {x} ≠ ⊤ := fun h1 ↦ by
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp ((Ideal.eq_top_iff_one _).mp h1)
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h1P : 1 - f * g ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp
      (by rw [map_sub, map_one, map_mul, sub_eq_zero]; exact hy)
    exact htop ((Ideal.eq_top_iff_one _).mpr <| by
      rw [show (1 : MvPolynomial (Fin N) K) = (1 - f * g) + f * g by ring]
      exact Ideal.add_mem _ (Ideal.mem_sup_left h1P)
        (Ideal.mem_sup_right (Ideal.mul_mem_right g _ (Ideal.mem_span_singleton_self f))))
  have hht_one : ∀ q ∈ (Ideal.span {x}).minimalPrimes,
      ringKrullDim (S ⧸ q) + 1 = ringKrullDim S := fun q hq ↦ by
    have _ : q.IsPrime := hq.1.1
    have hq1 : q.height = 1 := le_antisymm
      (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ q hq)
      ((Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hx0)).trans (Ideal.height_mono hq.1.2))
    have hform := Ideal.height_add_ringKrullDim_quotient_of_finiteType K q
    rw [hq1] at hform; simpa [add_comm] using hform
  have hdim_Sx : ringKrullDim (S ⧸ Ideal.span {x}) + 1 = ringKrullDim S := by
    obtain ⟨m₀, hm₀_max, hm₀_le⟩ := Ideal.exists_le_maximal (Ideal.span {x}) hSx_ne_top
    have _ : m₀.IsPrime := hm₀_max.isPrime
    obtain ⟨q₀, hq₀, _⟩ := Ideal.exists_minimalPrimes_le hm₀_le
    have hge : ringKrullDim S ≤ ringKrullDim (S ⧸ Ideal.span {x}) + 1 := by
      rw [← hht_one q₀ hq₀]
      exact add_le_add (ringKrullDim_le_of_surjective (Ideal.Quotient.factor hq₀.1.2)
        (Ideal.Quotient.factor_surjective hq₀.1.2)) le_rfl
    have hx_reg : x ∈ nonZeroDivisors S := mem_nonZeroDivisors_of_ne_zero hx0
    have hx_ker : (Ideal.Quotient.mk (Ideal.span {x})) x = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton x))
    exact le_antisymm (ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk (Ideal.span {x}))
      Ideal.Quotient.mk_surjective hx_reg hx_ker) hge
  have hmap : (Ideal.span {f}).map (Ideal.Quotient.mk P) = Ideal.span {x} := by
    rw [Ideal.map_span, Set.image_singleton]
  have heq_ring : (MvPolynomial (Fin N) K ⧸ (P ⊔ Ideal.span {f})) ≃+* (S ⧸ Ideal.span {x}) :=
    (DoubleQuot.quotQuotEquivQuotSup P (Ideal.span {f})).symm.trans (Ideal.quotEquivOfEq hmap)
  refine ⟨by rwa [ringKrullDim_eq_of_ringEquiv heq_ring], fun Q hQ ↦ ?_⟩
  have _ : Q.IsPrime := hQ.1.1
  have hPQ : P ≤ Q := le_sup_left.trans hQ.1.2
  let q := Q.map (Ideal.Quotient.mk P)
  have hq_min : q ∈ (Ideal.span {x}).minimalPrimes := by
    refine ⟨⟨Ideal.isPrime_map_quotientMk_of_isPrime hPQ, (Ideal.span_singleton_le_iff_mem q).mpr
      (Ideal.mem_map_of_mem _ (hQ.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))))⟩,
      fun q' hq' hq'q ↦ ?_⟩
    have _ : q'.IsPrime := hq'.1
    let Q' := q'.comap (Ideal.Quotient.mk P)
    have hPQ' : P ≤ Q' := Ideal.mk_ker (I := P) ▸ Ideal.comap_mono bot_le
    have hQ'Q : Q' ≤ Q := by
      have h := Ideal.comap_mono (f := Ideal.Quotient.mk P) hq'q
      rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hPQ] at h
    have heqQ : Q ≤ Q' := hQ.2 ⟨inferInstance, sup_le hPQ'
      ((Ideal.span_singleton_le_iff_mem Q').mpr (hq'.2 (Ideal.mem_span_singleton_self x)))⟩ hQ'Q
    intro z hz; obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hmem : u ∈ q.comap (Ideal.Quotient.mk P) := hz
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hPQ] at hmem
    exact heqQ hmem
  have hQ_equiv : (MvPolynomial (Fin N) K ⧸ Q) ≃+* (S ⧸ q) :=
    (Ideal.quotEquivOfEq (sup_eq_right.mpr hPQ).symm).trans
      (DoubleQuot.quotQuotEquivQuotSup P Q).symm
  rw [ringKrullDim_eq_of_ringEquiv hQ_equiv]
  exact hht_one q hq_min

end KrullDim

end AlgebraicGeometry
