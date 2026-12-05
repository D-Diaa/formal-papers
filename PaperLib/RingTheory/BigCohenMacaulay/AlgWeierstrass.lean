module

public import PaperLib.RingTheory.BigCohenMacaulay.AlgPowSer

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Weierstrass Preparation and Division for `AlgPowSer k d`

This file proves monic-factor closure, the Weierstrass preparation theorem, and the Weierstrass
division theorem (in characteristic `0`) for the ring `AlgPowSer k d` of algebraic formal power
series over a field `k`.

## Main results

* `BigCohenMacaulay.monic_dvd_mem_algPowSer`: monic divisors in `(MvPowerSeries (Fin d) k)[X]`
  of monic polynomials in `(AlgPowSer k d)[X]` have coefficients in `AlgPowSer k d`.
* `BigCohenMacaulay.weierstrassPrep_algPowSer`: Weierstrass preparation for `AlgPowSer k (d + 1)`.
* `BigCohenMacaulay.weierstrassDiv_algPowSer`: Weierstrass division for `AlgPowSer k (d + 1)`
  in characteristic `0`.
-/

@[expose] public section

namespace BigCohenMacaulay

open MvPowerSeries IsLocalRing
open scoped nonZeroDivisors Polynomial IntermediateField

section Prelim

private noncomputable def polyFracToPSFracW (k : Type*) [Field k] (d : ℕ) :
    FractionRing (MvPolynomial (Fin d) k) →+* FractionRing (MvPowerSeries (Fin d) k) :=
  IsFractionRing.lift
    (g := (algebraMap (MvPowerSeries (Fin d) k)
      (FractionRing (MvPowerSeries (Fin d) k))).comp MvPolynomial.coeToMvPowerSeries.ringHom)
    ((IsFractionRing.injective (MvPowerSeries (Fin d) k) _).comp
      (MvPolynomial.coe_injective (R := k) (σ := Fin d)))

private lemma polyFracToPSFracW_comp (k : Type*) [Field k] (d : ℕ) :
    (polyFracToPSFracW k d).comp (algebraMap (MvPolynomial (Fin d) k) _) =
      (algebraMap (MvPowerSeries (Fin d) k) (FractionRing (MvPowerSeries (Fin d) k))).comp
        MvPolynomial.coeToMvPowerSeries.ringHom :=
  RingHom.ext fun a ↦ by
    change polyFracToPSFracW k d (algebraMap (MvPolynomial (Fin d) k) _ a) =
      algebraMap (MvPowerSeries (Fin d) k) _
        ((a : MvPolynomial (Fin d) k) : MvPowerSeries (Fin d) k)
    rw [polyFracToPSFracW, IsFractionRing.lift_algebraMap]
    rfl

private abbrev AlgCl (k : Type*) [Field k] (d : ℕ) :=
  AlgebraicClosure (FractionRing (MvPowerSeries (Fin d) k))

private noncomputable def algKToAlgCl (k : Type*) [Field k] (d : ℕ) :
    FractionRing (MvPolynomial (Fin d) k) →+* AlgCl k d :=
  (algebraMap (FractionRing (MvPowerSeries (Fin d) k)) (AlgCl k d)).comp (polyFracToPSFracW k d)

private lemma algKToAlgCl_comp (k : Type*) [Field k] (d : ℕ) :
    (algKToAlgCl k d).comp (algebraMap (MvPolynomial (Fin d) k) _) =
      (algebraMap (MvPowerSeries (Fin d) k) (AlgCl k d)).comp
        MvPolynomial.coeToMvPowerSeries.ringHom :=
  RingHom.ext fun x ↦ by
    change algebraMap (FractionRing (MvPowerSeries (Fin d) k)) (AlgCl k d)
      (polyFracToPSFracW k d (algebraMap (MvPolynomial (Fin d) k) _ x)) =
      algebraMap (MvPowerSeries (Fin d) k) (AlgCl k d)
        (MvPolynomial.coeToMvPowerSeries.ringHom x)
    have h := congrArg (fun φ : MvPolynomial (Fin d) k →+*
        FractionRing (MvPowerSeries (Fin d) k) ↦
      algebraMap (FractionRing (MvPowerSeries (Fin d) k)) (AlgCl k d) (φ x))
      (polyFracToPSFracW_comp k d)
    simpa only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply] using h

private lemma clearPolyDenom {A : Type*} [CommRing A] [IsDomain A]
    (Q : (FractionRing A)[X]) :
    ∃ (D : A⁰) (P : A[X]),
      algebraMap A (FractionRing A) (D : A) • Q = P.map (algebraMap A (FractionRing A)) := by
  let K := FractionRing A
  have hsurj : ∀ i : Q.support, ∃ (num : A) (den : A⁰),
      Q.coeff i.1 = algebraMap A K num * (algebraMap A K den)⁻¹ := fun i ↦ by
    obtain ⟨⟨num, den⟩, hnd⟩ := IsLocalization.surj A⁰ (Q.coeff i.1)
    have hdne : algebraMap A K (den : A) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors den.2
    exact ⟨num, den, by rw [← div_eq_mul_inv, (eq_div_iff hdne).mpr hnd]⟩
  choose num den hnd using hsurj
  let D : A⁰ := ∏ i : Q.support, den i
  let P : A[X] := ∑ i : Q.support,
    Polynomial.monomial i.1 (num i * (∏ j ∈ Finset.univ.erase i, (den j : A)))
  refine ⟨D, P, ?_⟩
  ext n
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.coeff_map]
  by_cases hn : n ∈ Q.support
  · let i₀ : Q.support := ⟨n, hn⟩
    dsimp only [P]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i₀]
    · simp only [Polynomial.coeff_monomial, Finsupp.single_eq_same, map_mul, map_prod, i₀]
      dsimp only [D]
      rw [show (D : A) = ∏ j : Q.support, (den j : A) from
          map_prod (Submonoid.subtype A⁰) den Finset.univ, map_prod,
        ← Finset.mul_prod_erase Finset.univ (fun j ↦ algebraMap A K (den j : A))
        (Finset.mem_univ ⟨n, hn⟩), hnd ⟨n, hn⟩]
      have hdne : algebraMap A K (den ⟨n, hn⟩ : A) ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (den ⟨n, hn⟩).2
      field_simp [hdne]
      ring
    · intro j _ hji
      rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right_iff]
      exact fun h ↦ False.elim (hji (Subtype.ext h))
    · intro hi₀; exact (hi₀ (Finset.mem_univ i₀)).elim
  · rw [Polynomial.notMem_support_iff.mp hn, mul_zero]
    dsimp only [P]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_zero, map_zero]
    intro j _
    rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right_iff]
    exact fun h ↦ False.elim (hn (h ▸ j.2))

private lemma isAlgebraic_of_isIntegral_fracW {k : Type*} [Field k] {d : ℕ}
    {f : MvPowerSeries (Fin d) k}
    (hf : ∃ Q : (FractionRing (MvPolynomial (Fin d) k))[X], Q.Monic ∧
      Polynomial.eval₂ (polyFracToPSFracW k d)
        (algebraMap (MvPowerSeries (Fin d) k) (FractionRing (MvPowerSeries (Fin d) k)) f) Q =
          0) :
    f ∈ AlgPowSer k d := by
  let A := MvPolynomial (Fin d) k
  let B := MvPowerSeries (Fin d) k
  let K := FractionRing A
  let L := FractionRing B
  obtain ⟨Q, hQ_monic, hQ_eval⟩ := hf
  obtain ⟨D_sub, P, hPQ⟩ := clearPolyDenom Q
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero, smul_eq_zero] at hPQ
    have hd_ne : algebraMap A K (D_sub : A) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors D_sub.2
    exact hQ_monic.ne_zero (hPQ.resolve_left hd_ne)
  rw [mem_algPowSer_iff]
  refine ⟨P, hP0, ?_⟩
  apply IsFractionRing.injective B L
  rw [map_zero, Polynomial.aeval_def]
  have hcomm : (algebraMap B L).comp (algebraMap A B) =
      (polyFracToPSFracW k d).comp (algebraMap A K) := (polyFracToPSFracW_comp k d).symm
  rw [Polynomial.hom_eval₂ P (algebraMap A B) (algebraMap B L) f, hcomm,
    ← Polynomial.eval₂_map, ← hPQ, Polynomial.eval₂_smul, hQ_eval, mul_zero]

private lemma mem_algPowSer_of_isIntegral_algClosure {k : Type*} [Field k] {d : ℕ}
    {b : MvPowerSeries (Fin d) k}
    (hb : let _ : Algebra (FractionRing (MvPolynomial (Fin d) k)) (AlgCl k d) :=
        (algKToAlgCl k d).toAlgebra
      IsIntegral (FractionRing (MvPolynomial (Fin d) k))
        (algebraMap (MvPowerSeries (Fin d) k) (AlgCl k d) b)) :
    b ∈ AlgPowSer k d := by
  let B := MvPowerSeries (Fin d) k
  let L := FractionRing B
  let M := AlgCl k d
  let _ : Algebra (FractionRing (MvPolynomial (Fin d) k)) M := (algKToAlgCl k d).toAlgebra
  obtain ⟨Q, hQ_monic, hQ_eval⟩ := hb
  refine isAlgebraic_of_isIntegral_fracW ⟨Q, hQ_monic, ?_⟩
  apply (FaithfulSMul.algebraMap_injective L M)
  rw [map_zero]
  have h1 : algebraMap L M (Polynomial.eval₂ (polyFracToPSFracW k d) (algebraMap B L b) Q) =
      Polynomial.eval₂ (algKToAlgCl k d) (algebraMap L M (algebraMap B L b)) Q :=
    Polynomial.hom_eval₂ Q (polyFracToPSFracW k d) (algebraMap L M) (algebraMap B L b)
  rw [h1, ← IsScalarTower.algebraMap_apply B L M]
  exact hQ_eval

/-- Embedding `(AlgPowSer k d)[X] →+* AlgPowSer k (d + 1)` evaluating `X` at
`algX k (d + 1) 0`. -/
noncomputable def evalX0Alg (k : Type*) [Field k] (d : ℕ) :
    (AlgPowSer k d)[X] →+* AlgPowSer k (d + 1) :=
  Polynomial.eval₂RingHom (algShift k d) (algX k (d + 1) 0)

@[simp]
theorem evalX0Alg_C {k : Type*} [Field k] {d : ℕ} (a : AlgPowSer k d) :
    evalX0Alg k d (Polynomial.C a) = algShift k d a :=
  Polynomial.eval₂_C _ _

@[simp]
theorem evalX0Alg_X {k : Type*} [Field k] {d : ℕ} :
    evalX0Alg k d Polynomial.X = algX k (d + 1) 0 :=
  Polynomial.eval₂_X _ _

theorem evalX0Alg_eq_sum {k : Type*} [Field k] {d : ℕ} (r : (AlgPowSer k d)[X]) :
    evalX0Alg k d r = ∑ i ∈ r.support, algShift k d (r.coeff i) * (algX k (d + 1) 0) ^ i := by
  rw [evalX0Alg, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum]
  rfl

@[simp]
theorem coe_evalX0Alg {k : Type*} [Field k] {d : ℕ} (F : (AlgPowSer k d)[X]) :
    MvPowerSeries.finSuccEquiv k d
        ((evalX0Alg k d F : AlgPowSer k (d + 1)) : MvPowerSeries (Fin (d + 1)) k) =
      (F.map (AlgPowSer k d).val.toRingHom : PowerSeries (MvPowerSeries (Fin d) k)) := by
  refine congrFun (congrArg DFunLike.coe (Polynomial.ringHom_ext'
    (f := ((MvPowerSeries.finSuccEquiv k d).toRingEquiv.toRingHom.comp
      (AlgPowSer k (d + 1)).val.toRingHom).comp (evalX0Alg k d))
    (g := Polynomial.coeToPowerSeries.ringHom.comp
      (Polynomial.mapRingHom (AlgPowSer k d).val.toRingHom)) ?_ ?_)) F
  · refine RingHom.ext fun a ↦ ?_
    change MvPowerSeries.finSuccEquiv k d
        ((evalX0Alg k d (Polynomial.C a) : AlgPowSer k (d + 1)) :
          MvPowerSeries (Fin (d + 1)) k) =
      ((Polynomial.C a).map (AlgPowSer k d).val.toRingHom : PowerSeries (MvPowerSeries (Fin d) k))
    rw [evalX0Alg_C, coe_algShift, finSuccEquiv_shiftPS, Polynomial.map_C, Polynomial.coe_C]
    rfl
  · simp [MvPowerSeries.finSuccEquiv_X_zero]

private lemma mvPowerSeries_isAdicComplete (k : Type*) [Field k] (d : ℕ) :
    IsAdicComplete (maximalIdeal (MvPowerSeries (Fin d) k)) (MvPowerSeries (Fin d) k) := by
  rw [MvPowerSeries.maximalIdeal_eq_span_range_X k (Fin d)]
  infer_instance

private lemma isDistinguishedAt_of_monic_dvd {A : Type*} [CommRing A] [IsLocalRing A]
    {F Q : A[X]} (hF : F.IsDistinguishedAt (maximalIdeal A)) (hQ : Q.Monic) (hdvd : Q ∣ F) :
    Q.IsDistinguishedAt (maximalIdeal A) := by
  refine ⟨⟨fun {i} hi ↦ ?_⟩, hQ⟩
  obtain ⟨C, hFC⟩ := hdvd
  let k := ResidueField A
  have hmap_eq : Q.map (residue A) * C.map (residue A) = Polynomial.X ^ F.natDegree := by
    rw [← Polynomial.map_mul, ← hFC]
    exact hF.map_eq_X_pow
  have hQmap_dvd : Q.map (residue A) ∣ (Polynomial.X : k[X]) ^ F.natDegree :=
    ⟨C.map (residue A), hmap_eq.symm⟩
  obtain ⟨m, _, hQm⟩ := (dvd_prime_pow Polynomial.prime_X F.natDegree).mp hQmap_dvd
  have hQmap_monic : (Q.map (residue A)).Monic := hQ.map (residue A)
  obtain ⟨u, hu_mul⟩ := hQm
  have hu1 : (u : k[X]) = 1 := by
    have hlc : (Q.map (residue A)).leadingCoeff * (u : k[X]).leadingCoeff =
        (Polynomial.X ^ m : k[X]).leadingCoeff := by
      rw [← Polynomial.leadingCoeff_mul, hu_mul]
    rw [hQmap_monic.leadingCoeff, one_mul, (Polynomial.monic_X_pow m).leadingCoeff] at hlc
    have hu_deg : (u : k[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    rw [Polynomial.eq_C_of_natDegree_eq_zero hu_deg] at hlc ⊢
    rw [Polynomial.leadingCoeff_C] at hlc
    rw [hlc, map_one]
  have hQmap_eq : Q.map (residue A) = Polynomial.X ^ Q.natDegree := by
    have hxm : Q.map (residue A) = Polynomial.X ^ m := by
      rw [← hu_mul, hu1, mul_one]
    have hdeg : Q.natDegree = m := by
      rw [← hQ.natDegree_map (residue A), hxm, Polynomial.natDegree_X_pow]
    rwa [hdeg]
  rw [← IsLocalRing.residue_eq_zero_iff, ← Polynomial.coeff_map, hQmap_eq,
    Polynomial.coeff_X_pow, ite_eq_right_iff]
  exact fun h ↦ absurd h hi.ne

private lemma isDistinguishedAt_algPowSer_of_coe {k : Type*} [Field k] {d : ℕ}
    {F : (AlgPowSer k d)[X]}
    (hF : (F.map (AlgPowSer k d).val.toRingHom).IsDistinguishedAt
      (maximalIdeal (MvPowerSeries (Fin d) k))) :
    F.IsDistinguishedAt (maximalIdeal (AlgPowSer k d)) := by
  refine ⟨⟨fun {i} hi ↦ ?_⟩, ?_⟩
  · have hi' : i < (F.map (AlgPowSer k d).val.toRingHom).natDegree := by
      rwa [Polynomial.natDegree_map_eq_of_injective (f := (AlgPowSer k d).val.toRingHom)
        Subtype.coe_injective]
    have hmem := hF.mem hi'
    rw [Polynomial.coeff_map] at hmem
    rw [algPowSer_mem_maximalIdeal_iff]
    by_contra hne
    exact MvPowerSeries.mem_maximalIdeal_iff_constantCoeff.mp hmem (Ne.isUnit hne)
  · rw [Polynomial.Monic, Polynomial.leadingCoeff]
    apply Subtype.ext
    change (AlgPowSer k d).val.toRingHom (F.coeff F.natDegree) = 1
    rw [← Polynomial.coeff_map,
      ← Polynomial.natDegree_map_eq_of_injective (f := (AlgPowSer k d).val.toRingHom)
        Subtype.coe_injective (p := F)]
    exact hF.monic.leadingCoeff

private lemma isDistinguishedAt_coe_of_algPowSer {k : Type*} [Field k] {d : ℕ}
    {F : (AlgPowSer k d)[X]}
    (hF : F.IsDistinguishedAt (maximalIdeal (AlgPowSer k d))) :
    (F.map (AlgPowSer k d).val.toRingHom).IsDistinguishedAt
      (maximalIdeal (MvPowerSeries (Fin d) k)) := by
  refine ⟨⟨fun {i} hi ↦ ?_⟩, hF.monic.map _⟩
  rw [Polynomial.natDegree_map_eq_of_injective (f := (AlgPowSer k d).val.toRingHom)
    Subtype.coe_injective] at hi
  rw [Polynomial.coeff_map]
  exact MvPowerSeries.mem_maximalIdeal_iff_constantCoeff.mpr fun hu ↦
    hu.ne_zero ((algPowSer_mem_maximalIdeal_iff _).mp (hF.mem hi))

private noncomputable def liftPolyAlg {k : Type*} [Field k] {d : ℕ}
    (P : (MvPowerSeries (Fin d) k)[X]) (hP : ∀ i : ℕ, P.coeff i ∈ AlgPowSer k d) :
    (AlgPowSer k d)[X] :=
  ∑ i ∈ P.support, Polynomial.monomial i ⟨P.coeff i, hP i⟩

private lemma liftPolyAlg_map {k : Type*} [Field k] {d : ℕ}
    (P : (MvPowerSeries (Fin d) k)[X]) (hP : ∀ i : ℕ, P.coeff i ∈ AlgPowSer k d) :
    (liftPolyAlg P hP).map (AlgPowSer k d).val.toRingHom = P :=
  AddMonoidAlgebra.ext <| Finsupp.ext fun i ↦ by
    simp only [liftPolyAlg, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val]
    by_cases hi : i ∈ P.support
    · rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hxi; simp [hxi]
      · intro hi'; exact (hi' hi).elim
    · rw [Finset.sum_eq_zero]
      · exact (Polynomial.notMem_support_iff.mp hi).symm
      · intro x hx; simp [ne_of_mem_of_not_mem hx hi]

private lemma mem_algPowSer_of_forall_root_isIntegral {k : Type*} [Field k] {d : ℕ}
    {F : (MvPowerSeries (Fin d) k)[X]} (hF : F.Monic)
    (hroots : let _ : Algebra (FractionRing (MvPolynomial (Fin d) k)) (AlgCl k d) :=
        (algKToAlgCl k d).toAlgebra
      ∀ α : AlgCl k d, (F.map (algebraMap (MvPowerSeries (Fin d) k) (AlgCl k d))).IsRoot α →
        IsIntegral (FractionRing (MvPolynomial (Fin d) k)) α) :
    ∀ i : ℕ, F.coeff i ∈ AlgPowSer k d := by
  intro i
  let B_d := MvPowerSeries (Fin d) k
  let K_d := FractionRing (MvPolynomial (Fin d) k)
  let M := AlgCl k d
  let _ : Algebra K_d M := (algKToAlgCl k d).toAlgebra
  let I : Subalgebra K_d M := integralClosure K_d M
  let FM : M[X] := F.map (algebraMap B_d M)
  have hFM_monic : FM.Monic := hF.map (algebraMap B_d M)
  have hsplits : FM.Splits := IsAlgClosed.splits FM
  have hprod : FM = (FM.roots.map (fun α ↦ Polynomial.X - Polynomial.C α)).prod :=
    hsplits.eq_prod_roots_of_monic hFM_monic
  have hex : ∃ P : I[X], P.map I.val.toRingHom = FM := by
    have hmem_all : ∀ α ∈ FM.roots, α ∈ I := fun α hα ↦
      hroots α ((Polynomial.mem_roots hFM_monic.ne_zero).mp hα)
    suffices h : ∀ s : Multiset M, (∀ α ∈ s, α ∈ I) →
        ∃ P : I[X],
          P.map I.val.toRingHom = (s.map (fun α ↦ Polynomial.X - Polynomial.C α)).prod by
      obtain ⟨P, hP⟩ := h FM.roots hmem_all
      exact ⟨P, hP.trans hprod.symm⟩
    intro s hs
    induction s using Multiset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | cons a s ih =>
      obtain ⟨P, hP⟩ := ih (fun α hα ↦ hs α (Multiset.mem_cons_of_mem hα))
      let aI : I := ⟨a, hs a (Multiset.mem_cons_self a s)⟩
      refine ⟨(Polynomial.X - Polynomial.C aI) * P, ?_⟩
      rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hP,
        Multiset.map_cons, Multiset.prod_cons]
      rfl
  obtain ⟨P, hP⟩ := hex
  refine mem_algPowSer_of_isIntegral_algClosure ?_
  have hcoeff : algebraMap B_d M (F.coeff i) = (P.map I.val.toRingHom).coeff i := by
    rw [hP]
    simp [FM]
  rw [hcoeff, Polynomial.coeff_map]
  exact (P.coeff i).2

end Prelim

section RootsAlgebraic

private lemma exists_polyX0_annihilating {k : Type*} [Field k] {d : ℕ}
    {f : MvPowerSeries (Fin (d + 1)) k} (hf0 : f ≠ 0) (hf : f ∈ AlgPowSer k (d + 1)) :
    ∃ P : ((MvPolynomial (Fin d) k)[X])[X], P.coeff 0 ≠ 0 ∧
      Polynomial.eval₂ ((Polynomial.coeToPowerSeries.ringHom
        (R := MvPowerSeries (Fin d) k)).comp
        (Polynomial.mapRingHom MvPolynomial.coeToMvPowerSeries.ringHom))
        (MvPowerSeries.finSuccEquiv k d f) P = 0 := by
  rw [mem_algPowSer_iff] at hf
  obtain ⟨Q, hQ0, hQf⟩ := hf
  let A_d := MvPolynomial (Fin d) k
  let B_d := MvPowerSeries (Fin d) k
  let φ := MvPolynomial.finSuccEquiv k d
  have hQ_trim : ∃ Q' : (MvPolynomial (Fin (d + 1)) k)[X],
      Q'.coeff 0 ≠ 0 ∧ Polynomial.aeval f Q' = 0 := by
    suffices h : ∀ n : ℕ, ∀ R : (MvPolynomial (Fin (d + 1)) k)[X],
        R.natDegree ≤ n → R ≠ 0 → Polynomial.aeval f R = 0 →
        ∃ Q' : (MvPolynomial (Fin (d + 1)) k)[X],
          Q'.coeff 0 ≠ 0 ∧ Polynomial.aeval f Q' = 0 from
      h Q.natDegree Q le_rfl hQ0 hQf
    intro n
    induction n with
    | zero =>
      intro R hdeg hR0 hRf
      refine ⟨R, ?_, hRf⟩
      intro h0
      refine hR0 (AddMonoidAlgebra.ext <| Finsupp.ext fun i ↦ ?_)
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact h0
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hi)
    | succ n ih =>
      intro R hdeg hR0 hRf
      by_cases hc0 : R.coeff 0 = 0
      · have hRX : Polynomial.X * R.divX = R := by
          have h := Polynomial.X_mul_divX_add R
          rw [hc0, map_zero, add_zero] at h
          exact h
        have hdiv0 : R.divX ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hRX; exact hR0 hRX.symm
        have hdeg_div : R.divX.natDegree + 1 = R.natDegree := by
          conv_rhs => rw [← hRX, mul_comm, Polynomial.natDegree_mul_X hdiv0]
        have haf : Polynomial.aeval f R.divX = 0 := by
          have hmul : Polynomial.aeval f (Polynomial.X * R.divX) = 0 := by rw [hRX, hRf]
          rw [map_mul, Polynomial.aeval_X] at hmul
          exact (mul_eq_zero.mp hmul).resolve_left hf0
        exact ih R.divX (by omega) hdiv0 haf
      · exact ⟨R, hc0, hRf⟩
  obtain ⟨Q', hQ'0, hQ'f⟩ := hQ_trim
  let P : (A_d[X])[X] := Q'.map φ.toRingHom
  refine ⟨P, ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    exact (φ.map_ne_zero_iff).mpr hQ'0
  · rw [Polynomial.eval₂_map]
    have hcomp : ((Polynomial.coeToPowerSeries.ringHom (R := B_d)).comp
        (Polynomial.mapRingHom MvPolynomial.coeToMvPowerSeries.ringHom)).comp φ.toRingHom =
        (MvPowerSeries.finSuccEquiv k d).toRingEquiv.toRingHom.comp
          (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial (Fin (d + 1)) k →+* _) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        have hφC : φ.toRingHom (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
          change MvPolynomial.finSuccEquiv k d (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c)
          simp [MvPolynomial.finSuccEquiv_apply]
        rw [RingHom.comp_apply, RingHom.comp_apply, hφC, RingHom.comp_apply]
        dsimp only [A_d, B_d]
        simp [Polynomial.coeToPowerSeries.ringHom_apply, MvPowerSeries.finSuccEquiv_C]
      · intro j
        cases j using Fin.cases with
        | zero =>
          have hφX0 : φ.toRingHom (MvPolynomial.X 0) = Polynomial.X :=
            MvPolynomial.finSuccEquiv_X_zero
          rw [RingHom.comp_apply, RingHom.comp_apply, hφX0, RingHom.comp_apply]
          simp [Polynomial.coeToPowerSeries.ringHom_apply, MvPowerSeries.finSuccEquiv_X_zero]
        | succ i =>
          have hφXs : φ.toRingHom (MvPolynomial.X i.succ) = Polynomial.C (MvPolynomial.X i) :=
            MvPolynomial.finSuccEquiv_X_succ
          rw [RingHom.comp_apply, RingHom.comp_apply, hφXs, RingHom.comp_apply]
          dsimp only [A_d, B_d]
          simp [Polynomial.coeToPowerSeries.ringHom_apply, MvPowerSeries.finSuccEquiv_X_succ]
    change Polynomial.eval₂ (((Polynomial.coeToPowerSeries.ringHom (R := B_d)).comp
        (Polynomial.mapRingHom MvPolynomial.coeToMvPowerSeries.ringHom)).comp φ.toRingHom)
      ((MvPowerSeries.finSuccEquiv k d).toRingEquiv.toRingHom f) Q' = 0
    rw [hcomp, ← Polynomial.hom_eval₂ Q' MvPolynomial.coeToMvPowerSeries.ringHom
      (MvPowerSeries.finSuccEquiv k d).toRingEquiv.toRingHom f]
    have h0 : Polynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom f Q' = 0 := hQ'f
    rw [h0, map_zero]

private lemma isIntegral_root_of_distinguished_dvd {k : Type*} [Field k] {d : ℕ}
    {f : MvPowerSeries (Fin (d + 1)) k} (hf0 : f ≠ 0) (hf : f ∈ AlgPowSer k (d + 1))
    {F : (MvPowerSeries (Fin d) k)[X]}
    (hF : F.IsDistinguishedAt (maximalIdeal (MvPowerSeries (Fin d) k)))
    (hdvd : (F : PowerSeries (MvPowerSeries (Fin d) k)) ∣ MvPowerSeries.finSuccEquiv k d f) :
    let _ : Algebra (FractionRing (MvPolynomial (Fin d) k)) (AlgCl k d) :=
      (algKToAlgCl k d).toAlgebra
    ∀ α : AlgCl k d, (F.map (algebraMap (MvPowerSeries (Fin d) k) (AlgCl k d))).IsRoot α →
      IsIntegral (FractionRing (MvPolynomial (Fin d) k)) α := by
  intro _ α hα
  let B_d := MvPowerSeries (Fin d) k
  let K_d := FractionRing (MvPolynomial (Fin d) k)
  let M := AlgCl k d
  let _ : Algebra K_d M := (algKToAlgCl k d).toAlgebra
  have _ : IsAdicComplete (maximalIdeal B_d) B_d := mvPowerSeries_isAdicComplete k d
  have _ : UniqueFactorizationMonoid B_d := MvPowerSeries.uniqueFactorizationMonoid k (Fin d)
  have _ : IsIntegrallyClosed B_d := UniqueFactorizationMonoid.instIsIntegrallyClosed
  have hinj_BM : Function.Injective (algebraMap B_d M) :=
    (FaithfulSMul.algebraMap_injective (FractionRing B_d) M).comp
      (IsFractionRing.injective B_d (FractionRing B_d))
  have _ : Module.IsTorsionFree B_d M := Module.IsTorsionFree.of_smul_eq_zero fun {r x} h ↦ by
    rwa [Algebra.smul_def, mul_eq_zero, map_eq_zero_iff _ hinj_BM] at h
  have hF_int : IsIntegral B_d α := by
    refine ⟨F, hF.monic, ?_⟩
    simpa [Polynomial.eval₂_eq_eval_map] using hα
  let Q : B_d[X] := minpoly B_d α
  have hQ_monic : Q.Monic := minpoly.monic hF_int
  have hQ_dvd_F : Q ∣ F := minpoly.isIntegrallyClosed_dvd hF_int
    (by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hα)
  have hQ_dist : Q.IsDistinguishedAt (maximalIdeal B_d) :=
    isDistinguishedAt_of_monic_dvd hF hQ_monic hQ_dvd_F
  obtain ⟨P, hP0, hPf⟩ := exists_polyX0_annihilating hf0 hf
  let g := MvPowerSeries.finSuccEquiv k d f
  let emb : (MvPolynomial (Fin d) k)[X] →+* B_d[X] :=
    Polynomial.mapRingHom MvPolynomial.coeToMvPowerSeries.ringHom
  let A₀ : B_d[X] := emb (P.coeff 0)
  have hA₀_mem_PS : (A₀ : PowerSeries B_d) ∈ Ideal.span {(Q : PowerSeries B_d)} := by
    have hQ_dvd_g : (Q : PowerSeries B_d) ∣ g :=
      dvd_trans (map_dvd (Polynomial.coeToPowerSeries.ringHom (R := B_d)) hQ_dvd_F) hdvd
    have hg_mem : g ∈ Ideal.span {(Q : PowerSeries B_d)} :=
      Ideal.mem_span_singleton.mpr hQ_dvd_g
    have hsum : (A₀ : PowerSeries B_d) +
        ∑ i ∈ P.support.erase 0, (emb (P.coeff i) : PowerSeries B_d) * g ^ i = 0 := by
      have hpe : Polynomial.eval₂ ((Polynomial.coeToPowerSeries.ringHom (R := B_d)).comp emb)
          g P = 0 := hPf
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hpe
      have h0in : 0 ∈ P.support := Polynomial.mem_support_iff.mpr hP0
      rw [← Finset.add_sum_erase _ _ h0in] at hpe
      simpa only [pow_zero, mul_one, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        A₀] using hpe
    have htail : ∑ i ∈ P.support.erase 0, (emb (P.coeff i) : PowerSeries B_d) * g ^ i ∈
        Ideal.span {(Q : PowerSeries B_d)} := by
      refine Ideal.sum_mem _ fun i hi ↦ ?_
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      rw [← Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hi0), pow_succ']
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hg_mem)
    have hneg : -(A₀ : PowerSeries B_d) ∈ Ideal.span {(Q : PowerSeries B_d)} := by
      have heq : -(A₀ : PowerSeries B_d) =
          ∑ i ∈ P.support.erase 0, (emb (P.coeff i) : PowerSeries B_d) * g ^ i :=
        neg_eq_of_add_eq_zero_right hsum
      rw [heq]
      exact htail
    exact (Ideal.neg_mem_iff _).mp hneg
  have hA₀_mem_Poly : A₀ ∈ Ideal.span {Q} := by
    have hmk : hQ_dist.algEquivQuotient (Ideal.Quotient.mk (Ideal.span {Q}) A₀) = 0 := by
      change Ideal.Quotient.mk (Ideal.span {(Q : PowerSeries B_d)}) (A₀ : PowerSeries B_d) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hA₀_mem_PS
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hQ_dist.algEquivQuotient.injective
      (hmk.trans (map_zero _).symm))
  obtain ⟨C, hC⟩ := Ideal.mem_span_singleton.mp hA₀_mem_Poly
  have hA₀_eval_M : Polynomial.eval₂ (algebraMap B_d M) α A₀ = 0 := by
    rw [hC, Polynomial.eval₂_mul,
      show Polynomial.eval₂ (algebraMap B_d M) α Q = 0 from minpoly.aeval B_d α, zero_mul]
  let P₀ : (MvPolynomial (Fin d) k)[X] := P.coeff 0
  let R₀ : K_d[X] := P₀.map (algebraMap (MvPolynomial (Fin d) k) K_d)
  have hR₀_ne : R₀ ≠ 0 :=
    (Polynomial.map_ne_zero_iff (IsFractionRing.injective _ K_d)).mpr hP0
  have hR₀_eval : Polynomial.aeval α R₀ = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map,
      show (algebraMap K_d M).comp (algebraMap (MvPolynomial (Fin d) k) K_d) =
        (algebraMap B_d M).comp MvPolynomial.coeToMvPowerSeries.ringHom from algKToAlgCl_comp k d,
      ← Polynomial.eval₂_map]
    exact hA₀_eval_M
  exact IsAlgebraic.isIntegral ⟨R₀, hR₀_ne, hR₀_eval⟩

/-- Every monic divisor (in `MvPowerSeries (Fin d) k [X]`) of a monic polynomial in
`(AlgPowSer k d)[X]` also has all coefficients in `AlgPowSer k d`. -/
theorem monic_dvd_mem_algPowSer {k : Type*} [Field k] {d : ℕ}
    {F : (AlgPowSer k d)[X]} (hF : F.Monic)
    {G : (MvPowerSeries (Fin d) k)[X]} (hG : G.Monic)
    (hdvd : G ∣ F.map (AlgPowSer k d).val.toRingHom) :
    ∀ i : ℕ, G.coeff i ∈ AlgPowSer k d := by
  let B_d := MvPowerSeries (Fin d) k
  let K_d := FractionRing (MvPolynomial (Fin d) k)
  let M := AlgCl k d
  let _ : Algebra K_d M := (algKToAlgCl k d).toAlgebra
  refine mem_algPowSer_of_forall_root_isIntegral hG fun α hα ↦ ?_
  have hFα : (F.map ((AlgPowSer k d).val.toRingHom)).map (algebraMap B_d M) |>.IsRoot α := by
    obtain ⟨C, hC⟩ := hdvd
    rw [hC, Polynomial.map_mul, Polynomial.IsRoot.def, Polynomial.eval_mul, hα, zero_mul]
  let I : Subalgebra K_d M := integralClosure K_d M
  have hF_coeff : ∀ j : ℕ, algebraMap B_d M (F.coeff j : B_d) ∈ I := fun j ↦ by
    have hj : (F.coeff j : B_d) ∈ AlgPowSer k d := (F.coeff j).2
    rw [mem_algPowSer_iff] at hj
    obtain ⟨Q, hQ0, hQj⟩ := hj
    refine IsAlgebraic.isIntegral ⟨Q.map (algebraMap (MvPolynomial (Fin d) k) K_d),
      (Polynomial.map_ne_zero_iff (IsFractionRing.injective _ K_d)).mpr hQ0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map,
      show (algebraMap K_d M).comp (algebraMap (MvPolynomial (Fin d) k) K_d) =
        (algebraMap B_d M).comp MvPolynomial.coeToMvPowerSeries.ringHom from algKToAlgCl_comp k d,
      ← Polynomial.hom_eval₂ Q MvPolynomial.coeToMvPowerSeries.ringHom
        (algebraMap B_d M) (F.coeff j : B_d)]
    have h0 : Polynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom (F.coeff j : B_d) Q = 0 :=
      hQj
    rw [h0, map_zero]
  let FI : I[X] := ∑ j ∈ F.support, Polynomial.monomial j
    (⟨algebraMap B_d M (F.coeff j : B_d), hF_coeff j⟩ : I)
  have hFI_map : FI.map I.val.toRingHom =
      (F.map (AlgPowSer k d).val.toRingHom).map (algebraMap B_d M) := by
    ext j
    simp only [FI, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial, Polynomial.coeff_map, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Subalgebra.coe_val]
    by_cases hj : j ∈ F.support
    · rw [Finset.sum_eq_single j]
      · simp
      · intro x _ hxi; simp [hxi]
      · intro hj'; exact (hj' hj).elim
    · rw [Finset.sum_eq_zero]
      · symm; simp [Polynomial.notMem_support_iff.mp hj]
      · intro x hx; simp [ne_of_mem_of_not_mem hx hj]
  have hFI_monic : FI.Monic :=
    Polynomial.monic_of_injective Subtype.coe_injective (hFI_map ▸ (hF.map _).map _)
  have hFI_eval : Polynomial.eval₂ I.val.toRingHom α FI = 0 := by
    rw [← Polynomial.eval_map, hFI_map]
    exact hFα
  have hint_I : IsIntegral I α := ⟨FI, hFI_monic, hFI_eval⟩
  have _ : Algebra.IsIntegral K_d I :=
    ⟨fun x ↦ (isIntegral_algebraMap_iff (R := K_d) (A := I) (B := M) (x := x)).mp x.2⟩
  exact isIntegral_trans (R := K_d) (A := I) α hint_I

end RootsAlgebraic

section WeierstrassPrep

/-- **Weierstrass Preparation Theorem for `AlgPowSer k (d + 1)`**: if `f ∈ AlgPowSer k (d + 1)`
has nonzero image modulo `X₁, ..., X_d`, then `f = evalX0Alg k d F * u` for a monic distinguished
polynomial `F ∈ (AlgPowSer k d)[X]` and a unit `u ∈ (AlgPowSer k (d + 1))ˣ`. -/
theorem weierstrassPrep_algPowSer {k : Type*} [Field k] {d : ℕ}
    (f : AlgPowSer k (d + 1))
    (hf_reg : (MvPowerSeries.finSuccEquiv k d
      (f : MvPowerSeries (Fin (d + 1)) k)).map (residue (MvPowerSeries (Fin d) k)) ≠ 0) :
    ∃ (F : (AlgPowSer k d)[X]) (u : (AlgPowSer k (d + 1))ˣ),
      F.IsDistinguishedAt (maximalIdeal (AlgPowSer k d)) ∧
      F.natDegree = ((MvPowerSeries.finSuccEquiv k d
        (f : MvPowerSeries (Fin (d + 1)) k)).map
          (residue (MvPowerSeries (Fin d) k))).order.toNat ∧
      f = evalX0Alg k d F * (u : AlgPowSer k (d + 1)) := by
  let B_d := MvPowerSeries (Fin d) k
  let _ : IsAdicComplete (maximalIdeal B_d) B_d := mvPowerSeries_isAdicComplete k d
  let g := MvPowerSeries.finSuccEquiv k d (f : MvPowerSeries (Fin (d + 1)) k)
  let F_B : B_d[X] := g.weierstrassDistinguished hf_reg
  let U_B : PowerSeries B_d := g.weierstrassUnit hf_reg
  have hfac := g.isWeierstrassFactorization_weierstrassDistinguished_weierstrassUnit hf_reg
  have hf0 : (f : MvPowerSeries (Fin (d + 1)) k) ≠ 0 := fun h0 ↦ by
    apply hf_reg
    simp [h0]
  have hdvd : (F_B : PowerSeries B_d) ∣ g := ⟨U_B, hfac.eq_mul⟩
  have hF_coeff : ∀ i : ℕ, F_B.coeff i ∈ AlgPowSer k d :=
    mem_algPowSer_of_forall_root_isIntegral hfac.isDistinguishedAt.monic
      (isIntegral_root_of_distinguished_dvd hf0 f.2 hfac.isDistinguishedAt hdvd)
  let F : (AlgPowSer k d)[X] := liftPolyAlg F_B hF_coeff
  have hF_map : F.map (AlgPowSer k d).val.toRingHom = F_B := liftPolyAlg_map F_B hF_coeff
  have hF_dist : F.IsDistinguishedAt (maximalIdeal (AlgPowSer k d)) :=
    isDistinguishedAt_algPowSer_of_coe (hF_map ▸ hfac.isDistinguishedAt)
  let u_PS : MvPowerSeries (Fin (d + 1)) k := (MvPowerSeries.finSuccEquiv k d).symm U_B
  have hu_mul : ((evalX0Alg k d F : AlgPowSer k (d + 1)) : MvPowerSeries (Fin (d + 1)) k) * u_PS =
      (f : MvPowerSeries (Fin (d + 1)) k) := by
    apply (MvPowerSeries.finSuccEquiv k d).injective
    rw [map_mul, coe_evalX0Alg, hF_map]
    simpa [g, u_PS] using hfac.eq_mul.symm
  have hu_alg : u_PS ∈ AlgPowSer k (d + 1) := by
    let P : (AlgPowSer k (d + 1))[X] :=
      Polynomial.C (evalX0Alg k d F) * Polynomial.X - Polynomial.C f
    refine mem_algPowSer_of_isAlgebraic_root (P := P) ?_ ?_
    · intro hP0
      have h1 := congrArg (fun p : (AlgPowSer k (d + 1))[X] ↦ p.coeff 1) hP0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
        mul_one, Polynomial.coeff_C, Nat.one_ne_zero, ↓reduceIte, sub_zero,
        Polynomial.coeff_zero] at h1
      have hcoe := congrArg (fun x : AlgPowSer k (d + 1) ↦
        MvPowerSeries.finSuccEquiv k d (x : MvPowerSeries (Fin (d + 1)) k)) h1
      rw [coe_evalX0Alg, hF_map, Subalgebra.coe_zero, map_zero] at hcoe
      apply hfac.isDistinguishedAt.monic.ne_zero
      apply Polynomial.coe_injective
      exact hcoe
    · simp only [P, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val]
      rw [hu_mul, sub_self]
  let u_alg : AlgPowSer k (d + 1) := ⟨u_PS, hu_alg⟩
  have hu_unit : IsUnit u_alg := by
    rw [isUnit_algPowSer_iff]
    change constantCoeff u_PS ≠ 0
    have hconst : constantCoeff u_PS =
        constantCoeff (PowerSeries.constantCoeff U_B) := by
      have h0eq : (0 : Fin (d + 1) →₀ ℕ) = Finsupp.cons 0 (0 : Fin d →₀ ℕ) := by
        ext i; cases i using Fin.cases <;> simp
      rw [← coeff_zero_eq_constantCoeff_apply, h0eq, ← MvPowerSeries.coeff_coeff_finSuccEquiv]
      simp [u_PS, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        coeff_zero_eq_constantCoeff_apply]
    rw [hconst, ← isUnit_iff_ne_zero, ← MvPowerSeries.isUnit_iff_constantCoeff]
    exact hfac.isUnit.map PowerSeries.constantCoeff
  obtain ⟨u, hu⟩ := hu_unit
  refine ⟨F, u, hF_dist, ?_, Subtype.ext ?_⟩
  · rw [← Polynomial.natDegree_map_eq_of_injective (f := (AlgPowSer k d).val.toRingHom)
      Subtype.coe_injective (p := F), hF_map]
    exact hfac.natDegree_eq_toNat_order_map
  · rw [hu, Subalgebra.coe_mul]
    exact hu_mul.symm

end WeierstrassPrep

section WeierstrassDiv

private lemma exists_polyX0_not_dvd_root {k : Type*} [Field k] {d : ℕ}
    {f : MvPowerSeries (Fin (d + 1)) k} (hf0 : f ≠ 0) (hf : f ∈ AlgPowSer k (d + 1))
    {α : AlgCl k d}
    (hα_int :
      let _ : Algebra (FractionRing (MvPolynomial (Fin d) k)) (AlgCl k d) :=
        (algKToAlgCl k d).toAlgebra
      IsIntegral (FractionRing (MvPolynomial (Fin d) k)) α) :
    let B_d := MvPowerSeries (Fin d) k
    ∃ P : ((MvPolynomial (Fin d) k)[X])[X],
      Polynomial.eval₂ ((Polynomial.coeToPowerSeries.ringHom (R := B_d)).comp
        (Polynomial.mapRingHom MvPolynomial.coeToMvPowerSeries.ringHom))
        (MvPowerSeries.finSuccEquiv k d f) P = 0 ∧
      ∃ i : ℕ, Polynomial.eval₂
        ((algebraMap B_d (AlgCl k d)).comp MvPolynomial.coeToMvPowerSeries.ringHom)
        α (P.coeff i) ≠ 0 := by
  let A_d := MvPolynomial (Fin d) k
  let B_d := MvPowerSeries (Fin d) k
  let K_d := FractionRing A_d
  let L_d := FractionRing B_d
  let M := AlgCl k d
  let _ : Algebra K_d M := (algKToAlgCl k d).toAlgebra
  let emb : A_d[X] →+* B_d[X] := Polynomial.mapRingHom MvPolynomial.coeToMvPowerSeries.ringHom
  let embK : A_d[X] →+* K_d[X] := Polynomial.mapRingHom (algebraMap A_d K_d)
  let m_α : K_d[X] := minpoly K_d α
  have hm_ne : m_α ≠ 0 := minpoly.ne_zero hα_int
  have hm_deg : 1 ≤ m_α.natDegree := minpoly.natDegree_pos hα_int
  let PS := PowerSeries B_d
  let LPS := FractionRing PS
  let bToLPS : B_d →+* LPS := (algebraMap PS LPS).comp PowerSeries.C
  have hbToLPS_inj : Function.Injective bToLPS :=
    (IsFractionRing.injective PS LPS).comp PowerSeries.C_injective
  let lToLPS : L_d →+* LPS :=
    IsFractionRing.lift (g := bToLPS) hbToLPS_inj
  let kToLPS : K_d →+* LPS := lToLPS.comp (polyFracToPSFracW k d)
  let kxToLPS : K_d[X] →+* LPS :=
    Polynomial.eval₂RingHom kToLPS (algebraMap PS LPS PowerSeries.X)
  have hkx_inj : Function.Injective kxToLPS := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    obtain ⟨D, q, hq_eq⟩ := clearPolyDenom p
    have hcomm : kToLPS.comp (algebraMap A_d K_d) =
        bToLPS.comp MvPolynomial.coeToMvPowerSeries.ringHom := by
      refine RingHom.ext fun x ↦ ?_
      dsimp only [kToLPS, lToLPS, bToLPS]
      rw [RingHom.comp_apply, RingHom.comp_apply, ← RingHom.comp_apply (polyFracToPSFracW k d),
        polyFracToPSFracW_comp k d, RingHom.comp_apply, IsFractionRing.lift_algebraMap]
      rfl
    have hkx_q : kxToLPS (q.map (algebraMap A_d K_d)) =
        algebraMap PS LPS (emb q : PS) := by
      have hring : kxToLPS.comp (Polynomial.mapRingHom (algebraMap A_d K_d)) =
          (algebraMap PS LPS).comp
            ((Polynomial.coeToPowerSeries.ringHom (R := B_d)).comp emb) := by
        apply Polynomial.ringHom_ext'
        · refine RingHom.ext fun c ↦ ?_
          simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C,
            kxToLPS, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
            Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, emb]
          exact congrFun (congrArg DFunLike.coe hcomm) c
        · simp [kxToLPS, emb]
      exact congrFun (congrArg DFunLike.coe hring) q
    have hq_lps : algebraMap PS LPS (emb q : PS) = 0 := by
      rw [← hkx_q, ← hq_eq, Polynomial.smul_eq_C_mul, map_mul]
      dsimp only [kxToLPS]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      change kToLPS (algebraMap A_d K_d (D : A_d)) * kxToLPS p = 0
      rw [hp, mul_zero]
    have hq0 : q = 0 := by
      apply Polynomial.map_injective
        (MvPolynomial.coeToMvPowerSeries.ringHom : A_d →+* B_d)
        (MvPolynomial.coe_injective (σ := Fin d) (R := k))
      apply Polynomial.coe_injective
      exact IsFractionRing.injective PS LPS (by simpa [emb] using hq_lps)
    have hdne : algebraMap A_d K_d (D : A_d) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors D.2
    have hsmul : algebraMap A_d K_d (D : A_d) • p = 0 := by
      rw [hq_eq, hq0, Polynomial.map_zero]
    exact (smul_eq_zero.mp hsmul).resolve_left hdne
  obtain ⟨P₀, hP₀_coeff, hP₀_eval⟩ := exists_polyX0_annihilating hf0 hf
  have hP₀_ne : P₀ ≠ 0 := fun h0 ↦ hP₀_coeff (by simp [h0])
  let Q₀ : (K_d[X])[X] := P₀.map embK
  have hQ₀_ne : Q₀ ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Polynomial.map_injective _ (IsFractionRing.injective _ _))).mpr
      hP₀_ne
  let gLPS : LPS := algebraMap PS LPS (MvPowerSeries.finSuccEquiv k d f)
  have hQ₀_eval : Polynomial.eval₂ kxToLPS gLPS Q₀ = 0 := by
    rw [Polynomial.eval₂_map]
    have hcomm : kxToLPS.comp embK =
        (algebraMap PS LPS).comp ((Polynomial.coeToPowerSeries.ringHom (R := B_d)).comp emb) := by
      apply Polynomial.ringHom_ext'
      · refine RingHom.ext fun c ↦ ?_
        dsimp only [kxToLPS, embK, kToLPS, lToLPS, bToLPS, emb]
        simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
          Polynomial.coe_mapRingHom, Polynomial.map_C,
          Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
        change lToLPS (polyFracToPSFracW k d (algebraMap A_d K_d c)) =
          (algebraMap PS LPS) (PowerSeries.C (MvPolynomial.coeToMvPowerSeries.ringHom c))
        rw [← RingHom.comp_apply (polyFracToPSFracW k d), polyFracToPSFracW_comp k d,
          RingHom.comp_apply, IsFractionRing.lift_algebraMap]
        rfl
      · simp [kxToLPS, embK, emb]
    rw [hcomm, ← Polynomial.hom_eval₂ P₀
      ((Polynomial.coeToPowerSeries.ringHom (R := B_d)).comp emb) (algebraMap PS LPS)
      (MvPowerSeries.finSuccEquiv k d f), hP₀_eval, map_zero]
  have hreduce : ∀ (n : ℕ) (Q : (K_d[X])[X]),
      (∑ i ∈ Q.support, (Q.coeff i).natDegree) ≤ n →
      Q ≠ 0 → Polynomial.eval₂ kxToLPS gLPS Q = 0 →
      ∃ Q' : (K_d[X])[X], Q' ≠ 0 ∧ Polynomial.eval₂ kxToLPS gLPS Q' = 0 ∧
        ∃ i : ℕ, ¬ (m_α ∣ Q'.coeff i) := by
    intro n
    induction n with
    | zero =>
      intro Q hsum hQ0 hQeval
      refine ⟨Q, hQ0, hQeval, ?_⟩
      obtain ⟨i, hi⟩ : ∃ i, Q.coeff i ≠ 0 := by
        by_contra hall; push Not at hall; exact hQ0 (AddMonoidAlgebra.ext <| Finsupp.ext hall)
      refine ⟨i, fun hdvd ↦ ?_⟩
      have hi_supp : i ∈ Q.support := Polynomial.mem_support_iff.mpr hi
      have hdeg0 : (Q.coeff i).natDegree = 0 := by
        have hle := Finset.single_le_sum (f := fun j ↦ (Q.coeff j).natDegree)
          (fun _ _ ↦ Nat.zero_le _) hi_supp
        omega
      have hm_le : m_α.natDegree ≤ (Q.coeff i).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd hi
      omega
    | succ n ih =>
      intro Q hsum hQ0 hQeval
      by_cases hall : ∀ i : ℕ, m_α ∣ Q.coeff i
      · let Q1 : (K_d[X])[X] :=
          ∑ i ∈ Q.support, Polynomial.monomial i (Q.coeff i / m_α)
        have hQ_eq : Q = Polynomial.C m_α * Q1 := by
          refine AddMonoidAlgebra.ext <| Finsupp.ext fun i ↦ ?_
          rw [Polynomial.coeff_C_mul]
          by_cases hi : i ∈ Q.support
          · dsimp only [Q1]
            rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
            · simp only [Polynomial.coeff_monomial, Finsupp.single_eq_same]
              exact (EuclideanDomain.mul_div_cancel' hm_ne (hall i)).symm
            · intro j _ hji; simp [Polynomial.coeff_monomial, hji]
            · intro hi'; exact (hi' hi).elim
          · have hi0 : Q.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
            dsimp only [Q1]
            rw [Polynomial.finsetSum_coeff, Finset.sum_eq_zero, mul_zero, hi0]
            intro j hj
            simp [Polynomial.coeff_monomial, ne_of_mem_of_not_mem hj hi]
        have hQ1_ne : Q1 ≠ 0 := fun h0 ↦ hQ0 (by rw [hQ_eq, h0, mul_zero])
        have hQ1_eval : Polynomial.eval₂ kxToLPS gLPS Q1 = 0 := by
          have h1 : kxToLPS m_α * Polynomial.eval₂ kxToLPS gLPS Q1 = 0 := by
            rw [← Polynomial.eval₂_C (f := kxToLPS) (x := gLPS), ← Polynomial.eval₂_mul,
              ← hQ_eq, hQeval]
          exact (mul_eq_zero.mp h1).resolve_left
            (fun h0 ↦ hm_ne ((injective_iff_map_eq_zero _).mp hkx_inj m_α h0))
        have hsum_lt : (∑ i ∈ Q1.support, (Q1.coeff i).natDegree) ≤ n := by
          have hsupp_sub : Q1.support ⊆ Q.support := fun i hi ↦ by
            rw [Polynomial.mem_support_iff] at hi ⊢
            intro h0
            apply hi
            have := congrArg (fun p : (K_d[X])[X] ↦ p.coeff i) hQ_eq
            rw [h0, Polynomial.coeff_C_mul] at this
            exact (mul_eq_zero.mp this.symm).resolve_left hm_ne
          have hQ1_le : ∀ i ∈ Q1.support,
              (Q1.coeff i).natDegree + 1 ≤ (Q.coeff i).natDegree := by
            intro i hi
            have hi0 : Q1.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
            have hcoeff_eq : Q.coeff i = m_α * Q1.coeff i := by
              simpa [Polynomial.coeff_C_mul] using
                congrArg (fun p : (K_d[X])[X] ↦ p.coeff i) hQ_eq
            rw [hcoeff_eq, Polynomial.natDegree_mul hm_ne hi0]
            omega
          obtain ⟨i₀, hi₀⟩ := Polynomial.support_nonempty.mpr hQ1_ne
          have hle_sum : ∑ i ∈ Q1.support, (Q1.coeff i).natDegree <
              ∑ i ∈ Q.support, (Q.coeff i).natDegree := by
            calc ∑ i ∈ Q1.support, (Q1.coeff i).natDegree
                < ∑ i ∈ Q1.support, (Q.coeff i).natDegree := by
                  refine Finset.sum_lt_sum (fun i hi ↦ by have := hQ1_le i hi; omega)
                    ⟨i₀, hi₀, by have := hQ1_le i₀ hi₀; omega⟩
              _ ≤ ∑ i ∈ Q.support, (Q.coeff i).natDegree :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsupp_sub (fun _ _ _ ↦ Nat.zero_le _)
          exact Nat.lt_succ_iff.mp (lt_of_lt_of_le hle_sum hsum)
        exact ih Q1 hsum_lt hQ1_ne hQ1_eval
      · push Not at hall
        exact ⟨Q, hQ0, hQeval, hall⟩
  obtain ⟨Q1, hQ1_ne, hQ1_eval, i₀, hi₀_ndvd⟩ :=
    hreduce (∑ i ∈ Q₀.support, (Q₀.coeff i).natDegree) Q₀ le_rfl hQ₀_ne hQ₀_eval
  let pairs := Q1.support.sigma fun i ↦ (Q1.coeff i).support
  have hsurj : ∀ p : pairs, ∃ (num : A_d) (den : A_d⁰),
      (Q1.coeff p.1.1).coeff p.1.2 = algebraMap A_d K_d num * (algebraMap A_d K_d den)⁻¹ := by
    intro p
    obtain ⟨⟨num, den⟩, hnd⟩ := IsLocalization.surj A_d⁰ ((Q1.coeff p.1.1).coeff p.1.2)
    have hdne : algebraMap A_d K_d (den : A_d) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors den.2
    exact ⟨num, den, by rw [← div_eq_mul_inv, (eq_div_iff hdne).mpr hnd]⟩
  choose num den hnd using hsurj
  let D : A_d⁰ := ∏ p : pairs, den p
  let P1_coeff (i : ℕ) : A_d[X] :=
    if hi : i ∈ Q1.support then
      ∑ j : (Q1.coeff i).support,
        Polynomial.monomial j.1
          (num ⟨⟨i, j.1⟩, Finset.mem_sigma.mpr ⟨hi, j.2⟩⟩ *
            ∏ q ∈ Finset.univ.erase ⟨⟨i, j.1⟩, Finset.mem_sigma.mpr ⟨hi, j.2⟩⟩,
              (den q : A_d))
    else 0
  let P1 : (A_d[X])[X] := ∑ i ∈ Q1.support, Polynomial.monomial i (P1_coeff i)
  have hP1_coeff_map : ∀ i : ℕ,
      embK (P1.coeff i) = Polynomial.C (algebraMap A_d K_d (D : A_d)) * Q1.coeff i := by
    intro i
    have hP1i : P1.coeff i = P1_coeff i := by
      dsimp only [P1]
      rw [Polynomial.finsetSum_coeff]
      by_cases hi : i ∈ Q1.support
      · rw [Finset.sum_eq_single i]
        · simp
        · intro x _ hxi; simp [Polynomial.coeff_monomial, hxi]
        · intro hi'; exact (hi' hi).elim
      · rw [Finset.sum_eq_zero]
        · simp [P1_coeff, hi]
        · intro x hx; simp [Polynomial.coeff_monomial, ne_of_mem_of_not_mem hx hi]
    rw [hP1i]
    ext j
    simp only [embK, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_C_mul]
    by_cases hi : i ∈ Q1.support
    · dsimp only [P1_coeff]
      split_ifs
      rw [Polynomial.finsetSum_coeff]
      by_cases hj : j ∈ (Q1.coeff i).support
      · let j₀ : (Q1.coeff i).support := ⟨j, hj⟩
        let p₀ : pairs := ⟨⟨i, j⟩, Finset.mem_sigma.mpr ⟨hi, hj⟩⟩
        rw [Finset.sum_eq_single j₀]
        · simp only [Polynomial.coeff_monomial, Finsupp.single_eq_same, map_mul, map_prod, j₀]
          rw [show (D : A_d) = ∏ q : pairs, (den q : A_d) from
              map_prod (Submonoid.subtype A_d⁰) den Finset.univ, map_prod,
            ← Finset.mul_prod_erase Finset.univ (fun q ↦ algebraMap A_d K_d (den q : A_d))
              (Finset.mem_univ p₀), hnd p₀]
          have hdne : algebraMap A_d K_d (den p₀ : A_d) ≠ 0 :=
            IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (den p₀).2
          dsimp only [p₀]
          field_simp [hdne]
        · intro x _ hxj
          have hne : x.1 ≠ j := fun h ↦ hxj (Subtype.ext h)
          simp [Polynomial.coeff_monomial, hne]
        · intro hj₀; exact (hj₀ (Finset.mem_univ j₀)).elim
      · rw [Finset.sum_eq_zero, map_zero, Polynomial.notMem_support_iff.mp hj, mul_zero]
        intro x _
        simp [Polynomial.coeff_monomial, ne_of_mem_of_not_mem x.2 hj]
    · simp [P1_coeff, hi, Polynomial.notMem_support_iff.mp hi]
  have hP1_eq : P1.map embK = Polynomial.C (Polynomial.C (algebraMap A_d K_d (D : A_d))) * Q1 :=
    AddMonoidAlgebra.ext <| Finsupp.ext fun i ↦ by
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      exact hP1_coeff_map i
  refine ⟨P1, ?_, i₀, ?_⟩
  · apply IsFractionRing.injective PS LPS
    rw [map_zero]
    have hcomm : (algebraMap PS LPS).comp
        ((Polynomial.coeToPowerSeries.ringHom (R := B_d)).comp emb) = kxToLPS.comp embK := by
      apply Polynomial.ringHom_ext'
      · refine RingHom.ext fun c ↦ ?_
        dsimp only [kxToLPS, embK, kToLPS, lToLPS, bToLPS, emb]
        simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
          Polynomial.coe_mapRingHom, Polynomial.map_C,
          Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
        change (algebraMap PS LPS)
            (PowerSeries.C (MvPolynomial.coeToMvPowerSeries.ringHom c)) =
          lToLPS (polyFracToPSFracW k d (algebraMap A_d K_d c))
        rw [← RingHom.comp_apply (polyFracToPSFracW k d), polyFracToPSFracW_comp k d,
          RingHom.comp_apply, IsFractionRing.lift_algebraMap]
        rfl
      · simp [kxToLPS, embK, emb]
    rw [Polynomial.hom_eval₂ P1 ((Polynomial.coeToPowerSeries.ringHom (R := B_d)).comp emb)
        (algebraMap PS LPS) (MvPowerSeries.finSuccEquiv k d f), hcomm, ← Polynomial.eval₂_map,
      hP1_eq, Polynomial.eval₂_mul, hQ1_eval, mul_zero]
  · intro hev0
    apply hi₀_ndvd
    have hev_K : Polynomial.aeval α (embK (P1.coeff i₀)) = 0 := by
      dsimp only [embK]
      rw [Polynomial.aeval_def, Polynomial.coe_mapRingHom, Polynomial.eval₂_map,
        show (algebraMap K_d M).comp (algebraMap A_d K_d) =
          (algebraMap B_d M).comp MvPolynomial.coeToMvPowerSeries.ringHom from algKToAlgCl_comp k d]
      exact hev0
    have hdvd_P1 : m_α ∣ embK (P1.coeff i₀) := minpoly.dvd K_d α hev_K
    rw [hP1_coeff_map i₀] at hdvd_P1
    have hunit : IsUnit (Polynomial.C (algebraMap A_d K_d (D : A_d))) :=
      Polynomial.isUnit_C.mpr
        (IsUnit.mk0 _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors D.2))
    exact hunit.dvd_mul_left.mp hdvd_P1

private lemma weierstrassDiv_irred_algPowSer {k : Type*} [Field k] [CharZero k] {d : ℕ}
    (f : AlgPowSer k (d + 1)) (Q : (AlgPowSer k d)[X])
    (hQ_dist : Q.IsDistinguishedAt (maximalIdeal (AlgPowSer k d)))
    (hQ_irred : Irreducible ((Q.map (AlgPowSer k d).val.toRingHom).map
      (algebraMap (MvPowerSeries (Fin d) k) (FractionRing (MvPowerSeries (Fin d) k)))))
    (hQ_alg_roots :
      let _ : Algebra (FractionRing (MvPolynomial (Fin d) k)) (AlgCl k d) :=
        (algKToAlgCl k d).toAlgebra
      ∀ α : AlgCl k d, ((Q.map (AlgPowSer k d).val.toRingHom).map
          (algebraMap (MvPowerSeries (Fin d) k) (AlgCl k d))).IsRoot α →
        IsIntegral (FractionRing (MvPolynomial (Fin d) k)) α) :
    ∃ (q : AlgPowSer k (d + 1)) (r : (AlgPowSer k d)[X]),
      r.degree < Q.natDegree ∧ f = evalX0Alg k d Q * q + evalX0Alg k d r := by
  let A_d := MvPolynomial (Fin d) k
  let B_d := MvPowerSeries (Fin d) k
  let K_d := FractionRing A_d
  let M := AlgCl k d
  let _ : Algebra K_d M := (algKToAlgCl k d).toAlgebra
  have _ : IsAdicComplete (maximalIdeal B_d) B_d := mvPowerSeries_isAdicComplete k d
  let Q_B : B_d[X] := Q.map (AlgPowSer k d).val.toRingHom
  have hQ_B_dist : Q_B.IsDistinguishedAt (maximalIdeal B_d) :=
    isDistinguishedAt_coe_of_algPowSer hQ_dist
  have hQ_B_reg : ((Q_B : PowerSeries B_d)).map (residue B_d) ≠ 0 := by
    intro h0
    have hm := congrArg (PowerSeries.coeff Q_B.natDegree) h0
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe, hQ_B_dist.monic.coeff_natDegree,
      map_one, map_zero] at hm
    exact one_ne_zero hm
  have hQ_order : ((Q_B : PowerSeries B_d).map (residue B_d)).order.toNat = Q.natDegree := by
    have hpow : ((Q_B : PowerSeries B_d).map (residue B_d)) =
        (PowerSeries.X : PowerSeries (ResidueField B_d)) ^ Q_B.natDegree := by
      ext m
      rw [PowerSeries.coeff_map, Polynomial.coeff_coe, PowerSeries.coeff_X_pow]
      rcases lt_trichotomy m Q_B.natDegree with hlt | rfl | hgt
      · simp only [hlt.ne, ↓reduceIte]
        rw [IsLocalRing.residue_eq_zero_iff]
        exact hQ_B_dist.mem hlt
      · simp only [↓reduceIte, hQ_B_dist.monic.coeff_natDegree, map_one]
      · simp only [hgt.ne', ↓reduceIte, Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero]
    rw [hpow, PowerSeries.order_X_pow, ENat.toNat_natCast,
      Polynomial.natDegree_map_eq_of_injective (f := (AlgPowSer k d).val.toRingHom)
        Subtype.coe_injective]
  let g : PowerSeries B_d := MvPowerSeries.finSuccEquiv k d (f : MvPowerSeries (Fin (d + 1)) k)
  let q_B : PowerSeries B_d := g /ʷ (Q_B : PowerSeries B_d)
  let r_B : B_d[X] := g %ʷ (Q_B : PowerSeries B_d)
  have hdiv_B := g.isWeierstrassDivision_weierstrassDiv_weierstrassMod hQ_B_reg
  have hr_deg : r_B.degree < Q.natDegree := hQ_order ▸ hdiv_B.degree_lt
  have hr_coeff : ∀ j : ℕ, r_B.coeff j ∈ AlgPowSer k d := by
    classical
    by_cases hf0 : (f : MvPowerSeries (Fin (d + 1)) k) = 0
    · have hg0 : g = 0 := by simp [g, hf0]
      have hr0 : r_B = 0 := by simp [r_B, hg0]
      intro j; simp [hr0]
    · let QM : M[X] := Q_B.map (algebraMap B_d M)
      have hQM_monic : QM.Monic := hQ_B_dist.monic.map _
      have hQM_sep : QM.Separable := by
        let L_d := FractionRing B_d
        have hchar : CharZero L_d := charZero_of_inj_zero fun n hn ↦ by
          have h1 : (algebraMap B_d L_d) (MvPowerSeries.C (n : k)) = 0 := by simpa using hn
          have h2 : MvPowerSeries.C (σ := Fin d) (n : k) = 0 :=
            IsFractionRing.injective B_d L_d (h1.trans (map_zero _).symm)
          have h3 : (n : k) = 0 := by
            simpa using congrArg MvPowerSeries.constantCoeff h2
          exact (by simpa using h3 : n = 0)
        have hsep_L : (Q_B.map (algebraMap B_d L_d)).Separable := hQ_irred.separable
        rw [show QM = (Q_B.map (algebraMap B_d L_d)).map (algebraMap L_d M) by
          simp [QM, Polynomial.map_map, IsScalarTower.algebraMap_eq B_d L_d M]]
        exact hsep_L.map
      have hQM_splits : QM.Splits := IsAlgClosed.splits QM
      have hr_eval_int : ∀ α ∈ QM.roots,
          IsIntegral K_d (Polynomial.eval₂ (algebraMap B_d M) α r_B) := by
        intro α hα
        have hα_root : QM.IsRoot α := (Polynomial.mem_roots hQM_monic.ne_zero).mp hα
        have hα_int : IsIntegral K_d α := hQ_alg_roots α hα_root
        obtain ⟨P1, hP1_eval, i₀, hi₀⟩ := exists_polyX0_not_dvd_root hf0 f.2 hα_int
        let emb : A_d[X] →+* B_d[X] :=
          Polynomial.mapRingHom MvPolynomial.coeToMvPowerSeries.ringHom
        have hP1r_ps :
            Polynomial.eval₂ ((Polynomial.coeToPowerSeries.ringHom (R := B_d)).comp emb)
              (r_B : PowerSeries B_d) P1 ∈ Ideal.span {(Q_B : PowerSeries B_d)} := by
          have hg_sub : g - (r_B : PowerSeries B_d) = (Q_B : PowerSeries B_d) * q_B :=
            sub_eq_iff_eq_add.mpr hdiv_B.eq_mul_add
          have hsub_mem : g - (r_B : PowerSeries B_d) ∈ Ideal.span {(Q_B : PowerSeries B_d)} :=
            Ideal.mem_span_singleton.mpr ⟨q_B, hg_sub⟩
          let mkPS := Ideal.Quotient.mk (Ideal.span {(Q_B : PowerSeries B_d)})
          have hgr : mkPS g = mkPS (r_B : PowerSeries B_d) :=
            Ideal.Quotient.eq.mpr hsub_mem
          have hmk_eval :
              mkPS (Polynomial.eval₂ ((Polynomial.coeToPowerSeries.ringHom (R := B_d)).comp emb)
                (r_B : PowerSeries B_d) P1) = 0 := by
            rw [Polynomial.hom_eval₂ P1 _ mkPS _, ← hgr,
              ← Polynomial.hom_eval₂ P1 _ mkPS g, hP1_eval, map_zero]
          exact Ideal.Quotient.eq_zero_iff_mem.mp hmk_eval
        have hP1r_poly : Polynomial.eval₂ emb r_B P1 ∈ Ideal.span {Q_B} := by
          have hmk : hQ_B_dist.algEquivQuotient
              (Ideal.Quotient.mk (Ideal.span {Q_B}) (Polynomial.eval₂ emb r_B P1)) = 0 := by
            change Ideal.Quotient.mk (Ideal.span {(Q_B : PowerSeries B_d)})
              ((Polynomial.coeToPowerSeries.ringHom (R := B_d)) (Polynomial.eval₂ emb r_B P1)) = 0
            rw [Polynomial.hom_eval₂ P1 emb (Polynomial.coeToPowerSeries.ringHom (R := B_d)) r_B]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr hP1r_ps
          exact Ideal.Quotient.eq_zero_iff_mem.mp (hQ_B_dist.algEquivQuotient.injective
            (hmk.trans (map_zero _).symm))
        obtain ⟨C, hC⟩ := Ideal.mem_span_singleton.mp hP1r_poly
        have hM_eval : Polynomial.eval₂ (algebraMap B_d M) α (Polynomial.eval₂ emb r_B P1) =
            0 := by
          rw [hC, Polynomial.eval₂_mul,
            show Polynomial.eval₂ (algebraMap B_d M) α Q_B = 0 from by
              simpa [QM, Polynomial.eval_map] using hα_root, zero_mul]
        let E := K_d⟮α⟯
        have _ : FiniteDimensional K_d E := IntermediateField.adjoin.finiteDimensional hα_int
        have _ : Algebra.IsAlgebraic K_d E := Algebra.IsAlgebraic.of_finite K_d E
        have hcoeff_E : ∀ i : ℕ, ∃ cE : E,
            (cE : M) = Polynomial.eval₂ ((algebraMap B_d M).comp
              MvPolynomial.coeToMvPowerSeries.ringHom) α (P1.coeff i) := by
          intro i
          let S_i : K_d[X] := (P1.coeff i).map (algebraMap A_d K_d)
          refine ⟨Polynomial.aeval (IntermediateField.AdjoinSimple.gen K_d α) S_i, ?_⟩
          change algebraMap E M (Polynomial.aeval (IntermediateField.AdjoinSimple.gen K_d α) S_i) =
            _
          rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
          have hcomp_E : (algebraMap E M).comp (algebraMap K_d E) = algebraMap K_d M := rfl
          rw [hcomp_E, ← Polynomial.eval₂_map, Polynomial.eval₂_map,
            show (algebraMap K_d M).comp (algebraMap A_d K_d) =
              (algebraMap B_d M).comp MvPolynomial.coeToMvPowerSeries.ringHom from
              algKToAlgCl_comp k d]
          rfl
        choose cE hcE using hcoeff_E
        let PE : E[X] := ∑ i ∈ P1.support, Polynomial.monomial i (cE i)
        have hPE_ne : PE ≠ 0 := by
          intro h0
          have hci := congrArg (fun p : E[X] ↦ p.coeff i₀) h0
          rw [Polynomial.coeff_zero] at hci
          have hcE0 : cE i₀ = 0 := by
            by_cases hi : i₀ ∈ P1.support
            · dsimp only [PE] at hci
              rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i₀] at hci
              · simpa using hci
              · intro j _ hji; simp [Polynomial.coeff_monomial, hji]
              · intro hi'; exact (hi' hi).elim
            · apply Subtype.ext
              rw [hcE i₀, Polynomial.notMem_support_iff.mp hi]
              simp
          apply hi₀
          rw [← hcE i₀, hcE0]
          rfl
        have hPE_eval : Polynomial.aeval (Polynomial.eval₂ (algebraMap B_d M) α r_B) PE = 0 := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
          have heq : (∑ i ∈ PE.support, algebraMap E M (PE.coeff i) *
              (Polynomial.eval₂ (algebraMap B_d M) α r_B) ^ i) =
              Polynomial.eval₂ (algebraMap B_d M) α (Polynomial.eval₂ emb r_B P1) := by
            have hP1_sum : Polynomial.eval₂ emb r_B P1 =
                ∑ i ∈ P1.support, emb (P1.coeff i) * r_B ^ i := by
              rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
            rw [hP1_sum, ← Polynomial.coe_eval₂RingHom, map_sum]
            have hsupp_sub : PE.support ⊆ P1.support := fun i hi ↦ by
              by_contra hnot
              have hPEi : PE.coeff i = 0 := by
                dsimp only [PE]
                rw [Polynomial.finsetSum_coeff, Finset.sum_eq_zero]
                intro j hj; simp [Polynomial.coeff_monomial, ne_of_mem_of_not_mem hj hnot]
              exact (Polynomial.mem_support_iff.mp hi) hPEi
            rw [Finset.sum_subset hsupp_sub (fun i _ hi_nmem ↦ by
              have hPEi : PE.coeff i = 0 := Polynomial.notMem_support_iff.mp hi_nmem
              rw [hPEi, map_zero, zero_mul])]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hPEi : PE.coeff i = cE i := by
              dsimp only [PE]
              rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
              · simp
              · intro j _ hji; simp [Polynomial.coeff_monomial, hji]
              · intro hi'; exact (hi' hi).elim
            rw [hPEi, show algebraMap E M (cE i) = (cE i : M) from rfl, hcE i]
            simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul,
              Polynomial.eval₂_pow, emb, Polynomial.coe_mapRingHom, Polynomial.eval₂_map]
          rw [heq, hM_eval]
        have halg_E : IsAlgebraic E (Polynomial.eval₂ (algebraMap B_d M) α r_B) :=
          ⟨PE, hPE_ne, hPE_eval⟩
        have halg_K : IsAlgebraic K_d (Polynomial.eval₂ (algebraMap B_d M) α r_B) :=
          (Algebra.IsAlgebraic.isAlgebraic_iff K_d E).mpr halg_E
        exact halg_K.isIntegral
      let r_M : M[X] := r_B.map (algebraMap B_d M)
      let s : Finset M := QM.roots.toFinset
      have hs_card : s.card = Q.natDegree := by
        dsimp only [s]
        have hinj_BM : Function.Injective (algebraMap B_d M) :=
          (FaithfulSMul.algebraMap_injective (FractionRing B_d) M).comp
            (IsFractionRing.injective B_d (FractionRing B_d))
        rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hQM_sep),
          ← hQM_splits.natDegree_eq_card_roots,
          Polynomial.natDegree_map_eq_of_injective hinj_BM,
          Polynomial.natDegree_map_eq_of_injective (f := (AlgPowSer k d).val.toRingHom)
            Subtype.coe_injective]
      have hrM_deg : r_M.degree < s.card := by
        rw [hs_card]
        exact Polynomial.degree_map_le.trans_lt hr_deg
      have hrM_interp : r_M = Lagrange.interpolate s id (fun α ↦ r_M.eval α) :=
        Lagrange.eq_interpolate (Set.injOn_id (s : Set M)) hrM_deg
      let I : Subalgebra K_d M := integralClosure K_d M
      have hrM_coeff_mem : ∀ j : ℕ, r_M.coeff j ∈ I := fun j ↦ by
        rw [hrM_interp, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
        refine I.sum_mem fun α hα ↦ ?_
        have hα_roots : α ∈ QM.roots := Multiset.mem_toFinset.mp hα
        have hrα : r_M.eval α ∈ I := by
          change IsIntegral K_d (r_M.eval α)
          simpa [r_M, Polynomial.eval_map] using hr_eval_int α hα_roots
        have hα_int : α ∈ I :=
          hQ_alg_roots α ((Polynomial.mem_roots hQM_monic.ne_zero).mp hα_roots)
        rw [Polynomial.coeff_C_mul]
        refine I.mul_mem hrα ?_
        have hbasis : ∀ (t : Finset M), (∀ β ∈ t, β ∈ I) →
            ∀ l : ℕ, ((∏ β ∈ t, Polynomial.C ((α - β)⁻¹) *
              (Polynomial.X - Polynomial.C β)).coeff l) ∈ I := by
          intro t ht l
          induction t using Finset.induction_on generalizing l with
          | empty =>
            simp only [Finset.prod_empty, Polynomial.coeff_one]
            split_ifs <;> [exact I.one_mem; exact I.zero_mem]
          | @insert β t hβ ih =>
            rw [Finset.prod_insert hβ, Polynomial.coeff_mul]
            refine I.sum_mem fun x hx ↦
              I.mul_mem ?_ (ih (fun γ hγ ↦ ht γ (Finset.mem_insert_of_mem hγ)) x.2)
            have hβ_mem : β ∈ I := ht β (Finset.mem_insert_self β t)
            have hinv_mem : (α - β)⁻¹ ∈ I := by
              by_cases hab : α - β = 0
              · rw [hab, inv_zero]; exact I.zero_mem
              · have hdiff_int : IsIntegral K_d (α - β) := I.sub_mem hα_int hβ_mem
                let E := K_d⟮α - β⟯
                have _ : FiniteDimensional K_d E :=
                  IntermediateField.adjoin.finiteDimensional hdiff_int
                have _ : Algebra.IsAlgebraic K_d E := Algebra.IsAlgebraic.of_finite K_d E
                let z : E := (IntermediateField.AdjoinSimple.gen K_d (α - β))⁻¹
                have hz_int : IsIntegral K_d z :=
                  (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
                change IsIntegral K_d (algebraMap E M z)
                exact (isIntegral_algebraMap_iff (R := K_d) (A := E) (B := M)).mpr hz_int
            rw [Polynomial.coeff_C_mul]
            refine I.mul_mem hinv_mem ?_
            rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
            refine I.sub_mem ?_ ?_
            · split_ifs <;> [exact I.one_mem; exact I.zero_mem]
            · split_ifs <;> [exact hβ_mem; exact I.zero_mem]
        exact hbasis (s.erase α) (fun β hβ ↦ hQ_alg_roots β
          ((Polynomial.mem_roots hQM_monic.ne_zero).mp
            (Multiset.mem_toFinset.mp (Finset.mem_erase.mp hβ).2))) j
      intro j
      refine mem_algPowSer_of_isIntegral_algClosure ?_
      change algebraMap B_d M (r_B.coeff j) ∈ I
      simpa [r_M, Polynomial.coeff_map] using hrM_coeff_mem j
  let r : (AlgPowSer k d)[X] := liftPolyAlg r_B hr_coeff
  have hr_map : r.map (AlgPowSer k d).val.toRingHom = r_B := liftPolyAlg_map r_B hr_coeff
  have hr_deg_alg : r.degree < Q.natDegree := by
    rwa [← Polynomial.degree_map_eq_of_injective (f := (AlgPowSer k d).val.toRingHom)
      Subtype.coe_injective (p := r), hr_map]
  let q_PS : MvPowerSeries (Fin (d + 1)) k := (MvPowerSeries.finSuccEquiv k d).symm q_B
  have hq_mul : ((evalX0Alg k d Q : AlgPowSer k (d + 1)) : MvPowerSeries (Fin (d + 1)) k) *
      q_PS = ((f - evalX0Alg k d r : AlgPowSer k (d + 1)) : MvPowerSeries (Fin (d + 1)) k) := by
    apply (MvPowerSeries.finSuccEquiv k d).injective
    rw [map_mul, Subalgebra.coe_sub, map_sub, coe_evalX0Alg, coe_evalX0Alg, hr_map]
    have hq_apply : MvPowerSeries.finSuccEquiv k d q_PS = q_B :=
      (MvPowerSeries.finSuccEquiv k d).apply_symm_apply q_B
    rw [hq_apply]
    change (Q_B : PowerSeries B_d) * q_B = g - (r_B : PowerSeries B_d)
    exact (sub_eq_iff_eq_add.mpr hdiv_B.eq_mul_add).symm
  have hq_alg : q_PS ∈ AlgPowSer k (d + 1) := by
    let P : (AlgPowSer k (d + 1))[X] :=
      Polynomial.C (evalX0Alg k d Q) * Polynomial.X - Polynomial.C (f - evalX0Alg k d r)
    refine mem_algPowSer_of_isAlgebraic_root (P := P) ?_ ?_
    · intro hP0
      have h1 := congrArg (fun p : (AlgPowSer k (d + 1))[X] ↦ p.coeff 1) hP0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
        mul_one, Polynomial.coeff_C, Nat.one_ne_zero, ↓reduceIte, sub_zero,
        Polynomial.coeff_zero] at h1
      have hcoe := congrArg (fun x : AlgPowSer k (d + 1) ↦
        MvPowerSeries.finSuccEquiv k d (x : MvPowerSeries (Fin (d + 1)) k)) h1
      rw [coe_evalX0Alg, Subalgebra.coe_zero, map_zero] at hcoe
      apply hQ_B_dist.monic.ne_zero
      exact AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ by
        simpa [Q_B] using congrArg (PowerSeries.coeff n) hcoe
    · simp only [P, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val]
      rw [hq_mul, sub_self]
  refine ⟨⟨q_PS, hq_alg⟩, r, hr_deg_alg, Subtype.ext ?_⟩
  rw [Subalgebra.coe_add, Subalgebra.coe_mul, hq_mul, Subalgebra.coe_sub]
  ring

private lemma weierstrassDiv_distinguished_algPowSer {k : Type*} [Field k] [CharZero k] {d : ℕ} :
    ∀ (n : ℕ) (f : AlgPowSer k (d + 1)) (F : (AlgPowSer k d)[X]),
      F.natDegree = n →
      F.IsDistinguishedAt (maximalIdeal (AlgPowSer k d)) →
      (let _ : Algebra (FractionRing (MvPolynomial (Fin d) k)) (AlgCl k d) :=
        (algKToAlgCl k d).toAlgebra
      ∀ α : AlgCl k d, ((F.map (AlgPowSer k d).val.toRingHom).map
          (algebraMap (MvPowerSeries (Fin d) k) (AlgCl k d))).IsRoot α →
        IsIntegral (FractionRing (MvPolynomial (Fin d) k)) α) →
      ∃ (q : AlgPowSer k (d + 1)) (r : (AlgPowSer k d)[X]),
        r.degree < F.natDegree ∧ f = evalX0Alg k d F * q + evalX0Alg k d r := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f F hdeg hF_dist hF_roots
    let B_d := MvPowerSeries (Fin d) k
    let K_d := FractionRing (MvPolynomial (Fin d) k)
    let L_d := FractionRing B_d
    let M := AlgCl k d
    let _ : Algebra K_d M := (algKToAlgCl k d).toAlgebra
    have hinj_BM : Function.Injective (algebraMap B_d M) :=
      (FaithfulSMul.algebraMap_injective (FractionRing B_d) M).comp
        (IsFractionRing.injective B_d (FractionRing B_d))
    have _ : Module.IsTorsionFree B_d M :=
      Module.IsTorsionFree.of_smul_eq_zero fun {r x} h ↦ by
        rwa [Algebra.smul_def, mul_eq_zero, map_eq_zero_iff _ hinj_BM] at h
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hF1 : F = 1 := Polynomial.eq_one_of_monic_natDegree_zero hF_dist.monic hdeg
      refine ⟨f, 0, by simp, by simp [hF1]⟩
    · have _ : UniqueFactorizationMonoid B_d := MvPowerSeries.uniqueFactorizationMonoid k (Fin d)
      have _ : IsIntegrallyClosed B_d := UniqueFactorizationMonoid.instIsIntegrallyClosed
      let F_B : B_d[X] := F.map (AlgPowSer k d).val.toRingHom
      let F_L : L_d[X] := F_B.map (algebraMap B_d L_d)
      have hF_B_monic : F_B.Monic := hF_dist.monic.map _
      have hF_B_dist : F_B.IsDistinguishedAt (maximalIdeal B_d) :=
        isDistinguishedAt_coe_of_algPowSer hF_dist
      have hF_L_deg : F_L.natDegree = n := by
        dsimp only [F_L, F_B]
        rw [Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective B_d L_d),
          Polynomial.natDegree_map_eq_of_injective (f := (AlgPowSer k d).val.toRingHom)
            Subtype.coe_injective, hdeg]
      have hF_L_splits : (F_L.map (algebraMap L_d M)).Splits := IsAlgClosed.splits _
      have hF_L_roots_ne : (F_L.map (algebraMap L_d M)).roots ≠ 0 := by
        intro h0
        have hc := hF_L_splits.natDegree_eq_card_roots
        rw [h0, Multiset.card_zero, Polynomial.natDegree_map_eq_of_injective
          (FaithfulSMul.algebraMap_injective L_d M), hF_L_deg] at hc
        omega
      obtain ⟨α, hα_mem⟩ := Multiset.exists_mem_of_ne_zero hF_L_roots_ne
      have hα_root_L : (F_L.map (algebraMap L_d M)).IsRoot α :=
        (Polynomial.mem_roots ((hF_B_monic.map _).map _).ne_zero).mp hα_mem
      have hα_root_B : (F_B.map (algebraMap B_d M)).IsRoot α := by
        rw [show algebraMap B_d M = (algebraMap L_d M).comp (algebraMap B_d L_d) from rfl,
          ← Polynomial.map_map]
        exact hα_root_L
      have hα_int_B : IsIntegral B_d α := ⟨F_B, hF_B_monic, by
        simpa [Polynomial.eval₂_eq_eval_map] using hα_root_B⟩
      let Q_B : B_d[X] := minpoly B_d α
      have hQ_B_monic : Q_B.Monic := minpoly.monic hα_int_B
      have hQ_B_dvd : Q_B ∣ F_B := minpoly.isIntegrallyClosed_dvd hα_int_B
        (by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hα_root_B)
      have hQ_coeff : ∀ i : ℕ, Q_B.coeff i ∈ AlgPowSer k d :=
        monic_dvd_mem_algPowSer hF_dist.monic hQ_B_monic hQ_B_dvd
      let Q : (AlgPowSer k d)[X] := liftPolyAlg Q_B hQ_coeff
      have hQ_map : Q.map (AlgPowSer k d).val.toRingHom = Q_B := liftPolyAlg_map Q_B hQ_coeff
      have hQ_dist : Q.IsDistinguishedAt (maximalIdeal (AlgPowSer k d)) :=
        isDistinguishedAt_algPowSer_of_coe (hQ_map ▸ isDistinguishedAt_of_monic_dvd hF_B_dist
          hQ_B_monic hQ_B_dvd)
      have hQ_irred : Irreducible (Q_B.map (algebraMap B_d L_d)) := by
        have heq : Q_B.map (algebraMap B_d L_d) = minpoly L_d α := by
          change (minpoly B_d α).map (algebraMap B_d L_d) = minpoly L_d α
          exact (minpoly.isIntegrallyClosed_eq_field_fractions L_d M hα_int_B).symm
        rw [heq]
        exact minpoly.irreducible (hα_int_B.tower_top)
      have hQ_roots : ∀ β : M, (Q_B.map (algebraMap B_d M)).IsRoot β → IsIntegral K_d β := by
        intro β hβ
        apply hF_roots β
        change (F_B.map (algebraMap B_d M)).IsRoot β
        obtain ⟨C, hC⟩ := hQ_B_dvd
        rw [hC, Polynomial.map_mul, Polynomial.IsRoot.def, Polynomial.eval_mul, hβ, zero_mul]
      obtain ⟨F'_B, hF'_eq⟩ := hQ_B_dvd
      have hF'_monic : F'_B.Monic :=
        hQ_B_monic.of_mul_monic_left (hF'_eq ▸ hF_B_monic)
      have hF'_coeff : ∀ i : ℕ, F'_B.coeff i ∈ AlgPowSer k d :=
        monic_dvd_mem_algPowSer hF_dist.monic hF'_monic ⟨Q_B, hF'_eq.trans (mul_comm _ _)⟩
      let F' : (AlgPowSer k d)[X] := liftPolyAlg F'_B hF'_coeff
      have hF'_map : F'.map (AlgPowSer k d).val.toRingHom = F'_B :=
        liftPolyAlg_map F'_B hF'_coeff
      have hF_factor : F = Q * F' := by
        apply Polynomial.map_injective (AlgPowSer k d).val.toRingHom Subtype.coe_injective
        rw [Polynomial.map_mul, hQ_map, hF'_map]
        exact hF'_eq
      have hF'_dist : F'.IsDistinguishedAt (maximalIdeal (AlgPowSer k d)) :=
        isDistinguishedAt_algPowSer_of_coe (hF'_map ▸ isDistinguishedAt_of_monic_dvd hF_B_dist
          hF'_monic ⟨Q_B, hF'_eq.trans (mul_comm _ _)⟩)
      have hQ_pos : 1 ≤ Q.natDegree := by
        have h1 := minpoly.natDegree_pos (hα_int_B.tower_top (A := L_d))
        have h2 : (Q_B.map (algebraMap B_d L_d)).natDegree = Q.natDegree := by
          rw [Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective B_d L_d),
            ← hQ_map, Polynomial.natDegree_map_eq_of_injective
              (f := (AlgPowSer k d).val.toRingHom) Subtype.coe_injective]
        have heq : Q_B.map (algebraMap B_d L_d) = minpoly L_d α :=
          (minpoly.isIntegrallyClosed_eq_field_fractions L_d M hα_int_B).symm
        rw [heq] at h2
        omega
      have hF'_deg : F'.natDegree < n := by
        have hsum : F.natDegree = Q.natDegree + F'.natDegree := by
          rw [hF_factor, hQ_dist.monic.natDegree_mul' hF'_dist.monic.ne_zero]
        omega
      have hF'_roots : ∀ β : M,
          (F'_B.map (algebraMap B_d M)).IsRoot β → IsIntegral K_d β := by
        intro β hβ
        apply hF_roots β
        change (F_B.map (algebraMap B_d M)).IsRoot β
        rw [hF'_eq, Polynomial.map_mul, Polynomial.IsRoot.def, Polynomial.eval_mul, hβ, mul_zero]
      obtain ⟨q₀, r₀, hr₀_deg, hf_eq⟩ :=
        weierstrassDiv_irred_algPowSer f Q hQ_dist (hQ_map ▸ hQ_irred) (hQ_map ▸ hQ_roots)
      obtain ⟨q₁, r₁, hr₁_deg, hq₀_eq⟩ :=
        ih F'.natDegree hF'_deg q₀ F' rfl hF'_dist (hF'_map ▸ hF'_roots)
      refine ⟨q₁, Q * r₁ + r₀, ?_, ?_⟩
      · have hdeg1 : (Q * r₁).degree < F.natDegree := by
          calc (Q * r₁).degree ≤ Q.degree + r₁.degree := Polynomial.degree_mul_le Q r₁
            _ = (Q.natDegree : WithBot ℕ) + r₁.degree := by
                rw [Polynomial.degree_eq_natDegree hQ_dist.monic.ne_zero]
            _ < (Q.natDegree : WithBot ℕ) + (F'.natDegree : WithBot ℕ) :=
                WithBot.add_lt_add_left WithBot.coe_ne_bot hr₁_deg
            _ = ((Q.natDegree + F'.natDegree : ℕ) : WithBot ℕ) := by push_cast; rfl
            _ = F.natDegree := by
                rw [← hQ_dist.monic.natDegree_mul' hF'_dist.monic.ne_zero, ← hF_factor]
        have hdeg0 : r₀.degree < F.natDegree := by
          refine hr₀_deg.trans_le ?_
          rw [Nat.cast_le, hF_factor, hQ_dist.monic.natDegree_mul' hF'_dist.monic.ne_zero]
          omega
        exact (Polynomial.degree_add_le _ _).trans_lt (max_lt hdeg1 hdeg0)
      · rw [hf_eq, hq₀_eq, hF_factor, map_mul, map_add, map_mul]
        ring

/-- **Weierstrass Division Theorem for `AlgPowSer k (d + 1)`** (in characteristic `0`): if
`f, g ∈ AlgPowSer k (d + 1)` and `g` has nonzero image modulo `X₁, ..., X_d`, then
`f = g * q + evalX0Alg k d r` with `r.degree < n` where `n` is the residual `X₀`-order of `g`. -/
theorem weierstrassDiv_algPowSer {k : Type*} [Field k] [CharZero k] {d : ℕ}
    (f g : AlgPowSer k (d + 1))
    (hg_reg : (MvPowerSeries.finSuccEquiv k d
      (g : MvPowerSeries (Fin (d + 1)) k)).map (residue (MvPowerSeries (Fin d) k)) ≠ 0) :
    ∃ (q : AlgPowSer k (d + 1)) (r : (AlgPowSer k d)[X]),
      r.degree < ((MvPowerSeries.finSuccEquiv k d
        (g : MvPowerSeries (Fin (d + 1)) k)).map
          (residue (MvPowerSeries (Fin d) k))).order.toNat ∧
      f = g * q + evalX0Alg k d r := by
  let B_d := MvPowerSeries (Fin d) k
  let K_d := FractionRing (MvPolynomial (Fin d) k)
  let M := AlgCl k d
  let _ : Algebra K_d M := (algKToAlgCl k d).toAlgebra
  obtain ⟨F, u, hF_dist, hF_deg, hg_eq⟩ := weierstrassPrep_algPowSer g hg_reg
  have hg0 : (g : MvPowerSeries (Fin (d + 1)) k) ≠ 0 := fun h0 ↦ hg_reg (by simp [h0])
  have hF_roots : ∀ α : M, ((F.map (AlgPowSer k d).val.toRingHom).map
      (algebraMap B_d M)).IsRoot α → IsIntegral K_d α := by
    have hF_B_dist :
        (F.map (AlgPowSer k d).val.toRingHom).IsDistinguishedAt (maximalIdeal B_d) :=
      isDistinguishedAt_coe_of_algPowSer hF_dist
    have hdvd : ((F.map (AlgPowSer k d).val.toRingHom : B_d[X]) : PowerSeries B_d) ∣
        MvPowerSeries.finSuccEquiv k d (g : MvPowerSeries (Fin (d + 1)) k) := by
      refine ⟨MvPowerSeries.finSuccEquiv k d (u.val : MvPowerSeries (Fin (d + 1)) k), ?_⟩
      have h1 := congrArg (fun x : AlgPowSer k (d + 1) ↦
        MvPowerSeries.finSuccEquiv k d (x : MvPowerSeries (Fin (d + 1)) k)) hg_eq
      rw [Subalgebra.coe_mul, map_mul, coe_evalX0Alg] at h1
      exact h1
    exact isIntegral_root_of_distinguished_dvd hg0 g.2 hF_B_dist hdvd
  obtain ⟨q₁, r, hr_deg, hf_eq⟩ :=
    weierstrassDiv_distinguished_algPowSer F.natDegree f F rfl hF_dist hF_roots
  refine ⟨(u⁻¹ : (AlgPowSer k (d + 1))ˣ) * q₁, r, hF_deg ▸ hr_deg, ?_⟩
  rw [hf_eq, hg_eq]
  congr 1
  calc evalX0Alg k d F * q₁
      = evalX0Alg k d F *
          ((u : AlgPowSer k (d + 1)) * (u⁻¹ : (AlgPowSer k (d + 1))ˣ)) * q₁ := by simp
    _ = (evalX0Alg k d F * (u : AlgPowSer k (d + 1))) *
          ((u⁻¹ : (AlgPowSer k (d + 1))ˣ) * q₁) := by ring

end WeierstrassDiv

end BigCohenMacaulay
