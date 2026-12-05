module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.LocalNefRing
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.Polynomial.IsIntegral

import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.ZariskisMainTheorem

/-!
# Commutative-Algebraic Slicing and Berkovich Closed Immersions

Provides the affine commutative-algebraic prime-existence lemma over a valuation subring `K°`
and closed-immersion properties for Berkovich analytifications used in dimension-reduction
arguments for local semipositivity.

## Main results

- `AlgebraicGeometry.exists_nonzero_prime_lt_of_valuationSubring`: in a finitely generated domain
  `A` over `R = K°` with `trdeg_K Frac(A) ≥ 2`, any prime `Q` lying over `𝔪_R` with
  `trdeg_κ κ(Q) < trdeg_K Frac(A)` strictly contains a nonzero prime `P < Q` lying over
  `(0) ⊂ R`, proved via Noether normalization of the special fiber, Zariski's Main Theorem,
  and Going-Down.
- `AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding_berkovichMap`: a closed immersion of
  `K`-schemes induces a closed topological embedding on Berkovich analytifications.
- `AlgebraicGeometry.IsClosedImmersion.compactSpace_berkovich`: compactness of the Berkovich
  analytification is inherited along closed immersions.
-/

public section

universe u

open CategoryTheory Limits Opposite TopologicalSpace TauCeti.AlgebraicGeometry
open scoped Cardinal

namespace AlgebraicGeometry

section CommAlgSlice

private lemma not_comap_eq_map_maximalIdeal_of_trdeg_lt
    {R A : Type u} [CommRing R] [IsLocalRing R] [CommRing A] [Algebra R A]
    {m : ℕ} {Q : Ideal A} [Q.IsPrime]
    (hSA : MvPolynomial (Fin m) R →ₐ[R] A)
    {QS : Ideal (MvPolynomial (Fin m) R)} [QS.IsPrime]
    (hQS_eq : QS = Q.comap hSA.toRingHom)
    [Algebra (IsLocalRing.ResidueField R) Q.ResidueField]
    [IsScalarTower R (IsLocalRing.ResidueField R) Q.ResidueField]
    (hQ_tr : Algebra.trdeg (IsLocalRing.ResidueField R) Q.ResidueField < (m : Cardinal)) :
    QS ≠ Ideal.map (algebraMap R (MvPolynomial (Fin m) R)) (IsLocalRing.maximalIdeal R) := by
  classical
  let S := MvPolynomial (Fin m) R
  let κ := IsLocalRing.ResidueField R
  let mS : Ideal S := Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R)
  intro heq
  let res : R →+* κ := IsLocalRing.residue R
  let _ : Algebra S A := hSA.toRingHom.toAlgebra
  have hS_over : QS = Q.comap (algebraMap S A) := hQS_eq
  let fQS : S →+* Q.ResidueField :=
    (Ideal.ResidueField.map QS Q (algebraMap S A) hS_over).comp (algebraMap S QS.ResidueField)
  let lift_mS : S ⧸ mS →+* QS.ResidueField :=
    Ideal.Quotient.lift mS (algebraMap S QS.ResidueField) fun s hs ↦ by
      dsimp only [mS] at hs
      rw [← heq] at hs
      exact Ideal.algebraMap_residueField_eq_zero.mpr hs
  let lift_mR : κ →+* S ⧸ mS :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal R)
      ((Ideal.Quotient.mk mS).comp (algebraMap R S)) fun r hr ↦
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr)
  let ev_mS : MvPolynomial (Fin m) κ →+* S ⧸ mS :=
    MvPolynomial.eval₂Hom lift_mR (fun i ↦ Ideal.Quotient.mk mS (MvPolynomial.X i))
  let qS_map : MvPolynomial (Fin m) κ →+* Q.ResidueField :=
    (Ideal.ResidueField.map QS Q (algebraMap S A) hS_over).comp (lift_mS.comp ev_mS)
  have hev_comp : ev_mS.comp (MvPolynomial.map res) = Ideal.Quotient.mk mS := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, MvPolynomial.map_C, ev_mS, MvPolynomial.eval₂Hom_C]
      dsimp only [lift_mR, κ]
      rw [IsLocalRing.residue_def]
      erw [Ideal.Quotient.lift_mk]
    · intro i
      simp only [RingHom.comp_apply, MvPolynomial.map_X, ev_mS, MvPolynomial.eval₂Hom_X']
  have hqS_comp : qS_map.comp (MvPolynomial.map res) = fQS := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have h1 := RingHom.congr_fun hev_comp (MvPolynomial.C r)
      simp only [RingHom.comp_apply] at h1 ⊢
      change (Ideal.ResidueField.map QS Q (algebraMap S A) hS_over)
        (lift_mS (ev_mS (MvPolynomial.map res (MvPolynomial.C r)))) = _
      rw [h1]
      change (Ideal.ResidueField.map QS Q (algebraMap S A) hS_over)
        (lift_mS (Ideal.Quotient.mk mS (MvPolynomial.C r))) = _
      rw [Ideal.Quotient.lift_mk]
      rfl
    · intro i
      have h1 := RingHom.congr_fun hev_comp (MvPolynomial.X i)
      simp only [RingHom.comp_apply] at h1 ⊢
      change (Ideal.ResidueField.map QS Q (algebraMap S A) hS_over)
        (lift_mS (ev_mS (MvPolynomial.map res (MvPolynomial.X i)))) = _
      rw [h1]
      change (Ideal.ResidueField.map QS Q (algebraMap S A) hS_over)
        (lift_mS (Ideal.Quotient.mk mS (MvPolynomial.X i))) = _
      rw [Ideal.Quotient.lift_mk]
      rfl
  have hSκ_inj : Function.Injective lift_mS := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective u
    dsimp only [lift_mS] at hu
    rw [Ideal.Quotient.lift_mk] at hu
    change algebraMap S QS.ResidueField s = 0 at hu
    rw [Ideal.algebraMap_residueField_eq_zero, heq] at hu
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hu
  have hev_inj : Function.Injective ev_mS := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    obtain ⟨s, rfl⟩ := MvPolynomial.map_surjective res IsLocalRing.residue_surjective f
    have hs_mem : s ∈ mS := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← hev_comp, RingHom.comp_apply]
      exact hf
    clear hf
    induction hs_mem using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨r, hr, rfl⟩ := hs
      rw [MvPolynomial.algebraMap_eq, MvPolynomial.map_C,
        (IsLocalRing.residue_eq_zero_iff r).mpr hr, map_zero]
    | zero => rw [map_zero]
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul a y _ hy => rw [smul_eq_mul, map_mul, hy, mul_zero]
  have hqS_inj : Function.Injective qS_map :=
    ((Ideal.ResidueField.map QS Q (algebraMap S A) hS_over).injective).comp
      (hSκ_inj.comp hev_inj)
  have hqS_κ : ∀ c : κ, qS_map (algebraMap κ (MvPolynomial (Fin m) κ) c) =
      algebraMap κ Q.ResidueField c := by
    intro c
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
    have h1 := RingHom.congr_fun hqS_comp (MvPolynomial.C r)
    rw [RingHom.comp_apply, MvPolynomial.map_C] at h1
    rw [MvPolynomial.algebraMap_eq, h1, RingHom.comp_apply, Ideal.ResidueField.map_algebraMap]
    change algebraMap A Q.ResidueField (hSA (algebraMap R S r)) = _
    rw [hSA.commutes, ← IsScalarTower.algebraMap_apply R A Q.ResidueField,
      IsScalarTower.algebraMap_apply R κ Q.ResidueField]
    rfl
  let qS_alg : MvPolynomial (Fin m) κ →ₐ[κ] Q.ResidueField :=
    { qS_map with commutes' := hqS_κ }
  have hle_tr : Algebra.trdeg κ (MvPolynomial (Fin m) κ) ≤ Algebra.trdeg κ Q.ResidueField :=
    _root_.trdeg_le_of_injective qS_alg hqS_inj
  have hm_κ : Algebra.trdeg κ (MvPolynomial (Fin m) κ) = (m : Cardinal) := by
    rw [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin, Cardinal.lift_natCast]
  rw [hm_κ] at hle_tr
  exact not_lt_of_ge hle_tr hQ_tr

private lemma trdeg_fractionRing_mvPolynomial_eq (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] (m : ℕ)
    (hKS_hom : K →+* FractionRing (MvPolynomial (Fin m) (NormedField.valuationSubring K)))
    (hKS_eq : ∀ c : NormedField.valuationSubring K,
      hKS_hom (algebraMap (NormedField.valuationSubring K) K c) =
        algebraMap (NormedField.valuationSubring K)
          (FractionRing (MvPolynomial (Fin m) (NormedField.valuationSubring K))) c) :
    let _ : Algebra K (FractionRing (MvPolynomial (Fin m) (NormedField.valuationSubring K))) :=
      hKS_hom.toAlgebra
    (m : Cardinal) =
      Algebra.trdeg K (FractionRing (MvPolynomial (Fin m) (NormedField.valuationSubring K))) := by
  let R := NormedField.valuationSubring K
  let _ : Algebra K (FractionRing (MvPolynomial (Fin m) R)) := hKS_hom.toAlgebra
  have _ : IsScalarTower R K (FractionRing (MvPolynomial (Fin m) R)) :=
    .of_algebraMap_eq fun c ↦ (hKS_eq c).symm
  let S := MvPolynomial (Fin m) R
  let pK : MvPolynomial (Fin m) K →ₐ[K] FractionRing S :=
    MvPolynomial.aeval (fun i ↦ algebraMap S (FractionRing S) (MvPolynomial.X i))
  have hpK_eq : ∀ f : S,
      pK (MvPolynomial.map (algebraMap R K) f) = algebraMap S (FractionRing S) f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.map_C, MvPolynomial.aeval_C]
      change algebraMap K (FractionRing S) (algebraMap R K r) =
        algebraMap S (FractionRing S) (algebraMap R S r)
      rw [← IsScalarTower.algebraMap_apply R K (FractionRing S),
        ← IsScalarTower.algebraMap_apply R S (FractionRing S)]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a i ha =>
      simp only [map_mul, MvPolynomial.map_X, ha]
      rw [MvPolynomial.aeval_X]
  have hpK_inj : Function.Injective pK := by
    rw [injective_iff_map_eq_zero]
    intro F hF
    by_contra hF0
    change F ≠ 0 at hF0
    obtain ⟨c, gF, hc0, hF_eq, _⟩ := mvPolynomial_primitive_of_ne_zero_over_field K hF0
    change F = MvPolynomial.C c * MvPolynomial.map (algebraMap R K) gF at hF_eq
    have hmul :
        algebraMap K (FractionRing S) c * pK (MvPolynomial.map (algebraMap R K) gF) = 0 := by
      rw [← MvPolynomial.aeval_C (R := K) _ c, ← map_mul, ← hF_eq, hF]
    have hpg0 : pK (MvPolynomial.map (algebraMap R K) gF) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left ((map_ne_zero_iff _ (algebraMap K _).injective).mpr hc0)
    rw [hpK_eq] at hpg0
    have hgF0 : gF = 0 :=
      IsFractionRing.injective S (FractionRing S) (hpg0.trans (map_zero _).symm)
    rw [hgF0, map_zero, mul_zero] at hF_eq
    exact hF0 hF_eq
  let _ : Algebra (MvPolynomial (Fin m) K) (FractionRing S) := pK.toRingHom.toAlgebra
  have _ : IsScalarTower K (MvPolynomial (Fin m) K) (FractionRing S) :=
    .of_algebraMap_eq fun c ↦ (pK.commutes c).symm
  have _ : FaithfulSMul (MvPolynomial (Fin m) K) (FractionRing S) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hpK_inj
  have hpK_alg : Algebra.IsAlgebraic (MvPolynomial (Fin m) K) (FractionRing S) := by
    refine ⟨fun z ↦ ?_⟩
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := S) z
    let a' : MvPolynomial (Fin m) K := MvPolynomial.map (algebraMap R K) a
    let b' : MvPolynomial (Fin m) K := MvPolynomial.map (algebraMap R K) b
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hb'0 : b' ≠ 0 := fun h0 ↦ hb0 (MvPolynomial.map_injective (algebraMap R K)
      (IsFractionRing.injective R K) (h0.trans (map_zero _).symm))
    let P : Polynomial (MvPolynomial (Fin m) K) :=
      Polynomial.C b' * Polynomial.X - Polynomial.C a'
    have hP0 : P ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun f : Polynomial (MvPolynomial (Fin m) K) ↦ f.coeff 1) h0
      have hb' : P.coeff 1 = b' := by
        simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
          one_ne_zero, ↓reduceIte, sub_zero]
      exact hb'0 (hb'.symm.trans hc)
    refine ⟨P, hP0, ?_⟩
    simp only [P, Polynomial.aeval_sub, Polynomial.aeval_mul, Polynomial.aeval_C,
      Polynomial.aeval_X, sub_eq_zero]
    change pK b' * (algebraMap S (FractionRing S) a / algebraMap S (FractionRing S) b) = pK a'
    rw [hpK_eq b, hpK_eq a]
    have hbS0 : algebraMap S (FractionRing S) b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective S (FractionRing S))).mpr hb0
    exact mul_div_cancel₀ _ hbS0
  have htr_poly :
      Algebra.trdeg K (MvPolynomial (Fin m) K) = Algebra.trdeg K (FractionRing S) := by
    have hadd := _root_.trdeg_add_eq K (MvPolynomial (Fin m) K) (A := FractionRing S)
    have halg0 : Algebra.trdeg (MvPolynomial (Fin m) K) (FractionRing S) = 0 :=
      _root_.trdeg_eq_zero
    rw [halg0, add_zero] at hadd
    exact hadd
  have hm_poly : Algebra.trdeg K (MvPolynomial (Fin m) K) = (m : Cardinal) := by
    rw [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin, Cardinal.lift_natCast]
  exact hm_poly.symm.trans htr_poly

private lemma trdeg_fractionRing_eq_of_awayMap_bijective (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {A : Type u} [CommRing A] [IsDomain A]
    [Algebra (NormedField.valuationSubring K) A] [Algebra K (FractionRing A)]
    [IsScalarTower (NormedField.valuationSubring K) K (FractionRing A)] (m : ℕ)
    [Algebra (MvPolynomial (Fin m) (NormedField.valuationSubring K)) A]
    [IsScalarTower (NormedField.valuationSubring K)
      (MvPolynomial (Fin m) (NormedField.valuationSubring K)) A]
    (hh_inj : Function.Injective
      (algebraMap (MvPolynomial (Fin m) (NormedField.valuationSubring K)) A))
    (S' : Subalgebra (MvPolynomial (Fin m) (NormedField.valuationSubring K)) A) (r : S')
    (hrA0 : (r.1 : A) ≠ 0)
    (hbij : Function.Bijective (Localization.awayMap S'.val.toRingHom r))
    [Algebra.IsIntegral (MvPolynomial (Fin m) (NormedField.valuationSubring K)) S'] :
    (m : Cardinal) = Algebra.trdeg K (FractionRing A) := by
  let R := NormedField.valuationSubring K
  let S := MvPolynomial (Fin m) R
  let LF := FractionRing A
  let hKS_hom : K →+* FractionRing S :=
    IsFractionRing.lift (g := algebraMap R (FractionRing S)) fun x y hxy ↦ by
      rw [IsScalarTower.algebraMap_apply R S (FractionRing S),
        IsScalarTower.algebraMap_apply R S (FractionRing S)] at hxy
      exact MvPolynomial.C_injective (Fin m) R (IsFractionRing.injective S (FractionRing S) hxy)
  have hKS_eq : ∀ c : R,
      hKS_hom (algebraMap R K c) = algebraMap R (FractionRing S) c := fun c ↦ by
    dsimp only [hKS_hom]
    exact IsFractionRing.lift_algebraMap _ c
  have hKS_inj : Function.Injective hKS_hom := hKS_hom.injective
  let _ : Algebra K (FractionRing S) := hKS_hom.toAlgebra
  have _ : IsScalarTower R K (FractionRing S) := .of_algebraMap_eq fun c ↦ (hKS_eq c).symm
  let hSA_frac : FractionRing S →+* LF := IsFractionRing.map (A := S) (B := A) hh_inj
  have hSA_map_eq : ∀ s : S,
      hSA_frac (algebraMap S (FractionRing S) s) = algebraMap A LF (algebraMap S A s) :=
    fun s ↦ IsLocalization.map_eq _ s
  have hSA_K : ∀ c : K, hSA_frac (algebraMap K (FractionRing S) c) = algebraMap K LF c := by
    intro c
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := R) c
    change hSA_frac (hKS_hom (algebraMap R K a / algebraMap R K b)) =
      algebraMap K LF (algebraMap R K a / algebraMap R K b)
    rw [map_div₀, map_div₀, map_div₀, hKS_eq a, hKS_eq b]
    simp only [IsScalarTower.algebraMap_apply R S (FractionRing S), hSA_map_eq]
    rw [← IsScalarTower.algebraMap_apply S A LF, ← IsScalarTower.algebraMap_apply R S LF,
      IsScalarTower.algebraMap_apply R K LF, ← IsScalarTower.algebraMap_apply S A LF,
      ← IsScalarTower.algebraMap_apply R S LF, IsScalarTower.algebraMap_apply R K LF]
  let hSA_alg : FractionRing S →ₐ[K] LF := { hSA_frac with commutes' := hSA_K }
  let _ : Algebra (FractionRing S) LF := hSA_alg.toAlgebra
  have _ : IsScalarTower K (FractionRing S) LF := .of_algebraMap_eq fun c ↦ (hSA_K c).symm
  have _ : Algebra.IsAlgebraic (FractionRing S) LF := by
    rw [Algebra.isAlgebraic_iff_isIntegral]
    refine ⟨fun z ↦ ?_⟩
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    have his_int_S' : ∀ s' : S', _root_.IsIntegral (FractionRing S) (algebraMap S' LF s') := by
      intro s'
      obtain ⟨P, hP_monic, hP_eval⟩ := Algebra.IsIntegral.isIntegral (R := S) s'
      refine ⟨P.map (algebraMap S (FractionRing S)), hP_monic.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomm : (algebraMap (FractionRing S) LF).comp (algebraMap S (FractionRing S)) =
          (algebraMap S' LF).comp (algebraMap S S') := by
        apply RingHom.ext
        intro s
        change hSA_frac (algebraMap S (FractionRing S) s) =
          algebraMap A LF ((algebraMap S S' s : A))
        rw [hSA_map_eq]
        rfl
      rw [hcomm, ← Polynomial.hom_eval₂, hP_eval, map_zero]
    have his_alg : ∀ u : A, IsAlgebraic (FractionRing S) (algebraMap A LF u) := by
      intro u
      obtain ⟨s', n, hs'⟩ := Localization.awayMap_surjective_iff.mp hbij.2 u
      change (s' : A) = (r.1 : A) ^ n * u at hs'
      have hru_int : _root_.IsIntegral (FractionRing S) (algebraMap A LF (r.1 ^ n * u)) := by
        rw [← hs']
        exact his_int_S' s'
      have hr_int : _root_.IsIntegral (FractionRing S) (algebraMap A LF r.1) := his_int_S' r
      have hrn_alg : IsAlgebraic (FractionRing S) (algebraMap A LF r.1 ^ n) :=
        (hr_int.pow n).isAlgebraic
      have hru_alg : IsAlgebraic (FractionRing S) (algebraMap A LF (r.1 ^ n * u)) :=
        hru_int.isAlgebraic
      have hrn_ne : algebraMap A LF r.1 ^ n ≠ 0 := by
        rw [← map_pow]
        exact (map_ne_zero_iff _ (IsFractionRing.injective A LF)).mpr (pow_ne_zero n hrA0)
      have heq : algebraMap A LF u =
          algebraMap A LF (r.1 ^ n * u) * (algebraMap A LF r.1 ^ n)⁻¹ := by
        rw [map_mul, map_pow, mul_comm (algebraMap A LF r.1 ^ n),
          mul_assoc, mul_inv_cancel₀ hrn_ne, mul_one]
      rw [heq]
      exact (hru_alg.isIntegral.mul hrn_alg.inv.isIntegral).isAlgebraic
    rw [div_eq_mul_inv]
    exact (his_alg a).isIntegral.mul (his_alg b).inv.isIntegral
  have htr_SA : Algebra.trdeg (FractionRing S) LF = 0 := _root_.trdeg_eq_zero
  have htr_K_S : Algebra.trdeg K (FractionRing S) = Algebra.trdeg K LF := by
    have hadd := _root_.trdeg_add_eq K (FractionRing S) (A := LF)
    rw [htr_SA, add_zero] at hadd
    exact hadd
  exact (trdeg_fractionRing_mvPolynomial_eq K m hKS_hom hKS_eq).trans htr_K_S

/-- In a finitely generated domain `A` over `R = K°` with `trdeg_K Frac(A) ≥ 2`, any prime `Q`
lying over `𝔪_R` with `trdeg_κ κ(Q) < trdeg_K Frac(A)` strictly contains a prime `P < Q`
lying over `(0) ⊂ R`. -/
theorem exists_nonzero_prime_lt_of_valuationSubring (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {A : Type u} [CommRing A] [IsDomain A]
    [Algebra (NormedField.valuationSubring K) A]
    (hRA_inj : Function.Injective (algebraMap (NormedField.valuationSubring K) A))
    (hA_ft : Algebra.FiniteType (NormedField.valuationSubring K) A)
    [Algebra K (FractionRing A)]
    [IsScalarTower (NormedField.valuationSubring K) K (FractionRing A)]
    (_hdim : (2 : Cardinal) ≤ Algebra.trdeg K (FractionRing A))
    {Q : Ideal A} [Q.IsPrime]
    (hQ_R : Q.comap (algebraMap (NormedField.valuationSubring K) A) =
      IsLocalRing.maximalIdeal (NormedField.valuationSubring K))
    [Algebra (IsLocalRing.ResidueField (NormedField.valuationSubring K)) Q.ResidueField]
    [IsScalarTower (NormedField.valuationSubring K)
      (IsLocalRing.ResidueField (NormedField.valuationSubring K)) Q.ResidueField]
    (hQ_tr : Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
      Q.ResidueField < Algebra.trdeg K (FractionRing A)) :
    ∃ P : Ideal A, P.IsPrime ∧ P ≠ ⊥ ∧ P < Q ∧
      P.comap (algebraMap (NormedField.valuationSubring K) A) = ⊥ := by
  classical
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let I : Ideal A := Ideal.map (algebraMap R A) (IsLocalRing.maximalIdeal R)
  have hIQ : I ≤ Q := by
    rw [Ideal.map_le_iff_le_comap, hQ_R]
  have hI_ne_top : I ≠ ⊤ := ne_top_of_le_ne_top (inferInstance : Q.IsPrime).ne_top hIQ
  let A₀ := A ⧸ I
  have _ : Nontrivial A₀ := Ideal.Quotient.nontrivial_iff.mpr hI_ne_top
  let φ₀ : κ →+* A₀ :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal R)
      ((Ideal.Quotient.mk I).comp (algebraMap R A)) fun r hr ↦ by
      change Ideal.Quotient.mk I (algebraMap R A r) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr)
  let _ : Algebra κ A₀ := φ₀.toAlgebra
  have _ : IsScalarTower R κ A₀ := .of_algebraMap_eq fun r ↦ by rfl
  have _ : Algebra.FiniteType κ A₀ := Algebra.FiniteType.of_restrictScalars_finiteType R κ A₀
  obtain ⟨m, g, hg_inj, hg_fin⟩ := exists_finite_inj_algHom_of_fg κ A₀
  choose x hx using fun i : Fin m ↦ Ideal.Quotient.mk_surjective (g (MvPolynomial.X i))
  let S := MvPolynomial (Fin m) R
  let h : S →ₐ[R] A := MvPolynomial.aeval (R := R) x
  have hh_inj : Function.Injective h :=
    mvPolynomial_lift_injective_of_residue_injective hRA_inj hg_inj x hx
  let _ : Algebra S A := h.toRingHom.toAlgebra
  have _ : IsScalarTower R S A := .of_algebraMap_eq fun r ↦ (h.commutes r).symm
  have _ : Algebra.FiniteType S A := Algebra.FiniteType.of_restrictScalars_finiteType R S A
  let QS : Ideal S := Q.comap (algebraMap S A)
  have _ : QS.IsPrime := Ideal.IsPrime.comap (algebraMap S A)
  have _ : Q.LiesOver QS := ⟨rfl⟩
  have hQS_R : QS.comap (algebraMap R S) = IsLocalRing.maximalIdeal R := by
    ext r
    rw [Ideal.mem_comap, Ideal.mem_comap, ← IsScalarTower.algebraMap_apply R S A r]
    exact Ideal.ext_iff.mp hQ_R r
  have hfib_fin : Module.Finite QS.ResidueField (QS.Fiber A) := by
    rw [Module.finite_def]
    let _ : Algebra (MvPolynomial (Fin m) κ) A₀ := g.toRingHom.toAlgebra
    have hA₀_fin : Module.Finite (MvPolynomial (Fin m) κ) A₀ :=
      RingHom.finite_algebraMap.mp hg_fin
    obtain ⟨T₀, hT₀⟩ := Module.finite_def.mp hA₀_fin
    choose tA htA using fun t : T₀ ↦ Ideal.Quotient.mk_surjective t.1
    refine ⟨Finset.univ.image (fun t : T₀ ↦ (1 : QS.ResidueField) ⊗ₜ[S] tA t), ?_⟩
    rw [Submodule.eq_top_iff']
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c a =>
      have h1a : (1 : QS.ResidueField) ⊗ₜ[S] a ∈
          Submodule.span QS.ResidueField
            (Finset.univ.image (fun t : T₀ ↦ (1 : QS.ResidueField) ⊗ₜ[S] tA t) :
              Set (QS.Fiber A)) := by
        have ha₀ : Ideal.Quotient.mk I a ∈
            (⊤ : Submodule (MvPolynomial (Fin m) κ) A₀) := trivial
        rw [← hT₀, Finsupp.mem_span_iff_linearCombination] at ha₀
        obtain ⟨l, hl⟩ := ha₀
        have hl' : ∑ t ∈ l.support, l t • t.1 = Ideal.Quotient.mk I a := by
          simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hl
        choose liftP hliftP using fun f : MvPolynomial (Fin m) κ ↦
          MvPolynomial.map_surjective (IsLocalRing.residue R) IsLocalRing.residue_surjective f
        let P : T₀ → S := fun t ↦ liftP (l t)
        have hcomm_res : ∀ s : S,
            Ideal.Quotient.mk I (h s) = g (MvPolynomial.map (IsLocalRing.residue R) s) := by
          intro s
          induction s using MvPolynomial.induction_on with
          | C r =>
            rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq (R := R), AlgHom.commutes,
              ← MvPolynomial.algebraMap_eq (R := κ), g.commutes]
            rfl
          | add p q hp hq => simp only [map_add, hp, hq]
          | mul_X p i hp =>
            simp only [map_mul, MvPolynomial.map_X]
            change Ideal.Quotient.mk I (h p) * Ideal.Quotient.mk I (h (MvPolynomial.X i)) =
              g (MvPolynomial.map (IsLocalRing.residue R) p) * g (MvPolynomial.X i)
            rw [hp, show h (MvPolynomial.X i) = x i from MvPolynomial.aeval_X x i, hx i]
        have hdiff_I : a - ∑ t ∈ l.support, h (P t) * tA t ∈ I := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, sub_eq_zero]
          refine hl'.symm.trans (Finset.sum_congr rfl fun t _ ↦ ?_)
          rw [map_mul, hcomm_res (P t), hliftP (l t), htA t]
          rfl
        have htmul_I : ∀ y ∈ I, (1 : QS.ResidueField) ⊗ₜ[S] y = 0 := by
          intro y hy
          induction hy using Submodule.span_induction with
          | mem y hy =>
            obtain ⟨r, hr, rfl⟩ := hy
            have hrQS : MvPolynomial.C r ∈ QS := by
              rw [← hQS_R] at hr
              exact hr
            have hr0 : algebraMap S QS.ResidueField (MvPolynomial.C r) = 0 :=
              IsLocalRing.residue_eq_zero_iff _ |>.mpr
                (IsLocalization.AtPrime.to_map_mem_maximal_iff _ QS _ |>.mpr hrQS)
            calc (1 : QS.ResidueField) ⊗ₜ[S] (algebraMap R A r)
                = (1 : QS.ResidueField) ⊗ₜ[S] (algebraMap S A (MvPolynomial.C r)) := by
                  rw [← MvPolynomial.algebraMap_eq, IsScalarTower.algebraMap_apply R S A]
              _ = algebraMap S QS.ResidueField (MvPolynomial.C r) •
                    ((1 : QS.ResidueField) ⊗ₜ[S] (1 : A)) := by
                  rw [← mul_one (algebraMap S A (MvPolynomial.C r)), ← Algebra.smul_def,
                    ← TensorProduct.smul_tmul, TensorProduct.smul_tmul',
                    Algebra.smul_def, mul_one]
                  rw [smul_eq_mul, mul_one]
              _ = 0 := by rw [hr0, zero_smul]
          | zero => simp [TensorProduct.tmul_zero]
          | add x y _ _ hx hy => simp [TensorProduct.tmul_add, hx, hy]
          | smul b y _ hy =>
            have h1 : b • y = b * y := smul_eq_mul b y
            calc (1 : QS.ResidueField) ⊗ₜ[S] (b • y)
                = (1 : QS.ResidueField) ⊗ₜ[S] (b * y) := by rw [h1]
              _ = ((1 : QS.ResidueField) ⊗ₜ[S] y) *
                    ((1 : QS.ResidueField) ⊗ₜ[S] b) := by
                  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm y b]
              _ = 0 := by rw [hy, zero_mul]
        have ha_eq : (1 : QS.ResidueField) ⊗ₜ[S] a =
            ∑ t ∈ l.support, (algebraMap S QS.ResidueField (P t)) •
              ((1 : QS.ResidueField) ⊗ₜ[S] tA t) := by
          have h0 : (1 : QS.ResidueField) ⊗ₜ[S] (a - ∑ t ∈ l.support, h (P t) * tA t) = 0 :=
            htmul_I _ hdiff_I
          rw [TensorProduct.tmul_sub, sub_eq_zero] at h0
          rw [h0, TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          change (1 : QS.ResidueField) ⊗ₜ[S] (algebraMap S A (P t) * tA t) = _
          rw [← Algebra.smul_def, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul',
            Algebra.smul_def, mul_one]
          rw [smul_eq_mul, mul_one]
        rw [ha_eq]
        refine Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
      have hca : c ⊗ₜ[S] a = c • ((1 : QS.ResidueField) ⊗ₜ[S] a) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hca]
      exact Submodule.smul_mem _ c h1a
    | add z₁ z₂ hz₁ hz₂ => exact Submodule.add_mem _ hz₁ hz₂
  let eFib := PrimeSpectrum.preimageHomeomorphFiber S A ⟨QS, inferInstance⟩
  let qPt : PrimeSpectrum A := ⟨Q, inferInstance⟩
  let Q_F : Ideal (QS.Fiber A) := (eFib ⟨qPt, rfl⟩).asIdeal
  have _ : Q_F.IsPrime := (eFib ⟨qPt, rfl⟩).isPrime
  have hQ_F : Q_F.comap Algebra.TensorProduct.includeRight.toRingHom = Q :=
    congrArg (fun p : PrimeSpectrum A ↦ p.asIdeal)
      (congrArg Subtype.val (eFib.symm_apply_apply ⟨qPt, rfl⟩))
  have _ : Algebra.QuasiFinite QS.ResidueField (QS.Fiber A) := inferInstance
  have _ : Algebra.QuasiFiniteAt QS.ResidueField Q_F := inferInstance
  have _ : Algebra.QuasiFiniteAt S Q :=
    Algebra.QuasiFiniteAt.of_quasiFiniteAt_residueField QS Q Q_F hQ_F
  obtain ⟨S', hS'_fg, r, hrQ, hbij⟩ :=
    Algebra.QuasiFiniteAt.exists_fg_and_exists_notMem_and_awayMap_bijective (R := S) Q
  have _ : Module.Finite S S' := ⟨(Submodule.fg_top _).mpr hS'_fg⟩
  have _ : Algebra.IsIntegral S S' := Algebra.IsIntegral.of_finite S S'
  have _ : IsDomain S' := inferInstance
  have hSS'_inj : Function.Injective (algebraMap S S') := by
    intro a b hab
    exact hh_inj (congrArg Subtype.val hab)
  have _ : FaithfulSMul S S' := (faithfulSMul_iff_algebraMap_injective S S').mpr hSS'_inj
  have _ : Algebra.HasGoingDown S S' := inferInstance
  have hm_eq : (m : Cardinal) = Algebra.trdeg K (FractionRing A) :=
    trdeg_fractionRing_eq_of_awayMap_bijective K m hh_inj S' r
      (fun h0 ↦ hrQ (h0 ▸ Q.zero_mem)) hbij
  let mS : Ideal S := Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R)
  have hQS_ne_mS : QS ≠ mS :=
    not_comap_eq_map_maximalIdeal_of_trdeg_lt h rfl (hm_eq.symm ▸ hQ_tr)
  have hex_f₀ : ∃ f₀ ∈ QS, f₀ ∉ mS := by
    by_contra hnot
    push Not at hnot
    have hle1 : QS ≤ mS := fun s hs ↦ hnot s hs
    have hle2 : mS ≤ QS := by
      rw [Ideal.map_le_iff_le_comap, hQS_R]
    exact hQS_ne_mS (le_antisymm hle1 hle2)
  obtain ⟨f₀, hf₀_Q, hf₀_nmem⟩ := hex_f₀
  obtain ⟨gP, hgP_Q, hgP_irr, αP, hαP⟩ :=
    mvPolynomial_primitive_gauss_factor K hQS_R hf₀_Q hf₀_nmem
  let gPK : MvPolynomial (Fin m) K := MvPolynomial.map R.subtype gP
  have hgPK_prime : Prime gPK := UniqueFactorizationMonoid.irreducible_iff_prime.mp hgP_irr
  have hspan_K_prime : (Ideal.span {gPK}).IsPrime :=
    Ideal.span_singleton_prime hgPK_prime.ne_zero |>.mpr hgPK_prime
  let P_S : Ideal S := Ideal.span {gP}
  have hPS_eq_comap : P_S = (Ideal.span {gPK}).comap (MvPolynomial.map R.subtype) := by
    apply le_antisymm
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      change MvPolynomial.map R.subtype gP ∈ Ideal.span {gPK}
      exact Ideal.subset_span rfl
    · intro x hx
      rw [Ideal.mem_comap, Ideal.mem_span_singleton] at hx
      obtain ⟨u, hu⟩ := hx
      by_cases hx0 : x = 0
      · subst hx0; exact P_S.zero_mem
      have hxK0 : MvPolynomial.map R.subtype x ≠ 0 := fun h0 ↦
        hx0 ((MvPolynomial.map_injective R.subtype Subtype.coe_injective)
          (h0.trans (map_zero _).symm))
      have hu0 : u ≠ 0 := fun h0 ↦ hxK0 (by rw [hu, h0, mul_zero])
      obtain ⟨c, u₀, hc0, hu_eq, β₀, hu₀β⟩ :=
        mvPolynomial_primitive_of_ne_zero_over_field K hu0
      have hcR : c ∈ R := by
        by_contra hc_nmem
        have hc_inv : c⁻¹ ∈ R := (ValuationSubring.mem_or_inv_mem R c).resolve_left hc_nmem
        let r_inv : R := ⟨c⁻¹, hc_inv⟩
        have hr_inv_mem : r_inv ∈ IsLocalRing.maximalIdeal R := by
          refine (IsLocalRing.mem_maximalIdeal r_inv).mpr fun hunit ↦ ?_
          obtain ⟨v, hv⟩ := hunit
          have hmulK : ((v : R) : K) * (((v⁻¹ : Rˣ) : R) : K) = 1 :=
            congrArg (fun z : R ↦ (z : K)) (Units.mul_inv v)
          have hv_eq : ((v : R) : K) = c⁻¹ := congrArg Subtype.val hv
          rw [hv_eq] at hmulK
          have hc_eq : c = (((v⁻¹ : Rˣ) : R) : K) := by
            calc c = c * (c⁻¹ * (((v⁻¹ : Rˣ) : R) : K)) := by rw [hmulK, mul_one]
              _ = (c * c⁻¹) * (((v⁻¹ : Rˣ) : R) : K) := by ring
              _ = (((v⁻¹ : Rˣ) : R) : K) := by rw [mul_inv_cancel₀ hc0, one_mul]
          exact hc_nmem (hc_eq ▸ ((v⁻¹ : Rˣ) : R).2)
        have hS_eq : u₀ * gP = MvPolynomial.C r_inv * x := by
          apply MvPolynomial.map_injective R.subtype Subtype.coe_injective
          rw [map_mul, map_mul, MvPolynomial.map_C]
          change MvPolynomial.map R.subtype u₀ * gPK =
            MvPolynomial.C c⁻¹ * (MvPolynomial.map R.subtype x)
          have hcc : MvPolynomial.C c⁻¹ * MvPolynomial.C c = (1 : MvPolynomial (Fin m) K) := by
            rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
          rw [hu, hu_eq]
          calc MvPolynomial.map R.subtype u₀ * gPK
              = (MvPolynomial.C c⁻¹ * MvPolynomial.C c) *
                  (MvPolynomial.map R.subtype u₀ * gPK) := by rw [hcc, one_mul]
            _ = MvPolynomial.C c⁻¹ * (gPK * (MvPolynomial.C c *
                  MvPolynomial.map R.subtype u₀)) := by ring
        have hres0 : MvPolynomial.map (IsLocalRing.residue R) u₀ *
            MvPolynomial.map (IsLocalRing.residue R) gP = 0 := by
          rw [← map_mul, hS_eq, map_mul, MvPolynomial.map_C,
            (IsLocalRing.residue_eq_zero_iff r_inv).mpr hr_inv_mem, map_zero, zero_mul]
        have hu₀_ne : MvPolynomial.map (IsLocalRing.residue R) u₀ ≠ 0 := fun h0 ↦ by
          have h1 := congrArg (fun f : MvPolynomial (Fin m) κ ↦ f.coeff β₀) h0
          rw [MvPolynomial.coeff_map, hu₀β, map_one, AddMonoidAlgebra.coeff_zero] at h1
          exact one_ne_zero h1
        have hgP_ne : MvPolynomial.map (IsLocalRing.residue R) gP ≠ 0 := fun h0 ↦ by
          have h1 := congrArg (fun f : MvPolynomial (Fin m) κ ↦ f.coeff αP) h0
          rw [MvPolynomial.coeff_map, hαP, map_one, AddMonoidAlgebra.coeff_zero] at h1
          exact one_ne_zero h1
        exact (mul_eq_zero.mp hres0).elim hu₀_ne hgP_ne
      have hx_S : x = MvPolynomial.C ⟨c, hcR⟩ * u₀ * gP := by
        apply MvPolynomial.map_injective R.subtype Subtype.coe_injective
        rw [map_mul, map_mul, MvPolynomial.map_C]
        change MvPolynomial.map R.subtype x =
          MvPolynomial.C c * MvPolynomial.map R.subtype u₀ * gPK
        rw [hu, hu_eq, mul_comm gPK _]
      rw [hx_S, Ideal.mem_span_singleton]
      exact ⟨MvPolynomial.C ⟨c, hcR⟩ * u₀, by ring⟩
  have hPS_prime : P_S.IsPrime := by
    rw [hPS_eq_comap]
    exact Ideal.IsPrime.comap (MvPolynomial.map R.subtype)
  have hPS_le : P_S ≤ QS := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hgP_Q)
  have hPS_ne_bot : P_S ≠ ⊥ := by
    intro h0
    have hg0 : gP ∈ (⊥ : Ideal S) := h0 ▸ Ideal.subset_span rfl
    rw [Ideal.mem_bot] at hg0
    have h1 := congrArg (fun f : S ↦ f.coeff αP) hg0
    rw [hαP, AddMonoidAlgebra.coeff_zero] at h1
    exact one_ne_zero h1
  have hPS_R : P_S.comap (algebraMap R S) = ⊥ := by
    rw [eq_bot_iff]
    intro r hr
    rw [Ideal.mem_comap, hPS_eq_comap, Ideal.mem_comap, Ideal.mem_span_singleton] at hr
    obtain ⟨u, hu⟩ := hr
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.map_C] at hu
    by_contra hr0
    rw [Ideal.mem_bot] at hr0
    have hrK : (r : K) ≠ 0 := Subtype.coe_ne_coe.mpr hr0
    have hunit : IsUnit (MvPolynomial.C (σ := Fin m) (r : K)) :=
      (isUnit_iff_ne_zero.mpr hrK).map MvPolynomial.C
    have hu_unit : IsUnit gPK := isUnit_of_dvd_unit ⟨u, hu⟩ hunit
    exact hgP_irr.not_isUnit hu_unit
  let Q' : Ideal S' := Q.comap S'.val.toRingHom
  have _ : Q'.IsPrime := Ideal.IsPrime.comap S'.val.toRingHom
  have _ : Q'.LiesOver QS := ⟨rfl⟩
  obtain ⟨P', hP'Q', hP'_prime, hP'_over⟩ :=
    Q'.exists_ideal_le_liesOver_of_le (p := P_S) (q := QS) hPS_le
  obtain ⟨P, hP_prime, hP_le_Q, hP_S'⟩ :=
    exists_prime_comap_eq_of_localizationAway_bijective S'.val.toRingHom r Q hrQ hbij
      P' hP'_prime hP'Q'
  have hP_ne_bot : P ≠ ⊥ := by
    intro h0
    have hP'_bot : P' = ⊥ := eq_bot_iff.mpr fun s' hs' ↦ by
      have hmem : s'.1 ∈ P := Ideal.mem_comap.mp (by rw [hP_S']; exact hs')
      rw [h0, Ideal.mem_bot] at hmem
      exact Ideal.mem_bot.mpr (Subtype.ext hmem)
    have hPS_bot : P_S = ⊥ := eq_bot_iff.mpr fun s hs ↦ by
      have hmem : algebraMap S S' s ∈ P' := hP'_over.over.le hs
      rw [hP'_bot, Ideal.mem_bot] at hmem
      exact Ideal.mem_bot.mpr (hSS'_inj (hmem.trans (map_zero _).symm))
    exact hPS_ne_bot hPS_bot
  have hP_R : P.comap (algebraMap R A) = ⊥ :=
    comap_eq_bot_of_liesOver S' P P_S P' hP'_over hP_S' hPS_R
  have hP_lt_Q : P < Q := by
    refine lt_of_le_of_ne hP_le_Q fun hPQ ↦ ?_
    have hm_ne_bot : IsLocalRing.maximalIdeal R ≠ ⊥ := by
      obtain ⟨ϖ, hϖ0, hϖ1⟩ := NormedField.exists_norm_lt_one K
      intro hm0
      have hϖR : ϖ ∈ R := hϖ1.le
      have hϖ_nu : ¬IsUnit (⟨ϖ, hϖR⟩ : R) := by
        rintro ⟨u, hu⟩
        have huK : (u : R).1 = ϖ := congrArg (fun z : R ↦ (z : K)) hu
        have hu1 : ((u⁻¹ : Rˣ) : R).1 * ϖ = 1 := by
          rw [← huK]
          exact congrArg (fun z : R ↦ (z : K)) (Units.inv_mul u)
        have hnorm1 : ‖((u⁻¹ : Rˣ) : R).1‖ * ‖ϖ‖ = 1 := by
          rw [← norm_mul, hu1, norm_one]
        have hle1 : ‖((u⁻¹ : Rˣ) : R).1‖ ≤ 1 := ((u⁻¹ : Rˣ) : R).2
        nlinarith [norm_nonneg ((u⁻¹ : Rˣ) : R).1]
      have hmem : (⟨ϖ, hϖR⟩ : R) ∈ IsLocalRing.maximalIdeal R :=
        (IsLocalRing.mem_maximalIdeal _).mpr hϖ_nu
      rw [hm0, Ideal.mem_bot] at hmem
      exact (norm_pos_iff.mp hϖ0) (congrArg Subtype.val hmem)
    exact hm_ne_bot (hQ_R.symm.trans (hPQ ▸ hP_R))
  exact ⟨P, hP_prime, hP_ne_bot, hP_lt_Q, hP_R⟩

end CommAlgSlice

section ClosedImmersionBerkovich

/-- A closed immersion of `K`-schemes induces a closed topological embedding on Berkovich
analytifications. -/
theorem IsClosedImmersion.isClosedEmbedding_berkovichMap {K : Type u} [NormedField K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))] [IsClosedImmersion φ] :
    Topology.IsClosedEmbedding (φ.berkovichMap K) := by
  refine { toIsEmbedding := ⟨⟨?_⟩, ?_⟩, isClosed_range := ?_ }
  · refine le_antisymm ((φ.berkovichMap K).continuous.le_induced) ?_
    intro S hS
    change TopologicalSpace.GenerateOpen _ S at hS
    induction hS with
    | basic S hS =>
      rcases hS with ⟨V, rfl⟩ | ⟨V, g, W, hW, rfl⟩
      · rw [isOpen_induced_iff]
        obtain ⟨U, hU_open, hU_eq⟩ := φ.isClosedEmbedding.isInducing.isOpen_iff.mp V.isOpen
        refine ⟨{p : X.BerkovichAnalytification K | p.point ∈ U},
          Scheme.BerkovichAnalytification.isOpen_preimage_point ⟨U, hU_open⟩, ?_⟩
        ext q
        change φ q.point ∈ U ↔ q.point ∈ (V : Set Y)
        rw [← Set.mem_preimage, hU_eq]
      · refine (@isOpen_iff_forall_mem_open (Y.BerkovichAnalytification K)
          (TopologicalSpace.induced (φ.berkovichMap K) inferInstance) _).mpr fun q₀ hq₀ ↦ ?_
        obtain ⟨U₀, hU₀_open, hU₀_eq⟩ :=
          φ.isClosedEmbedding.isInducing.isOpen_iff.mp V.isOpen
        have hφq₀ : φ q₀.point ∈ U₀ := by
          have hq₀' : q₀.point ∈ (V : Set Y) := hq₀.1
          rwa [← hU₀_eq] at hq₀'
        obtain ⟨_, ⟨U, hU_aff, rfl⟩, hq₀U, hUU₀⟩ :=
          X.isBasis_affineOpens.exists_subset_of_mem_open hφq₀ hU₀_open
        have hpre_le : φ ⁻¹ᵁ U ≤ V := by
          intro y hy
          change y ∈ (V : Set Y)
          rw [← hU₀_eq]
          exact hUU₀ hy
        let g' : Γ(Y, φ ⁻¹ᵁ U) := Y.presheaf.map (homOfLE hpre_le).op g
        obtain ⟨f, hf⟩ := φ.app_surjective U hU_aff g'
        refine ⟨φ.berkovichMap K ⁻¹' {p | p.point ∈ U ∧ X.evalNorm K U f p ∈ W},
          fun q hq ↦ ?_,
          isOpen_induced_iff.mpr ⟨{p | p.point ∈ U ∧ X.evalNorm K U f p ∈ W},
            TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨U, f, W, hW, rfl⟩),
            rfl⟩, ?_⟩
        · change φ q.point ∈ U ∧ X.evalNorm K U f (φ.berkovichMap K q) ∈ W at hq
          refine ⟨hpre_le hq.1, ?_⟩
          rw [Scheme.evalNorm_berkovichMap, hf] at hq
          dsimp only [g'] at hq
          rw [Y.evalNorm_res hpre_le g hq.1] at hq
          exact hq.2
        · change φ q₀.point ∈ U ∧ X.evalNorm K U f (φ.berkovichMap K q₀) ∈ W
          refine ⟨hq₀U, ?_⟩
          rw [Scheme.evalNorm_berkovichMap, hf]
          dsimp only [g']
          rw [Y.evalNorm_res hpre_le g hq₀U]
          exact hq₀.2
    | univ => exact @isOpen_univ _ (TopologicalSpace.induced (φ.berkovichMap K) inferInstance)
    | inter _ _ _ _ ih1 ih2 =>
      exact @IsOpen.inter _ (TopologicalSpace.induced (φ.berkovichMap K) inferInstance) _ _ ih1 ih2
    | sUnion _ _ ih =>
      exact @isOpen_sUnion _ (TopologicalSpace.induced (φ.berkovichMap K) inferInstance) _ ih
  · intro q₁ q₂ hq
    have hpt : q₁.point = q₂.point :=
      φ.isClosedEmbedding.injective (congrArg Scheme.BerkovichAnalytification.point hq)
    rcases q₁ with ⟨p₁, s₁, hu₁, he₁⟩
    rcases q₂ with ⟨p₂, s₂, hu₂, he₂⟩
    dsimp only at hpt
    subst hpt
    refine Scheme.BerkovichAnalytification.ext rfl fun a ↦ ?_
    have hbij := (ConcreteCategory.isIso_iff_bijective (φ.residueFieldMap p₁)).mp inferInstance
    obtain ⟨b, rfl⟩ := hbij.2 a
    have hsn_eq : ∀ {p : X} {sn₁ sn₂ : MulRingSeminorm (X.residueField p)}
        {hu₁' hu₂' he₁' he₂'},
        (⟨p, sn₁, hu₁', he₁'⟩ : X.BerkovichAnalytification K) =
          ⟨p, sn₂, hu₂', he₂'⟩ →
        sn₁ = sn₂ := by
      intro p sn₁ sn₂ hu₁' hu₂' he₁' he₂' h
      injection h
    have hsn := hsn_eq hq
    exact congrArg (fun f : MulRingSeminorm (X.residueField (φ p₁)) ↦ f b) hsn
  · have hrange : Set.range (φ.berkovichMap K) =
        {p : X.BerkovichAnalytification K | p.point ∈ Set.range φ} := by
      ext p
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨q.point, rfl⟩
      · rintro ⟨y, hy⟩
        rcases p with ⟨xp, sp, hu, he⟩
        dsimp only at hy
        subst hy
        let e := asIso (φ.residueFieldMap y)
        let q : Y.BerkovichAnalytification K :=
          { point := y
            seminorm := sp.comp e.inv.hom
            isUltrametric := hu.comp e.inv.hom
            extends_norm := fun c ↦ by
              have hc : e.inv.hom (Y.residueFieldFromBase K y c) =
                  X.residueFieldFromBase K (φ y) c := by
                apply ((ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance).1
                change (e.inv ≫ e.hom) (Y.residueFieldFromBase K y c) =
                  e.hom (X.residueFieldFromBase K (φ y) c)
                rw [Iso.inv_hom_id]
                exact (Scheme.residueFieldFromBase_naturality K (X := X) φ y c).symm
              change sp (e.inv.hom (Y.residueFieldFromBase K y c)) = ‖c‖
              rw [hc, he c] }
        refine ⟨q, Scheme.BerkovichAnalytification.ext rfl fun b ↦ ?_⟩
        change sp (e.inv.hom (e.hom.hom b)) = sp b
        change sp ((e.hom ≫ e.inv) b) = sp b
        rw [Iso.hom_inv_id]
        rfl
    rw [hrange]
    exact φ.isClosedEmbedding.isClosed_range.preimage
      Scheme.BerkovichAnalytification.continuous_point

/-- Compactness of Berkovich analytification is inherited by closed subschemes. -/
theorem IsClosedImmersion.compactSpace_berkovich {K : Type u} [NormedField K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [CompactSpace (X.BerkovichAnalytification K)]
    (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))] [IsClosedImmersion φ] :
    CompactSpace (Y.BerkovichAnalytification K) :=
  (IsClosedImmersion.isClosedEmbedding_berkovichMap (K := K) φ).isCompact_preimage
    isCompact_univ |> fun hc ↦ ⟨by simpa using hc⟩

end ClosedImmersionBerkovich

end AlgebraicGeometry
