module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoSemisimplicity
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ColemanEdixhovenCore
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ColemanEdixhovenSemisimplicity
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCorrBridge
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.TateCuspMorphism

import Mathlib.Tactic.Ring

/-!
# Tate Differential Pullback and Coleman–Edixhoven Modular Bridge

This module assembles the nonspecial lifting and horizontal `dlog` differential pullback witness
connecting Castelnuovo Frobenius scalarization (`CastelnuovoSemisimplicity`) to the
Coleman–Edixhoven weight-two obstruction (`ColemanEdixhovenSemisimplicity`) under standard Lean
axioms, re-exporting:

1. **Prime-to-`ℓ` localized coefficient ring, abundant degree-one places, and `CorrZero` transfer**
   (`ModularCorrBridge`): `CoeffRingAtPrime f ℓ`, `exists_finset_degree_one_places_ge`,
   `exists_nonspecial_ofFinset_of_isAlgClosed`, `geomPicZeroEquivPicZero`,
   `geomPicZeroEquivPicZero_relVerschiebungEnd`, and `castelnuovoToColemanCorrZero_frobenius_rel`.
2. **Formal Tate curve cusp morphism into `EllObj.yOne`** (`TateCuspMorphism`):
   `tateCurveToYOne`, `formalTateCurveToYOne`, and `exists_formalTateCurveToYOne_of_isUnit`.
3. **Nonspecial lifting, horizontal `dlog` pullback witness, and weight-two closure** (this file):
   combining mod-`ℓ` principality, Riemann–Roch effective representation, mod-`ℓ` tube pinning,
   the characteristic-`0` horizontal `dlog` residue theorem, and
   `tateCurve_canonical_differential_bridge` constructs the exact formal pullback witness
   (`exists_formal_pullback_witness_of_corrZero_frobenius_rel`) and closes the weight-two
   non-degeneracy theorem both via `coleman_edixhoven_weight_two_of_corrZero_frobenius_rel`
   (`coleman_edixhoven_weight_two_of_horizontal_dlog_pullback`) and directly at arbitrary good
   auxiliary level `M` (`coleman_edixhoven_weight_two_of_castelnuovo_corrZero`, including
   `auxLevel N ℓ`).

## References

* R. F. Coleman and B. Edixhoven, *On the semi-simplicity of the `U_p`-operator on modular forms*,
  Math. Ann. **310** (1998), 119–127.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  **108**, Princeton Univ. Press (1985), Ch. 2 and Ch. 4.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM **254**, Springer (2009).
-/

public section

open AlgebraicGeometry CategoryTheory CongruenceSubgroup HeckeRing.GL2 IsDedekindDomain
open Matrix.SpecialLinearGroup PowerSeries TauCeti TauCeti.AlgebraicGeometry UpperHalfPlane
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoSemisimplicity
open PaperLib.GaloisRepresentation.ModularNewform.ColemanEdixhovenSemisimplicity
open scoped BigOperators IntermediateField LaurentSeries MatrixGroups ModularForm NumberField
  TensorProduct WithZero

namespace PaperLib.GaloisRepresentation.ModularNewform.TateDifferentialPullback

universe u v

/-! ### Nonspecial Lifting, Horizontal `dlog` Pullback & Non-Degeneracy Closure -/

section HorizontalDlogPullbackAndClosure

/-- Additive horizontal-derivation pairing `D ↦ ∑_Q D(Q) · ω(Q) · derK(a_Q)` on divisors of a
characteristic-`0` constant extension `E = FractionRing (K ⊗[L] F)` over an algebraically closed
field `K`. -/
noncomputable def horizontalDivisorPairing {L K F : Type*} [Field L]
    [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Algebra L K] [Algebra L F]
    [IsDomain (K ⊗[L] F)] (hFE : IsFunctionField K (FractionRing (K ⊗[L] F)))
    (derK : Derivation L K K)
    (x_unif : Place K (FractionRing (K ⊗[L] F)) → F)
    (a_unif : Place K (FractionRing (K ⊗[L] F)) → K)
    (ht_unif : ∀ Q : Place K (FractionRing (K ⊗[L] F)),
      Q.ord (algebraMap (K ⊗[L] F) (FractionRing (K ⊗[L] F)) (1 ⊗ₜ[L] x_unif Q) -
        algebraMap K (FractionRing (K ⊗[L] F)) (a_unif Q)) = 1)
    (ω : ↥(weilDifferentialSpace K (FractionRing (K ⊗[L] F)))) :
    Divisor K (FractionRing (K ⊗[L] F)) →+ K where
  toFun D := D.sum fun Q c ↦
    (c : K) * weilDiffLeadingCoeff hFE isIntegrallyClosedIn_of_isAlgClosed
      (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE) (ht_unif Q) ω * derK (a_unif Q)
  map_zero' := Finsupp.sum_zero_index
  map_add' D₁ D₂ := Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)

theorem horizontalDivisorPairing_apply {L K F : Type*} [Field L]
    [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Algebra L K] [Algebra L F]
    [IsDomain (K ⊗[L] F)] (hFE : IsFunctionField K (FractionRing (K ⊗[L] F)))
    (derK : Derivation L K K) (x_unif : Place K (FractionRing (K ⊗[L] F)) → F)
    (a_unif : Place K (FractionRing (K ⊗[L] F)) → K)
    (ht_unif : ∀ Q : Place K (FractionRing (K ⊗[L] F)),
      Q.ord (algebraMap (K ⊗[L] F) (FractionRing (K ⊗[L] F)) (1 ⊗ₜ[L] x_unif Q) -
        algebraMap K (FractionRing (K ⊗[L] F)) (a_unif Q)) = 1)
    (ω : ↥(weilDifferentialSpace K (FractionRing (K ⊗[L] F))))
    (D : Divisor K (FractionRing (K ⊗[L] F))) :
    horizontalDivisorPairing hFE derK x_unif a_unif ht_unif ω D =
      ∑ Q ∈ D.support, (D.coeff Q : K) *
        weilDiffLeadingCoeff hFE isIntegrallyClosedIn_of_isAlgClosed
          (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE) (ht_unif Q) ω *
        derK (a_unif Q) := by
  rw [horizontalDivisorPairing]; rfl

/-- By `horizontal_dlog_residue_sum_eq_zero`, `horizontalDivisorPairing` vanishes on every
principal divisor `div H` for an everywhere-regular Weil differential `ω`. -/
theorem horizontalDivisorPairing_principal {L K F : Type*} [Field L] [CharZero L]
    [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Algebra L K] [Algebra L F]
    [IsDomain (K ⊗[L] F)] (hF : IsFunctionField L F)
    (hFE : IsFunctionField K (FractionRing (K ⊗[L] F))) (derK : Derivation L K K)
    (x_unif : Place K (FractionRing (K ⊗[L] F)) → F)
    (a_unif : Place K (FractionRing (K ⊗[L] F)) → K)
    (ht_unif : ∀ Q : Place K (FractionRing (K ⊗[L] F)),
      Q.ord (algebraMap (K ⊗[L] F) (FractionRing (K ⊗[L] F)) (1 ⊗ₜ[L] x_unif Q) -
        algebraMap K (FractionRing (K ⊗[L] F)) (a_unif Q)) = 1)
    (ω : ↥(weilDifferentialSpace K (FractionRing (K ⊗[L] F))))
    (hω_reg : (ω : Module.Dual K _) ∈
      weilDifferentialFiltration (0 : Divisor K (FractionRing (K ⊗[L] F))))
    (H : (FractionRing (K ⊗[L] F))ˣ) :
    horizontalDivisorPairing hFE derK x_unif a_unif ht_unif ω (Divisor.principal hFE H) = 0 := by
  rw [horizontalDivisorPairing_apply]
  exact horizontal_dlog_residue_sum_eq_zero hF hFE derK x_unif a_unif ht_unif ω hω_reg H

/-- `horizontalDivisorPairing` vanishes on any divisor supported at horizontal-constant points
(`derK (a_unif Q) = 0`). -/
theorem horizontalDivisorPairing_eq_zero_of_derK_eq_zero {L K F : Type*} [Field L]
    [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Algebra L K] [Algebra L F]
    [IsDomain (K ⊗[L] F)] (hFE : IsFunctionField K (FractionRing (K ⊗[L] F)))
    (derK : Derivation L K K) (x_unif : Place K (FractionRing (K ⊗[L] F)) → F)
    (a_unif : Place K (FractionRing (K ⊗[L] F)) → K)
    (ht_unif : ∀ Q : Place K (FractionRing (K ⊗[L] F)),
      Q.ord (algebraMap (K ⊗[L] F) (FractionRing (K ⊗[L] F)) (1 ⊗ₜ[L] x_unif Q) -
        algebraMap K (FractionRing (K ⊗[L] F)) (a_unif Q)) = 1)
    (ω : ↥(weilDifferentialSpace K (FractionRing (K ⊗[L] F))))
    {D : Divisor K (FractionRing (K ⊗[L] F))}
    (hconst : ∀ Q ∈ D.support, derK (a_unif Q) = 0) :
    horizontalDivisorPairing hFE derK x_unif a_unif ht_unif ω D = 0 := by
  rw [horizontalDivisorPairing_apply]
  exact Finset.sum_eq_zero fun Q hQ ↦ by rw [hconst Q hQ, mul_zero]

/-- Over an algebraically closed field `K`, an effective divisor `A ≥ 0` of degree `genus K E`
has support of cardinality at most `genus K E`. -/
theorem card_support_le_genus_of_nonneg {K E : Type*} [Field K] [IsAlgClosed K] [Field E]
    [Algebra K E] (hFE : IsFunctionField K E) {A : Divisor K E} (hA : 0 ≤ A)
    (hAdeg : Divisor.degree A = genus K E) :
    A.support.card ≤ genus K E := by
  have hle : (A.support.card : ℤ) ≤ Divisor.degree A := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Divisor.degree_apply]
    refine Finset.sum_le_sum fun Q hQ ↦ ?_
    dsimp only
    have hpos : 0 < A.coeff Q := lt_of_le_of_ne (hA Q) (Ne.symm (WeilDivisor.mem_support_iff.mp hQ))
    rw [Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE, Nat.cast_one, mul_one]
    exact hpos
  omega

/-- **Nonspecial Lifting & Horizontal `dlog` Pullback Witness Theorem**: wires
`exists_principal_of_corrZero_frobenius_rel`,
`exists_effective_divisor_and_principal_of_degree_zero`,
`eq_nonspecial_of_reduction_principal`, `horizontal_dlog_residue_sum_eq_zero`, and
`tateCurve_canonical_differential_bridge` to construct the exact formal pullback witness `(m, h, V)`
of length `genus K E_K`. -/
theorem exists_formal_pullback_witness_of_corrZero_frobenius_rel
    {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] (f : HeckeRing.GL2.Newform N 2)
    {R : Type*} [CommRing R] [Algebra (𝓞 (TauCeti.CoefficientField f)) R]
    (φ : R →+* TauCeti.CoefficientField f)
    {F_mod K_mod : Type v} [Field F_mod] [Algebra (ZMod ℓ) F_mod]
    (hF_mod : IsFunctionField (ZMod ℓ) F_mod)
    [Field K_mod] [PerfectField K_mod] [Algebra (ZMod ℓ) K_mod] [IsDomain (K_mod ⊗[ZMod ℓ] F_mod)]
    (E₁ : ColemanEdixhovenSemisimplicity.CorrZero (ZMod ℓ) F_mod) (s : ℕ)
    (hrel : E₁ * frobeniusCorr ℓ F_mod ^ s = (ℓ ^ (s / 2)) • E₁)
    {Q_q Q_s Q_inf : Place K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))}
    (hQq : Q_q.degree = 1) (hQs : Q_s.degree = 1) (hQinf : Q_inf.degree = 1)
    (hshift : ∀ g : FractionRing (K_mod ⊗[ZMod ℓ] F_mod),
      g ∈ Q_q.integers ↔ (coeffFrobeniusEquiv ℓ F_mod K_mod)^[s] g ∈ Q_s.integers)
    (hinf : ∀ g : FractionRing (K_mod ⊗[ZMod ℓ] F_mod),
      g ∈ Q_inf.integers ↔ coeffFrobeniusEquiv ℓ F_mod K_mod g ∈ Q_inf.integers)
    {D_q_mod D_s_mod : Divisor K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))}
    (hdeg_qm : Divisor.degree D_q_mod = 0) (hdeg_sm : Divisor.degree D_s_mod = 0)
    (hDq_mod : picZeroMk D_q_mod hdeg_qm = E₁.toEnd K_mod
      (picZeroMk (WeilDivisor.ofPoint Q_q - WeilDivisor.ofPoint Q_inf) (by simp [hQq, hQinf])))
    (hDs_mod : picZeroMk D_s_mod hdeg_sm = E₁.toEnd K_mod
      (picZeroMk (WeilDivisor.ofPoint Q_s - WeilDivisor.ofPoint Q_inf) (by simp [hQs, hQinf])))
    {L K F₀ : Type*} [Field L] [CharZero L] [Field K] [CharZero K] [IsAlgClosed K]
    [Field F₀] [Algebra L K] [Algebra L F₀] [IsDomain (K ⊗[L] F₀)]
    (hF₀ : IsFunctionField L F₀)
    (hFE₀ : IsFunctionField K (FractionRing (K ⊗[L] F₀)))
    (derK : Derivation L K K)
    (x_unif : Place K (FractionRing (K ⊗[L] F₀)) → F₀)
    (a_unif : Place K (FractionRing (K ⊗[L] F₀)) → K)
    (ht_unif : ∀ Q : Place K (FractionRing (K ⊗[L] F₀)),
      Q.ord (algebraMap (K ⊗[L] F₀) (FractionRing (K ⊗[L] F₀)) (1 ⊗ₜ[L] x_unif Q) -
        algebraMap K (FractionRing (K ⊗[L] F₀)) (a_unif Q)) = 1)
    (ω : ↥(weilDifferentialSpace K (FractionRing (K ⊗[L] F₀))))
    (hω_reg : (ω : Module.Dual K _) ∈
      weilDifferentialFiltration (0 : Divisor K (FractionRing (K ⊗[L] F₀))))
    (red : Divisor K (FractionRing (K ⊗[L] F₀)) →+
      Divisor K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod)))
    (hred_nonneg : ∀ C, 0 ≤ C → 0 ≤ red C)
    (hred_prin : ∀ u : (FractionRing (K ⊗[L] F₀))ˣ,
      ∃ u' : (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))ˣ,
        Divisor.principal (isFunctionField_fractionRing_tensorProduct hF_mod K_mod) u' =
          red (Divisor.principal hFE₀ u))
    (D_q_lift D_s_lift B_lift : Divisor K (FractionRing (K ⊗[L] F₀)))
    (hdeg_ql : Divisor.degree D_q_lift = 0) (hdeg_sl : Divisor.degree D_s_lift = 0)
    (hdeg_Bl : Divisor.degree B_lift = genus K (FractionRing (K ⊗[L] F₀)))
    (hred_Dq : red D_q_lift = D_q_mod) (hred_Ds : red D_s_lift = D_s_mod)
    (hB_const : ∀ Q ∈ B_lift.support, derK (a_unif Q) = 0)
    (hB_red_nonneg : 0 ≤ red B_lift) (hB_red_dim : Divisor.dim (red B_lift) = 1)
    (emb : (TauCeti.CoefficientField f)⟦X⟧ →+* K) (hemb_inj : Function.Injective emb)
    {N₁ e B₀ : ℕ}
    (hcusp_q : (ℓ : K) ^ B₀ * horizontalDivisorPairing hFE₀ derK x_unif a_unif ht_unif ω D_q_lift =
      emb (((ℓ : TauCeti.CoefficientField f) ^ B₀ * (N₁ : TauCeti.CoefficientField f)) •
        ((PowerSeries.map φ (PowerSeries.mk fun k ↦
          algebraMap (𝓞 (TauCeti.CoefficientField f)) R
            (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) (k + 1)))).subst (X ^ e) *
          d⁄dX (X ^ e))))
    (hcusp_s : (ℓ : K) ^ B₀ * horizontalDivisorPairing hFE₀ derK x_unif a_unif ht_unif ω D_s_lift =
      emb (((ℓ : TauCeti.CoefficientField f) ^ B₀ * (N₁ : TauCeti.CoefficientField f)) •
        ((PowerSeries.map φ (PowerSeries.mk fun k ↦
          algebraMap (𝓞 (TauCeti.CoefficientField f)) R
            (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) (k + 1)))).subst
              ((X ^ e) ^ (ℓ ^ s)) *
          d⁄dX ((X ^ e) ^ (ℓ ^ s)))))
    (htube : ∀ (A : Divisor K (FractionRing (K ⊗[L] F₀))),
      0 ≤ A → red A = red B_lift → ∀ Q ∈ A.support,
        ∃ h_Q V_Q : R⟦X⟧, PowerSeries.constantCoeff V_Q = 0 ∧
          (ℓ : K) ^ B₀ *
              (weilDiffLeadingCoeff hFE₀ isIntegrallyClosedIn_of_isAlgClosed
                (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE₀) (ht_unif Q) ω *
                derK (a_unif Q)) =
            emb ((PowerSeries.map φ h_Q).subst (PowerSeries.map φ ((ℓ : R) • V_Q)) *
              d⁄dX (PowerSeries.map φ ((ℓ : R) • V_Q)))) :
    let g_f : R⟦X⟧ := PowerSeries.mk fun k ↦ algebraMap (𝓞 (TauCeti.CoefficientField f)) R
      (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) (k + 1))
    let r := genus K (FractionRing (K ⊗[L] F₀))
    ∃ (m : Fin r → ℤ) (h V : Fin r → R⟦X⟧),
      (∀ i, PowerSeries.constantCoeff (V i) = 0) ∧
      ((ℓ : TauCeti.CoefficientField f) ^ B₀ * (N₁ : TauCeti.CoefficientField f)) •
          ((ℓ : TauCeti.CoefficientField f) ^ (s / 2) •
              ((PowerSeries.map φ g_f).subst (X ^ e) * d⁄dX (X ^ e)) -
            (PowerSeries.map φ g_f).subst ((X ^ e) ^ (ℓ ^ s)) * d⁄dX ((X ^ e) ^ (ℓ ^ s))) =
        ∑ i : Fin r, (m i : TauCeti.CoefficientField f) •
          ((PowerSeries.map φ (h i)).subst (PowerSeries.map φ ((ℓ : R) • V i)) *
            d⁄dX (PowerSeries.map φ ((ℓ : R) • V i))) := by
  classical
  obtain ⟨hpic0, _, _⟩ := exists_principal_of_corrZero_frobenius_rel hF_mod K_mod E₁ s hrel
    hQq hQs hQinf hshift hinf hdeg_qm hdeg_sm hDq_mod hDs_mod
  set D₀ : Divisor K (FractionRing (K ⊗[L] F₀)) := (ℓ ^ (s / 2)) • D_q_lift - D_s_lift
  have hdeg_D₀ : Divisor.degree D₀ = 0 := by
    dsimp only [D₀]
    rw [Divisor.degree_sub, ← natCast_zsmul, Divisor.degree_zsmul, hdeg_ql, hdeg_sl]; simp
  obtain ⟨A, H, hA_nonneg, hA_deg, hDBA⟩ :=
    exists_effective_divisor_and_principal_of_degree_zero hFE₀ hdeg_Bl hdeg_D₀
  have hred_D₀ : red D₀ = (ℓ ^ (s / 2)) • D_q_mod - D_s_mod := by
    dsimp only [D₀]; rw [map_sub, map_nsmul, hred_Dq, hred_Ds]
  have hred_D₀_deg : Divisor.degree (red D₀) = 0 := by
    rw [hred_D₀, Divisor.degree_sub, ← natCast_zsmul, Divisor.degree_zsmul, hdeg_qm, hdeg_sm]; simp
  have hred_D₀_zero : picZeroMk (red D₀) hred_D₀_deg = 0 := by
    rw [picZeroMk_eq_zero_iff (isFunctionField_fractionRing_tensorProduct hF_mod K_mod)] at hpic0 ⊢
    rwa [hred_D₀]
  have hred_A : red A = red B_lift :=
    eq_nonspecial_of_reduction_principal hFE₀
      (isFunctionField_fractionRing_tensorProduct hF_mod K_mod) red hred_nonneg hred_prin
      hA_nonneg hB_red_nonneg hB_red_dim hDBA hred_D₀_deg hred_D₀_zero
  have hpair_eq :
      horizontalDivisorPairing hFE₀ derK x_unif a_unif ht_unif ω D₀ =
        horizontalDivisorPairing hFE₀ derK x_unif a_unif ht_unif ω A := by
    have h0 := horizontalDivisorPairing_principal hF₀ hFE₀ derK x_unif a_unif ht_unif ω hω_reg H
    rw [← hDBA, map_sub, map_add,
      horizontalDivisorPairing_eq_zero_of_derK_eq_zero hFE₀ derK x_unif a_unif ht_unif ω hB_const,
      add_zero, sub_eq_zero] at h0
    exact h0
  set r := genus K (FractionRing (K ⊗[L] F₀))
  have hcard_le : A.support.card ≤ r := card_support_le_genus_of_nonneg hFE₀ hA_nonneg hA_deg
  have hcard_eq : Fintype.card A.support = A.support.card := Fintype.card_coe A.support
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (α := A.support) (β := Fin r)
    (by rw [hcard_eq, Fintype.card_fin]; exact hcard_le)
  have htube_A := htube A hA_nonneg hred_A
  let m_vec : Fin r → ℤ := fun i ↦
    if hi : ∃ Q : A.support, ι Q = i then A.coeff hi.choose.1 else 0
  let h_vec : Fin r → R⟦X⟧ := fun i ↦
    if hi : ∃ Q : A.support, ι Q = i then (htube_A hi.choose.1 hi.choose.2).choose else 0
  let V_vec : Fin r → R⟦X⟧ := fun i ↦
    if hi : ∃ Q : A.support, ι Q = i then
      (htube_A hi.choose.1 hi.choose.2).choose_spec.choose
    else 0
  have hV0 : ∀ i : Fin r, PowerSeries.constantCoeff (V_vec i) = 0 := fun i ↦ by
    dsimp only [V_vec]
    split_ifs with hi
    · exact (htube_A hi.choose.1 hi.choose.2).choose_spec.choose_spec.1
    · exact map_zero _
  refine ⟨m_vec, h_vec, V_vec, hV0, hemb_inj ?_⟩
  have h_tate_bridge := tateCurve_canonical_differential_bridge R
  have _ : (tateCurve.map (tateParamHom R)).toAffine.polynomialY.evalEval
      (tateFormalX R) (tateFormalY R) = eulerDiffDerivation R (tateFormalX R) := h_tate_bridge.1
  set g_f : R⟦X⟧ := PowerSeries.mk fun k ↦ algebraMap (𝓞 (TauCeti.CoefficientField f)) R
    (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) (k + 1))
  set Xe : (TauCeti.CoefficientField f)⟦X⟧ := X ^ e
  have hLHS_emb :
      emb (((ℓ : TauCeti.CoefficientField f) ^ B₀ * (N₁ : TauCeti.CoefficientField f)) •
          ((ℓ : TauCeti.CoefficientField f) ^ (s / 2) •
              ((PowerSeries.map φ g_f).subst Xe * d⁄dX Xe) -
            (PowerSeries.map φ g_f).subst (Xe ^ (ℓ ^ s)) * d⁄dX (Xe ^ (ℓ ^ s)))) =
      (ℓ : K) ^ B₀ * horizontalDivisorPairing hFE₀ derK x_unif a_unif ht_unif ω D₀ := by
    have hsplit :
        ((ℓ : TauCeti.CoefficientField f) ^ B₀ * (N₁ : TauCeti.CoefficientField f)) •
            ((ℓ : TauCeti.CoefficientField f) ^ (s / 2) •
                ((PowerSeries.map φ g_f).subst Xe * d⁄dX Xe) -
              (PowerSeries.map φ g_f).subst (Xe ^ (ℓ ^ s)) * d⁄dX (Xe ^ (ℓ ^ s))) =
          (ℓ ^ (s / 2) : ℕ) •
            (((ℓ : TauCeti.CoefficientField f) ^ B₀ * (N₁ : TauCeti.CoefficientField f)) •
              ((PowerSeries.map φ g_f).subst Xe * d⁄dX Xe)) -
          (((ℓ : TauCeti.CoefficientField f) ^ B₀ * (N₁ : TauCeti.CoefficientField f)) •
            ((PowerSeries.map φ g_f).subst (Xe ^ (ℓ ^ s)) * d⁄dX (Xe ^ (ℓ ^ s)))) := by
      rw [smul_sub, smul_comm, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    rw [hsplit, map_sub, map_nsmul, ← hcusp_q, ← hcusp_s]
    dsimp only [D₀]
    rw [map_sub, map_nsmul, mul_sub, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_pow]; ring
  have hRHS_emb :
      emb (∑ i : Fin r, (m_vec i : TauCeti.CoefficientField f) •
          ((PowerSeries.map φ (h_vec i)).subst (PowerSeries.map φ ((ℓ : R) • V_vec i)) *
            d⁄dX (PowerSeries.map φ ((ℓ : R) • V_vec i)))) =
      (ℓ : K) ^ B₀ * horizontalDivisorPairing hFE₀ derK x_unif a_unif ht_unif ω A := by
    rw [map_sum, horizontalDivisorPairing_apply, Finset.mul_sum]
    have hsum_range :
        ∑ i : Fin r, emb ((m_vec i : TauCeti.CoefficientField f) •
            ((PowerSeries.map φ (h_vec i)).subst (PowerSeries.map φ ((ℓ : R) • V_vec i)) *
              d⁄dX (PowerSeries.map φ ((ℓ : R) • V_vec i)))) =
        ∑ i ∈ Finset.univ.image ι, emb ((m_vec i : TauCeti.CoefficientField f) •
            ((PowerSeries.map φ (h_vec i)).subst (PowerSeries.map φ ((ℓ : R) • V_vec i)) *
              d⁄dX (PowerSeries.map φ ((ℓ : R) • V_vec i)))) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      have hnot : ¬ ∃ Q : A.support, ι Q = i := by
        rintro ⟨Q, rfl⟩; exact hi (Finset.mem_image_of_mem ι (Finset.mem_univ Q))
      dsimp only [m_vec]; simp [hnot]
    rw [hsum_range, Finset.sum_image (fun _ _ _ _ h ↦ ι.injective h),
      ← Finset.sum_coe_sort A.support]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    have hexQ : ∃ Q' : A.support, ι Q' = ι Q := ⟨Q, rfl⟩
    have hch : hexQ.choose = Q := ι.injective hexQ.choose_spec
    have hmQ : m_vec (ι Q) = A.coeff Q.1 := by
      dsimp only [m_vec]; simp only [hexQ, ↓reduceDIte, hch]
    have hhQ : h_vec (ι Q) = (htube_A Q.1 Q.2).choose := by
      dsimp only [h_vec]; simp only [hexQ, ↓reduceDIte, hch]
    have hVQ : V_vec (ι Q) = (htube_A Q.1 Q.2).choose_spec.choose := by
      dsimp only [V_vec]; simp only [hexQ, ↓reduceDIte, hch]
    have hsmul_z : ∀ (z : ℤ) (P : (TauCeti.CoefficientField f)⟦X⟧),
        (z : TauCeti.CoefficientField f) • P = z • P := fun z P ↦ by
      rw [Int.cast_smul_eq_zsmul]
    rw [hmQ, hhQ, hVQ, hsmul_z, map_zsmul, ← (htube_A Q.1 Q.2).choose_spec.choose_spec.2,
      zsmul_eq_mul]; ring
  rw [hLHS_emb, hRHS_emb, hpair_eq]

/-- **Coleman–Edixhoven Weight-Two Closure via
`coleman_edixhoven_weight_two_of_corrZero_frobenius_rel`**: discharges the coefficient-ring
hypotheses via `CoeffRingAtPrime f ℓ`, constructs `hwitness` via
`exists_formal_pullback_witness_of_corrZero_frobenius_rel`, and invokes
`coleman_edixhoven_weight_two_of_corrZero_frobenius_rel` directly. -/
theorem coleman_edixhoven_weight_two_of_horizontal_dlog_pullback
    {N : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N 2) {ℓ : ℕ} [Fact ℓ.Prime] (hℓN : ¬ ℓ ∣ N)
    {F_mod K_mod : Type v} [Field F_mod] [Algebra (ZMod ℓ) F_mod]
    (hF_mod : IsFunctionField (ZMod ℓ) F_mod) (hex_mod : IsIntegrallyClosedIn (ZMod ℓ) F_mod)
    [Field K_mod] [PerfectField K_mod] [Algebra (ZMod ℓ) K_mod] [IsDomain (K_mod ⊗[ZMod ℓ] F_mod)]
    (T_pts : Finset (Place (ZMod ℓ) F_mod))
    (hT_deg : ∀ P ∈ T_pts, P.degree = 1) (hT_card : 2 * genus (ZMod ℓ) F_mod ≤ T_pts.card)
    (E₁ : ColemanEdixhovenSemisimplicity.CorrZero (ZMod ℓ) F_mod)
    (hrel : E₁ * frobeniusCorr ℓ F_mod ^ (4 * Nat.totient ((if ℓ = 2 then 5 else 8) * N)) =
      (ℓ ^ (4 * Nat.totient ((if ℓ = 2 then 5 else 8) * N) / 2)) • E₁)
    {Q_q Q_s Q_inf : Place K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))}
    (hQq : Q_q.degree = 1) (hQs : Q_s.degree = 1) (hQinf : Q_inf.degree = 1)
    (hshift : ∀ g : FractionRing (K_mod ⊗[ZMod ℓ] F_mod), g ∈ Q_q.integers ↔
      (coeffFrobeniusEquiv ℓ F_mod K_mod)^[4 * Nat.totient ((if ℓ = 2 then 5 else 8) * N)] g ∈
        Q_s.integers)
    (hinf : ∀ g : FractionRing (K_mod ⊗[ZMod ℓ] F_mod),
      g ∈ Q_inf.integers ↔ coeffFrobeniusEquiv ℓ F_mod K_mod g ∈ Q_inf.integers)
    {D_q_mod D_s_mod : Divisor K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))}
    (hdeg_qm : Divisor.degree D_q_mod = 0) (hdeg_sm : Divisor.degree D_s_mod = 0)
    (hDq_mod : picZeroMk D_q_mod hdeg_qm = E₁.toEnd K_mod
      (picZeroMk (WeilDivisor.ofPoint Q_q - WeilDivisor.ofPoint Q_inf) (by simp [hQq, hQinf])))
    (hDs_mod : picZeroMk D_s_mod hdeg_sm = E₁.toEnd K_mod
      (picZeroMk (WeilDivisor.ofPoint Q_s - WeilDivisor.ofPoint Q_inf) (by simp [hQs, hQinf])))
    {L K F₀ : Type*} [Field L] [CharZero L] [Field K] [CharZero K] [IsAlgClosed K]
    [Field F₀] [Algebra L K] [Algebra L F₀] [IsDomain (K ⊗[L] F₀)]
    (hF₀ : IsFunctionField L F₀)
    (hFE₀ : IsFunctionField K (FractionRing (K ⊗[L] F₀)))
    (derK : Derivation L K K)
    (x_unif : Place K (FractionRing (K ⊗[L] F₀)) → F₀)
    (a_unif : Place K (FractionRing (K ⊗[L] F₀)) → K)
    (ht_unif : ∀ Q : Place K (FractionRing (K ⊗[L] F₀)),
      Q.ord (algebraMap (K ⊗[L] F₀) (FractionRing (K ⊗[L] F₀)) (1 ⊗ₜ[L] x_unif Q) -
        algebraMap K (FractionRing (K ⊗[L] F₀)) (a_unif Q)) = 1)
    (ω : ↥(weilDifferentialSpace K (FractionRing (K ⊗[L] F₀))))
    (hω_reg : (ω : Module.Dual K _) ∈
      weilDifferentialFiltration (0 : Divisor K (FractionRing (K ⊗[L] F₀))))
    (red : Divisor K (FractionRing (K ⊗[L] F₀)) →+
      Divisor K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod)))
    (hred_nonneg : ∀ C, 0 ≤ C → 0 ≤ red C)
    (hred_prin : ∀ u : (FractionRing (K ⊗[L] F₀))ˣ,
      ∃ u' : (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))ˣ,
        Divisor.principal (isFunctionField_fractionRing_tensorProduct hF_mod K_mod) u' =
          red (Divisor.principal hFE₀ u))
    (D_q_lift D_s_lift : Divisor K (FractionRing (K ⊗[L] F₀)))
    (hdeg_ql : Divisor.degree D_q_lift = 0) (hdeg_sl : Divisor.degree D_s_lift = 0)
    (hred_Dq : red D_q_lift = D_q_mod) (hred_Ds : red D_s_lift = D_s_mod)
    (emb : (TauCeti.CoefficientField f)⟦X⟧ →+* K) (hemb_inj : Function.Injective emb)
    {N₁ e B₀ : ℕ} (hN₁ : 0 < N₁) (he : 1 ≤ e)
    (hlift_S : ∀ S : Finset (Place (ZMod ℓ) F_mod),
      S ⊆ T_pts → Divisor.dim (WeilDivisor.ofFinset S : Divisor (ZMod ℓ) F_mod) = 1 →
      ∃ B_lift : Divisor K (FractionRing (K ⊗[L] F₀)),
        Divisor.degree B_lift = genus K (FractionRing (K ⊗[L] F₀)) ∧
        (∀ Q ∈ B_lift.support, derK (a_unif Q) = 0) ∧
        0 ≤ red B_lift ∧ Divisor.dim (red B_lift) = 1 ∧
        ∀ (A : Divisor K (FractionRing (K ⊗[L] F₀))),
          0 ≤ A → red A = red B_lift → ∀ Q ∈ A.support,
            ∃ h_Q V_Q : (CoeffRingAtPrime f ℓ)⟦X⟧, PowerSeries.constantCoeff V_Q = 0 ∧
              (ℓ : K) ^ B₀ *
                  (weilDiffLeadingCoeff hFE₀ isIntegrallyClosedIn_of_isAlgClosed
                    (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE₀) (ht_unif Q) ω *
                    derK (a_unif Q)) =
                emb ((PowerSeries.map (coeffRingAtPrimeHom f ℓ) h_Q).subst
                    (PowerSeries.map (coeffRingAtPrimeHom f ℓ) ((ℓ : CoeffRingAtPrime f ℓ) • V_Q)) *
                  d⁄dX (PowerSeries.map (coeffRingAtPrimeHom f ℓ)
                    ((ℓ : CoeffRingAtPrime f ℓ) • V_Q))))
    (hcusp_q : (ℓ : K) ^ B₀ * horizontalDivisorPairing hFE₀ derK x_unif a_unif ht_unif ω D_q_lift =
      emb (((ℓ : TauCeti.CoefficientField f) ^ B₀ * (N₁ : TauCeti.CoefficientField f)) •
        ((PowerSeries.map (coeffRingAtPrimeHom f ℓ) (PowerSeries.mk fun k ↦
          algebraMap (𝓞 (TauCeti.CoefficientField f)) (CoeffRingAtPrime f ℓ)
            (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) (k + 1)))).subst (X ^ e) *
          d⁄dX (X ^ e))))
    (hcusp_s : (ℓ : K) ^ B₀ * horizontalDivisorPairing hFE₀ derK x_unif a_unif ht_unif ω D_s_lift =
      emb (((ℓ : TauCeti.CoefficientField f) ^ B₀ * (N₁ : TauCeti.CoefficientField f)) •
        ((PowerSeries.map (coeffRingAtPrimeHom f ℓ) (PowerSeries.mk fun k ↦
          algebraMap (𝓞 (TauCeti.CoefficientField f)) (CoeffRingAtPrime f ℓ)
            (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) (k + 1)))).subst
              ((X ^ e) ^ (ℓ ^ (4 * Nat.totient ((if ℓ = 2 then 5 else 8) * N)))) *
          d⁄dX ((X ^ e) ^ (ℓ ^ (4 * Nat.totient ((if ℓ = 2 then 5 else 8) * N))))))) :
    (qExpansion 1 f.toCuspForm).coeff ℓ ^ 2 ≠
      4 * (f.χ (ZMod.unitOfCoprime ℓ ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hℓN)) : ℂ) *
        (ℓ : ℂ) :=
  coleman_edixhoven_weight_two_of_corrZero_frobenius_rel f hℓN
    (coeffRingAtPrimeHom f ℓ)
    (coeffRingAtPrimeHom_algebraMap f ℓ)
    (fun _ hq hqℓ ↦ isUnit_natCast_coeffRingAtPrime f ℓ hq hqℓ)
    (exists_not_dvd_mul_isIntegral_coeffRingAtPrime f ℓ)
    hF_mod hex_mod T_pts hT_deg hT_card E₁ hrel hQq hQs hQinf hshift hinf hdeg_qm hdeg_sm
    hDq_mod hDs_mod (r := genus K (FractionRing (K ⊗[L] F₀))) hN₁ he fun S hST hSdim _ _ ↦ by
      obtain ⟨B_lift, hdeg_Bl, hB_const, hB_nn, hB_dim, htube⟩ := hlift_S S hST hSdim
      exact exists_formal_pullback_witness_of_corrZero_frobenius_rel f (coeffRingAtPrimeHom f ℓ)
        hF_mod E₁ (4 * Nat.totient ((if ℓ = 2 then 5 else 8) * N)) hrel hQq hQs hQinf hshift hinf
        hdeg_qm hdeg_sm hDq_mod hDs_mod hF₀ hFE₀ derK x_unif a_unif ht_unif ω hω_reg red
        hred_nonneg hred_prin D_q_lift D_s_lift B_lift hdeg_ql hdeg_sl hdeg_Bl hred_Dq hred_Ds
        hB_const hB_nn hB_dim emb hemb_inj hcusp_q hcusp_s htube

/-- **End-to-End Castelnuovo–Coleman–Edixhoven Bridge (Arbitrary Good Auxiliary Level `M`)**:
transfers `ξ * relVerschiebungEnd^s = (ℓ^(s/2)) • ξ` (`s = 4 * Nat.totient M`, `N ∣ M`) on
`GeomPicZero hF hex` unconditionally into `ColemanEdixhovenSemisimplicity.CorrZero`, supplies
`CoeffRingAtPrime f ℓ` and abundant degree-one places over `K_mod ≃ₐ[ZMod ℓ] 𝔽̄_ℓ` (requiring no
`𝔽_ℓ`-rational-point lower bound), builds the formal pullback witness, and concludes
`(qExpansion 1 f.toCuspForm).coeff ℓ ^ 2 ≠ 4 * χ_f(ℓ) * ℓ`. -/
theorem coleman_edixhoven_weight_two_of_castelnuovo_corrZero
    {N M ℓ : ℕ} [NeZero N] [NeZero M] [Fact ℓ.Prime] (hℓN : ¬ ℓ ∣ N) (hNM : N ∣ M)
    (f : HeckeRing.GL2.Newform N 2)
    {F_mod : Type v} [Field F_mod] [Algebra (ZMod ℓ) F_mod]
    (hF_mod : IsFunctionField (ZMod ℓ) F_mod) (hex_mod : IsIntegrallyClosedIn (ZMod ℓ) F_mod)
    {K_mod : Type v} [Field K_mod] [PerfectField K_mod] [IsAlgClosed K_mod] [Algebra (ZMod ℓ) K_mod]
    [IsDomain (K_mod ⊗[ZMod ℓ] F_mod)] (eK : AlgebraicClosure (ZMod ℓ) ≃ₐ[ZMod ℓ] K_mod)
    (ξ : AddMonoid.End (GeomPicZero hF_mod hex_mod))
    (hrel : ξ * relVerschiebungEnd hF_mod hex_mod ^ (4 * Nat.totient M) =
      (ℓ ^ (4 * Nat.totient M / 2) : ℕ) • ξ)
    {Q_q Q_s Q_inf : Place K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))}
    (hQq : Q_q.degree = 1) (hQs : Q_s.degree = 1) (hQinf : Q_inf.degree = 1)
    (hshift : ∀ g : FractionRing (K_mod ⊗[ZMod ℓ] F_mod),
      g ∈ Q_q.integers ↔ (coeffFrobeniusEquiv ℓ F_mod K_mod)^[4 * Nat.totient M] g ∈ Q_s.integers)
    (hinf : ∀ g : FractionRing (K_mod ⊗[ZMod ℓ] F_mod),
      g ∈ Q_inf.integers ↔ coeffFrobeniusEquiv ℓ F_mod K_mod g ∈ Q_inf.integers)
    {D_q_mod D_s_mod : Divisor K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))}
    (hdeg_qm : Divisor.degree D_q_mod = 0) (hdeg_sm : Divisor.degree D_s_mod = 0)
    (hDq_mod : picZeroMk D_q_mod hdeg_qm =
      (geomEndToColemanCorrZero hF_mod hex_mod eK ξ).toEnd K_mod
        (picZeroMk (WeilDivisor.ofPoint Q_q - WeilDivisor.ofPoint Q_inf) (by simp [hQq, hQinf])))
    (hDs_mod : picZeroMk D_s_mod hdeg_sm =
      (geomEndToColemanCorrZero hF_mod hex_mod eK ξ).toEnd K_mod
        (picZeroMk (WeilDivisor.ofPoint Q_s - WeilDivisor.ofPoint Q_inf) (by simp [hQs, hQinf])))
    (badPts : Finset (Place K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))))
    {L K F₀ : Type*} [Field L] [CharZero L] [Field K] [CharZero K] [IsAlgClosed K]
    [Field F₀] [Algebra L K] [Algebra L F₀] [IsDomain (K ⊗[L] F₀)]
    (hF₀ : IsFunctionField L F₀)
    (hFE₀ : IsFunctionField K (FractionRing (K ⊗[L] F₀)))
    (derK : Derivation L K K)
    (x_unif : Place K (FractionRing (K ⊗[L] F₀)) → F₀)
    (a_unif : Place K (FractionRing (K ⊗[L] F₀)) → K)
    (ht_unif : ∀ Q : Place K (FractionRing (K ⊗[L] F₀)),
      Q.ord (algebraMap (K ⊗[L] F₀) (FractionRing (K ⊗[L] F₀)) (1 ⊗ₜ[L] x_unif Q) -
        algebraMap K (FractionRing (K ⊗[L] F₀)) (a_unif Q)) = 1)
    (ω : ↥(weilDifferentialSpace K (FractionRing (K ⊗[L] F₀))))
    (hω_reg : (ω : Module.Dual K _) ∈
      weilDifferentialFiltration (0 : Divisor K (FractionRing (K ⊗[L] F₀))))
    (red : Divisor K (FractionRing (K ⊗[L] F₀)) →+
      Divisor K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod)))
    (hred_nonneg : ∀ C, 0 ≤ C → 0 ≤ red C)
    (hred_prin : ∀ u : (FractionRing (K ⊗[L] F₀))ˣ,
      ∃ u' : (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))ˣ,
        Divisor.principal (isFunctionField_fractionRing_tensorProduct hF_mod K_mod) u' =
          red (Divisor.principal hFE₀ u))
    (D_q_lift D_s_lift : Divisor K (FractionRing (K ⊗[L] F₀)))
    (hdeg_ql : Divisor.degree D_q_lift = 0) (hdeg_sl : Divisor.degree D_s_lift = 0)
    (hred_Dq : red D_q_lift = D_q_mod) (hred_Ds : red D_s_lift = D_s_mod)
    (emb : (TauCeti.CoefficientField f)⟦X⟧ →+* K) (hemb_inj : Function.Injective emb)
    {N₁ e B₀ : ℕ} (hN₁ : 0 < N₁) (he : 1 ≤ e)
    (hlift_S : ∀ S : Finset (Place K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))),
      Disjoint S badPts →
      Divisor.dim
        (WeilDivisor.ofFinset S : Divisor K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))) = 1 →
      ∃ B_lift : Divisor K (FractionRing (K ⊗[L] F₀)),
        Divisor.degree B_lift = genus K (FractionRing (K ⊗[L] F₀)) ∧
        (∀ Q ∈ B_lift.support, derK (a_unif Q) = 0) ∧
        red B_lift = WeilDivisor.ofFinset S ∧
        ∀ (A : Divisor K (FractionRing (K ⊗[L] F₀))),
          0 ≤ A → red A = WeilDivisor.ofFinset S → ∀ Q ∈ A.support,
            ∃ h_Q V_Q : (CoeffRingAtPrime f ℓ)⟦X⟧, PowerSeries.constantCoeff V_Q = 0 ∧
              (ℓ : K) ^ B₀ *
                  (weilDiffLeadingCoeff hFE₀ isIntegrallyClosedIn_of_isAlgClosed
                    (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE₀) (ht_unif Q) ω *
                    derK (a_unif Q)) =
                emb ((PowerSeries.map (coeffRingAtPrimeHom f ℓ) h_Q).subst
                    (PowerSeries.map (coeffRingAtPrimeHom f ℓ) ((ℓ : CoeffRingAtPrime f ℓ) • V_Q)) *
                  d⁄dX (PowerSeries.map (coeffRingAtPrimeHom f ℓ)
                    ((ℓ : CoeffRingAtPrime f ℓ) • V_Q))))
    (hcusp_q : (ℓ : K) ^ B₀ * horizontalDivisorPairing hFE₀ derK x_unif a_unif ht_unif ω D_q_lift =
      emb (((ℓ : TauCeti.CoefficientField f) ^ B₀ * (N₁ : TauCeti.CoefficientField f)) •
        ((PowerSeries.map (coeffRingAtPrimeHom f ℓ) (PowerSeries.mk fun k ↦
          algebraMap (𝓞 (TauCeti.CoefficientField f)) (CoeffRingAtPrime f ℓ)
            (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) (k + 1)))).subst (X ^ e) *
          d⁄dX (X ^ e))))
    (hcusp_s : (ℓ : K) ^ B₀ * horizontalDivisorPairing hFE₀ derK x_unif a_unif ht_unif ω D_s_lift =
      emb (((ℓ : TauCeti.CoefficientField f) ^ B₀ * (N₁ : TauCeti.CoefficientField f)) •
        ((PowerSeries.map (coeffRingAtPrimeHom f ℓ) (PowerSeries.mk fun k ↦
          algebraMap (𝓞 (TauCeti.CoefficientField f)) (CoeffRingAtPrime f ℓ)
            (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) (k + 1)))).subst
              ((X ^ e) ^ (ℓ ^ (4 * Nat.totient M))) *
          d⁄dX ((X ^ e) ^ (ℓ ^ (4 * Nat.totient M)))))) :
    (qExpansion 1 f.toCuspForm).coeff ℓ ^ 2 ≠
      4 * (f.χ (ZMod.unitOfCoprime ℓ ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hℓN)) : ℂ) *
        (ℓ : ℂ) := by
  have hℓ : ℓ.Prime := Fact.out
  intro hdeg
  set s := 4 * Nat.totient M
  obtain ⟨hs4, _⟩ := halfHeckeEigenvalue_pow_four_mul_totient f hℓ hℓN hdeg M hNM
  have hF_Kmod := isFunctionField_fractionRing_tensorProduct hF_mod K_mod
  obtain ⟨S, hSdisj, _, _, hSdim, _⟩ :=
    exists_nonspecial_ofFinset_of_isAlgClosed hF_Kmod badPts
  obtain ⟨B_lift, hdeg_Bl, hB_const, hred_B, htube⟩ := hlift_S S hSdisj hSdim
  have hrel_ce :=
    geomEndToColemanCorrZero_frobenius_rel_of_verschiebung hF_mod hex_mod eK hinf ξ s hrel
  obtain ⟨m_vec, h_vec, V_vec, hV0, hpull⟩ :=
    exists_formal_pullback_witness_of_corrZero_frobenius_rel f (coeffRingAtPrimeHom f ℓ) hF_mod
      (geomEndToColemanCorrZero hF_mod hex_mod eK ξ) s hrel_ce hQq hQs hQinf hshift hinf
      hdeg_qm hdeg_sm hDq_mod hDs_mod hF₀ hFE₀ derK x_unif a_unif ht_unif ω hω_reg red
      hred_nonneg hred_prin D_q_lift D_s_lift B_lift hdeg_ql hdeg_sl hdeg_Bl hred_Dq hred_Ds
      hB_const (by rw [hred_B]; exact WeilDivisor.ofFinset_nonneg S) (by rw [hred_B]; exact hSdim)
      emb hemb_inj hcusp_q hcusp_s (fun A hA hredA ↦ htube A hA (hredA.trans hred_B))
  let g_f : (CoeffRingAtPrime f ℓ)⟦X⟧ := PowerSeries.mk fun k ↦
    algebraMap (𝓞 (TauCeti.CoefficientField f)) (CoeffRingAtPrime f ℓ)
      (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) (k + 1))
  have hcoeff_If : ∀ k : ℕ, 1 ≤ k →
      PowerSeries.coeff k (formalPrimitiveOfHom (coeffRingAtPrimeHom f ℓ) g_f) =
        newformFormalIntegralCoeff f k := fun k hk ↦ by
    have hk0 : k ≠ 0 := by omega
    rw [coeff_formalPrimitiveOfHom, newformFormalIntegralCoeff_of_pos f hk]
    simp only [hk0, ↓reduceIte, g_f, PowerSeries.coeff_mk, Nat.sub_add_cancel hk,
      coeffRingAtPrimeHom_algebraMap, Algebra.smul_def,
      show algebraMap ℚ (TauCeti.CoefficientField f) (k : ℚ)⁻¹ =
        (k : TauCeti.CoefficientField f)⁻¹ by simp, div_eq_inv_mul]
  refine not_exists_bounded_prime_denom_telescopic hℓ hs4 hN₁ ⟨B₀, fun m hm ↦ ?_⟩
  obtain ⟨d, hd⟩ := bounded_prime_denom_of_principal_divisor_pullback (coeffRingAtPrimeHom f ℓ) hℓ
    (fun _ hq hqℓ ↦ isUnit_natCast_coeffRingAtPrime f ℓ hq hqℓ) g_f he m_vec h_vec V_vec hV0 hpull
    (ℓ ^ (s * m))
  have hexp_sm : ℓ ^ (s * m) = ℓ ^ s * ℓ ^ (s * (m - 1)) := by
    rw [← pow_add]; congr 1
    cases m with | zero => omega | succ k => simp [Nat.mul_succ, add_comm]
  rw [hcoeff_If (ℓ ^ (s * m)) (Nat.one_le_pow _ _ hℓ.pos),
    show PowerSeries.coeff (ℓ ^ (s * m))
      (PowerSeries.expand (ℓ ^ s) (pow_ne_zero s hℓ.ne_zero)
        (formalPrimitiveOfHom (coeffRingAtPrimeHom f ℓ) g_f)) =
      newformFormalIntegralCoeff f (ℓ ^ (s * (m - 1))) by
        rw [hexp_sm, PowerSeries.coeff_expand_mul]; exact hcoeff_If _ (Nat.one_le_pow _ _ hℓ.pos),
    mul_assoc, telescopic_formalIntegralCoeff_eq f hℓ hℓN hdeg M hNM N₁ hm] at hd
  obtain ⟨u, hu_ndvd, hu_int⟩ :=
    exists_not_dvd_mul_isIntegral_coeffRingAtPrime f ℓ ((ℓ : CoeffRingAtPrime f ℓ) * d)
  set q_val : ℚ := (u : ℚ) * (ℓ : ℚ) ^ B₀ * (((N₁ * s : ℕ) : ℚ) / (ℓ : ℚ) ^ (s * (m - 1) / 2))
  have hq_map : algebraMap ℚ (TauCeti.CoefficientField f) q_val =
      (u : TauCeti.CoefficientField f) *
        coeffRingAtPrimeHom f ℓ ((ℓ : CoeffRingAtPrime f ℓ) * d) := by
    dsimp only [q_val]
    rw [map_mul, map_mul, map_natCast, map_pow, map_natCast, mul_assoc, hd]
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ (TauCeti.CoefficientField f))
      (algebraMap ℚ (TauCeti.CoefficientField f)).injective).mp (hq_map ▸ hu_int))
  exact ⟨z, u, hu_ndvd, hz.symm⟩

end HorizontalDlogPullbackAndClosure

end PaperLib.GaloisRepresentation.ModularNewform.TateDifferentialPullback
