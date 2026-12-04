module

public import PaperLib.AlgebraicGeometry.Singularity.JacobianRegularity
public import PaperLib.RingTheory.RegularLocalRing.MultiplicityOne.Basic
public import Mathlib.Algebra.Field.ZMod

import PaperLib.RingTheory.Nullstellensatz.Rabinowitsch
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Jacobian Criterion for Multiplicity-One Ideals and Regularity Descent

Building on `PaperLib.RingTheory.RegularLocalRing.MultiplicityOne.Basic`,
`PaperLib.RingTheory.Jacobian.Smoothness`, `PaperLib.RingTheory.Nullstellensatz.Rabinowitsch`,
and `PaperLib.AlgebraicGeometry.Singularity.JacobianRegularity`, this module proves the Jacobian
criterion for multiplicity-one zero-dimensional ideals, removes the Artinian hypothesis under the
global full-rank Jacobian condition, descends Artinianness, reducedness, and scheme regularity from
algebraically closed extensions to arbitrary base fields, and supplies concrete positive and
negative witnesses over `ℚ` and `ZMod 3`.

## Main definitions

- `PaperLib.MvPolynomial.pointVanishingIdealResidueFieldAlgEquiv`,
  `PaperLib.MvPolynomial.localizationQuotientAlgEquivField`,
  `PaperLib.MvPolynomial.primeSpectrumQuotientEquivAffineZeroLocus`: residue-field, local-ring, and
  spectrum identifications at full-rank zeros.
- `PaperLib.MvPolynomial.positivePointSystem`, `PaperLib.MvPolynomial.doublePointSystem`: concrete
  simple-point and double-point systems in two variables.

## Main results

- **Local Nakayama criterion at a full-rank point**:
  `PaperLib.MvPolynomial.rank_jacobianMatrixOver_pointVanishingIdeal`,
  `PaperLib.MvPolynomial.not_hasHigherMultiplicity_of_rank_eq`,
  `PaperLib.MvPolynomial.pointVanishingIdeal_le_sq_sup_of_rank_eq`,
  `PaperLib.MvPolynomial.map_span_range_localization_eq_maximalIdeal_of_rank_eq`,
  `PaperLib.MvPolynomial.finrank_localization_quotient_eq_one_of_rank_eq`,
  `PaperLib.MvPolynomial.eq_pointVanishingIdeal_of_isPrime_of_le_of_rank_eq`.
- **Converse (multiplicity-one implies full-rank Jacobian)**:
  `PaperLib.MvPolynomial.map_span_range_localization_eq_maximalIdeal_of_finrank_eq_one`,
  `PaperLib.MvPolynomial.pointVanishingIdeal_le_sq_sup_of_map_localization_eq_maximalIdeal`,
  `PaperLib.MvPolynomial.not_hasHigherMultiplicity_of_finrank_eq_one`,
  `PaperLib.MvPolynomial.rank_jacobiMatrixAt_eq_of_finrank_eq_one`,
  `PaperLib.MvPolynomial.rank_jacobiMatrixAt_eq_of_isMultiplicityOne`.
- **Jacobian criterion (`IsArtinianRing` + `[IsAlgClosed k]`)**:
  `PaperLib.MvPolynomial.isMultiplicityOne_span_range_iff_rank_eq`,
  `PaperLib.MvPolynomial.isMultiplicityOne_span_range_iff_forall_primeSpectrum`.
- **Global full-rank implies Artinian, multiplicity-one, reduced, and regular scheme**:
  `PaperLib.MvPolynomial.isMaximal_of_isPrime_of_span_range_le_of_rank_eq`,
  `PaperLib.MvPolynomial.isArtinianRing_quotient_span_range_of_rank_eq`,
  `PaperLib.MvPolynomial.isMultiplicityOne_span_range_of_rank_eq`,
  `PaperLib.MvPolynomial.isReduced_quotient_span_range_of_rank_eq`,
  `PaperLib.MvPolynomial.isReduced_affineZeroScheme_of_rank_eq`,
  `PaperLib.MvPolynomial.isRegularRing_quotient_span_range_of_rank_eq`,
  `PaperLib.MvPolynomial.isRegular_affineZeroScheme_of_rank_eq`.
- **Base-field descent theorems**:
  `PaperLib.MvPolynomial.isArtinianRing_quotient_span_range_of_baseChange_rank_eq`,
  `PaperLib.MvPolynomial.isReduced_quotient_span_range_of_baseChange_rank_eq`,
  `PaperLib.MvPolynomial.isReduced_affineZeroScheme_of_baseChange_rank_eq`,
  `PaperLib.MvPolynomial.isRegular_affineZeroScheme_of_baseChange_rank_eq`,
  `PaperLib.MvPolynomial.isArtinianRing_quotient_span_range_of_algebraicClosure_rank_eq`,
  `PaperLib.MvPolynomial.isReduced_quotient_span_range_of_algebraicClosure_rank_eq`,
  `PaperLib.MvPolynomial.isReduced_affineZeroScheme_of_algebraicClosure_rank_eq`,
  `PaperLib.MvPolynomial.isRegular_affineZeroScheme_of_algebraicClosure_rank_eq`.
- **Concrete witnesses over `ℚ` and `ZMod 3`**:
  `PaperLib.MvPolynomial.isMultiplicityOne_span_pair_rat`,
  `PaperLib.MvPolynomial.isArtinianRing_quotient_span_pair_rat`,
  `PaperLib.MvPolynomial.isReduced_quotient_span_pair_rat`,
  `PaperLib.MvPolynomial.isRegular_affineZeroScheme_span_pair_rat`,
  `PaperLib.MvPolynomial.isMultiplicityOne_span_pair_zmod3`,
  `PaperLib.MvPolynomial.isArtinianRing_quotient_span_pair_zmod3`,
  `PaperLib.MvPolynomial.isReduced_quotient_span_pair_zmod3`,
  `PaperLib.MvPolynomial.isRegular_affineZeroScheme_span_pair_zmod3`,
  `PaperLib.MvPolynomial.not_isReduced_quotient_double_rat`,
  `PaperLib.MvPolynomial.not_isMultiplicityOne_span_double_rat`,
  `PaperLib.MvPolynomial.not_isRegular_affineZeroScheme_double_rat`,
  `PaperLib.MvPolynomial.rank_jacobiMatrixAt_double_zero_rat`,
  `PaperLib.MvPolynomial.not_isReduced_quotient_double_zmod3`,
  `PaperLib.MvPolynomial.not_isMultiplicityOne_span_double_zmod3`,
  `PaperLib.MvPolynomial.not_isRegular_affineZeroScheme_double_zmod3`,
  `PaperLib.MvPolynomial.rank_jacobiMatrixAt_double_zero_zmod3`.

## References

- D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics 150, Springer, 1995, DOI: `10.1007/978-1-4612-5350-1`.
- H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1987,
  DOI: `10.1017/cbo9781139171762`.
- E. Kunz, *Kähler Differentials*, Vieweg, 1986, DOI: `10.1007/978-3-663-14074-0`.
-/

public section

open AlgebraicGeometry IsLocalRing Matrix MvPolynomial

namespace PaperLib

section LocalNakayamaAndConverse

namespace MvPolynomial

section ResidueFieldIdent

variable {k σ τ : Type*} [Field k]

/-- Canonical `k`-algebra isomorphism identifying the residue field of `pointVanishingIdeal x`
with the base field `k` via evaluation at `x : σ → k`. -/
noncomputable def pointVanishingIdealResidueFieldAlgEquiv (x : σ → k) :
    (pointVanishingIdeal x).ResidueField ≃ₐ[k] k :=
  let φ : (pointVanishingIdeal x).ResidueField →ₐ[k] k :=
    Ideal.ResidueField.liftₐ (pointVanishingIdeal x) (aeval x)
      (fun p hp ↦ by simpa [pointVanishingIdeal_def, aeval_eq_eval] using hp)
      fun s hs ↦ by
        rw [Submonoid.mem_comap, IsUnit.mem_submonoid_iff, isUnit_iff_ne_zero]
        exact fun h0 ↦ hs (by simpa [pointVanishingIdeal_def, aeval_eq_eval] using h0)
  have hsurj : Function.Surjective φ := fun c ↦
    ⟨algebraMap k (pointVanishingIdeal x).ResidueField c, φ.commutes c⟩
  AlgEquiv.ofBijective φ ⟨RingHom.injective φ.toRingHom, hsurj⟩

/-- Applying `PaperLib.MvPolynomial.pointVanishingIdealResidueFieldAlgEquiv x` to the residue image
of `p` gives `eval x p`. -/
@[simp, grind =]
theorem pointVanishingIdealResidueFieldAlgEquiv_algebraMap (x : σ → k) (p : MvPolynomial σ k) :
    pointVanishingIdealResidueFieldAlgEquiv x
        (algebraMap (MvPolynomial σ k) (pointVanishingIdeal x).ResidueField p) =
      eval x p := by
  exact (Ideal.ResidueField.liftₐ_algebraMap (pointVanishingIdeal x) (aeval x)
    (fun q hq ↦ by simpa [pointVanishingIdeal_def, aeval_eq_eval] using hq)
    (fun s hs ↦ by
      rw [Submonoid.mem_comap, IsUnit.mem_submonoid_iff, isUnit_iff_ne_zero]
      exact fun h0 ↦ hs (by simpa [pointVanishingIdeal_def, aeval_eq_eval] using h0)) p).trans
    (congrFun (aeval_eq_eval x) p)

/-- Over a field `k` with `[Fintype σ]` and `[Finite τ]`, the Jacobian matrix of `g` specialized
to `(pointVanishingIdeal x).ResidueField` has the same rank as `TauCeti.jacobiMatrixAt g x`. -/
theorem rank_jacobianMatrixOver_pointVanishingIdeal [Fintype σ] [Finite τ]
    (g : τ → MvPolynomial σ k) (x : σ → k) :
    (jacobianMatrixOver (pointVanishingIdeal x).ResidueField g).rank =
      (TauCeti.jacobiMatrixAt g x).rank := by
  let e := (pointVanishingIdealResidueFieldAlgEquiv x).toRingHom
  have hmap : (jacobianMatrixOver (pointVanishingIdeal x).ResidueField g).map e =
      TauCeti.jacobiMatrixAt g x := by
    ext j i
    simp [e]
  rw [← hmap, Matrix.rank_map]

end ResidueFieldIdent

section LocalNakayama

variable {k σ τ : Type*} [Field k] [Fintype σ] [Finite τ]
  {g : τ → MvPolynomial σ k} {x : σ → k}

omit [Fintype σ] [Finite τ] in
private lemma mem_affineZeroLocus_of_mem_tauCeti (hx : x ∈ TauCeti.affineZeroLocus g) :
    x ∈ Ideal.affineZeroLocus (Ideal.span (Set.range g)) := by
  rwa [Ideal.affineZeroLocus_span_range_eq]

omit [Fintype σ] [Finite τ] in
private noncomputable def localizationQuotientAlgEquivK {I : Ideal (MvPolynomial σ k)}
    (p : Ideal (MvPolynomial σ k)) [p.IsPrime]
    [(p.map (Ideal.Quotient.mk I)).IsPrime] (hIp : I ≤ p) :
    Localization.AtPrime (p.map (Ideal.Quotient.mk I)) ≃ₐ[k]
      (Localization.AtPrime p ⧸ I.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime p))) :=
  let e := Ideal.localizationQuotientAlgEquiv I p hIp
  { e.toRingEquiv with
    commutes' := fun c ↦ by
      change e (algebraMap (MvPolynomial σ k ⧸ I) _
        (algebraMap k (MvPolynomial σ k ⧸ I) c)) = _
      rw [AlgEquiv.commutes]
      rfl }

/-- If `x ∈ TauCeti.affineZeroLocus g` and `(TauCeti.jacobiMatrixAt g x).rank = Fintype.card σ`,
then `x` is not a solution of higher multiplicity of `Ideal.span (Set.range g)`. -/
theorem not_hasHigherMultiplicity_of_rank_eq (hx : x ∈ TauCeti.affineZeroLocus g)
    (hrank : (TauCeti.jacobiMatrixAt g x).rank = Fintype.card σ) :
    ¬ (Ideal.span (Set.range g)).HasHigherMultiplicity x := by
  rw [hasHigherMultiplicity_span_range_iff_rank_lt (mem_affineZeroLocus_of_mem_tauCeti hx), hrank]
  exact lt_irrefl _

/-- At a full-rank zero `x ∈ TauCeti.affineZeroLocus g`, `pointVanishingIdeal x` is contained in
`(pointVanishingIdeal x) ^ 2 ⊔ Ideal.span (Set.range g)`. -/
theorem pointVanishingIdeal_le_sq_sup_of_rank_eq (hx : x ∈ TauCeti.affineZeroLocus g)
    (hrank : (TauCeti.jacobiMatrixAt g x).rank = Fintype.card σ) :
    pointVanishingIdeal x ≤ (pointVanishingIdeal x) ^ 2 ⊔ Ideal.span (Set.range g) := by
  by_contra hnot
  exact not_hasHigherMultiplicity_of_rank_eq hx hrank ⟨mem_affineZeroLocus_of_mem_tauCeti hx, hnot⟩

/-- **Local Nakayama Lemma at a full-rank point**: if `x ∈ TauCeti.affineZeroLocus g` and
`(TauCeti.jacobiMatrixAt g x).rank = Fintype.card σ`, then `Ideal.span (Set.range g)` generates the
maximal ideal of `Localization.AtPrime (pointVanishingIdeal x)`. -/
theorem map_span_range_localization_eq_maximalIdeal_of_rank_eq
    (hx : x ∈ TauCeti.affineZeroLocus g)
    (hrank : (TauCeti.jacobiMatrixAt g x).rank = Fintype.card σ) :
    (Ideal.span (Set.range g)).map
        (algebraMap (MvPolynomial σ k) (Localization.AtPrime (pointVanishingIdeal x))) =
      maximalIdeal (Localization.AtPrime (pointVanishingIdeal x)) := by
  let R := MvPolynomial σ k
  let mx := pointVanishingIdeal x
  let A := Localization.AtPrime mx
  let IA := (Ideal.span (Set.range g)).map (algebraMap R A)
  have hle_mx : Ideal.span (Set.range g) ≤ mx :=
    le_pointVanishingIdeal_iff_mem_affineZeroLocus.mpr (mem_affineZeroLocus_of_mem_tauCeti hx)
  have hIA_le : IA ≤ maximalIdeal A :=
    (Ideal.map_mono hle_mx).trans Localization.AtPrime.map_eq_maximalIdeal.le
  have hsq : maximalIdeal A ≤ IA ⊔ maximalIdeal A • maximalIdeal A := by
    have hmap := Ideal.map_mono (f := algebraMap R A)
      (pointVanishingIdeal_le_sq_sup_of_rank_eq hx hrank)
    rw [Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_sup, Ideal.map_pow,
      Localization.AtPrime.map_eq_maximalIdeal, sup_comm] at hmap
    rwa [Ideal.smul_eq_mul, ← sq]
  have : IsNoetherianRing R := MvPolynomial.isNoetherianRing
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing mx.primeCompl A inferInstance
  have hfg : (maximalIdeal A).FG := IsNoetherian.noetherian _
  have hmax_le : maximalIdeal A ≤ IA :=
    Submodule.le_of_le_smul_of_le_jacobson hfg (ringJacobson_eq_maximalIdeal A).ge hsq
  exact le_antisymm hIA_le hmax_le

/-- At a full-rank zero `x ∈ TauCeti.affineZeroLocus g`, the localization of
`MvPolynomial σ k ⧸ Ideal.span (Set.range g)` at `(pointVanishingIdeal x) / Ideal.span (Set.range
g)` is `k`-algebra isomorphic to `k`. -/
noncomputable def localizationQuotientAlgEquivField
    (hx : x ∈ TauCeti.affineZeroLocus g)
    (hrank : (TauCeti.jacobiMatrixAt g x).rank = Fintype.card σ)
    [((pointVanishingIdeal x).map (Ideal.Quotient.mk (Ideal.span (Set.range g)))).IsPrime] :
    Localization.AtPrime
        ((pointVanishingIdeal x).map (Ideal.Quotient.mk (Ideal.span (Set.range g)))) ≃ₐ[k] k :=
  let I := Ideal.span (Set.range g)
  let mx := pointVanishingIdeal x
  have hIm : I ≤ mx :=
    le_pointVanishingIdeal_iff_mem_affineZeroLocus.mpr
      (by rwa [Ideal.affineZeroLocus_span_range_eq])
  let e0 := Ideal.localizationQuotientAlgEquiv I mx hIm
  let eK : Localization.AtPrime (mx.map (Ideal.Quotient.mk I)) ≃ₐ[k]
      (Localization.AtPrime mx ⧸
        I.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime mx))) :=
    { e0.toRingEquiv with
      commutes' := fun c ↦ by
        change e0 (algebraMap (MvPolynomial σ k ⧸ I) _
          (algebraMap k (MvPolynomial σ k ⧸ I) c)) = _
        rw [AlgEquiv.commutes]
        rfl }
  have hmap := map_span_range_localization_eq_maximalIdeal_of_rank_eq hx hrank
  eK.trans ((Ideal.quotientEquivAlgOfEq k hmap).trans (pointVanishingIdealResidueFieldAlgEquiv x))

/-- At a full-rank zero `x ∈ TauCeti.affineZeroLocus g`, the localization of
`MvPolynomial σ k ⧸ Ideal.span (Set.range g)` at `(pointVanishingIdeal x) / Ideal.span (Set.range
g)` has `k`-dimension `1`. -/
theorem finrank_localization_quotient_eq_one_of_rank_eq
    (hx : x ∈ TauCeti.affineZeroLocus g)
    (hrank : (TauCeti.jacobiMatrixAt g x).rank = Fintype.card σ)
    [((pointVanishingIdeal x).map (Ideal.Quotient.mk (Ideal.span (Set.range g)))).IsPrime] :
    Module.finrank k
        (Localization.AtPrime
          ((pointVanishingIdeal x).map (Ideal.Quotient.mk (Ideal.span (Set.range g))))) = 1 := by
  rw [(localizationQuotientAlgEquivField hx hrank).toLinearEquiv.finrank_eq,
    Module.finrank_self]

/-- At a full-rank zero `x ∈ TauCeti.affineZeroLocus g`, every prime ideal `P` containing
`Ideal.span (Set.range g)` and contained in `pointVanishingIdeal x` equals `pointVanishingIdeal x`.
-/
theorem eq_pointVanishingIdeal_of_isPrime_of_le_of_rank_eq
    (hx : x ∈ TauCeti.affineZeroLocus g)
    (hrank : (TauCeti.jacobiMatrixAt g x).rank = Fintype.card σ)
    {P : Ideal (MvPolynomial σ k)} [P.IsPrime]
    (hIP : Ideal.span (Set.range g) ≤ P) (hPx : P ≤ pointVanishingIdeal x) :
    P = pointVanishingIdeal x := by
  let mx := pointVanishingIdeal x
  let A := Localization.AtPrime mx
  have hdisj : Disjoint (mx.primeCompl : Set (MvPolynomial σ k)) P :=
    Set.disjoint_left.mpr fun _ hs hp ↦ hs (hPx hp)
  have hdisj_mx : Disjoint (mx.primeCompl : Set (MvPolynomial σ k)) mx :=
    Set.disjoint_left.mpr fun _ hs h ↦ hs h
  have hP_prime : (P.map (algebraMap (MvPolynomial σ k) A)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint mx.primeCompl A P inferInstance hdisj
  have hle_max : P.map (algebraMap (MvPolynomial σ k) A) ≤ maximalIdeal A :=
    le_maximalIdeal hP_prime.ne_top
  have hmax_le : maximalIdeal A ≤ P.map (algebraMap (MvPolynomial σ k) A) :=
    (map_span_range_localization_eq_maximalIdeal_of_rank_eq hx hrank).symm.trans_le
      (Ideal.map_mono hIP)
  have hmap_eq : P.map (algebraMap (MvPolynomial σ k) A) =
      mx.map (algebraMap (MvPolynomial σ k) A) :=
    (le_antisymm hle_max hmax_le).trans Localization.AtPrime.map_eq_maximalIdeal.symm
  have hcomP : (P.map (algebraMap (MvPolynomial σ k) A)).comap (algebraMap _ A) = P :=
    IsLocalization.under_map_of_isPrime_disjoint mx.primeCompl A inferInstance hdisj
  have hcommx : (mx.map (algebraMap (MvPolynomial σ k) A)).comap (algebraMap _ A) = mx :=
    IsLocalization.under_map_of_isPrime_disjoint mx.primeCompl A inferInstance hdisj_mx
  rw [← hcomP, hmap_eq, hcommx]

end LocalNakayama

section ConverseMultiplicityOne

section PointwiseConverse

variable {k σ τ : Type*} [Field k] {g : τ → MvPolynomial σ k} {x : σ → k}

/-- If `x ∈ TauCeti.affineZeroLocus g` and the localization of
`MvPolynomial σ k ⧸ Ideal.span (Set.range g)` at `(pointVanishingIdeal x) / Ideal.span (Set.range
g)` has `k`-dimension `1`, then `Ideal.span (Set.range g)` generates the maximal ideal of
`Localization.AtPrime (pointVanishingIdeal x)`. -/
theorem map_span_range_localization_eq_maximalIdeal_of_finrank_eq_one
    (hx : x ∈ TauCeti.affineZeroLocus g)
    [((pointVanishingIdeal x).map (Ideal.Quotient.mk (Ideal.span (Set.range g)))).IsPrime]
    (h1 : Module.finrank k
        (Localization.AtPrime
          ((pointVanishingIdeal x).map (Ideal.Quotient.mk (Ideal.span (Set.range g))))) = 1) :
    (Ideal.span (Set.range g)).map
        (algebraMap (MvPolynomial σ k) (Localization.AtPrime (pointVanishingIdeal x))) =
      maximalIdeal (Localization.AtPrime (pointVanishingIdeal x)) := by
  let I := Ideal.span (Set.range g)
  let mx := pointVanishingIdeal x
  let A := Localization.AtPrime mx
  let IA := I.map (algebraMap (MvPolynomial σ k) A)
  have hIm : I ≤ mx :=
    le_pointVanishingIdeal_iff_mem_affineZeroLocus.mpr (mem_affineZeroLocus_of_mem_tauCeti hx)
  have h1' : Module.finrank k (A ⧸ IA) = 1 := by
    rwa [← (localizationQuotientAlgEquivK mx hIm).toLinearEquiv.finrank_eq]
  have hbij : Function.Bijective (algebraMap k (A ⧸ IA)) :=
    (Algebra.finrank_eq_one_iff_bijective_algebraMap (F := k) (E := A ⧸ IA)).mp h1'
  let e : k ≃+* (A ⧸ IA) := (AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ IA)) hbij).toRingEquiv
  have hfield : IsField (A ⧸ IA) := e.symm.toMulEquiv.isField (Field.toIsField k)
  have hIA_max : IA.IsMaximal := (Ideal.Quotient.maximal_ideal_iff_isField_quotient IA).mpr hfield
  have hIA_le : IA ≤ maximalIdeal A :=
    (Ideal.map_mono hIm).trans Localization.AtPrime.map_eq_maximalIdeal.le
  exact hIA_max.eq_of_le (maximalIdeal.isMaximal A).ne_top hIA_le

/-- If `I` generates `maximalIdeal (Localization.AtPrime (pointVanishingIdeal x))`, then
`pointVanishingIdeal x ≤ (pointVanishingIdeal x) ^ 2 ⊔ I`. -/
theorem pointVanishingIdeal_le_sq_sup_of_map_localization_eq_maximalIdeal
    {I : Ideal (MvPolynomial σ k)}
    (hmap : I.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime (pointVanishingIdeal x))) =
      maximalIdeal (Localization.AtPrime (pointVanishingIdeal x))) :
    pointVanishingIdeal x ≤ (pointVanishingIdeal x) ^ 2 ⊔ I := by
  let mx := pointVanishingIdeal x
  let A := Localization.AtPrime mx
  intro z hz
  have hzA : algebraMap (MvPolynomial σ k) A z ∈ I.map (algebraMap (MvPolynomial σ k) A) := by
    rw [hmap]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A mx z).mpr hz
  obtain ⟨s, hs, hsz⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff mx.primeCompl A I z).mp hzA
  have hcs : eval x s ≠ 0 := fun h0 ↦ hs (by simpa [mx] using h0)
  have hus : s - C (eval x s) ∈ mx := by simp [mx]
  have hsq : (s - C (eval x s)) * z ∈ mx ^ 2 := by
    rw [sq]
    exact Ideal.mul_mem_mul hus hz
  have heq : z = C (eval x s)⁻¹ * (s * z) - C (eval x s)⁻¹ * ((s - C (eval x s)) * z) := by
    have hmul : C (eval x s)⁻¹ * C (eval x s) = (1 : MvPolynomial σ k) := by
      rw [← map_mul, inv_mul_cancel₀ hcs, map_one]
    calc z = 1 * z := (one_mul z).symm
      _ = (C (eval x s)⁻¹ * C (eval x s)) * z := by rw [hmul]
      _ = C (eval x s)⁻¹ * (s * z) - C (eval x s)⁻¹ * ((s - C (eval x s)) * z) := by ring
  rw [heq]
  exact sub_mem (Ideal.mem_sup_right (I.mul_mem_left _ hsz))
    (Ideal.mem_sup_left ((mx ^ 2).mul_mem_left _ hsq))

/-- If `x ∈ TauCeti.affineZeroLocus g` and the localization of
`MvPolynomial σ k ⧸ Ideal.span (Set.range g)` at `(pointVanishingIdeal x) / Ideal.span (Set.range
g)` has `k`-dimension `1`, then `x` does not have higher multiplicity for `Ideal.span (Set.range
g)`. -/
theorem not_hasHigherMultiplicity_of_finrank_eq_one
    (hx : x ∈ TauCeti.affineZeroLocus g)
    [((pointVanishingIdeal x).map (Ideal.Quotient.mk (Ideal.span (Set.range g)))).IsPrime]
    (h1 : Module.finrank k
        (Localization.AtPrime
          ((pointVanishingIdeal x).map (Ideal.Quotient.mk (Ideal.span (Set.range g))))) = 1) :
    ¬ (Ideal.span (Set.range g)).HasHigherMultiplicity x := by
  have hle := pointVanishingIdeal_le_sq_sup_of_map_localization_eq_maximalIdeal
    (map_span_range_localization_eq_maximalIdeal_of_finrank_eq_one hx h1)
  exact fun hmult ↦ hmult.not_pointVanishingIdeal_le hle

end PointwiseConverse

variable {k σ τ : Type*} [Field k] [Fintype σ] [Finite τ]
  {g : τ → MvPolynomial σ k} {x : σ → k}

/-- If `x ∈ TauCeti.affineZeroLocus g` and the localization of
`MvPolynomial σ k ⧸ Ideal.span (Set.range g)` at `(pointVanishingIdeal x) / Ideal.span (Set.range
g)` has `k`-dimension `1`, then `(TauCeti.jacobiMatrixAt g x).rank = Fintype.card σ`. -/
theorem rank_jacobiMatrixAt_eq_of_finrank_eq_one
    (hx : x ∈ TauCeti.affineZeroLocus g)
    [((pointVanishingIdeal x).map (Ideal.Quotient.mk (Ideal.span (Set.range g)))).IsPrime]
    (h1 : Module.finrank k
        (Localization.AtPrime
          ((pointVanishingIdeal x).map (Ideal.Quotient.mk (Ideal.span (Set.range g))))) = 1) :
    (TauCeti.jacobiMatrixAt g x).rank = Fintype.card σ := by
  have hnot := not_hasHigherMultiplicity_of_finrank_eq_one hx h1
  rw [hasHigherMultiplicity_span_range_iff_rank_lt (mem_affineZeroLocus_of_mem_tauCeti hx)] at hnot
  exact le_antisymm (TauCeti.jacobiMatrixAt g x).rank_le_card_width (not_lt.mp hnot)

/-- If `Ideal.span (Set.range g)` has multiplicity one, then at every zero
`x ∈ TauCeti.affineZeroLocus g`, the Jacobian matrix `TauCeti.jacobiMatrixAt g x` has full column
rank `Fintype.card σ`. -/
theorem rank_jacobiMatrixAt_eq_of_isMultiplicityOne
    (hmult : PaperLib.Ideal.IsMultiplicityOne (Ideal.span (Set.range g)))
    (hx : x ∈ TauCeti.affineZeroLocus g) :
    (TauCeti.jacobiMatrixAt g x).rank = Fintype.card σ := by
  let I := Ideal.span (Set.range g)
  have hIm : I ≤ pointVanishingIdeal x :=
    le_pointVanishingIdeal_iff_mem_affineZeroLocus.mpr (mem_affineZeroLocus_of_mem_tauCeti hx)
  have : ((pointVanishingIdeal x).map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.isPrime_map_quotientMk_of_isPrime hIm
  exact rank_jacobiMatrixAt_eq_of_finrank_eq_one hx
    (hmult ⟨(pointVanishingIdeal x).map (Ideal.Quotient.mk I), inferInstance⟩)

end ConverseMultiplicityOne

end MvPolynomial

end LocalNakayamaAndConverse

section JacobianCriterionAlgClosed

namespace MvPolynomial

section PointIdealHelpers

variable {k σ : Type*} [Field k] [IsAlgClosed k] [Finite σ]

private lemma pointVanishingIdeal_eq_pointEquivMaximalIdeal (x : σ → k) :
    pointVanishingIdeal x = (pointEquivMaximalIdeal k σ x : Ideal (MvPolynomial σ k)) := by
  rw [pointVanishingIdeal_eq_span_X_sub_C, pointEquivMaximalIdeal_apply_coe]

private lemma pointVanishingIdeal_symm_eq (m : Ideal (MvPolynomial σ k)) [m.IsMaximal] :
    pointVanishingIdeal ((pointEquivMaximalIdeal k σ).symm ⟨m, ‹_›⟩) = m := by
  rw [pointVanishingIdeal_eq_pointEquivMaximalIdeal, Equiv.apply_symm_apply]

end PointIdealHelpers

variable {k σ τ : Type*} [Field k] [IsAlgClosed k] [Fintype σ] [Finite τ]

omit [IsAlgClosed k] in
private lemma rank_jacobianMatrixOver_residueField_eq_of_eq {Q₁ Q₂ : Ideal (MvPolynomial σ k)}
    [Q₁.IsPrime] [Q₂.IsPrime] (hQ : Q₁ = Q₂) (g : τ → MvPolynomial σ k) :
    (jacobianMatrixOver Q₁.ResidueField g).rank = (jacobianMatrixOver Q₂.ResidueField g).rank := by
  let φ : Q₁.ResidueField →+* Q₂.ResidueField :=
    Ideal.ResidueField.map Q₁ Q₂ (RingHom.id _) (hQ.trans (Ideal.comap_id Q₂).symm)
  have hmap : (jacobianMatrixOver Q₁.ResidueField g).map φ =
      jacobianMatrixOver Q₂.ResidueField g := by
    ext j i
    dsimp only [φ]
    rw [Matrix.map_apply, jacobianMatrixOver_apply, jacobianMatrixOver_apply,
      Ideal.ResidueField.map_algebraMap, RingHom.id_apply]
  rw [← hmap, Matrix.rank_map]

omit [Finite τ] in
/-- When `MvPolynomial σ k ⧸ Ideal.span (Set.range g)` is Artinian over an algebraically closed
field `k`, `PrimeSpectrum (MvPolynomial σ k ⧸ Ideal.span (Set.range g))` is in bijection with
`TauCeti.affineZeroLocus g`. -/
noncomputable def primeSpectrumQuotientEquivAffineZeroLocus (g : τ → MvPolynomial σ k)
    [IsArtinianRing (MvPolynomial σ k ⧸ Ideal.span (Set.range g))] :
    PrimeSpectrum (MvPolynomial σ k ⧸ Ideal.span (Set.range g)) ≃ TauCeti.affineZeroLocus g where
  toFun P :=
    let I := Ideal.span (Set.range g)
    have hPmax : P.asIdeal.IsMaximal := IsArtinianRing.isMaximal_of_isPrime P.asIdeal
    let Q := P.asIdeal.comap (Ideal.Quotient.mk I)
    have hQmax : Q.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    let x := (pointEquivMaximalIdeal k σ).symm ⟨Q, hQmax⟩
    have hx : x ∈ TauCeti.affineZeroLocus g := by
      rw [← Ideal.affineZeroLocus_span_range_eq]
      change Ideal.span (Set.range g) ≤ pointVanishingIdeal x
      rw [pointVanishingIdeal_symm_eq Q]
      intro p hp
      change Ideal.Quotient.mk I p ∈ P.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
      exact P.asIdeal.zero_mem
    ⟨x, hx⟩
  invFun x :=
    let I := Ideal.span (Set.range g)
    have hIx : I ≤ pointVanishingIdeal x.1 := by
      rw [le_pointVanishingIdeal_iff_mem_affineZeroLocus, Ideal.affineZeroLocus_span_range_eq]
      exact x.2
    ⟨(pointVanishingIdeal x.1).map (Ideal.Quotient.mk I),
      Ideal.isPrime_map_quotientMk_of_isPrime hIx⟩
  left_inv P := by
    apply PrimeSpectrum.ext
    dsimp only
    let I := Ideal.span (Set.range g)
    have : P.asIdeal.IsMaximal := IsArtinianRing.isMaximal_of_isPrime P.asIdeal
    have : (P.asIdeal.comap (Ideal.Quotient.mk I)).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    rw [pointVanishingIdeal_symm_eq, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  right_inv x := Subtype.ext <| by
    dsimp only
    let I := Ideal.span (Set.range g)
    have hIx : I ≤ pointVanishingIdeal x.1 := by
      rw [le_pointVanishingIdeal_iff_mem_affineZeroLocus, Ideal.affineZeroLocus_span_range_eq]
      exact x.2
    have hcom : ((pointVanishingIdeal x.1).map (Ideal.Quotient.mk I)).comap
        (Ideal.Quotient.mk I) = pointVanishingIdeal x.1 :=
      Ideal.comap_map_mk hIx
    apply (pointEquivMaximalIdeal k σ).injective
    apply Subtype.ext
    rw [← pointVanishingIdeal_eq_pointEquivMaximalIdeal,
      ← pointVanishingIdeal_eq_pointEquivMaximalIdeal, pointVanishingIdeal_symm_eq]
    exact hcom

omit [Finite τ] in
@[simp, grind =]
theorem primeSpectrumQuotientEquivAffineZeroLocus_symm_asIdeal (g : τ → MvPolynomial σ k)
    [IsArtinianRing (MvPolynomial σ k ⧸ Ideal.span (Set.range g))]
    (x : TauCeti.affineZeroLocus g) :
    ((primeSpectrumQuotientEquivAffineZeroLocus g).symm x).asIdeal =
      (pointVanishingIdeal x.1).map (Ideal.Quotient.mk (Ideal.span (Set.range g))) := by
  rfl

omit [Finite τ] in
@[simp, grind =]
theorem pointVanishingIdeal_primeSpectrumQuotientEquivAffineZeroLocus (g : τ → MvPolynomial σ k)
    [IsArtinianRing (MvPolynomial σ k ⧸ Ideal.span (Set.range g))]
    (P : PrimeSpectrum (MvPolynomial σ k ⧸ Ideal.span (Set.range g))) :
    pointVanishingIdeal (primeSpectrumQuotientEquivAffineZeroLocus g P).1 =
      P.asIdeal.comap (Ideal.Quotient.mk (Ideal.span (Set.range g))) := by
  let I := Ideal.span (Set.range g)
  have : P.asIdeal.IsMaximal := IsArtinianRing.isMaximal_of_isPrime P.asIdeal
  have : (P.asIdeal.comap (Ideal.Quotient.mk I)).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  exact pointVanishingIdeal_symm_eq (P.asIdeal.comap (Ideal.Quotient.mk I))

omit [Field k] [IsAlgClosed k] [Fintype σ] [Finite τ] in
private lemma finrank_localization_eq_of_eq {R : Type*} [CommRing R] (K : Type*) [Field K]
    [Algebra K R] {p q : Ideal R} [hp : p.IsPrime] [hq : q.IsPrime] (hpq : p = q) :
    Module.finrank K (Localization.AtPrime p) = Module.finrank K (Localization.AtPrime q) := by
  subst hpq
  cases Subsingleton.elim hp hq
  rfl

/-- **Jacobian criterion for multiplicity-one Artinian ideals**: over an algebraically closed field
`k` with `[Fintype σ]` and `[Finite τ]`, if `MvPolynomial σ k ⧸ Ideal.span (Set.range g)` is
Artinian, then `Ideal.span (Set.range g)` has multiplicity one if and only if
`(TauCeti.jacobiMatrixAt g x).rank = Fintype.card σ` at every `x ∈ TauCeti.affineZeroLocus g`. -/
theorem isMultiplicityOne_span_range_iff_rank_eq (g : τ → MvPolynomial σ k)
    [IsArtinianRing (MvPolynomial σ k ⧸ Ideal.span (Set.range g))] :
    PaperLib.Ideal.IsMultiplicityOne (Ideal.span (Set.range g)) ↔
      ∀ x ∈ TauCeti.affineZeroLocus g, (TauCeti.jacobiMatrixAt g x).rank = Fintype.card σ := by
  refine ⟨fun h x hx ↦ rank_jacobiMatrixAt_eq_of_isMultiplicityOne h hx, fun h P ↦ ?_⟩
  let x := primeSpectrumQuotientEquivAffineZeroLocus g P
  have hPas : (pointVanishingIdeal x.1).map (Ideal.Quotient.mk (Ideal.span (Set.range g))) =
      P.asIdeal := by
    rw [← primeSpectrumQuotientEquivAffineZeroLocus_symm_asIdeal, Equiv.symm_apply_apply]
  have : ((pointVanishingIdeal x.1).map (Ideal.Quotient.mk (Ideal.span (Set.range g)))).IsPrime :=
    hPas ▸ P.isPrime
  have h1 := finrank_localization_quotient_eq_one_of_rank_eq x.2 (h x.1 x.2)
  exact (finrank_localization_eq_of_eq k hPas).symm.trans h1

/-- **Jacobian criterion (`PrimeSpectrum` form)**: under the hypotheses of
`PaperLib.MvPolynomial.isMultiplicityOne_span_range_iff_rank_eq`, `Ideal.span (Set.range g)` has
multiplicity one if and only if at every `P : PrimeSpectrum (MvPolynomial σ k ⧸ Ideal.span
(Set.range g))`, the specialized Jacobian matrix over the residue field of `P.asIdeal.comap
(Ideal.Quotient.mk _)` has full column rank `Fintype.card σ`. -/
theorem isMultiplicityOne_span_range_iff_forall_primeSpectrum (g : τ → MvPolynomial σ k)
    [IsArtinianRing (MvPolynomial σ k ⧸ Ideal.span (Set.range g))] :
    PaperLib.Ideal.IsMultiplicityOne (Ideal.span (Set.range g)) ↔
      ∀ P : PrimeSpectrum (MvPolynomial σ k ⧸ Ideal.span (Set.range g)),
        (jacobianMatrixOver
          (P.asIdeal.comap (Ideal.Quotient.mk (Ideal.span (Set.range g)))).ResidueField g).rank =
            Fintype.card σ := by
  rw [isMultiplicityOne_span_range_iff_rank_eq]
  let e := primeSpectrumQuotientEquivAffineZeroLocus g
  refine ⟨fun h P ↦ ?_, fun h x hx ↦ ?_⟩
  · have hP := pointVanishingIdeal_primeSpectrumQuotientEquivAffineZeroLocus g P
    rw [← rank_jacobianMatrixOver_residueField_eq_of_eq hP g,
      rank_jacobianMatrixOver_pointVanishingIdeal]
    exact h (e P).1 (e P).2
  · let P := e.symm ⟨x, hx⟩
    have hxP : e P = ⟨x, hx⟩ := e.apply_symm_apply ⟨x, hx⟩
    have hP := pointVanishingIdeal_primeSpectrumQuotientEquivAffineZeroLocus g P
    rw [hxP] at hP
    rw [← rank_jacobianMatrixOver_pointVanishingIdeal g x,
      rank_jacobianMatrixOver_residueField_eq_of_eq hP g]
    exact h P

end MvPolynomial

end JacobianCriterionAlgClosed

section GlobalFullRank

namespace MvPolynomial

variable {k : Type*} {σ τ : Type*} [Field k] [IsAlgClosed k] [Fintype σ] [Finite τ]
  {g : τ → MvPolynomial σ k}

/-- **Full-rank Jacobian forces every prime containing `I` to be maximal**: over an algebraically
closed field `k` with `[Fintype σ]` and `[Finite τ]`, if `(TauCeti.jacobiMatrixAt g x).rank =
Fintype.card σ` at every `x ∈ TauCeti.affineZeroLocus g`, then every prime ideal `P` containing
`Ideal.span (Set.range g)` is maximal. -/
theorem isMaximal_of_isPrime_of_span_range_le_of_rank_eq
    (hrank : ∀ x ∈ TauCeti.affineZeroLocus g, (TauCeti.jacobiMatrixAt g x).rank = Fintype.card σ)
    {P : Ideal (MvPolynomial σ k)} [P.IsPrime] (hIP : Ideal.span (Set.range g) ≤ P) :
    P.IsMaximal := by
  obtain ⟨m, hm, hPm⟩ := Ideal.exists_le_maximal P Ideal.IsPrime.ne_top'
  let x := (pointEquivMaximalIdeal k σ).symm ⟨m, hm⟩
  have hx_eq : pointVanishingIdeal x = m := pointVanishingIdeal_symm_eq m
  have hx : x ∈ TauCeti.affineZeroLocus g := by
    rw [← Ideal.affineZeroLocus_span_range_eq]
    change Ideal.span (Set.range g) ≤ pointVanishingIdeal x
    rw [hx_eq]
    exact hIP.trans hPm
  have hPeq : P = pointVanishingIdeal x :=
    eq_pointVanishingIdeal_of_isPrime_of_le_of_rank_eq hx (hrank x hx) hIP (hx_eq ▸ hPm)
  rwa [hPeq, hx_eq]

/-- If `(TauCeti.jacobiMatrixAt g x).rank = Fintype.card σ` at every `x ∈ TauCeti.affineZeroLocus g`
over an algebraically closed field `k`, then `MvPolynomial σ k ⧸ Ideal.span (Set.range g)` is an
Artinian ring. -/
theorem isArtinianRing_quotient_span_range_of_rank_eq
    (hrank : ∀ x ∈ TauCeti.affineZeroLocus g, (TauCeti.jacobiMatrixAt g x).rank = Fintype.card σ) :
    IsArtinianRing (MvPolynomial σ k ⧸ Ideal.span (Set.range g)) := by
  let I := Ideal.span (Set.range g)
  have : IsNoetherianRing (MvPolynomial σ k) := MvPolynomial.isNoetherianRing
  have : IsNoetherianRing (MvPolynomial σ k ⧸ I) := Ideal.Quotient.isNoetherianRing I
  have : Ring.KrullDimLE 0 (MvPolynomial σ k ⧸ I) := by
    rw [Ring.krullDimLE_zero_iff]
    intro Q hQ
    let P := Q.comap (Ideal.Quotient.mk I)
    have hPprime : P.IsPrime := Ideal.comap_isPrime (Ideal.Quotient.mk I) Q
    have hIP : I ≤ P := Ideal.mk_ker.symm.trans_le (Ideal.ker_le_comap _)
    have hPmax : P.IsMaximal := isMaximal_of_isPrime_of_span_range_le_of_rank_eq hrank hIP
    have hQeq : Q = P.map (Ideal.Quotient.mk I) :=
      (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Q).symm
    rw [hQeq]
    exact (Ideal.map_eq_top_or_isMaximal_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective hPmax).resolve_left
      (Ideal.isPrime_map_quotientMk_of_isPrime hIP).ne_top
  exact IsNoetherianRing.isArtinianRing_of_krullDimLE_zero

/-- If `(TauCeti.jacobiMatrixAt g x).rank = Fintype.card σ` at every `x ∈ TauCeti.affineZeroLocus g`
over an algebraically closed field `k`, then `Ideal.span (Set.range g)` has multiplicity one. -/
theorem isMultiplicityOne_span_range_of_rank_eq
    (hrank : ∀ x ∈ TauCeti.affineZeroLocus g, (TauCeti.jacobiMatrixAt g x).rank = Fintype.card σ) :
    PaperLib.Ideal.IsMultiplicityOne (Ideal.span (Set.range g)) := by
  have := isArtinianRing_quotient_span_range_of_rank_eq hrank
  exact (isMultiplicityOne_span_range_iff_rank_eq g).mpr hrank

/-- If `(TauCeti.jacobiMatrixAt g x).rank = Fintype.card σ` at every `x ∈ TauCeti.affineZeroLocus g`
over an algebraically closed field `k`, then `MvPolynomial σ k ⧸ Ideal.span (Set.range g)` is
reduced. -/
theorem isReduced_quotient_span_range_of_rank_eq
    (hrank : ∀ x ∈ TauCeti.affineZeroLocus g, (TauCeti.jacobiMatrixAt g x).rank = Fintype.card σ) :
    IsReduced (MvPolynomial σ k ⧸ Ideal.span (Set.range g)) :=
  (isMultiplicityOne_span_range_of_rank_eq hrank).isReduced

/-- If `(TauCeti.jacobiMatrixAt g x).rank = Fintype.card σ` at every `x ∈ TauCeti.affineZeroLocus g`
over an algebraically closed field `k`, then `MvPolynomial.affineZeroScheme g` is reduced. -/
theorem isReduced_affineZeroScheme_of_rank_eq
    (hrank : ∀ x ∈ TauCeti.affineZeroLocus g, (TauCeti.jacobiMatrixAt g x).rank = Fintype.card σ) :
    AlgebraicGeometry.IsReduced (affineZeroScheme g) := by
  rw [affineZeroScheme_def, affine_isReduced_iff]
  exact isReduced_quotient_span_range_of_rank_eq hrank

/-- If `(TauCeti.jacobiMatrixAt g x).rank = Fintype.card σ` at every `x ∈ TauCeti.affineZeroLocus g`
over an algebraically closed field `k`, then `MvPolynomial σ k ⧸ Ideal.span (Set.range g)` is a
regular ring. -/
theorem isRegularRing_quotient_span_range_of_rank_eq
    (hrank : ∀ x ∈ TauCeti.affineZeroLocus g, (TauCeti.jacobiMatrixAt g x).rank = Fintype.card σ) :
    IsRegularRing (MvPolynomial σ k ⧸ Ideal.span (Set.range g)) := by
  have := isArtinianRing_quotient_span_range_of_rank_eq hrank
  have := isReduced_quotient_span_range_of_rank_eq hrank
  exact CommRing.isRegularRing_of_isArtinianRing_of_isReduced _

/-- If `(TauCeti.jacobiMatrixAt g x).rank = Fintype.card σ` at every `x ∈ TauCeti.affineZeroLocus g`
over an algebraically closed field `k`, then `MvPolynomial.affineZeroScheme g` is a regular scheme.
-/
theorem isRegular_affineZeroScheme_of_rank_eq
    (hrank : ∀ x ∈ TauCeti.affineZeroLocus g, (TauCeti.jacobiMatrixAt g x).rank = Fintype.card σ) :
    TauCeti.AlgebraicGeometry.IsRegular (affineZeroScheme g) := by
  rw [affineZeroScheme_def, TauCeti.AlgebraicGeometry.isRegular_Spec_iff]
  exact isRegularRing_quotient_span_range_of_rank_eq hrank

end MvPolynomial

end GlobalFullRank

section BaseFieldDescent

namespace MvPolynomial

private lemma map_span_range_baseChange {k₀ K σ τ : Type*} [CommRing k₀] [CommRing K]
    [Algebra k₀ K] (g₀ : τ → MvPolynomial σ k₀) :
    (Ideal.span (Set.range g₀)).map (MvPolynomial.map (algebraMap k₀ K)) =
      Ideal.span (Set.range fun j ↦ (g₀ j).map (algebraMap k₀ K)) := by
  rw [Ideal.map_span, ← Set.range_comp]
  rfl

section GeneralExtension

variable {k₀ K σ τ : Type*} [Field k₀] [Field K] [Algebra k₀ K] [IsAlgClosed K]
  [Fintype σ] [Finite τ] {g₀ : τ → MvPolynomial σ k₀}

/-- **Base-field descent of Artinianness**: if over an algebraically closed extension `K` of `k₀`
the Jacobian matrix of `g₀` has full rank `Fintype.card σ` at every `K`-point of its zero locus,
then `MvPolynomial σ k₀ ⧸ Ideal.span (Set.range g₀)` is Artinian. -/
theorem isArtinianRing_quotient_span_range_of_baseChange_rank_eq
    (hrank : ∀ x ∈ TauCeti.affineZeroLocus (fun j ↦ (g₀ j).map (algebraMap k₀ K)),
      (TauCeti.jacobiMatrixAt (fun j ↦ (g₀ j).map (algebraMap k₀ K)) x).rank = Fintype.card σ) :
    IsArtinianRing (MvPolynomial σ k₀ ⧸ Ideal.span (Set.range g₀)) := by
  have hartK := isArtinianRing_quotient_span_range_of_rank_eq hrank
  rw [← map_span_range_baseChange (k₀ := k₀) (K := K) g₀] at hartK
  exact isArtinianRing_quotient_of_baseChange (Ideal.span (Set.range g₀)) hartK

/-- **Base-field descent of reducedness**: if over an algebraically closed extension `K` of `k₀` the
Jacobian matrix of `g₀` has full rank `Fintype.card σ` at every `K`-point of its zero locus, then
`MvPolynomial σ k₀ ⧸ Ideal.span (Set.range g₀)` is reduced. -/
theorem isReduced_quotient_span_range_of_baseChange_rank_eq
    (hrank : ∀ x ∈ TauCeti.affineZeroLocus (fun j ↦ (g₀ j).map (algebraMap k₀ K)),
      (TauCeti.jacobiMatrixAt (fun j ↦ (g₀ j).map (algebraMap k₀ K)) x).rank = Fintype.card σ) :
    IsReduced (MvPolynomial σ k₀ ⧸ Ideal.span (Set.range g₀)) := by
  have hredK := isReduced_quotient_span_range_of_rank_eq hrank
  rw [← map_span_range_baseChange (k₀ := k₀) (K := K) g₀] at hredK
  exact isReduced_quotient_of_baseChange (Ideal.span (Set.range g₀)) hredK

/-- **Base-field descent of scheme reducedness**: if over an algebraically closed extension `K` of
`k₀` the Jacobian matrix of `g₀` has full rank `Fintype.card σ` at every `K`-point of its zero
locus, then `MvPolynomial.affineZeroScheme g₀` is reduced. -/
theorem isReduced_affineZeroScheme_of_baseChange_rank_eq
    (hrank : ∀ x ∈ TauCeti.affineZeroLocus (fun j ↦ (g₀ j).map (algebraMap k₀ K)),
      (TauCeti.jacobiMatrixAt (fun j ↦ (g₀ j).map (algebraMap k₀ K)) x).rank = Fintype.card σ) :
    AlgebraicGeometry.IsReduced (affineZeroScheme g₀) := by
  rw [affineZeroScheme_def, affine_isReduced_iff]
  exact isReduced_quotient_span_range_of_baseChange_rank_eq (K := K) hrank

/-- **Base-field descent of scheme regularity**: if over an algebraically closed extension `K` of
`k₀` the Jacobian matrix of `g₀` has full rank `Fintype.card σ` at every `K`-point of its zero
locus, then `MvPolynomial.affineZeroScheme g₀` is a regular scheme. -/
theorem isRegular_affineZeroScheme_of_baseChange_rank_eq
    (hrank : ∀ x ∈ TauCeti.affineZeroLocus (fun j ↦ (g₀ j).map (algebraMap k₀ K)),
      (TauCeti.jacobiMatrixAt (fun j ↦ (g₀ j).map (algebraMap k₀ K)) x).rank = Fintype.card σ) :
    TauCeti.AlgebraicGeometry.IsRegular (affineZeroScheme g₀) := by
  have : IsArtinianRing (MvPolynomial σ k₀ ⧸ Ideal.span (Set.range g₀)) :=
    isArtinianRing_quotient_span_range_of_baseChange_rank_eq (K := K) hrank
  have : IsReduced (MvPolynomial σ k₀ ⧸ Ideal.span (Set.range g₀)) :=
    isReduced_quotient_span_range_of_baseChange_rank_eq (K := K) hrank
  have : IsRegularRing (MvPolynomial σ k₀ ⧸ Ideal.span (Set.range g₀)) :=
    CommRing.isRegularRing_of_isArtinianRing_of_isReduced _
  rw [affineZeroScheme_def, TauCeti.AlgebraicGeometry.isRegular_Spec_iff]
  exact this

end GeneralExtension

section AlgebraicClosureExtension

variable {k₀ σ τ : Type*} [Field k₀] [Fintype σ] [Finite τ] {g₀ : τ → MvPolynomial σ k₀}

/-- Specialization of
`PaperLib.MvPolynomial.isArtinianRing_quotient_span_range_of_baseChange_rank_eq` to
`AlgebraicClosure k₀`. -/
theorem isArtinianRing_quotient_span_range_of_algebraicClosure_rank_eq
    (hrank : ∀ x ∈ TauCeti.affineZeroLocus
        (fun j ↦ (g₀ j).map (algebraMap k₀ (AlgebraicClosure k₀))),
      (TauCeti.jacobiMatrixAt
        (fun j ↦ (g₀ j).map (algebraMap k₀ (AlgebraicClosure k₀))) x).rank = Fintype.card σ) :
    IsArtinianRing (MvPolynomial σ k₀ ⧸ Ideal.span (Set.range g₀)) :=
  isArtinianRing_quotient_span_range_of_baseChange_rank_eq (K := AlgebraicClosure k₀) hrank

/-- Specialization of
`PaperLib.MvPolynomial.isReduced_quotient_span_range_of_baseChange_rank_eq` to
`AlgebraicClosure k₀`. -/
theorem isReduced_quotient_span_range_of_algebraicClosure_rank_eq
    (hrank : ∀ x ∈ TauCeti.affineZeroLocus
        (fun j ↦ (g₀ j).map (algebraMap k₀ (AlgebraicClosure k₀))),
      (TauCeti.jacobiMatrixAt
        (fun j ↦ (g₀ j).map (algebraMap k₀ (AlgebraicClosure k₀))) x).rank = Fintype.card σ) :
    IsReduced (MvPolynomial σ k₀ ⧸ Ideal.span (Set.range g₀)) :=
  isReduced_quotient_span_range_of_baseChange_rank_eq (K := AlgebraicClosure k₀) hrank

/-- Specialization of `PaperLib.MvPolynomial.isReduced_affineZeroScheme_of_baseChange_rank_eq` to
`AlgebraicClosure k₀`. -/
theorem isReduced_affineZeroScheme_of_algebraicClosure_rank_eq
    (hrank : ∀ x ∈ TauCeti.affineZeroLocus
        (fun j ↦ (g₀ j).map (algebraMap k₀ (AlgebraicClosure k₀))),
      (TauCeti.jacobiMatrixAt
        (fun j ↦ (g₀ j).map (algebraMap k₀ (AlgebraicClosure k₀))) x).rank = Fintype.card σ) :
    AlgebraicGeometry.IsReduced (affineZeroScheme g₀) :=
  isReduced_affineZeroScheme_of_baseChange_rank_eq (K := AlgebraicClosure k₀) hrank

/-- Specialization of `PaperLib.MvPolynomial.isRegular_affineZeroScheme_of_baseChange_rank_eq` to
`AlgebraicClosure k₀`. -/
theorem isRegular_affineZeroScheme_of_algebraicClosure_rank_eq
    (hrank : ∀ x ∈ TauCeti.affineZeroLocus
        (fun j ↦ (g₀ j).map (algebraMap k₀ (AlgebraicClosure k₀))),
      (TauCeti.jacobiMatrixAt
        (fun j ↦ (g₀ j).map (algebraMap k₀ (AlgebraicClosure k₀))) x).rank = Fintype.card σ) :
    TauCeti.AlgebraicGeometry.IsRegular (affineZeroScheme g₀) :=
  isRegular_affineZeroScheme_of_baseChange_rank_eq (K := AlgebraicClosure k₀) hrank

end AlgebraicClosureExtension

end MvPolynomial

end BaseFieldDescent

section ConcreteWitnesses

namespace MvPolynomial

/-- The positive simple-point system `![X 0 - 1, X 1 - 2]` in `MvPolynomial (Fin 2) k`. -/
noncomputable def positivePointSystem (k : Type*) [CommRing k] :
    Fin 2 → MvPolynomial (Fin 2) k :=
  ![X 0 - 1, X 1 - 2]

/-- Definitional expansion of `PaperLib.MvPolynomial.positivePointSystem`. -/
theorem positivePointSystem_def (k : Type*) [CommRing k] :
    positivePointSystem k = ![X 0 - 1, X 1 - 2] := by
  rfl

@[simp, grind =]
theorem positivePointSystem_zero (k : Type*) [CommRing k] :
    positivePointSystem k 0 = X 0 - 1 := by
  rfl

@[simp, grind =]
theorem positivePointSystem_one (k : Type*) [CommRing k] :
    positivePointSystem k 1 = X 1 - 2 := by
  rfl

/-- The negative double-point system `![X 0 ^ 2, X 1]` in `MvPolynomial (Fin 2) k`. -/
noncomputable def doublePointSystem (k : Type*) [CommRing k] :
    Fin 2 → MvPolynomial (Fin 2) k :=
  ![X 0 ^ 2, X 1]

/-- Definitional expansion of `PaperLib.MvPolynomial.doublePointSystem`. -/
theorem doublePointSystem_def (k : Type*) [CommRing k] :
    doublePointSystem k = ![X 0 ^ 2, X 1] := by
  rfl

@[simp, grind =]
theorem doublePointSystem_zero (k : Type*) [CommRing k] :
    doublePointSystem k 0 = X 0 ^ 2 := by
  rfl

@[simp, grind =]
theorem doublePointSystem_one (k : Type*) [CommRing k] :
    doublePointSystem k 1 = X 1 := by
  rfl

private lemma span_range_positivePointSystem (k : Type*) [CommRing k] :
    Ideal.span (Set.range (positivePointSystem k)) =
      Ideal.span ({X 0 - 1, X 1 - 2} : Set (MvPolynomial (Fin 2) k)) := by
  congr 1
  ext p
  simp only [Set.mem_range, Fin.exists_fin_two, positivePointSystem_zero, positivePointSystem_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private lemma span_range_doublePointSystem (k : Type*) [CommRing k] :
    Ideal.span (Set.range (doublePointSystem k)) =
      Ideal.span ({X 0 ^ 2, X 1} : Set (MvPolynomial (Fin 2) k)) := by
  congr 1
  ext p
  simp only [Set.mem_range, Fin.exists_fin_two, doublePointSystem_zero, doublePointSystem_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private lemma rank_jacobiMatrixAt_doublePointSystem_zero_lt (k : Type*) [Field k] :
    (0 : Fin 2 → k) ∈ TauCeti.affineZeroLocus (doublePointSystem k) ∧
      (TauCeti.jacobiMatrixAt (doublePointSystem k) 0).rank < 2 := by
  refine ⟨?_, ?_⟩
  · rw [TauCeti.mem_affineZeroLocus]
    intro j
    fin_cases j <;> simp
  · change (TauCeti.jacobiMatrixAt (doublePointSystem k) 0).rank < Fintype.card (Fin 2)
    rw [Matrix.rank_lt_card_iff_exists_mulVec_eq_zero]
    refine ⟨![1, 0], fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
    ext j
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply]

private lemma rank_jacobiMatrixAt_positivePointSystem {k K : Type*} [Field k] [Field K]
    [Algebra k K] (x : Fin 2 → K) :
    (TauCeti.jacobiMatrixAt (fun j ↦ (positivePointSystem k j).map (algebraMap k K)) x).rank =
      2 := by
  have hmat : TauCeti.jacobiMatrixAt
      (fun j ↦ (positivePointSystem k j).map (algebraMap k K)) x = 1 := by
    ext j i
    fin_cases j <;> fin_cases i <;>
      simp [positivePointSystem_def, ← map_ofNat C, pderiv_X]
  rw [hmat, Matrix.rank_one, Fintype.card_fin]

private lemma isMultiplicityOne_span_pair_field (k : Type*) [Field k] :
    PaperLib.Ideal.IsMultiplicityOne
      (Ideal.span ({X 0 - 1, X 1 - 2} : Set (MvPolynomial (Fin 2) k))) := by
  let I : Ideal (MvPolynomial (Fin 2) k) := Ideal.span {X 0 - 1, X 1 - 2}
  let x : Fin 2 → k := ![1, 2]
  have hImx : I = pointVanishingIdeal x := by
    rw [pointVanishingIdeal_eq_span_X_sub_C]
    refine congrArg Ideal.span ?_
    ext p
    simp [x, Fin.exists_fin_two]
    tauto
  have hker : RingHom.ker (aeval x : MvPolynomial (Fin 2) k →ₐ[k] k).toRingHom = I := by
    rw [hImx]
    ext p
    simp [pointVanishingIdeal_def]
  have hsurj : Function.Surjective (aeval x : MvPolynomial (Fin 2) k →ₐ[k] k) := fun c ↦
    ⟨C c, by simp⟩
  let eQ : (MvPolynomial (Fin 2) k ⧸ I) ≃ₐ[k] k :=
    (Ideal.quotientEquivAlgOfEq k hker.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hsurj)
  intro P
  have hunit : ∀ a : MvPolynomial (Fin 2) k ⧸ I, a ≠ 0 → IsUnit a := fun a ha0 ↦ by
    have hu : IsUnit (eQ a) := isUnit_iff_ne_zero.mpr (by simpa using eQ.injective.ne ha0)
    simpa using hu.map eQ.symm.toRingHom
  have hPbot : P.asIdeal = ⊥ := by
    rw [eq_bot_iff]
    intro a ha
    by_contra ha0
    exact P.isPrime.ne_top (P.asIdeal.eq_top_of_isUnit_mem ha (hunit a ha0))
  let eLoc : (MvPolynomial (Fin 2) k ⧸ I) ≃ₐ[MvPolynomial (Fin 2) k ⧸ I]
      Localization.AtPrime P.asIdeal :=
    IsLocalization.atUnits (MvPolynomial (Fin 2) k ⧸ I) P.asIdeal.primeCompl
      fun a ha ↦ hunit a (fun h0 ↦ ha (by simpa [hPbot] using h0))
  let eLocInvK : Localization.AtPrime P.asIdeal ≃ₐ[k] (MvPolynomial (Fin 2) k ⧸ I) :=
    { eLoc.symm.toRingEquiv with
      commutes' := fun c ↦ by
        change eLoc.symm (algebraMap (MvPolynomial (Fin 2) k ⧸ I) _
          (algebraMap k (MvPolynomial (Fin 2) k ⧸ I) c)) = _
        rw [AlgEquiv.commutes]
        rfl }
  let eLocK : Localization.AtPrime P.asIdeal ≃ₐ[k] k := eLocInvK.trans eQ
  rw [eLocK.toLinearEquiv.finrank_eq, Module.finrank_self]

private lemma X_zero_notMem_span_double_field (k : Type*) [Field k] :
    (X 0 : MvPolynomial (Fin 2) k) ∉
      Ideal.span ({X 0 ^ 2, X 1} : Set (MvPolynomial (Fin 2) k)) := by
  intro hx
  let φ : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k := aeval ![Polynomial.X, 0]
  have hmem : φ (X 0) ∈ (Ideal.span ({X 0 ^ 2, X 1} : Set (MvPolynomial (Fin 2) k))).map φ :=
    Ideal.mem_map_of_mem _ hx
  have hle : (Ideal.span ({X 0 ^ 2, X 1} : Set (MvPolynomial (Fin 2) k))).map φ ≤
      Ideal.span {Polynomial.X ^ 2} := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨q, hq, rfl⟩
    rcases hq with rfl | rfl
    · simp only [φ, map_pow, aeval_X, Matrix.cons_val_zero]
      exact Ideal.mem_span_singleton_self _
    · simp only [φ, aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one, SetLike.mem_coe]
      exact Ideal.zero_mem _
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (hle hmem)
  have h1 := congrArg (fun p : Polynomial k ↦ p.coeff 1) hr
  simp [φ, sq, mul_assoc] at h1

private lemma not_isReduced_quotient_double_field (k : Type*) [Field k] :
    ¬ IsReduced (MvPolynomial (Fin 2) k ⧸
      Ideal.span ({X 0 ^ 2, X 1} : Set (MvPolynomial (Fin 2) k))) := by
  intro hred
  let I : Ideal (MvPolynomial (Fin 2) k) := Ideal.span {X 0 ^ 2, X 1}
  have hnil : IsNilpotent (Ideal.Quotient.mk I (X 0)) :=
    ⟨2, by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_insert _ _)⟩
  exact X_zero_notMem_span_double_field k (Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero)

private lemma not_isRegular_affineZeroScheme_double_field (k : Type*) [Field k] :
    ¬ TauCeti.AlgebraicGeometry.IsRegular (affineZeroScheme (doublePointSystem k)) := by
  intro hreg
  have hredS : AlgebraicGeometry.IsReduced (affineZeroScheme (doublePointSystem k)) :=
    Scheme.isReduced_of_regularLocus_eq_univ
      (@Scheme.regularLocus_eq_univ (affineZeroScheme (doublePointSystem k)) hreg)
  rw [affineZeroScheme_def, affine_isReduced_iff, span_range_doublePointSystem] at hredS
  exact not_isReduced_quotient_double_field k hredS

/-- Positive witness over `ℚ`: `Ideal.span {X 0 - 1, X 1 - 2}` has multiplicity one. -/
theorem isMultiplicityOne_span_pair_rat :
    PaperLib.Ideal.IsMultiplicityOne
      (Ideal.span ({X 0 - 1, X 1 - 2} : Set (MvPolynomial (Fin 2) ℚ))) :=
  isMultiplicityOne_span_pair_field ℚ

/-- Positive witness over `ℚ`: `MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {X 0 - 1, X 1 - 2}` is
Artinian. -/
theorem isArtinianRing_quotient_span_pair_rat :
    IsArtinianRing (MvPolynomial (Fin 2) ℚ ⧸
      Ideal.span ({X 0 - 1, X 1 - 2} : Set (MvPolynomial (Fin 2) ℚ))) := by
  rw [← span_range_positivePointSystem]
  exact isArtinianRing_quotient_span_range_of_algebraicClosure_rank_eq
    fun x _ ↦ rank_jacobiMatrixAt_positivePointSystem x

/-- Positive witness over `ℚ`: `MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {X 0 - 1, X 1 - 2}` is
reduced. -/
theorem isReduced_quotient_span_pair_rat :
    IsReduced (MvPolynomial (Fin 2) ℚ ⧸
      Ideal.span ({X 0 - 1, X 1 - 2} : Set (MvPolynomial (Fin 2) ℚ))) :=
  isMultiplicityOne_span_pair_rat.isReduced

/-- Positive witness over `ℚ`: `affineZeroScheme ![X 0 - 1, X 1 - 2]` is a regular scheme. -/
theorem isRegular_affineZeroScheme_span_pair_rat :
    TauCeti.AlgebraicGeometry.IsRegular (affineZeroScheme (positivePointSystem ℚ)) :=
  isRegular_affineZeroScheme_of_algebraicClosure_rank_eq
    fun x _ ↦ rank_jacobiMatrixAt_positivePointSystem x

/-- Positive witness over `ZMod 3`: `Ideal.span {X 0 - 1, X 1 - 2}` has multiplicity one. -/
theorem isMultiplicityOne_span_pair_zmod3 :
    PaperLib.Ideal.IsMultiplicityOne (k := ZMod 3)
      (Ideal.span ({X 0 - 1, X 1 - 2} : Set (MvPolynomial (Fin 2) (ZMod 3)))) :=
  isMultiplicityOne_span_pair_field (ZMod 3)

/-- Positive witness over `ZMod 3`: `MvPolynomial (Fin 2) (ZMod 3) ⧸ Ideal.span {X 0 - 1, X 1 -
2}` is Artinian. -/
theorem isArtinianRing_quotient_span_pair_zmod3 :
    IsArtinianRing (MvPolynomial (Fin 2) (ZMod 3) ⧸
      Ideal.span ({X 0 - 1, X 1 - 2} : Set (MvPolynomial (Fin 2) (ZMod 3)))) := by
  rw [← span_range_positivePointSystem]
  exact isArtinianRing_quotient_span_range_of_algebraicClosure_rank_eq
    (k₀ := ZMod 3) fun x _ ↦ rank_jacobiMatrixAt_positivePointSystem x

/-- Positive witness over `ZMod 3`: `MvPolynomial (Fin 2) (ZMod 3) ⧸ Ideal.span {X 0 - 1, X 1 -
2}` is reduced. -/
theorem isReduced_quotient_span_pair_zmod3 :
    IsReduced (MvPolynomial (Fin 2) (ZMod 3) ⧸
      Ideal.span ({X 0 - 1, X 1 - 2} : Set (MvPolynomial (Fin 2) (ZMod 3)))) :=
  isMultiplicityOne_span_pair_zmod3.isReduced

/-- Positive witness over `ZMod 3`: `affineZeroScheme ![X 0 - 1, X 1 - 2]` is a regular scheme. -/
theorem isRegular_affineZeroScheme_span_pair_zmod3 :
    TauCeti.AlgebraicGeometry.IsRegular (affineZeroScheme (positivePointSystem (ZMod 3))) :=
  isRegular_affineZeroScheme_of_algebraicClosure_rank_eq
    (k₀ := ZMod 3) fun x _ ↦ rank_jacobiMatrixAt_positivePointSystem x

/-- Negative witness over `ℚ`: `MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {X 0 ^ 2, X 1}` is not
reduced. -/
theorem not_isReduced_quotient_double_rat :
    ¬ IsReduced (MvPolynomial (Fin 2) ℚ ⧸
      Ideal.span ({X 0 ^ 2, X 1} : Set (MvPolynomial (Fin 2) ℚ))) :=
  not_isReduced_quotient_double_field ℚ

/-- Negative witness over `ℚ`: `Ideal.span {X 0 ^ 2, X 1}` does not have multiplicity one. -/
theorem not_isMultiplicityOne_span_double_rat :
    ¬ PaperLib.Ideal.IsMultiplicityOne
      (Ideal.span ({X 0 ^ 2, X 1} : Set (MvPolynomial (Fin 2) ℚ))) :=
  fun h ↦ not_isReduced_quotient_double_rat h.isReduced

/-- Negative witness over `ℚ`: `affineZeroScheme ![X 0 ^ 2, X 1]` is not a regular scheme. -/
theorem not_isRegular_affineZeroScheme_double_rat :
    ¬ TauCeti.AlgebraicGeometry.IsRegular (affineZeroScheme (doublePointSystem ℚ)) :=
  not_isRegular_affineZeroScheme_double_field ℚ

/-- Negative Jacobian-deficiency witness over `ℚ`: at `0`, `doublePointSystem ℚ` vanishes and has
Jacobian rank `< 2`. -/
theorem rank_jacobiMatrixAt_double_zero_rat :
    (0 : Fin 2 → ℚ) ∈ TauCeti.affineZeroLocus (doublePointSystem ℚ) ∧
      (TauCeti.jacobiMatrixAt (doublePointSystem ℚ) 0).rank < 2 :=
  rank_jacobiMatrixAt_doublePointSystem_zero_lt ℚ

/-- Negative witness over `ZMod 3`: `MvPolynomial (Fin 2) (ZMod 3) ⧸ Ideal.span {X 0 ^ 2, X 1}` is
not reduced. -/
theorem not_isReduced_quotient_double_zmod3 :
    ¬ IsReduced (MvPolynomial (Fin 2) (ZMod 3) ⧸
      Ideal.span ({X 0 ^ 2, X 1} : Set (MvPolynomial (Fin 2) (ZMod 3)))) :=
  not_isReduced_quotient_double_field (ZMod 3)

/-- Negative witness over `ZMod 3`: `Ideal.span {X 0 ^ 2, X 1}` does not have multiplicity one. -/
theorem not_isMultiplicityOne_span_double_zmod3 :
    ¬ PaperLib.Ideal.IsMultiplicityOne (k := ZMod 3)
      (Ideal.span ({X 0 ^ 2, X 1} : Set (MvPolynomial (Fin 2) (ZMod 3)))) :=
  fun h ↦ not_isReduced_quotient_double_zmod3 h.isReduced

/-- Negative witness over `ZMod 3`: `affineZeroScheme ![X 0 ^ 2, X 1]` is not a regular scheme. -/
theorem not_isRegular_affineZeroScheme_double_zmod3 :
    ¬ TauCeti.AlgebraicGeometry.IsRegular (affineZeroScheme (doublePointSystem (ZMod 3))) :=
  not_isRegular_affineZeroScheme_double_field (ZMod 3)

/-- Negative Jacobian-deficiency witness over `ZMod 3`: at `0`, `doublePointSystem (ZMod 3)`
vanishes and has Jacobian rank `< 2`. -/
theorem rank_jacobiMatrixAt_double_zero_zmod3 :
    (0 : Fin 2 → ZMod 3) ∈ TauCeti.affineZeroLocus (doublePointSystem (ZMod 3)) ∧
      (TauCeti.jacobiMatrixAt (doublePointSystem (ZMod 3)) 0).rank < 2 :=
  rank_jacobiMatrixAt_doublePointSystem_zero_lt (ZMod 3)

end MvPolynomial

end ConcreteWitnesses

end PaperLib
