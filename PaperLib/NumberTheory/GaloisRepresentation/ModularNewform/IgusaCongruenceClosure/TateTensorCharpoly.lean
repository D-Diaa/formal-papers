/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.IgusaCongruenceClosure.AffineCharpolyBridge
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveDescent
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RationalModularModel

import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.Tactic.Linarith
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveAffine
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveHecke
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveIsogeny
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularInfinityChart

/-!
# Mod-`ℓ` Tate Identifications and Characteristic-Zero Tensor Charpoly Equivalences

For level `L ≥ 4` (or `L ≥ 5`) and good primes `ℓ ∤ L`, this module proves under standard Lean
axioms:

1. **Unconditional mod-`ℓ` pair counting and direct-`k_Q` Tate identifications**
   (`exists_localRingAt_of_isIntegral`, `isUnit_localRingAt_iff_residue_ne_zero`,
   `unconditional_pair_counting_mod_ell`, `tateNormalForm_Δ_map`,
   `localRingAt_point_of_tate_integral`, `redPlace_tate_identifications`): integral Tate points
   specialize to affine special-fiber places, and matching the Frobenius and Verschiebung–diamond
   coordinates identifies the corresponding places directly over `ResidueFieldAt Q`.
2. **Characteristic-zero tensor charpoly and `ℚ̄` base-change identifications**
   (`finiteDimensional_toAlgebra_of_fieldRange`, `finrank_fieldRange_eq_finrank_toAlgebra`,
   `fieldRange_comp_algEquiv`, `finiteDimensional_comp_algEquiv_fieldRange`,
   `charpoly_mulLeft_comp_algEquiv`, `tensor_basis_finrank_and_charpoly`, `placeEval_pullback_eq`,
   `y1RatTensorAlgClosureEquiv_tateAB`, `fracTensor_algHom_ext`, `autConstExt_tmul`,
   `localDiamondCoordAut_rat_eq`, `y1RatTensorAlgClosureEquiv_diamondAut`,
   `y1RatTensorAlgClosureEquiv_galoisAction`).

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Publ. Math. Soc.
  Japan **11**, Princeton Univ. Press (1971), Ch. 7 (MR314766).
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Math. Studies
  **108**, Princeton Univ. Press (1985), Ch. 12–13 (MR772569).
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM **254**, Springer (2009),
  Ch. 3 (MR2464941).
-/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory IsLocalRing Limits
open NumberField OnePoint PeriodPair UpperHalfPlane
open PaperLib.GaloisRepresentation.ModularNewform
open AlgebraicPicardDescent CastelnuovoCorrespondence ConstantExtensionPlaces
  CorrSpanFunctoriality EichlerShimuraCongruence HeckeCorrRepresentation ModularCurveAffine
  ModularCurveCover ModularCurveDescent ModularCurveHecke ModularCurveIsogeny ModularCurveModel
  ModularCurvePicard ModularCurveReduction ModularCurveSpan ModularDivisorDescent
  ModularDivisorReduction ModularFiberIntegrality ModularInertiaTriviality ModularInfinityChart
  ModularInfinitySmooth ModularJLine ModularPicardReduction ModularProperModel ModularRigidifier
  RationalBaseModel RationalCuspPlace RationalHeckeBase RationalHeckeModel RationalModularModel
  SpanDivisorAction TateFieldPoints
open TauCeti TauCeti.AlgebraicGeometry WeierstrassCurve PointedWeierstrassCurve
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory IntermediateField Matrix NumberField
open scoped PaperLib.GaloisRepresentation.ModularNewform.ModularDivisorReduction
open scoped Polynomial TensorProduct ValuativeRel WeierstrassCurve

namespace PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.IgusaCongruenceClosure

/-! ### 1. Mod-`ℓ` Pair Counting and Direct-`k_Q` Tate Identifications -/

section TateIdentifications

/-- Integral elements over `LocalRingAt Q` in `AlgebraicClosure ℚ` lie in `LocalRingAt Q`. -/
theorem exists_localRingAt_of_isIntegral {ℓ : ℕ} [Fact ℓ.Prime]
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
    {f : (LocalRingAt Q)[X]} (hf : f.Monic) {α : AlgebraicClosure ℚ}
    (hα : (f.map (localRingAtToAlgClosure Q)).IsRoot α) :
    ∃ r : LocalRingAt Q, localRingAtToAlgClosure Q r = α :=
  let _ : Algebra (LocalRingAt Q) (AlgebraicClosure ℚ) := (localRingAtToAlgClosure Q).toAlgebra
  have _ := isFractionRing_localRingAt (ℓ := ℓ) Q
  have _ := valuationRing_localRingAt (ℓ := ℓ) Q
  IsIntegrallyClosed.isIntegral_iff.mp ⟨f, hf, by rwa [← Polynomial.eval_map]⟩

/-- Unit characterization in `LocalRingAt Q` via nonvanishing in `ResidueFieldAt Q`. -/
theorem isUnit_localRingAt_iff_residue_ne_zero (Q : Ideal (𝓞 (AlgebraicClosure ℚ)))
    [Q.IsPrime] [Q.IsMaximal] (x : LocalRingAt Q) :
    IsUnit x ↔ localRingAtToResidueFieldAt Q x ≠ 0 := by
  rw [← localRingAtResidueEquiv_residue Q x,
    (localRingAtResidueEquiv Q).map_ne_zero_iff, residue_ne_zero_iff_isUnit]

private theorem multiset_map_eq_of_prod_X_sub_C_eq {K idx : Type*} [Field K]
    (s : Finset idx) (f : idx → K) (u v : K) (ℓ : ℕ)
    (h : ∏ i ∈ s, (Polynomial.X - Polynomial.C (f i)) =
      (Polynomial.X - Polynomial.C u) * (Polynomial.X - Polynomial.C v) ^ ℓ) :
    s.val.map f = u ::ₘ Multiset.replicate ℓ v := by
  classical
  have hL : (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).roots = s.val.map f := by
    rw [show (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))) =
        ((s.val.map f).map fun c ↦ Polynomial.X - Polynomial.C c).prod by
          rw [Multiset.map_map]; rfl,
      Polynomial.roots_multiset_prod_X_sub_C]
  have hR : ((Polynomial.X - Polynomial.C u) * (Polynomial.X - Polynomial.C v) ^ ℓ).roots =
      u ::ₘ Multiset.replicate ℓ v := by
    rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero u)
      (pow_ne_zero ℓ (Polynomial.X_sub_C_ne_zero v))), Polynomial.roots_X_sub_C,
      Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton,
      Multiset.singleton_add]
  exact hL.symm.trans ((congrArg Polynomial.roots h).trans hR)

private theorem exists_unique_except_of_multiset_eq {K idx : Type*} [DecidableEq idx]
    (s : Finset idx) (f : idx → K) (u v : K) (ℓ : ℕ)
    (h : s.val.map f = u ::ₘ Multiset.replicate ℓ v) :
    ∃ i₀ ∈ s, f i₀ = u ∧ ∀ i ∈ s.erase i₀, f i = v := by
  obtain ⟨i₀, hi₀, hfi₀⟩ := Multiset.mem_map.mp (h ▸ Multiset.mem_cons_self u _)
  refine ⟨i₀, hi₀, hfi₀, fun i hi ↦ ?_⟩
  have her : (s.erase i₀).val.map f = Multiset.replicate ℓ v :=
    (Multiset.cons_inj_right u).mp <| by
      rw [← hfi₀, Finset.erase_val, ← Multiset.map_cons,
        Multiset.cons_erase (Finset.mem_def.mp hi₀), h, hfi₀]
  exact Multiset.eq_of_mem_replicate (her ▸ Multiset.mem_map_of_mem f hi)

/-- **Unconditional mod-`ℓ` pair counting**: if `α`, `β`, and `α + β` each take a value once and
another value `ℓ` times (`ℓ ≥ 2`), then the same unique index carries `(a_V, b_V)` and the
remaining `ℓ` indices carry `(r_a, r_b)`. -/
theorem unconditional_pair_counting_mod_ell {K idx : Type*} [Field K] [DecidableEq idx]
    (ℓ : ℕ) (hℓ2 : 2 ≤ ℓ) (s : Finset idx) (α β : idx → K) (a_V r_a b_V r_b : K)
    (hα : ∏ i ∈ s, (Polynomial.X - Polynomial.C (α i)) =
      (Polynomial.X - Polynomial.C a_V) * (Polynomial.X - Polynomial.C r_a) ^ ℓ)
    (hβ : ∏ i ∈ s, (Polynomial.X - Polynomial.C (β i)) =
      (Polynomial.X - Polynomial.C b_V) * (Polynomial.X - Polynomial.C r_b) ^ ℓ)
    (hαβ : ∏ i ∈ s, (Polynomial.X - Polynomial.C (α i + β i)) =
      (Polynomial.X - Polynomial.C (a_V + b_V)) * (Polynomial.X - Polynomial.C (r_a + r_b)) ^ ℓ) :
    ∃ i₀ ∈ s, (α i₀ = a_V ∧ β i₀ = b_V) ∧ ∀ i ∈ s.erase i₀, α i = r_a ∧ β i = r_b := by
  classical
  have hmα := multiset_map_eq_of_prod_X_sub_C_eq s α a_V r_a ℓ hα
  have hmβ := multiset_map_eq_of_prod_X_sub_C_eq s β b_V r_b ℓ hβ
  have hmαβ :=
    multiset_map_eq_of_prod_X_sub_C_eq s (fun i ↦ α i + β i) (a_V + b_V) (r_a + r_b) ℓ hαβ
  have hcard : s.card = ℓ + 1 := by
    have := congrArg Multiset.card hmα
    simpa only [Multiset.card_map, Finset.card_val, Multiset.card_cons,
      Multiset.card_replicate] using this
  by_cases ha : a_V = r_a
  · obtain ⟨i₀, hi₀, hβ₀, hβ_rest⟩ := exists_unique_except_of_multiset_eq s β b_V r_b ℓ hmβ
    have hall_α (i : idx) (hi : i ∈ s) : α i = r_a :=
      (Multiset.mem_cons.mp (hmα ▸ Multiset.mem_map_of_mem α hi)).elim (·.trans ha)
        Multiset.eq_of_mem_replicate
    exact ⟨i₀, hi₀, ⟨(hall_α i₀ hi₀).trans ha.symm, hβ₀⟩,
      fun i hi ↦ ⟨hall_α i (Finset.mem_of_mem_erase hi), hβ_rest i hi⟩⟩
  · by_cases hb : b_V = r_b
    · obtain ⟨i₀, hi₀, hα₀, hα_rest⟩ := exists_unique_except_of_multiset_eq s α a_V r_a ℓ hmα
      have hall_β (i : idx) (hi : i ∈ s) : β i = r_b :=
        (Multiset.mem_cons.mp (hmβ ▸ Multiset.mem_map_of_mem β hi)).elim (·.trans hb)
          Multiset.eq_of_mem_replicate
      exact ⟨i₀, hi₀, ⟨hα₀, (hall_β i₀ hi₀).trans hb.symm⟩,
        fun i hi ↦ ⟨hα_rest i hi, hall_β i (Finset.mem_of_mem_erase hi)⟩⟩
    · obtain ⟨i_a, hi_a, hα_a, hα_rest⟩ := exists_unique_except_of_multiset_eq s α a_V r_a ℓ hmα
      obtain ⟨i_b, hi_b, hβ_b, hβ_rest⟩ := exists_unique_except_of_multiset_eq s β b_V r_b ℓ hmβ
      have heq : i_a = i_b := by
        by_contra hne
        have hcnt_rhs : ℓ ≤ Multiset.count (r_a + r_b) (s.val.map fun i ↦ α i + β i) := by
          rw [hmαβ, Multiset.count_cons, Multiset.count_replicate_self]; omega
        have hcnt_lhs : Multiset.count (r_a + r_b) (s.val.map fun i ↦ α i + β i) =
            (s.filter fun i ↦ α i + β i = r_a + r_b).card := by
          rw [Multiset.count_map]; change (s.filter fun i ↦ r_a + r_b = α i + β i).card = _
          congr 1; ext i; simp [eq_comm]
        have hsub : (s.filter fun i ↦ α i + β i = r_a + r_b) ⊆ (s.erase i_a).erase i_b :=
          fun i hi ↦ by
            obtain ⟨his, hisum⟩ := Finset.mem_filter.mp hi
            refine Finset.mem_erase.mpr ⟨fun hib ↦ ?_, Finset.mem_erase.mpr ⟨fun hia ↦ ?_, his⟩⟩
            · rw [hib, hα_rest i_b (Finset.mem_erase.mpr ⟨Ne.symm hne, hi_b⟩), hβ_b] at hisum
              exact hb (add_left_cancel hisum)
            · rw [hia, hα_a, hβ_rest i_a (Finset.mem_erase.mpr ⟨hne, hi_a⟩)] at hisum
              exact ha (add_right_cancel hisum)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, hi_b⟩),
          Finset.card_erase_of_mem hi_a, hcard] at hle; omega
      subst heq; exact ⟨i_a, hi_a, ⟨hα_a, hβ_b⟩, fun i hi ↦ ⟨hα_rest i hi, hβ_rest i hi⟩⟩

/-- Ring homomorphism compatibility of the Tate normal form discriminant. -/
theorem tateNormalForm_Δ_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a b : R) :
    f (WeierstrassCurve.tateNormalForm a b).Δ =
      (WeierstrassCurve.tateNormalForm (f a) (f b)).Δ := by
  rw [← WeierstrassCurve.map_Δ, WeierstrassCurve.map_tateNormalForm]

private theorem place_mem_integers_y1CoordRing_of_tate_elliptic (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (K : Type) [Field K] [IsAlgClosed K] [IsDomain (Y1CoordRing K L)] (hLK : IsUnit (L : K))
    (hFK : IsFunctionField K (ModularCurveReduction.Y1FunctionField K L))
    (P : Place K (ModularCurveReduction.Y1FunctionField K L))
    (ha : algebraMap (Y1CoordRing K L) _ (y1CoordA K L h4) ∈ P.integers)
    (hb : algebraMap (Y1CoordRing K L) _ (y1CoordB K L h4) ∈ P.integers)
    (hΔ : (WeierstrassCurve.tateNormalForm
        (placeEval hFK P ⟨algebraMap (Y1CoordRing K L) _ (y1CoordA K L h4), ha⟩)
        (placeEval hFK P ⟨algebraMap (Y1CoordRing K L) _ (y1CoordB K L h4), hb⟩)).Δ ≠ 0) :
    ∃ (hmem : ∀ x : Y1CoordRing K L, algebraMap (Y1CoordRing K L) _ x ∈ P.integers),
      placeEvalCoordHom L K hFK P hmem (y1CoordA K L h4) =
        placeEval hFK P ⟨algebraMap (Y1CoordRing K L) _ (y1CoordA K L h4), ha⟩ ∧
      placeEvalCoordHom L K hFK P hmem (y1CoordB K L h4) =
        placeEval hFK P ⟨algebraMap (Y1CoordRing K L) _ (y1CoordB K L h4), hb⟩ := by
  let A := Y1CoordRing K L; let F := ModularCurveReduction.Y1FunctionField K L
  let aI : P.integers := ⟨algebraMap A F (y1CoordA K L h4), ha⟩
  let bI : P.integers := ⟨algebraMap A F (y1CoordB K L h4), hb⟩
  have hΔI_unit : IsUnit (WeierstrassCurve.tateNormalForm aI bI).Δ := by
    by_contra hnu
    exact hΔ ((tateNormalForm_Δ_map (placeEval hFK P).toRingHom aI bI).symm.trans
      ((placeEval_eq_zero_iff hFK P _).mpr ((mem_maximalIdeal _).mpr hnu)))
  have _ : (WeierstrassCurve.tateNormalForm aI bI).IsElliptic := ⟨hΔI_unit⟩
  have _ : (WeierstrassCurve.tateNormalForm (y1CoordA K L h4) (y1CoordB K L h4)).IsElliptic :=
    ⟨isUnit_tateNormalForm_y1Coord_Δ K L h4⟩
  have hj_mem : algebraMap A F (y1JInvariant K L) ∈ P.integers := by
    have hcurv :
        (WeierstrassCurve.tateNormalForm (y1CoordA K L h4) (y1CoordB K L h4)).map (algebraMap A F) =
          (WeierstrassCurve.tateNormalForm aI bI).map (algebraMap P.integers F) := by
      rw [WeierstrassCurve.map_tateNormalForm, WeierstrassCurve.map_tateNormalForm]; rfl
    have hj_congr : ∀ (U₁ U₂ : WeierstrassCurve F) [U₁.IsElliptic] [U₂.IsElliptic],
        U₁ = U₂ → U₁.j = U₂.j := by rintro _ _ _ _ rfl; rfl
    have hj_eq : algebraMap A F (y1JInvariant K L) =
        algebraMap P.integers F (WeierstrassCurve.tateNormalForm aI bI).j := by
      rw [y1JInvariant_eq_tateNormalForm_j K L h4, ← WeierstrassCurve.map_j]
      exact (hj_congr _ _ hcurv).trans
        (WeierstrassCurve.map_j (W := WeierstrassCurve.tateNormalForm aI bI)
          (algebraMap P.integers F))
    rw [hj_eq]; exact (WeierstrassCurve.tateNormalForm aI bI).j.2
  refine ⟨fun x ↦ ?_, placeEvalCoordHom_apply .., placeEvalCoordHom_apply ..⟩
  let _ : Algebra K[X] A := (y1JAlgHom K L h4).toRingHom.toAlgebra
  have _ : Module.Finite K[X] A :=
    RingHom.finite_algebraMap.mp (ModularJLine.finite_y1JAlgHom K L h4 hLK)
  obtain ⟨q, hq_monic, hq_eval⟩ := Algebra.IsIntegral.isIntegral (R := K[X]) x
  let evJ : K[X] →+* P.integers :=
    (Polynomial.aeval (⟨algebraMap A F (y1JInvariant K L), hj_mem⟩ : P.integers)).toRingHom
  have hcomp :
      (algebraMap P.integers F).comp evJ = (algebraMap A F).comp (y1JAlgHom K L h4).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c; simp only [RingHom.comp_apply, evJ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.aeval_C, y1JAlgHom_C]
      exact (IsScalarTower.algebraMap_apply K P.integers F c).symm.trans
        (IsScalarTower.algebraMap_apply K A F c)
    · simp [evJ, y1JAlgHom_X]; rfl
  have hint : IsIntegral P.integers (algebraMap A F x) := ⟨q.map evJ, hq_monic.map evJ, by
    rw [Polynomial.eval₂_map, hcomp]
    have h1 := congrArg (algebraMap A F) hq_eval; rwa [map_zero, Polynomial.hom_eval₂] at h1⟩
  exact (IsIntegrallyClosed.isIntegral_iff.mp hint).elim fun r hr ↦ hr ▸ r.2

/-- Lifting a place of `Y₁(L)_{ℚ̄}` whose Tate coordinates are `LocalRingAt Q`-integral with
nonvanishing mod-`Q` discriminant to a special-fiber affine point. -/
theorem localRingAt_point_of_tate_integral (L ℓ : ℕ) [NeZero L] [hℓ : Fact ℓ.Prime]
    (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)]
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
    [Q.IsMaximal] [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    (P : Place (AlgebraicClosure ℚ) (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L))
    (ha : algebraMap (Y1CoordRing (AlgebraicClosure ℚ) L) _
      (y1CoordA (AlgebraicClosure ℚ) L h4) ∈ P.integers)
    (hb : algebraMap (Y1CoordRing (AlgebraicClosure ℚ) L) _
      (y1CoordB (AlgebraicClosure ℚ) L h4) ∈ P.integers)
    (aW bW : LocalRingAt Q)
    (haW : localRingAtToAlgClosure Q aW = placeEval
      (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4) P
      ⟨algebraMap (Y1CoordRing (AlgebraicClosure ℚ) L) _ (y1CoordA (AlgebraicClosure ℚ) L h4), ha⟩)
    (hbW : localRingAtToAlgClosure Q bW = placeEval
      (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4) P
      ⟨algebraMap (Y1CoordRing (AlgebraicClosure ℚ) L) _ (y1CoordB (AlgebraicClosure ℚ) L h4), hb⟩)
    (hΔ_ne : localRingAtToResidueFieldAt Q (WeierstrassCurve.tateNormalForm aW bW).Δ ≠ 0) :
    ∃ ψk : Y1CoordRing (ResidueFieldAt Q) L →ₐ[ResidueFieldAt Q] ResidueFieldAt Q,
      redPlace L ℓ h4 hℓL Q P = localAffinePointToPlace L ℓ h4 hℓL (ResidueFieldAt Q) ψk ∧
      ψk (y1CoordA (ResidueFieldAt Q) L h4) = localRingAtToResidueFieldAt Q aW ∧
      ψk (y1CoordB (ResidueFieldAt Q) L h4) = localRingAtToResidueFieldAt Q bW := by
  let W := LocalRingAt Q; let Ω := AlgebraicClosure ℚ; let kQ := ResidueFieldAt Q
  let hFΩ := ModularJLine.isFunctionField_y1FunctionField_algClosure L h4
  have hLΩ : IsUnit (L : Ω) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
  have hLW : IsUnit (L : W) := by
    simpa only [map_natCast] using
      (isUnit_natCast_zLocAt L ℓ hℓL).map (zLocAtToLocalRingAt (ℓ := ℓ) Q)
  have hΔW_unit := (isUnit_localRingAt_iff_residue_ne_zero Q _).mpr hΔ_ne
  have _ : (WeierstrassCurve.tateNormalForm aW bW).IsElliptic := ⟨hΔW_unit⟩
  have hΔΩ_ne : (WeierstrassCurve.tateNormalForm
      (placeEval hFΩ P ⟨algebraMap (Y1CoordRing Ω L) _ (y1CoordA Ω L h4), ha⟩)
      (placeEval hFΩ P ⟨algebraMap (Y1CoordRing Ω L) _ (y1CoordB Ω L h4), hb⟩)).Δ ≠ 0 := by
    rw [← haW, ← hbW, ← tateNormalForm_Δ_map (localRingAtToAlgClosure Q) aW bW]
    exact (hΔW_unit.map (localRingAtToAlgClosure Q)).ne_zero
  obtain ⟨hmem, hψa, hψb⟩ :=
    place_mem_integers_y1CoordRing_of_tate_elliptic L h4 Ω hLΩ hFΩ P ha hb hΔΩ_ne
  let ψK := placeEvalCoordHom L Ω hFΩ P hmem
  have hP_eq : P = localAffinePointToPlace L ℓ h4 hℓL Ω ψK :=
    (localAffinePointToPlace_eq_iff L ℓ h4 hℓL Ω ψK P).mpr fun a ↦
      ⟨P.mem_integers_iff.mp (hmem a), by
        rw [placeEvalCoordHom_apply]
        exact (P.mem_maximalIdeal_iff_valuation_lt_one (f := ⟨_, hmem a⟩)).symm.trans
          (placeEval_eq_zero_iff hFΩ P ⟨_, hmem a⟩).symm⟩
  let jW : W := (WeierstrassCurve.tateNormalForm aW bW).j
  have hjK : ψK (y1JInvariant Ω L) = localRingAtToAlgClosure Q jW := by
    have _ : (WeierstrassCurve.tateNormalForm (y1CoordA Ω L h4) (y1CoordB Ω L h4)).IsElliptic :=
      ⟨isUnit_tateNormalForm_y1Coord_Δ Ω L h4⟩
    have hcurv : (WeierstrassCurve.tateNormalForm (y1CoordA Ω L h4) (y1CoordB Ω L h4)).map
        ψK.toRingHom = (WeierstrassCurve.tateNormalForm aW bW).map (localRingAtToAlgClosure Q) := by
      rw [WeierstrassCurve.map_tateNormalForm, WeierstrassCurve.map_tateNormalForm]
      change WeierstrassCurve.tateNormalForm (ψK _) (ψK _) = WeierstrassCurve.tateNormalForm _ _
      rw [hψa, hψb, haW, hbW]
    have hj_congr : ∀ (U₁ U₂ : WeierstrassCurve Ω) [U₁.IsElliptic] [U₂.IsElliptic],
        U₁ = U₂ → U₁.j = U₂.j := by rintro _ _ _ _ rfl; rfl
    rw [y1JInvariant_eq_tateNormalForm_j Ω L h4]
    exact (WeierstrassCurve.map_j (W := WeierstrassCurve.tateNormalForm (y1CoordA Ω L h4)
        (y1CoordB Ω L h4)) ψK.toRingHom).symm.trans
      ((hj_congr _ _ hcurv).trans
        (WeierstrassCurve.map_j (W := WeierstrassCurve.tateNormalForm aW bW)
          (localRingAtToAlgClosure Q)))
  have hlift (x : Y1CoordRing W L) : ∃ r : W,
      localRingAtToAlgClosure Q r = ψK (y1CoordRingMap (localRingAtToAlgClosure Q) L h4 x) := by
    let _ : Algebra W[X] (Y1CoordRing W L) := (y1JAlgHom W L h4).toRingHom.toAlgebra
    have _ : Module.Finite W[X] (Y1CoordRing W L) :=
      RingHom.finite_algebraMap.mp (ModularJLine.finite_y1JAlgHom W L h4 hLW)
    obtain ⟨q, hq_monic, hq_eval⟩ := Algebra.IsIntegral.isIntegral (R := W[X]) x
    let evJ : W[X] →+* W := (Polynomial.aeval jW).toRingHom
    have hcomp : (localRingAtToAlgClosure Q).comp evJ =
        (ψK.toRingHom.comp (y1CoordRingMap (localRingAtToAlgClosure Q) L h4)).comp
          (y1JAlgHom W L h4).toRingHom := by
      apply Polynomial.ringHom_ext
      · intro c; change localRingAtToAlgClosure Q (Polynomial.aeval jW (Polynomial.C c)) =
          ψK (y1CoordRingMap _ L h4 (y1JAlgHom W L h4 (Polynomial.C c)))
        rw [Polynomial.aeval_C, y1JAlgHom_C, y1CoordRingMap_algebraMap, AlgHom.commutes]; rfl
      · change localRingAtToAlgClosure Q (Polynomial.aeval jW Polynomial.X) =
          ψK (y1CoordRingMap _ L h4 (y1JAlgHom W L h4 Polynomial.X))
        rw [Polynomial.aeval_X, y1JAlgHom_X, y1CoordRingMap_y1JInvariant, hjK]
    refine exists_localRingAt_of_isIntegral (ℓ := ℓ) Q (hq_monic.map evJ) ?_
    rw [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_map, hcomp]
    have h1 :=
      congrArg (ψK.toRingHom.comp (y1CoordRingMap (localRingAtToAlgClosure Q) L h4)) hq_eval
    rwa [map_zero, Polynomial.hom_eval₂] at h1
  let ψW : Y1CoordRing W L →ₐ[W] W :=
    { toFun := fun x ↦ (hlift x).choose
      map_one' := injective_localRingAtToAlgClosure Q <| by
        rw [(hlift 1).choose_spec, map_one, map_one, map_one]
      map_mul' := fun x y ↦ injective_localRingAtToAlgClosure Q <| by
        rw [(hlift (x * y)).choose_spec, map_mul, map_mul, map_mul, (hlift x).choose_spec,
          (hlift y).choose_spec]
      map_zero' := injective_localRingAtToAlgClosure Q <| by
        rw [(hlift 0).choose_spec, map_zero, map_zero, map_zero]
      map_add' := fun x y ↦ injective_localRingAtToAlgClosure Q <| by
        rw [(hlift (x + y)).choose_spec, map_add, map_add, map_add, (hlift x).choose_spec,
          (hlift y).choose_spec]
      commutes' := fun c ↦ injective_localRingAtToAlgClosure Q <| by
        rw [(hlift (algebraMap W _ c)).choose_spec, y1CoordRingMap_algebraMap, AlgHom.commutes]
        rfl }
  have hψW_K (x : Y1CoordRing W L) : localRingAtToAlgClosure Q (ψW x) =
      ψK (y1CoordRingMap (localRingAtToAlgClosure Q) L h4 x) := (hlift x).choose_spec
  let liftW := Algebra.TensorProduct.lift (AlgHom.id W kQ) ((Algebra.ofId W kQ).comp ψW)
    fun _ _ ↦ Commute.all _ _
  let ψk : Y1CoordRing kQ L →ₐ[kQ] kQ :=
    ({ toRingHom := liftW.toRingHom
       commutes' := fun s ↦ by change liftW (s ⊗ₜ[W] 1) = s; simp [liftW] } :
        kQ ⊗[W] Y1CoordRing W L →ₐ[kQ] kQ).comp
      (y1CoordRingBaseChangeEquiv W kQ L h4 hLW).symm.toAlgHom
  have hψW_k (x : Y1CoordRing W L) : localRingAtToResidueFieldAt Q (ψW x) =
      ψk (y1CoordRingMap (localRingAtToResidueFieldAt Q) L h4 x) := by
    have h1 : y1CoordRingMap (localRingAtToResidueFieldAt Q) L h4 x =
        y1CoordRingBaseChangeEquiv W kQ L h4 hLW (1 ⊗ₜ[W] x) := by
      rw [y1CoordRingBaseChangeEquiv_tmul, map_one, _root_.one_mul]; rfl
    rw [h1]; change _ = liftW ((y1CoordRingBaseChangeEquiv W kQ L h4 hLW).symm
      (y1CoordRingBaseChangeEquiv W kQ L h4 hLW _))
    rw [AlgEquiv.symm_apply_apply]; simp [liftW]; rfl
  have hψW_a : ψW (y1CoordA W L h4) = aW := injective_localRingAtToAlgClosure Q <| by
    rw [hψW_K, y1CoordRingMap_y1CoordA, hψa, haW]
  have hψW_b : ψW (y1CoordB W L h4) = bW := injective_localRingAtToAlgClosure Q <| by
    rw [hψW_K, y1CoordRingMap_y1CoordB, hψb, hbW]
  exact ⟨ψk,
    by rw [hP_eq]; exact redPlace_localAffinePoint_compat L ℓ h4 hℓL Q ψW ψK hψW_K ψk hψW_k,
    by rw [← y1CoordRingMap_y1CoordA (localRingAtToResidueFieldAt Q) L h4, ← hψW_k, hψW_a],
    by rw [← y1CoordRingMap_y1CoordB (localRingAtToResidueFieldAt Q) L h4, ← hψW_k, hψW_b]⟩

/-- **Direct-`k_Q` Tate coordinate place identifications**: matching the Frobenius and
Verschiebung–diamond branches directly on `Place (ResidueFieldAt Q) (Y1FunctionField k_Q L)`. -/
theorem redPlace_tate_identifications (L ℓ : ℕ) [NeZero L] [hℓ : Fact ℓ.Prime]
    (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)]
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
    [Q.IsMaximal] [CharP (ResidueFieldAt Q) ℓ]
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)] [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    (v P : Place (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L))
    (φk ψk : Y1CoordRing (ResidueFieldAt Q) L →ₐ[ResidueFieldAt Q] ResidueFieldAt Q)
    (hv_red : redPlace L ℓ h4 hℓL Q v = localAffinePointToPlace L ℓ h4 hℓL (ResidueFieldAt Q) φk)
    (hP_red : redPlace L ℓ h4 hℓL Q P = localAffinePointToPlace L ℓ h4 hℓL (ResidueFieldAt Q) ψk) :
    let kQ := ResidueFieldAt Q
    let u_ℓ : (ZMod L)ˣ := ZMod.unitOfCoprime ℓ (hℓ.out.coprime_iff_not_dvd.mpr hℓL)
    (ψk (y1CoordA kQ L h4) = φk (y1CoordA kQ L h4) ^ ℓ ∧
     ψk (y1CoordB kQ L h4) = φk (y1CoordB kQ L h4) ^ ℓ →
       redPlace L ℓ h4 hℓL Q P = y1FrobPlace L ℓ h4 Q (redPlace L ℓ h4 hℓL Q v)) ∧
    (ψk (y1CoordA kQ L h4) ^ ℓ = φk (localDiamondCoordAut kQ L h4 u_ℓ (y1CoordA kQ L h4)) ∧
     ψk (y1CoordB kQ L h4) ^ ℓ = φk (localDiamondCoordAut kQ L h4 u_ℓ (y1CoordB kQ L h4)) →
       redPlace L ℓ h4 hℓL Q P =
         (y1FrobPlace L ℓ h4 Q).symm (placeEquivOfAlgEquiv
           (localDiamondFuncAut kQ L h4 u_ℓ⁻¹) (redPlace L ℓ h4 hℓL Q v))) := by
  intro kQ u_ℓ
  let _ := isIntegral_x1Fiber_of_charP kQ h4 hℓL rfl
  let _ : ExpChar kQ ℓ := ExpChar.prime hℓ.out
  have hLkQ : IsUnit (L : kQ) := isUnit_natCast_of_charP kQ hℓL
  let frob := frobResidueFieldAtEquiv ℓ Q
  let frobFunc := y1FuncEquivOfRingEquiv L h4 frob
  let frobPt (η : Y1CoordRing kQ L →ₐ[kQ] kQ) : Y1CoordRing kQ L →ₐ[kQ] kQ :=
    { toRingHom := frob.toRingHom.comp (η.toRingHom.comp (y1CoordRingMap frob.symm.toRingHom L h4))
      commutes' := fun c ↦ by
        change frob (η (y1CoordRingMap frob.symm.toRingHom L h4 (algebraMap kQ _ c))) = c
        rw [y1CoordRingMap_algebraMap, η.commutes, Algebra.algebraMap_self, RingHom.id_apply]
        exact frob.apply_symm_apply c }
  have hfrob_place (η : Y1CoordRing kQ L →ₐ[kQ] kQ) :
      y1FrobPlace L ℓ h4 Q (localAffinePointToPlace L ℓ h4 hℓL kQ η) =
        localAffinePointToPlace L ℓ h4 hℓL kQ (frobPt η) :=
    (localAffinePointToPlace_eq_iff L ℓ h4 hℓL kQ (frobPt η) _).mpr fun a ↦ by
      rw [y1FrobPlace_valuation, show frobFunc.symm (algebraMap _ _ a) =
          algebraMap _ _ (y1CoordRingMap frob.symm.toRingHom L h4 a) from
        frobFunc.injective (by
          rw [RingEquiv.apply_symm_apply, y1FuncEquivOfRingEquiv_algebraMap]
          congr 1; change a = ((y1CoordRingMap frob.toRingHom L h4).comp
            (y1CoordRingMap frob.symm.toRingHom L h4)) a
          rw [← y1CoordRingMap_comp,
            show frob.toRingHom.comp frob.symm.toRingHom = RingHom.id _ from
              RingHom.ext frob.apply_symm_apply, y1CoordRingMap_id]; rfl)]
      have h1 := localAffinePointToPlace_ord_nonneg_and_pos_iff L ℓ h4 hℓL kQ η
        (y1CoordRingMap frob.symm.toRingHom L h4 a)
      exact ⟨h1.1, h1.2.trans (map_eq_zero_iff frob frob.injective).symm⟩
  constructor
  · rintro ⟨ha, hb⟩
    rw [hP_red, hv_red, hfrob_place φk]
    congr 1; refine y1CoordRing_algHom_ext L h4 hLkQ ?_ ?_
    · change ψk (y1CoordA kQ L h4) = frob (φk (y1CoordRingMap frob.symm.toRingHom L h4 _))
      rw [y1CoordRingMap_y1CoordA, frobResidueFieldAtEquiv_apply, ha]
    · change ψk (y1CoordB kQ L h4) = frob (φk (y1CoordRingMap frob.symm.toRingHom L h4 _))
      rw [y1CoordRingMap_y1CoordB, frobResidueFieldAtEquiv_apply, hb]
  · rintro ⟨ha, hb⟩
    apply (y1FrobPlace L ℓ h4 Q).injective
    rw [Equiv.apply_symm_apply, hP_red, hv_red, hfrob_place ψk]
    have hdiam : placeEquivOfAlgEquiv (localDiamondFuncAut kQ L h4 u_ℓ⁻¹)
        (localAffinePointToPlace L ℓ h4 hℓL kQ φk) =
        localAffinePointToPlace L ℓ h4 hℓL kQ
          (φk.comp (localDiamondCoordAut kQ L h4 u_ℓ).toAlgHom) :=
      (localAffinePointToPlace_eq_iff L ℓ h4 hℓL kQ _ _).mpr fun a ↦ by
        rw [placeEquivOfAlgEquiv_valuation,
          show (localDiamondFuncAut kQ L h4 u_ℓ⁻¹).symm (algebraMap _ _ a) =
            algebraMap _ _ (localDiamondCoordAut kQ L h4 u_ℓ a) by
              change (localDiamondFuncAut kQ L h4 u_ℓ⁻¹)⁻¹ (algebraMap _ _ a) = _
              rw [← localDiamondFuncAut_inv, inv_inv]
              exact localDiamondFuncAut_algebraMap kQ L h4 u_ℓ a]
        exact localAffinePointToPlace_ord_nonneg_and_pos_iff L ℓ h4 hℓL kQ φk _
    rw [hdiam]; congr 1; refine y1CoordRing_algHom_ext L h4 hLkQ ?_ ?_
    · change frob (ψk (y1CoordRingMap frob.symm.toRingHom L h4 _)) =
        φk (localDiamondCoordAut kQ L h4 u_ℓ (y1CoordA kQ L h4))
      rw [y1CoordRingMap_y1CoordA, frobResidueFieldAtEquiv_apply, ha]
    · change frob (ψk (y1CoordRingMap frob.symm.toRingHom L h4 _)) =
        φk (localDiamondCoordAut kQ L h4 u_ℓ (y1CoordB kQ L h4))
      rw [y1CoordRingMap_y1CoordB, frobResidueFieldAtEquiv_apply, hb]

end TateIdentifications

/-! ### 2. Characteristic-Zero Tensor Charpoly and `ℚ̄` Base-Change Identifications -/

section TensorCharpolyAndRatEquivs

private def ringEquivFieldRange {k F E : Type*} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] (emb : F →ₐ[k] E) : F ≃+* emb.fieldRange :=
  RingEquiv.ofBijective
    ({ toFun := fun x ↦ ⟨emb x, ⟨x, rfl⟩⟩, map_one' := Subtype.ext (map_one emb),
       map_mul' := fun x y ↦ Subtype.ext (map_mul emb x y),
       map_zero' := Subtype.ext (map_zero emb),
       map_add' := fun x y ↦ Subtype.ext (map_add emb x y) } :
      F →+* emb.fieldRange)
    ⟨fun _ _ h ↦ emb.injective (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩

/-- Finite-dimensionality transfer from `emb.fieldRange` to the `emb.toAlgebra` structure. -/
theorem finiteDimensional_toAlgebra_of_fieldRange {k F E : Type*} [Field k] [Field F]
    [Field E] [Algebra k F] [Algebra k E] (emb : F →ₐ[k] E) [FiniteDimensional emb.fieldRange E]
    [Algebra F E] (hAlg : algebraMap F E = emb.toRingHom) : FiniteDimensional F E :=
  Module.Finite.of_equiv_equiv (ringEquivFieldRange emb).symm (RingEquiv.refl E)
    (RingHom.ext fun x ↦ by
      rw [hAlg]; change emb ((ringEquivFieldRange emb).symm x) = x.1
      exact congrArg Subtype.val ((ringEquivFieldRange emb).apply_symm_apply x))

/-- Equality of vector-space dimensions over `emb.fieldRange` and over `F`. -/
theorem finrank_fieldRange_eq_finrank_toAlgebra {k F E : Type*} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] (emb : F →ₐ[k] E) [FiniteDimensional emb.fieldRange E]
    [Algebra F E] (hAlg : algebraMap F E = emb.toRingHom) :
    Module.finrank emb.fieldRange E = Module.finrank F E := by
  have _ := finiteDimensional_toAlgebra_of_fieldRange emb hAlg
  let e := ringEquivFieldRange emb; let b := Module.finBasis F E
  have hli : LinearIndependent emb.fieldRange b := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hg' : ∑ i, e.symm (g i) • b i = 0 := (Finset.sum_congr rfl fun i _ ↦ by
      rw [Algebra.smul_def, hAlg]; change emb (e.symm (g i)) * b i = (g i).1 * b i
      exact congrArg (· * b i) (congrArg Subtype.val (e.apply_symm_apply (g i)))).trans hg
    intro i; apply e.symm.injective; rw [map_zero]
    exact Fintype.linearIndependent_iff.mp b.linearIndependent _ hg' i
  have hsp : Submodule.span emb.fieldRange (Set.range b) = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    rw [← b.sum_repr z]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [show b.repr z i • b i = e (b.repr z i) • b i by
      rw [Algebra.smul_def, Algebra.smul_def, hAlg]; rfl]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact (Module.finrank_eq_card_basis (Module.Basis.mk hli hsp.ge)).trans (Fintype.card_fin _)

/-- Field-range invariance under precomposition by a `k`-algebra equivalence. -/
theorem fieldRange_comp_algEquiv {k F₁ F₂ E : Type*} [Field k] [Field F₁] [Field F₂]
    [Field E] [Algebra k F₁] [Algebra k F₂] [Algebra k E] (f : F₂ →ₐ[k] E) (e : F₁ ≃ₐ[k] F₂) :
    (f.comp e.toAlgHom).fieldRange = f.fieldRange := by
  ext x; simp only [AlgHom.mem_fieldRange, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨e y, hy⟩, fun ⟨y, hy⟩ ↦ ⟨e.symm y, by simpa using hy⟩⟩

/-- Finite-dimensionality invariance under precomposition by a `k`-algebra equivalence. -/
theorem finiteDimensional_comp_algEquiv_fieldRange {k F₁ F₂ E : Type*} [Field k] [Field F₁]
    [Field F₂] [Field E] [Algebra k F₁] [Algebra k F₂] [Algebra k E] (f : F₂ →ₐ[k] E)
    (e : F₁ ≃ₐ[k] F₂) [FiniteDimensional f.fieldRange E] :
    FiniteDimensional (f.comp e.toAlgHom).fieldRange E :=
  Module.Finite.of_equiv_equiv
    (IntermediateField.equivOfEq (fieldRange_comp_algEquiv f e).symm).toRingEquiv
    (RingEquiv.refl E) (RingHom.ext fun _ ↦ rfl)

/-- Transport of multiplication characteristic polynomials along a base-field equivalence `e`. -/
theorem charpoly_mulLeft_comp_algEquiv {k F₁ F₂ E : Type*} [Field k] [Field F₁] [Field F₂]
    [Field E] [Algebra k F₁] [Algebra k F₂] [Algebra k E] (f : F₁ →ₐ[k] E) (e : F₁ ≃ₐ[k] F₂)
    [FiniteDimensional f.fieldRange E] [Algebra F₁ E] (hAlg₁ : algebraMap F₁ E = f.toRingHom)
    [Algebra F₂ E] (hAlg₂ : algebraMap F₂ E = (f.comp e.symm.toAlgHom).toRingHom) (y : E) :
    have _ := finiteDimensional_toAlgebra_of_fieldRange f hAlg₁
    have _ := finiteDimensional_comp_algEquiv_fieldRange f e.symm
    have _ := finiteDimensional_toAlgebra_of_fieldRange (f.comp e.symm.toAlgHom) hAlg₂
    let _ := Module.Free.of_divisionRing F₁ E; let _ := Module.Free.of_divisionRing F₂ E
    (LinearMap.mulLeft F₂ y).charpoly = ((LinearMap.mulLeft F₁ y).charpoly).map e.toRingHom := by
  classical
  intro _ _ _ _ _; let bA := Module.finBasis F₁ E
  let b₂ : Module.Basis (Fin (Module.finrank F₁ E)) F₂ E := Module.Basis.mk
    (Fintype.linearIndependent_iff.mpr fun g hg ↦ by
      have hg' : ∑ i, e.symm (g i) • bA i = 0 := (Finset.sum_congr rfl fun i _ ↦ by
        rw [Algebra.smul_def, Algebra.smul_def, hAlg₁, hAlg₂]; rfl).trans hg
      intro i; exact e.symm.injective (by
        rw [map_zero]; exact Fintype.linearIndependent_iff.mp bA.linearIndependent _ hg' i))
    (fun z _ ↦ by
      rw [← bA.sum_repr z]; refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [show bA.repr z i • bA i = e (bA.repr z i) • bA i by
        rw [Algebra.smul_def, Algebra.smul_def, hAlg₁, hAlg₂]
        change f (bA.repr z i) * bA i = f (e.symm (e (bA.repr z i))) * bA i
        rw [AlgEquiv.symm_apply_apply]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  rw [← LinearMap.charpoly_toMatrix _ b₂, ← LinearMap.charpoly_toMatrix _ bA, ← Matrix.charpoly_map]
  congr 1; ext i j
  rw [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    LinearMap.mulLeft_apply, LinearMap.mulLeft_apply]
  have hrepr : b₂.repr (y * b₂ j) = (bA.repr (y * bA j)).mapRange e.toRingHom (map_zero _) := by
    apply b₂.repr.symm.injective
    rw [LinearEquiv.symm_apply_apply, Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype _ (fun i a ↦ a • b₂ i) (fun _ ↦ zero_smul _ _),
      show b₂ j = bA j by simp [b₂]]
    conv_lhs => rw [← bA.sum_repr (y * bA j)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show b₂ k = bA k by simp [b₂], Finsupp.mapRange_apply, Algebra.smul_def, Algebra.smul_def,
      hAlg₁, hAlg₂]
    change f (bA.repr (y * bA j) k) * bA k = f (e.symm (e (bA.repr (y * bA j) k))) * bA k
    rw [AlgEquiv.symm_apply_apply]
  rw [hrepr, Finsupp.mapRange_apply]

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

/-- Base-change invariance of finrank and multiplication characteristic polynomials along
`ℚ ↪ AlgebraicClosure ℚ`. -/
theorem tensor_basis_finrank_and_charpoly {F₀ E₀ : Type} [Field F₀] [Field E₀]
    [Algebra ℚ F₀] [Algebra ℚ E₀] (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀)
    (hE₀ : IsFunctionField ℚ E₀) (hexE₀ : IsIntegrallyClosedIn ℚ E₀) (emb : F₀ →ₐ[ℚ] E₀)
    [FiniteDimensional emb.fieldRange E₀] [Algebra F₀ E₀] [FiniteDimensional F₀ E₀]
    [Module.Free F₀ E₀] (hAlg₀ : algebraMap F₀ E₀ = emb.toRingHom) :
    let Ω := AlgebraicClosure ℚ
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ Ω
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hexE₀ Ω
    let F_K := FractionRing (F₀ ⊗[ℚ] Ω); let E_K := FractionRing (E₀ ⊗[ℚ] Ω)
    let emb_K := constExtAlgHom (K := Ω) emb
    let _ := finiteDimensional_constExtAlgHom_fieldRange (K := Ω) emb
    Module.finrank emb_K.fieldRange E_K = Module.finrank F₀ E₀ ∧
    ∀ [Algebra F_K E_K] [FiniteDimensional F_K E_K] [Module.Free F_K E_K],
      algebraMap F_K E_K = emb_K.toRingHom → ∀ y : E₀,
      (LinearMap.mulLeft F_K (algebraMap E₀ E_K y)).charpoly =
        ((LinearMap.mulLeft F₀ y).charpoly).map (algebraMap F₀ F_K) := by
  intro Ω _ _ F_K E_K emb_K _; classical
  let b := Module.finBasis F₀ E₀
  let v : Fin (Module.finrank F₀ E₀) → E_K := fun i ↦ algebraMap E₀ E_K (b i)
  let jF : (F₀ ⊗[ℚ] Ω) ≃+* F_K := RingEquiv.ofBijective (algebraMap (F₀ ⊗[ℚ] Ω) F_K)
    (algebraMap_tensor_geomFunctionField_bijective hF₀ hex₀)
  let jE : (E₀ ⊗[ℚ] Ω) ≃+* E_K := RingEquiv.ofBijective (algebraMap (E₀ ⊗[ℚ] Ω) E_K)
    (algebraMap_tensor_geomFunctionField_bijective hE₀ hexE₀)
  have hbasis (instA : Algebra F_K E_K) (hAlgK : algebraMap F_K E_K = emb_K.toRingHom) :
      ∃ bK : Module.Basis (Fin (Module.finrank F₀ E₀)) F_K E_K,
        ∀ i, bK i = algebraMap E₀ E_K (b i) := by
    have hv_li : LinearIndependent F_K v := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      let t (i : Fin (Module.finrank F₀ E₀)) : F₀ ⊗[ℚ] Ω := jF.symm (g i)
      have hsumT :
          ∑ i, Algebra.TensorProduct.map emb (AlgHom.id ℚ Ω) (t i) * (b i ⊗ₜ[ℚ] (1 : Ω)) = 0 := by
        apply jE.injective; rw [map_zero, map_sum]
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hg
        rw [map_mul, Algebra.smul_def, hAlgK]
        change jE (Algebra.TensorProduct.map emb (AlgHom.id ℚ Ω) (t i)) *
            algebraMap (E₀ ⊗[ℚ] Ω) E_K (b i ⊗ₜ[ℚ] 1) = emb_K (g i) * algebraMap E₀ E_K (b i)
        congr 1
        rw [show g i = algebraMap (F₀ ⊗[ℚ] Ω) F_K (t i) from (jF.apply_symm_apply _).symm]
        induction t i using TensorProduct.inductionOn with
        | tmul a c =>
          rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, constExtAlgHom_algebraMap_tensor]
          rfl
        | add x y hx hy => simp only [map_add, hx, hy]
      let u := Module.Basis.ofVectorSpace ℚ Ω; let uF := u.baseChange F₀; let uE := u.baseChange E₀
      have hrepr_mul (x : F₀ ⊗[ℚ] Ω) (e : E₀) (k) :
          uE.repr (Algebra.TensorProduct.map emb (AlgHom.id ℚ Ω) x * (e ⊗ₜ[ℚ] (1 : Ω))) k =
            uF.repr x k • e := by
        induction x using TensorProduct.inductionOn with
        | tmul a c =>
          rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul,
            _root_.mul_one, Module.Basis.baseChange_repr_tmul, Module.Basis.baseChange_repr_tmul,
            Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, hAlg₀]
          change algebraMap ℚ E₀ (u.repr c k) * (emb a * e) =
            emb (algebraMap ℚ F₀ (u.repr c k) * a) * e
          rw [map_mul, AlgHom.commutes, mul_assoc]
        | add x y hx hy =>
          rw [map_add, add_mul, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, add_smul,
            hx, hy]
      intro i; have ht0 : t i = 0 := by
        apply uF.repr.injective; ext k; rw [map_zero, Finsupp.zero_apply]
        have hk := congrArg (fun z ↦ uE.repr z k) hsumT
        rw [map_zero, Finsupp.zero_apply, map_sum, ← Finsupp.applyAddHom_apply, map_sum] at hk
        simp only [Finsupp.applyAddHom_apply, hrepr_mul] at hk
        exact Fintype.linearIndependent_iff.mp b.linearIndependent (fun j ↦ uF.repr (t j) k) hk i
      rw [show g i = jF (t i) from (jF.apply_symm_apply _).symm, ht0, map_zero]
    have hmem_E (e : E₀) : algebraMap E₀ E_K e ∈ Submodule.span F_K (Set.range v) := by
      rw [← b.sum_repr e, map_sum]; refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [show algebraMap E₀ E_K (b.repr e i • b i) = algebraMap F₀ F_K (b.repr e i) • v i by
        rw [Algebra.smul_def, Algebra.smul_def, hAlg₀, hAlgK, map_mul]
        change algebraMap E₀ E_K (emb (b.repr e i)) * _ = constExtAlgHom (K := Ω) emb _ * _
        rw [constExtAlgHom_algebraMap_base]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hv_span : Submodule.span F_K (Set.range v) = ⊤ := eq_top_iff.mpr fun z _ ↦ by
      obtain ⟨t, rfl⟩ := jE.surjective z
      refine TensorProduct.inductionOn (motive := fun t ↦ jE t ∈ Submodule.span F_K (Set.range v)) t
        (fun e c ↦ ?_) (fun _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
      rw [show jE (e ⊗ₜ[ℚ] c) = algebraMap Ω F_K c • algebraMap E₀ E_K e by
        rw [Algebra.smul_def, hAlgK]
        change algebraMap (E₀ ⊗[ℚ] Ω) E_K (e ⊗ₜ[ℚ] c) = emb_K (algebraMap Ω F_K c) * _
        rw [emb_K.commutes c, IsScalarTower.algebraMap_apply Ω (E₀ ⊗[ℚ] Ω) E_K,
          IsScalarTower.algebraMap_apply E₀ (E₀ ⊗[ℚ] Ω) E_K, ← map_mul]
        congr 1; change e ⊗ₜ[ℚ] c = ((1 : E₀) ⊗ₜ[ℚ] c) * (e ⊗ₜ[ℚ] (1 : Ω))
        rw [Algebra.TensorProduct.tmul_mul_tmul, _root_.one_mul, _root_.mul_one]]
      exact Submodule.smul_mem _ _ (hmem_E e)
    exact ⟨Module.Basis.mk hv_li hv_span.ge, fun i ↦ by simp [v]⟩
  refine ⟨?_, ?_⟩
  · let _ : Algebra F_K E_K := emb_K.toAlgebra
    obtain ⟨bK, _⟩ := hbasis emb_K.toAlgebra rfl
    exact (finrank_fieldRange_eq_finrank_toAlgebra emb_K rfl).trans
      ((Module.finrank_eq_card_basis bK).trans (Fintype.card_fin _))
  · intro instA _ _ hAlgK y; obtain ⟨bK, hbK_apply⟩ := hbasis instA hAlgK
    rw [← LinearMap.charpoly_toMatrix _ bK, ← LinearMap.charpoly_toMatrix _ b,
      ← Matrix.charpoly_map]
    congr 1; ext i j
    rw [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
      LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, hbK_apply]
    have hrepr : bK.repr (algebraMap E₀ E_K y * algebraMap E₀ E_K (b j)) =
        (b.repr (y * b j)).mapRange (algebraMap F₀ F_K) (map_zero _) := by
      apply bK.repr.symm.injective
      rw [LinearEquiv.symm_apply_apply, Module.Basis.repr_symm_apply,
        Finsupp.linearCombination_apply,
        Finsupp.sum_fintype _ (fun i a ↦ a • bK i) (fun _ ↦ zero_smul _ _), ← map_mul]
      conv_lhs => rw [← b.sum_repr (y * b j)]
      rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hbK_apply, Finsupp.mapRange_apply, Algebra.smul_def, Algebra.smul_def, hAlg₀, hAlgK,
        map_mul]
      change algebraMap E₀ E_K (emb (b.repr (y * b j) k)) * _ = constExtAlgHom (K := Ω) emb _ * _
      rw [constExtAlgHom_algebraMap_base]
    rw [hrepr, Finsupp.mapRange_apply]

/-- Pullback compatibility of `placeEval` along an algebra embedding `emb : F →ₐ[Ω] E`. -/
theorem placeEval_pullback_eq {Ω F E : Type*} [Field Ω] [IsAlgClosed Ω] [Field F] [Field E]
    [Algebra Ω F] [Algebra Ω E] (hF : IsFunctionField Ω F) (hE : IsFunctionField Ω E)
    (emb : F →ₐ[Ω] E) [FiniteDimensional emb.fieldRange E] (R : Place Ω E) (x : F)
    (hx : emb x ∈ R.integers) :
    let e : F ≃ₐ[Ω] emb.fieldRange := AlgEquiv.ofInjectiveField emb
    let Q_R := (placeEquivOfAlgEquiv e).symm (R.restrict Ω emb.fieldRange)
    ∃ hxQ : x ∈ Q_R.integers, placeEval hF Q_R ⟨x, hxQ⟩ = placeEval hE R ⟨emb x, hx⟩ := by
  intro e Q_R
  have hxQ : x ∈ Q_R.integers := by
    rw [Place.mem_integers_iff, placeEquivOfAlgEquiv_valuation_symm, ← Place.mem_integers_iff,
      Place.mem_integers_restrict_iff]; exact hx
  refine ⟨hxQ, ?_⟩
  let c := placeEval hE R ⟨emb x, hx⟩
  have hlt_R : R.valuation (emb x - algebraMap Ω E c) < 1 := by
    have hm := (placeEval_eq_zero_iff hE R (⟨emb x, hx⟩ - algebraMap Ω R.integers c)).mp
      (by rw [map_sub, AlgHom.commutes]; exact sub_self c)
    simpa using R.mem_maximalIdeal_iff_valuation_lt_one.mp hm
  have hlt_Q : Q_R.valuation (x - algebraMap Ω F c) < 1 := by
    rw [placeEquivOfAlgEquiv_valuation_symm]
    by_cases h0 : e (x - algebraMap Ω F c) = 0
    · rw [h0, map_zero]; exact zero_lt_one
    · rw [Place.valuation_lt_one_iff_ord_pos _ h0]
      have hneE : emb x - algebraMap Ω E c ≠ 0 := fun hz ↦ h0 <| Subtype.ext <| by
        change emb (x - algebraMap Ω F c) = 0; rwa [map_sub, AlgHom.commutes]
      have hposR : 0 < R.ord (emb x - algebraMap Ω E c) :=
        (R.valuation_lt_one_iff_ord_pos hneE).mp hlt_R
      have hord_eq := Place.ord_algebraMap_restrict Ω emb.fieldRange R (e (x - algebraMap Ω F c))
      have heqE :
          algebraMap emb.fieldRange E (e (x - algebraMap Ω F c)) = emb x - algebraMap Ω E c := by
        change emb (x - algebraMap Ω F c) = _; rw [map_sub, AlgHom.commutes]
      rw [heqE] at hord_eq
      have hram_pos : (0 : ℤ) < (Place.ramificationIdx emb.fieldRange R : ℤ) := by
        exact_mod_cast Place.ramificationIdx_pos emb.fieldRange R
      nlinarith
  have h0 := (placeEval_eq_zero_iff hF Q_R (⟨x, hxQ⟩ - algebraMap Ω Q_R.integers c)).mpr
    (Q_R.mem_maximalIdeal_iff_valuation_lt_one.mpr (by simpa using hlt_Q))
  rw [map_sub, AlgHom.commutes] at h0; exact sub_eq_zero.mp h0

/-- Transport of universal Tate normal form parameters under `y1RatTensorAlgClosureEquiv`. -/
theorem y1RatTensorAlgClosureEquiv_tateAB (L : ℕ) [NeZero L] (hL : 5 ≤ L) :
    have h4 : 4 ≤ L := by omega
    let _ := isDomain_y1RatCoordRing hL; let _ := isDomain_y1CoordRing_algClosure L h4
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
      (isIntegrallyClosedIn_y1RatFunctionField hL) (AlgebraicClosure ℚ)
    let eΩ := y1RatTensorAlgClosureEquiv L hL
    let F₀ := Y1RatFunctionField L; let F_alg := FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ)
    let FΩ := ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L
    eΩ (algebraMap F₀ F_alg (algebraMap (Y1RatCoordRing L) F₀ (y1RatUniversalA L))) =
      algebraMap (Y1CoordRing (AlgebraicClosure ℚ) L) FΩ (y1CoordA (AlgebraicClosure ℚ) L h4) ∧
    eΩ (algebraMap F₀ F_alg (algebraMap (Y1RatCoordRing L) F₀ (y1RatUniversalB L))) =
      algebraMap (Y1CoordRing (AlgebraicClosure ℚ) L) FΩ (y1CoordB (AlgebraicClosure ℚ) L h4) := by
  intro h4 _ _ _ eΩ F₀ F_alg FΩ
  obtain ⟨hA, hB⟩ := y1RatUniversalA_and_B_eq_y1Coord L hL h4
  constructor <;>
  · dsimp only [eΩ, F₀, F_alg, FΩ]
    rw [IsScalarTower.algebraMap_apply (Y1RatFunctionField L)
      (Y1RatFunctionField L ⊗[ℚ] AlgebraicClosure ℚ)
      (FractionRing (Y1RatFunctionField L ⊗[ℚ] AlgebraicClosure ℚ))]
    change y1RatTensorAlgClosureEquiv L hL
      (algebraMap (Y1RatFunctionField L ⊗[ℚ] AlgebraicClosure ℚ) _ (algebraMap _ _ _ ⊗ₜ[ℚ] 1)) = _
    rw [Algebra.algebraMap_self, RingHom.id_apply, y1RatTensorAlgClosureEquiv_algebraMap_tmul,
      y1CoordRingBaseChangeEquiv_tmul, map_one, _root_.one_mul]
    first | rw [← hA, y1CoordRingMap_y1CoordA] | rw [← hB, y1CoordRingMap_y1CoordB]

/-- Extensionality for `K`-algebra homomorphisms out of `FractionRing (F₀ ⊗[k] K)` by pure tensors.
-/
theorem fracTensor_algHom_ext {k K F₀ E : Type*} [Field k] [Field K] [Algebra k K]
    [Field F₀] [Field E] [Algebra k F₀] [Algebra K E] [IsDomain (F₀ ⊗[k] K)]
    {f g : FractionRing (F₀ ⊗[k] K) →ₐ[K] E}
    (h : ∀ (a : F₀) (c : K),
      f (algebraMap (F₀ ⊗[k] K) _ (a ⊗ₜ[k] c)) = g (algebraMap (F₀ ⊗[k] K) _ (a ⊗ₜ[k] c))) :
    f = g := by
  apply AlgHom.toRingHom_injective; refine IsFractionRing.ringHom_ext (A := F₀ ⊗[k] K) fun w ↦ ?_
  induction w using TensorProduct.inductionOn with
  | tmul a c => exact h a c
  | add w₁ w₂ h₁ h₂ =>
    change f (algebraMap _ _ (w₁ + w₂)) = g (algebraMap _ _ (w₁ + w₂))
    rw [map_add, map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂

/-- Pure-tensor action of `autConstExt`. -/
theorem autConstExt_tmul {k K A : Type*} [Field k] [Field K] [Algebra k K] [Field A]
    [Algebra k A] (g : K ≃ₐ[k] K) (a : A) (c : K) :
    autConstExt (F := A) g (algebraMap (A ⊗[k] K) (FractionRing (A ⊗[k] K)) (a ⊗ₜ[k] c)) =
      algebraMap (A ⊗[k] K) (FractionRing (A ⊗[k] K)) (a ⊗ₜ[k] g c) := by
  have hsplit (x : A) (y : K) :
      algebraMap (A ⊗[k] K) (FractionRing (A ⊗[k] K)) (x ⊗ₜ[k] y) =
        algebraMap A (FractionRing (A ⊗[k] K)) x * algebraMap K (FractionRing (A ⊗[k] K)) y := by
    rw [IsScalarTower.algebraMap_apply A (A ⊗[k] K) (FractionRing (A ⊗[k] K)),
      IsScalarTower.algebraMap_apply K (A ⊗[k] K) (FractionRing (A ⊗[k] K)), ← map_mul]
    change _ = algebraMap _ _ ((x ⊗ₜ[k] (1 : K)) * ((1 : A) ⊗ₜ[k] y))
    rw [Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]
  rw [hsplit a c, hsplit a (g c), map_mul, (autConstExt (F := A) g).commutes a,
    autConstExt_algebraMap_const (F := A) g c]

open MonObj MonoidalCategory in
private lemma yOneTate_rat_eq_universal (L : ℕ) [NeZero L] (hL : 5 ≤ L) :
    yOneTateA ℚ L = y1RatUniversalA L ∧ yOneTateB ℚ L = y1RatUniversalB L := by
  classical
  let _ := isDomain_y1RatCoordRing hL
  have hLQ : IsUnit (L : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
  let f := IsScalarTower.toAlgHom ℚ (Y1RatCoordRing L) (Y1RatFunctionField L)
  have hf_inj : Function.Injective f := IsFractionRing.injective _ (Y1RatFunctionField L)
  let kHom := yOneEllHomOfAlgHom hLQ f
  have htate_sec {K : Type} [Field K] [DecidableEq K] {a b : K} [(tateNormalForm a b).IsElliptic] :
      (tateNormalForm a b).toEllipticCurveGeomPointsMulEquiv.symm
        (.ofAdd (tateZeroPoint (a := a) (b := b))) = affineSection (tateNormalForm a b) _ :=
    (tateNormalForm a b).toEllipticCurveGeomPointsMulEquiv.injective <|
      Multiplicative.toAdd.injective <| by
        rw [MulEquiv.apply_symm_apply, toAdd_ofAdd, tateZeroPoint_eq]
        exact (toAdd_toEllipticCurveGeomPointsMulEquiv_affineSection (tateNormalForm a b) _).symm
  have hord := (EllObj.isOfNaiveExactOrder_yOnePoint (B := specQ) (N := L)).pointsPullback
    kHom.isPullback kHom.zero_total
  rw [yOneEllHomOfAlgHom_pointsPullback_yOnePoint (by omega) hLQ f, htate_sec] at hord
  have hAB := algHomOfSpecQ_yOne_tate_universalA_B (L := L) (by omega)
    (h := (inferInstance : (yOneCurveOfAlgHom f).IsElliptic)) hord kHom
    ((yOneEllHomOfAlgHom_pointsPullback_universalTate hLQ f).trans htate_sec)
  rw [show algHomOfSpecQ (y1RatCoordRing_algebraMap_eq L) kHom.base kHom.base_structureMap = f from
    AlgHom.ext fun x ↦ by
      have hiso : (EllObj.yOne specQ L).base.isoSpec.inv.appTop ≫
          (Scheme.ΓSpecIso Γ((EllObj.yOne specQ L).base, ⊤)).hom = 𝟙 _ := by
        rw [← Scheme.toSpecΓ_appTop, ← Scheme.Hom.comp_appTop]
        exact (congrArg Scheme.Hom.appTop (EllObj.yOne specQ L).base.isoSpec.hom_inv_id).trans
          Scheme.Hom.id_appTop
      have hcomp := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f.toRingHom)
      have h2 := congrArg (fun g : Γ((EllObj.yOne specQ L).base, ⊤) ⟶ .of (Y1RatFunctionField L) ↦
        g.hom x) (by
        rw [hcomp, ← Category.assoc]
        change ((EllObj.yOne specQ L).base.isoSpec.inv.appTop ≫
          (Scheme.ΓSpecIso Γ((EllObj.yOne specQ L).base, ⊤)).hom) ≫ _ = _
        rw [hiso, Category.id_comp] :
        (EllObj.yOne specQ L).base.isoSpec.inv.appTop ≫
          (Spec.map (CommRingCat.ofHom f.toRingHom)).appTop ≫
          (Scheme.ΓSpecIso (.of (Y1RatFunctionField L))).hom = CommRingCat.ofHom f.toRingHom)
      rw [algHomOfSpecQ_apply, yOneEllHomOfAlgHom_base hLQ f, Scheme.Hom.comp_appTop]
      exact h2] at hAB
  exact ⟨hf_inj hAB.1.symm, hf_inj hAB.2.symm⟩

/-- Exact identification on `Y1RatCoordRing L` of `localDiamondCoordAut ℚ L` with
`y1RatDiamondCoordAut`. -/
theorem localDiamondCoordAut_rat_eq (L : ℕ) [NeZero L] (hL : 5 ≤ L) (h4 : 4 ≤ L)
    (u : (ZMod L)ˣ) (x : Y1RatCoordRing L) :
    localDiamondCoordAut ℚ L h4 u x = y1RatDiamondCoordAut hL u x := by
  classical
  let _ := isDomain_y1RatCoordRing hL
  let _ : Algebra ℚ (ModularCurveAffine.Y1CoordRing L) :=
    ((algebraMap ℂ (ModularCurveAffine.Y1CoordRing L)).comp (algebraMap ℚ ℂ)).toAlgebra
  have _ : IsScalarTower ℚ ℂ (ModularCurveAffine.Y1CoordRing L) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra ℚ (RiemannSurface.MeromorphicFunction (X1 L)) :=
    ((algebraMap ℂ (RiemannSurface.MeromorphicFunction (X1 L))).comp (algebraMap ℚ ℂ)).toAlgebra
  have _ : IsScalarTower ℚ ℂ (RiemannSurface.MeromorphicFunction (X1 L)) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hLQ : IsUnit (L : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
  let bc : Y1RatCoordRing L →ₐ[ℚ] ModularCurveAffine.Y1CoordRing L :=
    ((y1RatBaseChangeCoordEquiv (by omega)).toAlgHom.restrictScalars ℚ).comp
      (Algebra.TensorProduct.includeRight (R := ℚ) (A := ℂ) (B := Y1RatCoordRing L))
  have hbc_inj : Function.Injective (((y1CoordRingToMeromorphicX1 hL).restrictScalars ℚ).comp bc) :=
    (y1CoordRingToMeromorphicX1_injective hL).comp ((y1RatBaseChangeCoordEquiv _).injective.comp
      (Algebra.TensorProduct.includeRight_injective (algebraMap ℚ ℂ).injective))
  obtain ⟨hTA, hTB⟩ := yOneTate_rat_eq_universal L hL
  have hpt (z : ℍ) :
      y1CoordRingToMeromorphicX1 hL (bc (localDiamondCoordAut ℚ L h4 u (y1RatUniversalA L)))
        (.ofQuotient (Quotient.mk'' z)) =
        analyticDiamondAut hL u (tateA L) (.ofQuotient (Quotient.mk'' z)) ∧
      y1CoordRingToMeromorphicX1 hL (bc (localDiamondCoordAut ℚ L h4 u (y1RatUniversalB L)))
        (.ofQuotient (Quotient.mk'' z)) =
        analyticDiamondAut hL u (tateB L) (.ofQuotient (Quotient.mk'' z)) := by
    let pt : X1 L := .ofQuotient (Quotient.mk'' z)
    obtain ⟨φr, hval, hevA, hevB⟩ := exists_y1CoordRing_factor_regAt hL z
    let _ : Algebra ℚ (RegAt pt) :=
      ((algebraMap ℂ (RegAt pt)).comp (algebraMap ℚ ℂ)).toAlgebra
    have _ : IsScalarTower ℚ ℂ (RegAt pt) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let f : Y1RatCoordRing L →ₐ[ℚ] ℂ :=
      (((evalRegAt pt).restrictScalars ℚ).comp (φr.restrictScalars ℚ)).comp bc
    have hfA : f (yOneTateA ℚ L) = (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1 := by
      rw [hTA]; exact (congrArg (fun a ↦ evalRegAt pt (φr a)) (y1RatBaseChangeCoordEquiv_universalA
        (L := L) (by omega))).trans hevA
    have hfB : f (yOneTateB ℚ L) = (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2 := by
      rw [hTB]; exact (congrArg (fun b ↦ evalRegAt pt (φr b)) (y1RatBaseChangeCoordEquiv_universalB
        (L := L) (by omega))).trans hevB
    let Wf := yOneCurveOfAlgHom f
    have hWf_eq : Wf = tateNormalForm (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1
        (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2 := by
      change tateNormalForm (f (yOneTateA ℚ L)) (f (yOneTateB ℚ L)) = _; rw [hfA, hfB]
    have hT_c : tateVarChange (by omega) z • z.periodPair.weierstrassCurve = Wf :=
      (tateVarChange_smul_curve (L := L) (by omega) z).trans hWf_eq.symm
    obtain ⟨hb, hsm⟩ := tateVarChange_smul_pointed (L := L) (by omega) z
    have hpt_ext : ∀ {E₁ E₂ : WeierstrassCurve ℂ} (e : E₁ = E₂) (P : E₁.toAffine.Point)
        (Q : E₂.toAffine.Point), (⟨E₁, P⟩ : PointedWeierstrassCurve ℂ) = ⟨E₂, Q⟩ →
        P = pointCast e.symm Q := by rintro _ _ rfl _ _ h; cases h; rw [pointCast_refl]
    have hP0_cast : (Affine.Point.addEquivVariableChange z.periodPair.weierstrassCurve
        (tateVarChange (by omega) z)).symm (z.periodPair.weierstrassPoint (1 / L)) =
        pointCast hT_c.symm tateZeroPoint := by
      rw [Affine.Point.coe_addEquivVariableChange_symm]
      refine hpt_ext hT_c _ _ ?_
      rw [← PointedWeierstrassCurve.smul_mk, ← UpperHalfPlane.pointedWeierstrassCurve_def, hsm,
        PointedWeierstrassCurve.tateNormalForm_def]
      exact PointedWeierstrassCurve.ext_cast hWf_eq.symm (by
        change cast _ (Affine.Point.some 0 0 _) = tateZeroPoint
        rw [tateZeroPoint_eq]
        exact (show ∀ {E₁ E₂ : WeierstrassCurve ℂ} (h : E₁ = E₂)
          (h1 : E₁.toAffine.Nonsingular 0 0) (h2 : E₂.toAffine.Nonsingular 0 0),
          cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) h)
            (Affine.Point.some 0 0 h1) = Affine.Point.some 0 0 h2 from by
          rintro _ _ rfl _ _; rfl) hWf_eq.symm _ _)
    have hcoe_u : tateNormalFormCoeffs ⟨Wf, u.val.val • tateZeroPoint⟩ =
        tateNormalFormCoeffs ⟨z.periodPair.weierstrassCurve,
          u.val.val • z.periodPair.weierstrassPoint (1 / L)⟩ := by
      rw [← tateNormalFormCoeffs_smul (tateVarChange (by omega) z)
        ⟨z.periodPair.weierstrassCurve, _⟩]
      congr 1; symm
      refine PointedWeierstrassCurve.ext_cast hT_c ?_
      rw [PointedWeierstrassCurve.smul_point, ← Affine.Point.coe_addEquivVariableChange_symm,
        map_nsmul, hP0_cast]
      exact (show ∀ {U₁ U₂ : WeierstrassCurve ℂ} (h : U₁ = U₂) (Q : U₂.toAffine.Point),
        cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) h)
          (u.val.val • pointCast h.symm Q) = u.val.val • Q from by
          rintro _ _ rfl _; rw [pointCast_refl]; rfl) hT_c tateZeroPoint
    have hord_z : addOrderOf (tateZeroPoint : Wf.toAffine.Point) = L :=
      addOrderOf_tateZeroPoint_yOneCurveOfAlgHom h4 hLQ f
    have hcop_u : Nat.Coprime u.val.val L := (ZMod.natCast_zmod_val u.val ▸
      ZMod.isUnit_iff_coprime u.val.val L).mp u.isUnit
    have hord_u : addOrderOf (u.val.val • (tateZeroPoint : Wf.toAffine.Point)) = L := by
      rw [addOrderOf_nsmul' _ fun h0 ↦ by rw [h0, Nat.coprime_zero_left] at hcop_u; omega,
        hord_z, Nat.gcd_comm, hcop_u.gcd_eq_one, Nat.div_one]
    obtain ⟨_, C, hCX, -⟩ := PointedWeierstrassCurve.existsUnique_smul_eq_tateNormalForm
      ⟨Wf, u.val.val • tateZeroPoint⟩
      (nsmul_ne_zero_of_lt_addOrderOf (by omega) (by dsimp only; omega))
      (nsmul_ne_zero_of_lt_addOrderOf (by omega) (by dsimp only; omega))
    rw [PointedWeierstrassCurve.tateNormalForm_def] at hCX
    have hC : C • Wf = tateNormalForm (tateNormalFormCoeffs ⟨Wf, u.val.val • tateZeroPoint⟩).1
        (tateNormalFormCoeffs ⟨Wf, u.val.val • tateZeroPoint⟩).2 :=
      congrArg PointedWeierstrassCurve.curve hCX
    have _ : (tateNormalForm (tateNormalFormCoeffs ⟨Wf, u.val.val • tateZeroPoint⟩).1
        (tateNormalFormCoeffs ⟨Wf, u.val.val • tateZeroPoint⟩).2).IsElliptic := hC ▸ inferInstance
    have hdiam := localDiamond_tate h4 hLQ f u C hC (by
      rw [Affine.Point.coe_addEquivVariableChange_symm]
      exact hpt_ext hC _ _ (hCX.trans (PointedWeierstrassCurve.ext_cast rfl (by
        change Affine.Point.some 0 0 _ = tateZeroPoint; exact tateZeroPoint_eq.symm))))
    have hval_u (y : Y1RatCoordRing L) :
        y1CoordRingToMeromorphicX1 hL (bc y) pt = (f y : OnePoint ℂ) := by
      change _ = ((evalRegAt pt (φr (bc y)) : ℂ) : OnePoint ℂ)
      rw [coe_evalRegAt]
      exact (congrArg (fun ρ : ModularCurveAffine.Y1CoordRing L →ₐ[ℂ]
        RiemannSurface.MeromorphicFunction (X1 L) ↦ ρ (bc y) pt) hval).symm
    rw [hval_u, hval_u, ← hTA, ← hTB, hdiam.1, hdiam.2, hcoe_u]
    exact ⟨(analyticDiamondAut_tateA_ofQuotient_mk hL u z).symm,
      (analyticDiamondAut_tateB_ofQuotient_mk hL u z).symm⟩
  have hRHS (a : Y1RatCoordRing L) :
      y1CoordRingToMeromorphicX1 hL (bc (y1RatDiamondCoordAut hL u a)) =
        analyticDiamondAut hL u (y1CoordRingToMeromorphicX1 hL (bc a)) := by
    change y1CoordRingToMeromorphicX1 hL (y1RatBaseChangeCoordEquiv (by omega) (1 ⊗ₜ _)) = _
    rw [y1RatBaseChangeCoordEquiv_diamondCoordAut,
      y1CoordRingToMeromorphicX1_algDiamondCoordAut]; rfl
  have heq : (((y1CoordRingToMeromorphicX1 hL).restrictScalars ℚ).comp bc).comp
      (localDiamondCoordAut ℚ L h4 u).toAlgHom =
      (((y1CoordRingToMeromorphicX1 hL).restrictScalars ℚ).comp bc).comp
        (y1RatDiamondCoordAut hL u).toAlgHom := by
    apply y1RatCoordRing_algHom_ext
    · change y1CoordRingToMeromorphicX1 hL (bc (localDiamondCoordAut ℚ L h4 u
          (y1RatUniversalA L))) =
        y1CoordRingToMeromorphicX1 hL (bc (y1RatDiamondCoordAut hL u (y1RatUniversalA L)))
      rw [hRHS, show y1CoordRingToMeromorphicX1 hL (bc (y1RatUniversalA L)) = tateA L by
        dsimp only [bc]
        rw [AlgHom.comp_apply, AlgHom.coe_restrictScalars', AlgEquiv.coe_toAlgHom]
        change y1CoordRingToMeromorphicX1 hL (y1RatBaseChangeCoordEquiv _ ((1 : ℂ) ⊗ₜ _)) = _
        rw [y1RatBaseChangeCoordEquiv_universalA, y1CoordRingToMeromorphicX1_universalA]]
      exact Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun z ↦ (hpt z).1
    · change y1CoordRingToMeromorphicX1 hL (bc (localDiamondCoordAut ℚ L h4 u
          (y1RatUniversalB L))) =
        y1CoordRingToMeromorphicX1 hL (bc (y1RatDiamondCoordAut hL u (y1RatUniversalB L)))
      rw [hRHS, show y1CoordRingToMeromorphicX1 hL (bc (y1RatUniversalB L)) = tateB L by
        dsimp only [bc]
        rw [AlgHom.comp_apply, AlgHom.coe_restrictScalars', AlgEquiv.coe_toAlgHom]
        change y1CoordRingToMeromorphicX1 hL (y1RatBaseChangeCoordEquiv _ ((1 : ℂ) ⊗ₜ _)) = _
        rw [y1RatBaseChangeCoordEquiv_universalB, y1CoordRingToMeromorphicX1_universalB]]
      exact Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun z ↦ (hpt z).2
  exact hbc_inj (AlgHom.congr_fun heq x)

private theorem y1RatTensor_comm_of_coord (L : ℕ) [NeZero L] (hL : 5 ≤ L) (h4 : 4 ≤ L)
    (φ₁ φ₂ : FractionRing (Y1RatFunctionField L ⊗[ℚ] AlgebraicClosure ℚ) →+*
      ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L)
    (hconst : ∀ c : AlgebraicClosure ℚ,
      φ₁ (algebraMap (Y1RatFunctionField L ⊗[ℚ] AlgebraicClosure ℚ) _ (1 ⊗ₜ[ℚ] c)) =
        φ₂ (algebraMap (Y1RatFunctionField L ⊗[ℚ] AlgebraicClosure ℚ) _ (1 ⊗ₜ[ℚ] c)))
    (hcoord : ∀ a : Y1RatCoordRing L,
      φ₁ (algebraMap (Y1RatFunctionField L ⊗[ℚ] AlgebraicClosure ℚ) _
        (algebraMap (Y1RatCoordRing L) (Y1RatFunctionField L) a ⊗ₜ[ℚ] 1)) =
      φ₂ (algebraMap (Y1RatFunctionField L ⊗[ℚ] AlgebraicClosure ℚ) _
        (algebraMap (Y1RatCoordRing L) (Y1RatFunctionField L) a ⊗ₜ[ℚ] 1)))
    (z : FractionRing (Y1RatFunctionField L ⊗[ℚ] AlgebraicClosure ℚ)) : φ₁ z = φ₂ z := by
  let _ := isDomain_y1RatCoordRing hL; let _ := isDomain_y1CoordRing_algClosure L h4
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
    (isIntegrallyClosedIn_y1RatFunctionField hL) (AlgebraicClosure ℚ)
  let F₀ := Y1RatFunctionField L; let Ω := AlgebraicClosure ℚ
  let incR : F₀ →+* FractionRing (F₀ ⊗[ℚ] Ω) :=
    (algebraMap (F₀ ⊗[ℚ] Ω) _).comp (Algebra.TensorProduct.includeLeftRingHom)
  have hfn : ∀ y : F₀, φ₁ (incR y) = φ₂ (incR y) := RingHom.congr_fun <|
    IsLocalization.ringHom_ext (M := nonZeroDivisors (Y1RatCoordRing L)) (S := F₀)
      (j := φ₁.comp incR) (k := φ₂.comp incR) (RingHom.ext hcoord)
  refine RingHom.congr_fun (IsFractionRing.ringHom_ext (A := F₀ ⊗[ℚ] Ω) fun w ↦ ?_) z
  induction w using TensorProduct.inductionOn with
  | tmul a c =>
    rw [show a ⊗ₜ[ℚ] c = (a ⊗ₜ[ℚ] (1 : Ω)) * ((1 : F₀) ⊗ₜ[ℚ] c) by
      rw [Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul],
      map_mul, map_mul, map_mul]
    exact congrArg₂ (· * ·) (hfn a) (hconst c)
  | add w₁ w₂ h₁ h₂ =>
    rw [RingHom.map_add, RingHom.map_add, RingHom.map_add, h₁, h₂]

/-- `y1RatTensorAlgClosureEquiv` intertwines `constExtAlgHom (y1RatDiamondAut u)` with
`localDiamondFuncAut (AlgebraicClosure ℚ) u`. -/
theorem y1RatTensorAlgClosureEquiv_diamondAut (L : ℕ) [NeZero L] (hL : 5 ≤ L) (h4 : 4 ≤ L)
    (u : (ZMod L)ˣ)
    (z : FractionRing (Y1RatFunctionField L ⊗[ℚ] AlgebraicClosure ℚ)) :
    let _ := isDomain_y1RatCoordRing hL; let _ := isDomain_y1CoordRing_algClosure L h4
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
      (isIntegrallyClosedIn_y1RatFunctionField hL) (AlgebraicClosure ℚ)
    y1RatTensorAlgClosureEquiv L hL
        (constExtAlgHom (K := AlgebraicClosure ℚ) (y1RatDiamondAut hL u).toAlgHom z) =
      localDiamondFuncAut (AlgebraicClosure ℚ) L h4 u (y1RatTensorAlgClosureEquiv L hL z) := by
  intro _ _ _
  let eΩ := y1RatTensorAlgClosureEquiv L hL
  refine y1RatTensor_comm_of_coord L hL h4
    (eΩ.toRingHom.comp
      (constExtAlgHom (K := AlgebraicClosure ℚ) (y1RatDiamondAut hL u).toAlgHom).toRingHom)
    ((localDiamondFuncAut (AlgebraicClosure ℚ) L h4 u).toRingHom.comp eΩ.toRingHom)
    (fun c ↦ ?_) (fun a ↦ ?_) z
  · change eΩ (constExtAlgHom (y1RatDiamondAut hL u).toAlgHom _) =
      localDiamondFuncAut (AlgebraicClosure ℚ) L h4 u (eΩ _)
    rw [show algebraMap (Y1RatFunctionField L ⊗[ℚ] AlgebraicClosure ℚ) _ (1 ⊗ₜ[ℚ] c) =
        algebraMap (AlgebraicClosure ℚ) _ c from rfl, AlgHom.commutes, AlgEquiv.commutes,
      AlgEquiv.commutes]
  · change eΩ (constExtAlgHom (y1RatDiamondAut hL u).toAlgHom _) =
      localDiamondFuncAut (AlgebraicClosure ℚ) L h4 u (eΩ _)
    dsimp only [eΩ]
    rw [constExtAlgHom_algebraMap_tensor, AlgEquiv.coe_toAlgHom, y1RatDiamondAut_algebraMap,
      y1RatTensorAlgClosureEquiv_algebraMap_tmul, y1RatTensorAlgClosureEquiv_algebraMap_tmul,
      y1CoordRingBaseChangeEquiv_tmul, y1CoordRingBaseChangeEquiv_tmul, map_one, _root_.one_mul,
      _root_.one_mul, localDiamondFuncAut_algebraMap, ← localDiamondCoordAut_rat_eq L hL h4 u a,
      localDiamondCoordAut_y1CoordRingMap]

/-- `y1RatTensorAlgClosureEquiv` intertwines `autConstExt σ` with `galoisActionY1FunctionField σ`.
-/
theorem y1RatTensorAlgClosureEquiv_galoisAction (L : ℕ) [NeZero L] (hL : 5 ≤ L) (h4 : 4 ≤ L)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (z : FractionRing (Y1RatFunctionField L ⊗[ℚ] AlgebraicClosure ℚ)) :
    let _ := isDomain_y1RatCoordRing hL; let _ := isDomain_y1CoordRing_algClosure L h4
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
      (isIntegrallyClosedIn_y1RatFunctionField hL) (AlgebraicClosure ℚ)
    y1RatTensorAlgClosureEquiv L hL (autConstExt (F := Y1RatFunctionField L) σ z) =
      galoisActionY1FunctionField L h4 σ (y1RatTensorAlgClosureEquiv L hL z) := by
  intro _ _ _
  let Ω := AlgebraicClosure ℚ; let eΩ := y1RatTensorAlgClosureEquiv L hL
  refine y1RatTensor_comm_of_coord L hL h4
    (eΩ.toRingHom.comp (autConstExt (F := Y1RatFunctionField L) σ).toRingHom)
    ((galoisActionY1FunctionField L h4 σ).toRingHom.comp eΩ.toRingHom)
    (fun c ↦ ?_) (fun a ↦ ?_) z
  · change eΩ (autConstExt (F := Y1RatFunctionField L) σ _) =
      galoisActionY1FunctionField L h4 σ (eΩ _)
    rw [autConstExt_tmul,
      show algebraMap (Y1RatFunctionField L ⊗[ℚ] Ω) _ (1 ⊗ₜ[ℚ] σ c) = algebraMap Ω _ (σ c) from rfl,
      show algebraMap (Y1RatFunctionField L ⊗[ℚ] Ω) _ (1 ⊗ₜ[ℚ] c) = algebraMap Ω _ c from rfl,
      AlgEquiv.commutes, AlgEquiv.commutes, galoisActionY1FunctionField_const]
  · change eΩ (autConstExt (F := Y1RatFunctionField L) σ _) =
      galoisActionY1FunctionField L h4 σ (eΩ _)
    dsimp only [eΩ]
    rw [autConstExt_tmul, map_one, y1RatTensorAlgClosureEquiv_algebraMap_tmul,
      y1CoordRingBaseChangeEquiv_tmul, map_one, _root_.one_mul,
      galoisActionY1FunctionField_algebraMap, galoisActionY1CoordRing_apply]
    congr 1; rw [← RingHom.comp_apply, ← y1CoordRingMap_comp]
    exact congrArg (fun f : ℚ →+* Ω ↦ y1CoordRingMap f L h4 a)
      (RingHom.ext fun q ↦ (σ.commutes q).symm)

end TensorCharpolyAndRatEquivs

end PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.IgusaCongruenceClosure
