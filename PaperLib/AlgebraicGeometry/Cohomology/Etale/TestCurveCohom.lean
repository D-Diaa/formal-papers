/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TestCurveDescent
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TestRingAcyclicity
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Basic
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Curve

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Perm.Cycle.Type
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.FunctionField
import TauCeti.FieldTheory.FunctionField.Place.Existence

/-!
# Native Test-Ring Étale Cohomology of Algebraic Curves

For a smooth proper integral curve `C / Ω` over an algebraically closed field `Ω` and a prime `ℓ`
invertible in `Ω`, this module establishes unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) and directly in native `TestRing` cohomology:

1. **Smooth proper curve `cd_ℓ ≤ 2` and degree-2 trace**
   (`testRingSmoothCurve_H_subsingleton_of_ge_three`,
   `smoothCurveH2TraceEquiv`, `testRingSmoothCurveH2TraceEquiv`, `projLineTraceCompat`):
   `H^q_Test(C, ℤ/ℓ) = 0` for all `q ≥ 3`, and `H^2_Test(C, ℤ/ℓ) ≃+ ZMod ℓ`, sending the puncture
   class of every closed point `x` to `1` and compatible with the `ConstantLineFormula` trace on
   `ℙ¹_Ω`.
2. **Affine curve higher vanishing in `TestRing`** (`puncturedCurve_H_subsingleton_of_ge_two`,
   `testRingAffineCurve_H_subsingleton_of_ge_two`): for every nonempty finite closed puncture set
   `S` and every nonempty affine open subscheme `U ⊆ C`, `H^q_Test(U, ℤ/ℓ) = 0` for all `q ≥ 2`.
3. **Dévissage to finite `ℓ`-primary `locConstCoeff Λ` and filtered `TestRing` sheaves**
   (`IsFiniteEllPrimaryTestSheaf`, `testRingAffineCurve_H_subsingleton_of_ge_two_locConst`,
   `testRingAffineCurve_H_subsingleton_of_ge_two_sheaf`,
   `testRingSmoothCurve_H_subsingleton_of_ge_three_sheaf`): extends higher vanishing to every
   finite `ℓ`-primary abelian group `Λ` and every `TestRing` coefficient sheaf admitting a finite
   filtration with finite `ℓ`-primary locally constant graded pieces.
4. **Geometric-points compatibility** (`testRingGeomCurve_H_subsingleton_of_ge_three`,
   `testRingGeomCurveH2TraceEquiv`, `testRingGeomAffineCurve_H_subsingleton_of_ge_two`):
   transports the smooth proper and affine curve theorems directly to
   `H (freeAb.obj (testIncl ⋙ (geomPoints R Ω).obj Y)) (locConstCoeff ⟨ZMod ℓ⟩) q`.
5. **Ground realizations and drop-one sharpness counterexamples**: concrete realizations on `ℙ¹_Ω`,
   `𝔸¹_Ω`, and `𝔾_{m,Ω}`, together with sharpness showing failure when dropping `q ≥ 3` to `q = 2`
   on proper `ℙ¹_Ω`, dropping the affine hypothesis to proper `ℙ¹_Ω`, or dropping `IsUnit (ℓ : Ω)`
   in characteristic `ℓ` via the native `TestRing` Artin–Schreier exact sequence.

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4, Tome 3*, LNM **305**, Springer, 1973.
* J. S. Milne, *Étale Cohomology*, Princeton Math. Ser. **33**, Princeton Univ. Press, 1980.
* G. Tamme, *Introduction to Étale Cohomology*, Universitext, Springer, 1994.
* L. Fu, *Étale Cohomology Theory*, 2nd ed., World Scientific, 2015.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry
open scoped _root_.AlgebraicGeometry.Scheme BigOperators Polynomial IntermediateField

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

/-! ### Section 1: Smooth Proper Curve Cohomological Dimension and Degree-2 Trace -/

section SmoothCurveTrace

variable {Ω : Type} [Field Ω]


end SmoothCurveTrace

/-! ### Section 2: Punctured and Affine Curve Higher Vanishing in Native `TestRing` -/

section AffineCurveVanishing

variable {Ω : Type} [Field Ω]


/-- Every affine open subscheme `U` of a smooth proper integral curve `C / Ω` (`[IsAlgClosed Ω]`)
is a proper open subset (`U ≠ ⊤`). -/
theorem affineOpen_ne_top_of_smoothProperCurve [IsAlgClosed Ω] (C : Scheme.{0})
    [C.Over (Spec (.of Ω))] [IsIntegral C] [IsProper (C ↘ Spec (.of Ω))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of Ω))] (U : C.Opens) (hU : IsAffineOpen U) :
    U ≠ ⊤ := by
  intro htop
  have _ : C.IsCurveOver Ω := Scheme.IsCurveOver.of_smooth Ω C
  have _ : IsNoetherian C := Scheme.IsCurveOver.isNoetherian Ω C
  have _ : Smooth (C ↘ Spec (.of Ω)) := SmoothOfRelativeDimension.smooth 1 _
  have _ : C.IsSeparated := Scheme.IsSeparated.of_isSeparated (C ↘ Spec (.of Ω))
  have _ : ∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk y.1) :=
    fun y ↦ TauCeti.AlgebraicGeometry.isDiscreteValuationRing_stalk_of_smooth Ω y
  let hF : IsFunctionField Ω C.functionField :=
    Scheme.IsCurveOver.isFunctionField (k := Ω) (X := C)
  have hic : IsIntegrallyClosedIn Ω C.functionField :=
    ⟨(algebraMap Ω C.functionField).injective, fun {x} ↦ ⟨fun hx ↦ by
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (minpoly Ω x)
        (ne_of_gt (minpoly.degree_pos hx))
      obtain ⟨u0, hu0⟩ := (Polynomial.irreducible_X_sub_C r).associated_of_dvd
        (minpoly.irreducible hx) (Polynomial.dvd_iff_isRoot.mpr hr)
      have h0 := minpoly.aeval Ω x
      rw [← hu0, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, mul_eq_zero] at h0
      rcases h0 with h1 | h2
      · exact ⟨r, (sub_eq_zero.mp h1).symm⟩
      · exact absurd h2 (u0.isUnit.map (Polynomial.aeval x)).ne_zero,
      fun ⟨r, hr⟩ ↦ hr ▸ isIntegral_algebraMap⟩⟩
  have hbij := C.baseRingToGlobalSections_bijective_of_isIntegrallyClosedIn Ω hic
  let eTop : Ω ≃+* Γ(C, ⊤) := RingEquiv.ofBijective _ hbij
  let eU : Ω ≃+* Γ(C, U) :=
    eTop.trans
      (C.presheaf.mapIso (eqToIso (congrArg Opposite.op htop))).symm.commRingCatIsoToRingEquiv
  let isoRing : CommRingCat.of Ω ≅ Γ(C, U) :=
    { hom := CommRingCat.ofHom eU.toRingHom
      inv := CommRingCat.ofHom eU.symm.toRingHom
      hom_inv_id := CommRingCat.hom_ext (RingHom.ext eU.symm_apply_apply)
      inv_hom_id := CommRingCat.hom_ext (RingHom.ext eU.apply_symm_apply) }
  have hsubU : Subsingleton (U : Scheme.{0}) := by
    let isoU : (U : Scheme.{0}) ≅ Spec (.of Ω) := hU.isoSpec ≪≫ Scheme.Spec.mapIso isoRing.op
    have hbijU : Function.Bijective isoU.hom.base :=
      (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso isoU)).bijective
    exact Function.Injective.subsingleton hbijU.1
  have hsubC : Subsingleton C := ⟨fun a b ↦ by
    have ha : a ∈ U := htop ▸ trivial
    have hb : b ∈ U := htop ▸ trivial
    exact congrArg Subtype.val (hsubU.elim ⟨a, ha⟩ ⟨b, hb⟩)⟩
  let hex : ValuativeCriterion.Existence (C ↘ Spec (.of Ω)) :=
    Scheme.IsCurveOver.valuativeCriterion_existence Ω C
  let hdim : ∀ x : C, Order.coheight x ≤ 1 := Scheme.IsCurveOver.coheight_le_one (k := Ω) (X := C)
  obtain ⟨P₀⟩ := Place.nonempty hF
  let D₀ : SchemeWeilDivisor C :=
    (SchemeWeilDivisor.equivFunctionFieldDivisor hex hdim).symm (WeilDivisor.ofPoint P₀)
  have hD₀_ne : D₀ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (SchemeWeilDivisor.equivFunctionFieldDivisor hex hdim) h0
    rw [AddEquiv.apply_symm_apply, map_zero] at h1
    have h2 := congrArg (fun E : Divisor Ω C.functionField ↦ E.coeff P₀) h1
    simp only [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_zero] at h2
    exact one_ne_zero h2
  obtain ⟨x, _⟩ := Finsupp.support_nonempty_iff.mpr hD₀_ne
  have hco : Order.coheight (genericPoint C) = 0 :=
    Order.coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
  have heq : x.1 = genericPoint C := hsubC.elim x.1 (genericPoint C)
  rw [← heq, x.2] at hco
  exact one_ne_zero hco


end AffineCurveVanishing

/-! ### Section 3: Dévissage to Finite `ℓ`-Primary `locConstCoeff` and Filtered Sheaves -/


/-! ### Section 4: Geometric-Points Compatibility (`geomPoints R Ω`) -/

section GeomPointsCompatibility

variable {R : CommRingCat.{0}} {Ω : Type} [Field Ω] [Algebra R Ω]


end GeomPointsCompatibility

/-! ### Section 5: Ground Realizations (`ℙ¹_Ω`, `𝔸¹_Ω`, `𝔾_{m,Ω}`) and Sharpness Counterexamples -/

section GroundRealizationsAndSharpness

/-- Canonical smooth proper projective line model `ℙ¹_Ω` built from `RatFunc Ω`. -/
abbrev projLineCurveScheme (Ω : Type) [Field Ω] : Scheme.{0} :=
  twoChartModel (IsFunctionField.ratFunc Ω) (RatFunc.X_ne_zero (K := Ω))


/-! #### Drop-One Sharpness for `IsUnit (ℓ : Ω)`: Artin–Schreier Witness in Characteristic `ℓ` -/


/-- In characteristic `ℓ`, any root `a` of `X^ℓ - X - t` in `AlgebraicClosure (RatFunc Ω)` is moved
by some `RatFunc Ω`-algebra endomorphism `σ` (`σ a ≠ a`). -/
private theorem artinSchreier_exists_aut_ne (Ω : Type) [Field Ω] (ℓ : ℕ) [Fact ℓ.Prime]
    [CharP Ω ℓ] (a : AlgebraicClosure (RatFunc Ω))
    (ha_eq : a ^ ℓ - a = algebraMap (RatFunc Ω) (AlgebraicClosure (RatFunc Ω)) RatFunc.X) :
    ∃ σ : AlgebraicClosure (RatFunc Ω) →ₐ[RatFunc Ω] AlgebraicClosure (RatFunc Ω), σ a ≠ a := by
  classical
  let K := AlgebraicClosure (RatFunc Ω)
  have ha_not_rat : a ∉ Set.range (algebraMap (RatFunc Ω) K) := by
    rintro ⟨r, hr⟩
    have hr_eq : r ^ ℓ - r = RatFunc.X := (algebraMap (RatFunc Ω) K).injective <| by
      rw [map_sub, map_pow, hr, ha_eq]
    obtain ⟨p, q, hq0, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial Ω) r
    have hq_ne : q ≠ 0 := nonZeroDivisors.ne_zero hq0
    have hq_rf : (algebraMap (Polynomial Ω) (RatFunc Ω) q) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Ω) (RatFunc Ω))).mpr hq_ne
    have hclear : p ^ ℓ - p * q ^ (ℓ - 1) = Polynomial.X * q ^ ℓ :=
      IsFractionRing.injective (Polynomial Ω) (RatFunc Ω) <| by
        have hpos : 0 < ℓ := (Fact.out : ℓ.Prime).pos
        have hmul := congrArg (· * (algebraMap (Polynomial Ω) (RatFunc Ω) q) ^ ℓ) hr_eq
        simp only [sub_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero ℓ hq_rf)] at hmul
        have hqpow : (algebraMap (Polynomial Ω) (RatFunc Ω) q) ^ ℓ =
            algebraMap (Polynomial Ω) (RatFunc Ω) q *
              (algebraMap (Polynomial Ω) (RatFunc Ω) q) ^ (ℓ - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hpos]
        rw [hqpow, div_mul_eq_mul_div, ← mul_assoc, mul_right_comm,
          mul_div_cancel_right₀ _ hq_rf, ← hqpow] at hmul
        rw [map_sub, map_mul, map_pow, map_pow, map_mul, map_pow, RatFunc.algebraMap_X]
        exact hmul
    have hp_ne : p ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow (Fact.out : ℓ.Prime).ne_zero, zero_mul, sub_zero] at hclear
      exact mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero ℓ hq_ne) hclear.symm
    have hdeg_rhs : (Polynomial.X * q ^ ℓ).natDegree = 1 + ℓ * q.natDegree := by
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero ℓ hq_ne),
        Polynomial.natDegree_X, Polynomial.natDegree_pow]
    by_cases hle : p.natDegree ≤ q.natDegree
    · have h1 : (p ^ ℓ).natDegree ≤ ℓ * q.natDegree := by
        rw [Polynomial.natDegree_pow]; exact Nat.mul_le_mul_left ℓ hle
      have h2 : (p * q ^ (ℓ - 1)).natDegree ≤ ℓ * q.natDegree := by
        rw [Polynomial.natDegree_mul hp_ne (pow_ne_zero _ hq_ne), Polynomial.natDegree_pow]
        have hpos : 0 < ℓ := (Fact.out : ℓ.Prime).pos
        have : p.natDegree + (ℓ - 1) * q.natDegree ≤ q.natDegree + (ℓ - 1) * q.natDegree :=
          Nat.add_le_add_right hle _
        have hmul : q.natDegree + (ℓ - 1) * q.natDegree = ℓ * q.natDegree := by
          have h := (add_mul 1 (ℓ - 1) q.natDegree).symm
          rwa [one_mul, Nat.add_sub_of_le hpos] at h
        omega
      have h3 : (p ^ ℓ - p * q ^ (ℓ - 1)).natDegree ≤ ℓ * q.natDegree :=
        le_trans (Polynomial.natDegree_sub_le _ _) (max_le h1 h2)
      rw [hclear, hdeg_rhs] at h3; omega
    · push Not at hle
      have hpos : 0 < ℓ := (Fact.out : ℓ.Prime).pos
      have hlt : (p * q ^ (ℓ - 1)).natDegree < (p ^ ℓ).natDegree := by
        rw [Polynomial.natDegree_mul hp_ne (pow_ne_zero _ hq_ne), Polynomial.natDegree_pow,
          Polynomial.natDegree_pow]
        have h1 : (ℓ - 1) * q.natDegree < (ℓ - 1) * p.natDegree :=
          Nat.mul_lt_mul_of_pos_left hle (Nat.sub_pos_of_lt (Fact.out : ℓ.Prime).one_lt)
        have h2 : p.natDegree + (ℓ - 1) * p.natDegree = ℓ * p.natDegree := by
          have h := (add_mul 1 (ℓ - 1) p.natDegree).symm
          rwa [one_mul, Nat.add_sub_of_le hpos] at h
        omega
      have hdeg_lhs : (p ^ ℓ - p * q ^ (ℓ - 1)).natDegree = ℓ * p.natDegree := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_pow]
      have hmod := congrArg (· % ℓ)
        (hdeg_lhs.symm.trans ((congrArg Polynomial.natDegree hclear).trans hdeg_rhs))
      rw [Nat.mul_mod_right, add_comm, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (Fact.out : ℓ.Prime).one_lt] at hmod
      exact zero_ne_one hmod
  let P_AS : Polynomial (RatFunc Ω) := Polynomial.X ^ ℓ - Polynomial.X - Polynomial.C RatFunc.X
  have hP_mon : P_AS.Monic := by
    have hdeg : (Polynomial.X + Polynomial.C RatFunc.X : Polynomial (RatFunc Ω)).degree <
        (Polynomial.X ^ ℓ : Polynomial (RatFunc Ω)).degree := by
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · rw [Polynomial.degree_X, Polynomial.degree_X_pow]
        exact_mod_cast (Fact.out : ℓ.Prime).one_lt
      · exact lt_of_le_of_lt Polynomial.degree_C_le
          (by rw [Polynomial.degree_X_pow]; exact_mod_cast (Fact.out : ℓ.Prime).pos)
    have hp : P_AS = Polynomial.X ^ ℓ - (Polynomial.X + Polynomial.C RatFunc.X) := by
      dsimp only [P_AS]; ring
    exact hp ▸ (Polynomial.monic_X_pow ℓ).sub_of_left hdeg
  have hP_aeval : Polynomial.aeval a P_AS = 0 := by
    simp only [P_AS, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    exact sub_eq_zero.mpr ha_eq
  have ha_int : IsIntegral (RatFunc Ω) a := ⟨P_AS, hP_mon, hP_aeval⟩
  have hP_sep : P_AS.Separable := by
    have _ : CharP (RatFunc Ω) ℓ :=
      charP_of_injective_algebraMap (algebraMap Ω (RatFunc Ω)).injective ℓ
    have hder : Polynomial.derivative P_AS = -1 := by
      simp only [P_AS, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero]
      rw [CharP.cast_eq_zero (RatFunc Ω) ℓ, map_zero, zero_mul, zero_sub]
    rw [Polynomial.Separable, hder]
    exact ⟨0, -1, by ring⟩
  have hmin_sep : (minpoly (RatFunc Ω) a).Separable :=
    hP_sep.of_dvd (minpoly.dvd (RatFunc Ω) a hP_aeval)
  have hmin_deg : 1 < (minpoly (RatFunc Ω) a).natDegree := by
    have hpos : 0 < (minpoly (RatFunc Ω) a).natDegree := minpoly.natDegree_pos ha_int
    by_contra hle; push Not at hle
    have h1 : (minpoly (RatFunc Ω) a).natDegree = 1 := by omega
    have hmon := minpoly.monic ha_int
    have hlin : minpoly (RatFunc Ω) a =
        Polynomial.X + Polynomial.C ((minpoly (RatFunc Ω) a).coeff 0) := by
      have hlc : (minpoly (RatFunc Ω) a).coeff 1 = 1 := by
        rw [← h1, ← Polynomial.leadingCoeff, hmon.leadingCoeff]
      have h := Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le h1.le)
      rwa [hlc, map_one, one_mul] at h
    have h0 := minpoly.aeval (RatFunc Ω) a
    rw [hlin, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at h0
    exact ha_not_rat ⟨-((minpoly (RatFunc Ω) a).coeff 0),
      by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left h0).symm⟩
  let qK : Polynomial K := (minpoly (RatFunc Ω) a).map (algebraMap (RatFunc Ω) K)
  have hqK_nodup : qK.roots.Nodup := Polynomial.nodup_roots hmin_sep.map
  have hqK_card : qK.roots.card = (minpoly (RatFunc Ω) a).natDegree := by
    rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits qK), Polynomial.natDegree_map]
  have hex_b : ∃ b ∈ qK.roots, b ≠ a := by
    by_contra hnot; push Not at hnot
    have hle : qK.roots.card ≤ 1 := by
      by_cases ha_mem : a ∈ qK.roots
      · have heq : qK.roots = {a} := by
          refine Multiset.ext.mpr fun x ↦ ?_
          rw [Multiset.nodup_iff_count_le_one] at hqK_nodup
          by_cases hx : x = a
          · rw [hx, Multiset.count_singleton_self]
            have h1 := Multiset.count_pos.mpr ha_mem
            have h2 := hqK_nodup a
            omega
          · rw [Multiset.count_eq_zero.mpr (fun hm ↦ hx (hnot x hm)),
              Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_singleton] using hx)]
        rw [heq]; simp
      · have heq : qK.roots = 0 := Multiset.eq_zero_of_forall_notMem fun x hx ↦
          ha_mem (hnot x hx ▸ hx)
        rw [heq]; simp
    omega
  obtain ⟨b, hb_root, hba⟩ := hex_b
  have hb_aeval : Polynomial.aeval b (minpoly (RatFunc Ω) a) = 0 := by
    have h1 := (Polynomial.mem_roots ((minpoly.monic ha_int).map _).ne_zero).mp hb_root
    rwa [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def] at h1
  let τ : (RatFunc Ω)⟮a⟯ →ₐ[RatFunc Ω] K :=
    (IntermediateField.algHomAdjoinIntegralEquiv (RatFunc Ω) ha_int).symm
      ⟨b, Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero ha_int, hb_aeval⟩⟩
  have hτ_a : τ ⟨a, IntermediateField.mem_adjoin_simple_self (RatFunc Ω) a⟩ = b :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen (RatFunc Ω) ha_int _
  have _ : Algebra.IsAlgebraic (RatFunc Ω)⟮a⟯ K :=
    Algebra.IsAlgebraic.tower_top (K := RatFunc Ω) (L := (RatFunc Ω)⟮a⟯) (A := K)
  obtain ⟨σ, hσ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (K := RatFunc Ω) (L := (RatFunc Ω)⟮a⟯) (E := K) (M := K) τ
  refine ⟨σ, fun hfix ↦ hba ?_⟩
  have h1 := congrArg (fun f : (RatFunc Ω)⟮a⟯ →ₐ[RatFunc Ω] K ↦
    f ⟨a, IntermediateField.mem_adjoin_simple_self (RatFunc Ω) a⟩) hσ
  exact (h1.trans hτ_a).symm.trans hfix


end GroundRealizationsAndSharpness

end PaperLib.AlgebraicGeometry.Cohomology.Etale
