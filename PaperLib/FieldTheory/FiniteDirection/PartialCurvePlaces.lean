module

public import PaperLib.FieldTheory.FiniteDirection.PartialExtension
public import PaperLib.FieldTheory.FiniteDirection.PartialRedei
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.FieldTheory.RatFunc.Defs
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneCurveBound
import PaperLib.FieldTheory.FiniteDirection.CarlitzMcConnel
import PaperLib.NumberTheory.MulChar.WeilPolynomialBound
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.FieldTheory.FunctionField.Consequences.PlaneModel
import TauCeti.FieldTheory.FunctionField.Place.BoundedDegree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Residue
import TauCeti.FieldTheory.FunctionField.PlaneCurve.Basic
import TauCeti.FieldTheory.FunctionField.PlaneCurve.ConstantField
import TauCeti.RingTheory.Polynomial.GaussLemma

/-!
# Function-Field Places of Partial Rédei Quotient Curves

This module establishes under standard Lean axioms the function-field rational-place decomposition
for non-linear monic irreducible factors `F₀ ∈ F[Y][X]` of the partial Rédei quotient
`(X ^ q - X) /ₘ partialRedeiH S g`, together with the restriction partition of degree-one places
over `RatFunc F`.

## Main declarations

* `FiniteField.partialRedei_curve_places`: genus bound, Hasse–Weil upper bound, at least `d`
  degree-one places over `∞`, at least `d` degree-one places over every `m ∉ D_{S, g}`, exact count
  `q + 1` at `d = 2`, and quadratic discriminant splitting at `d = 2` for
  `K = Frac(F[Y, X] / (F₀))`.
* `FiniteField.card_places_infty_add_sum_le`, `FiniteField.card_places_infty_add_sum_univ_eq`:
  partition of degree-one places of a function field `K / F` over `RatFunc F` into places over `∞`
  and places over `(Y - m)` for `m : F`.
-/

@[expose] public section

open scoped Polynomial Polynomial.Bivariate IntermediateField

namespace FiniteField

universe u

/-! ### 1. Function-Field Places of Non-Linear Quotient Factors -/

section PartialCurvePlaces

open _root_.Polynomial

private lemma prod_X_add_C_eval_one_deg' {F : Type*} [Field F] [Fintype F]
    {S : Finset F} (g : F → F) :
    ∀ {F₀ : (F[X])[X]}, F₀.Monic → Irreducible F₀ → 2 ≤ F₀.natDegree →
      F₀ ∣ (X ^ Fintype.card F - X) /ₘ (partialRedeiH S g) →
      2 ≤ S.card → S.card < Fintype.card F →
      ∃ T ⊆ by classical exact (Finset.univ \ S),
        T.card = F₀.natDegree ∧
        (∀ j ≤ F₀.natDegree, (F₀.coeff j).natDegree ≤ F₀.natDegree - j) ∧
        MvPolynomial.homogeneousComponent F₀.natDegree (Bivariate.equivMvPolynomial F F₀) =
          Bivariate.equivMvPolynomial F (∏ u ∈ T, (X + C (C u * X))) := by
  classical
  intro F₀ hF₀_mon _ _ hF₀_dvd hS2 hS_lt
  set q := Fintype.card F
  set Q₀ := (X ^ q - X) /ₘ (partialRedeiH S g)
  have haux := coeff_partialRedeiQ_deg_and_top hS2 hS_lt g
  have hQ₀_mon : Q₀.Monic := haux.1
  have hQ₀_deg : Q₀.natDegree = q - S.card := haux.2.1
  have hQ₀_coeff_deg : ∀ j ≤ Q₀.natDegree, (Q₀.coeff j).natDegree ≤ Q₀.natDegree - j := by
    intro j hj
    rw [hQ₀_deg] at hj ⊢
    exact (haux.2.2.2 j hj).1
  have hF₀_coeff_deg :=
    natDegree_coeff_dvd_le_of_monic_top hF₀_mon hQ₀_mon hF₀_dvd hQ₀_coeff_deg
  obtain ⟨G₀, hF₀G₀⟩ := hF₀_dvd
  have hG₀_mon : G₀.Monic := hF₀_mon.of_mul_monic_left (hF₀G₀ ▸ hQ₀_mon)
  obtain ⟨T, hT_sub, hT_card, hF₀_top, _⟩ :=
    topHom_factors_of_dvd_Q hS2 hS_lt g hF₀_mon hG₀_mon (by
      simpa only [Algebra.algebraMap_self, mapRingHom_id, Polynomial.map_id] using hF₀G₀.symm)
  refine ⟨T, hT_sub, hT_card, hF₀_coeff_deg, ?_⟩
  simpa using hF₀_top

private lemma mul_X_add_C_top_coeff {F : Type*} [Field F] (R : Finset F) :
    ∀ i ≤ R.card,
      ((∏ u ∈ R, (X + C (C u * X))).coeff i).coeff (R.card - i) =
        (∏ u ∈ R, (X + C u : F[X])).coeff i := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    intro i hi
    simp only [Finset.card_empty, Nat.le_zero] at hi
    subst hi
    simp
  | insert u R' huR ihR =>
    intro i hi
    rw [Finset.card_insert_of_notMem huR] at hi
    rw [Finset.prod_insert huR, Finset.prod_insert huR, Finset.card_insert_of_notMem huR]
    have hP'_deg : (∏ x ∈ R', (X + C (C x * X))).natDegree ≤ R'.card := by
      refine (natDegree_prod_le _ _).trans ?_
      exact (Finset.sum_le_sum fun _ _ ↦ by rw [natDegree_X_add_C]).trans (by simp)
    have hc1 : ((X + C (C u * X)) * ∏ x ∈ R', (X + C (C x * X))).coeff i =
        (if i = 0 then 0 else (∏ x ∈ R', (X + C (C x * X))).coeff (i - 1)) +
          (C u * X) * (∏ x ∈ R', (X + C (C x * X))).coeff i := by
      rw [add_mul, coeff_add, coeff_C_mul]; cases i <;> simp
    have hc2 : ((X + C u) * ∏ x ∈ R', (X + C x : F[X])).coeff i =
        (if i = 0 then 0 else (∏ x ∈ R', (X + C x : F[X])).coeff (i - 1)) +
          u * (∏ x ∈ R', (X + C x : F[X])).coeff i := by
      rw [add_mul, coeff_add, coeff_C_mul]; cases i <;> simp
    rw [hc1, hc2, coeff_add]
    have hleft : (if i = 0 then (0 : F[X]) else
        (∏ x ∈ R', (X + C (C x * X))).coeff (i - 1)).coeff (R'.card + 1 - i) =
        (if i = 0 then (0 : F) else
          (∏ x ∈ R', (X + C x : F[X])).coeff (i - 1)) := by
      cases i with
      | zero => simp
      | succ m' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [show R'.card + 1 - (m' + 1) = R'.card - m' by omega]
        exact ihR m' (by omega)
    have hright : ((C u * X) * (∏ x ∈ R', (X + C (C x * X))).coeff i).coeff
        (R'.card + 1 - i) = u * (∏ x ∈ R', (X + C x : F[X])).coeff i := by
      rcases eq_or_lt_of_le hi with rfl | hi_lt
      · have hc0 : (∏ x ∈ R', (X + C (C x * X))).coeff (R'.card + 1) = 0 :=
          coeff_eq_zero_of_natDegree_lt (hP'_deg.trans_lt (Nat.lt_succ_self _))
        have hP2_deg : (∏ x ∈ R', (X + C x : F[X])).natDegree ≤ R'.card := by
          refine (natDegree_prod_le _ _).trans ?_
          exact (Finset.sum_le_sum fun _ _ ↦ by rw [natDegree_X_add_C]).trans (by simp)
        have hc0' : (∏ x ∈ R', (X + C x : F[X])).coeff (R'.card + 1) = 0 :=
          coeff_eq_zero_of_natDegree_lt (hP2_deg.trans_lt (Nat.lt_succ_self _))
        rw [hc0, hc0', mul_zero, coeff_zero, mul_zero]
      · rw [show R'.card + 1 - i = (R'.card - i) + 1 by omega, mul_assoc, coeff_C_mul,
          mul_comm X _, coeff_mul_X, ihR i (by omega)]
    rw [hleft, hright]

private lemma card_places_over_separable {F K : Type*} [Field F] [Finite F] [DecidableEq F]
    [Field K] [Algebra F K] [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K]
    (hK_ff : TauCeti.IsFunctionField F K) [FiniteDimensional (RatFunc F) K]
    [Algebra.IsIntegral (RatFunc F) K]
    {F₀ : (F[X])[X]} (hF₀_mon : F₀.Monic) {y : K}
    (hy_gen : (RatFunc F)⟮y⟯ = ⊤)
    (hmin_eq : minpoly (RatFunc F) y = F₀.map (algebraMap F[X] (RatFunc F)))
    (m : F) (hm_sep : (F₀.map (evalRingHom m)).Separable) :
    Nat.card {P : TauCeti.Place F K // P.degree = 1 ∧
      P.restrict F (RatFunc F) = TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C m)} =
      (F₀.map (evalRingHom m)).roots.toFinset.card := by
  classical
  let _ := hK_ff
  let _ : Fintype F := Fintype.ofFinite F
  set P_m := TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C m)
  have hPm_deg : P_m.degree = 1 := TauCeti.Place.degree_adicOfIrreducible_X_sub_C m
  let e_m : F ≃ₐ[F] P_m.ResidueField := P_m.residueFieldEquivOfDegreeEqOne hPm_deg
  let ι_m : F[X] →+* P_m.integers :=
    { toFun := fun p ↦ ⟨algebraMap F[X] (RatFunc F) p, by
        by_contra h
        exact TauCeti.Place.adicOfIrreducible_ne_infty _
          (TauCeti.Place.exists_algebraMap_notMem_integers_iff_eq_infty.mp ⟨p, h⟩)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  have hι_coe : (algebraMap P_m.integers (RatFunc F)).comp ι_m = algebraMap F[X] (RatFunc F) :=
    RingHom.ext fun _ ↦ rfl
  have hres_ι : (IsLocalRing.residue P_m.integers).comp ι_m =
      e_m.toRingHom.comp (evalRingHom m) := by
    refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_
    · simp only [RingHom.comp_apply, coe_evalRingHom, eval_C]
      change IsLocalRing.residue P_m.integers (ι_m (C c)) = e_m c
      rw [TauCeti.Place.residueFieldEquivOfDegreeEqOne_apply]
      have hC : ι_m (C c) = algebraMap F P_m.integers c := Subtype.ext <| by
        change algebraMap F[X] (RatFunc F) (C c) = algebraMap F (RatFunc F) c
        rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply F F[X] (RatFunc F)]
      rw [hC, IsScalarTower.algebraMap_apply F P_m.integers P_m.ResidueField]
      rfl
    · simp only [RingHom.comp_apply, coe_evalRingHom, eval_X]
      change IsLocalRing.residue P_m.integers (ι_m X) = e_m m
      rw [TauCeti.Place.residueFieldEquivOfDegreeEqOne_apply]
      have hX : ι_m X = ⟨RatFunc.X, TauCeti.Place.X_mem_integers_adicOfIrreducible _⟩ :=
        Subtype.ext (by
          change algebraMap F[X] (RatFunc F) X = RatFunc.X; exact RatFunc.algebraMap_X)
      rw [hX]
      exact TauCeti.Place.residue_X_adicOfIrreducible_X_sub_C m
  let F₀_int : P_m.integers[X] := F₀.map ι_m
  have hF₀_int_min :
      F₀_int.map (algebraMap P_m.integers (RatFunc F)) = minpoly (RatFunc F) y := by
    dsimp only [F₀_int]
    rw [Polynomial.map_map, hι_coe, hmin_eq]
  let ψ_m : F[X] := F₀.map (evalRingHom m)
  have hF₀_int_res : F₀_int.map (IsLocalRing.residue P_m.integers) = ψ_m.map e_m.toRingHom := by
    dsimp only [F₀_int, ψ_m]
    rw [Polynomial.map_map, hres_ι, Polynomial.map_map]
  have hψ_mon : ψ_m.Monic := hF₀_mon.map _
  have hψ_sqf : Squarefree ψ_m := hm_sep.squarefree
  set fac := UniqueFactorizationMonoid.normalizedFactors ψ_m
  have hfac_nodup : fac.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro q₁
    by_contra hgt
    have h2 : 2 ≤ fac.count q₁ := by omega
    have hpos : 0 < fac.count q₁ := Nat.lt_of_lt_of_le (by decide) h2
    have hq₁_irr : Irreducible q₁ := UniqueFactorizationMonoid.irreducible_of_normalized_factor q₁
      (Multiset.count_pos.mp hpos)
    have hle_m : ({q₁, q₁} : Multiset F[X]) ≤ fac := by
      rw [Multiset.le_iff_count]
      intro r
      by_cases hr : r = q₁
      · subst hr; simp [h2]
      · simp [hr]
    have hdvd : q₁ * q₁ ∣ ψ_m := by
      have h1 : q₁ * q₁ = ({q₁, q₁} : Multiset F[X]).prod := by
        change q₁ * q₁ = (q₁ ::ₘ ({q₁} : Multiset F[X])).prod
        rw [Multiset.prod_cons, Multiset.prod_singleton]
      rw [h1]
      exact (Multiset.prod_dvd_prod_of_le hle_m).trans
        (UniqueFactorizationMonoid.prod_normalizedFactors hψ_mon.ne_zero).dvd
    exact hq₁_irr.not_isUnit (hψ_sqf q₁ hdvd)
  set FacS : Finset F[X] := fac.toFinset
  have hFacS_irr : ∀ q₁ : FacS, Irreducible q₁.1 := fun q₁ ↦
    UniqueFactorizationMonoid.irreducible_of_normalized_factor q₁.1
      (Multiset.mem_toFinset.mp q₁.2)
  have hFacS_mon : ∀ q₁ : FacS, q₁.1.Monic := fun q₁ ↦ by
    have hnorm : normalize q₁.1 = q₁.1 :=
      UniqueFactorizationMonoid.normalize_normalized_factor q₁.1 (Multiset.mem_toFinset.mp q₁.2)
    have hmon : (normalize q₁.1).Monic := monic_normalize (hFacS_irr q₁).ne_zero
    rwa [hnorm] at hmon
  have hFacS_prod : ∏ q₁ : FacS, q₁.1 = ψ_m := by
    have hprod_eq : ∏ q₁ : FacS, q₁.1 = fac.prod := by
      rw [show (∏ q₁ : FacS, q₁.1) = ∏ q₁ ∈ FacS, q₁ from Finset.prod_coe_sort FacS id]
      change (FacS.val.map id).prod = fac.prod
      rw [Multiset.map_id, show FacS.val = fac from Multiset.toFinset_val fac ▸ hfac_nodup.dedup]
    rw [hprod_eq]
    refine eq_of_monic_of_associated ?_ hψ_mon
      (UniqueFactorizationMonoid.prod_normalizedFactors hψ_mon.ne_zero)
    rw [← hprod_eq]
    exact monic_prod_of_monic Finset.univ (fun q₁ : FacS ↦ q₁.1) fun q₁ _ ↦ hFacS_mon q₁
  let γ : FacS → P_m.ResidueField[X] := fun q₁ ↦ q₁.1.map e_m.toRingHom
  have hγ_mon : ∀ q₁ : FacS, (γ q₁).Monic := fun q₁ ↦ (hFacS_mon q₁).map e_m.toRingHom
  have hγ_irr : ∀ q₁ : FacS, Irreducible (γ q₁) := fun q₁ ↦
    (MulEquiv.irreducible_iff (Polynomial.mapEquiv e_m.toRingEquiv).toMulEquiv).mpr
      (hFacS_irr q₁)
  have hγ_inj : Function.Injective γ := fun q₁ q₂ h ↦
    Subtype.ext (Polynomial.map_injective e_m.toRingHom e_m.injective h)
  have hγ_prod : ∏ q₁ : FacS, γ q₁ = F₀_int.map (IsLocalRing.residue P_m.integers) := by
    rw [hF₀_int_res, ← hFacS_prod, Polynomial.map_prod]
  obtain ⟨eK, heK⟩ := TauCeti.Place.exists_equiv_restrict_eq_of_prod_eq_map_residue
    (k := F) (k' := F) (F := RatFunc F) (F' := K) (TauCeti.IsFunctionField.ratFunc F)
    P_m hy_gen hF₀_int_min hγ_mon hγ_irr hγ_inj hγ_prod
  have hdeg_iff : ∀ Q : {Q : TauCeti.Place F K // Q.restrict F (RatFunc F) = P_m},
      Q.1.degree = 1 ↔ (eK.symm Q).1.natDegree = 1 := fun Q ↦ by
    have hdegQ := TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) Q.1
    rw [Q.2, hPm_deg, one_mul] at hdegQ
    have hrel := heK (eK.symm Q)
    rw [Equiv.apply_symm_apply] at hrel
    rw [hdegQ, hrel]
    have hnat : (γ (eK.symm Q)).natDegree = (eK.symm Q).1.natDegree :=
      natDegree_map_eq_of_injective e_m.injective _
    rw [hnat]
  have hcard1 :
      Nat.card {Q : TauCeti.Place F K // Q.degree = 1 ∧ Q.restrict F (RatFunc F) = P_m} =
        Nat.card {q₁ : FacS // q₁.1.natDegree = 1} :=
    Nat.card_congr
      { toFun := fun Q ↦ ⟨eK.symm ⟨Q.1, Q.2.2⟩, (hdeg_iff ⟨Q.1, Q.2.2⟩).mp Q.2.1⟩
        invFun := fun q₁ ↦ ⟨(eK q₁.1).1, (hdeg_iff (eK q₁.1)).mpr (by simpa using q₁.2),
          (eK q₁.1).2⟩
        left_inv := fun Q ↦ Subtype.ext (by simp)
        right_inv := fun q₁ ↦ Subtype.ext (by simp) }
  rw [hcard1]
  have hcard2 : Nat.card {q₁ : FacS // q₁.1.natDegree = 1} = ψ_m.roots.toFinset.card := by
    rw [← Fintype.card_eq_nat_card]
    · have eqv : {q₁ : FacS // q₁.1.natDegree = 1} ≃ ψ_m.roots.toFinset :=
        { toFun := fun q₁ ↦ ⟨-(q₁.1.1.coeff 0), by
            rw [Multiset.mem_toFinset, mem_roots hψ_mon.ne_zero, IsRoot]
            have hq_eq : q₁.1.1 = X - C (-(q₁.1.1.coeff 0)) := by
              rw [map_neg, sub_neg_eq_add]
              exact (hFacS_mon q₁.1).eq_X_add_C q₁.2
            have hdvd : q₁.1.1 ∣ ψ_m := by
              rw [← hFacS_prod]
              exact Finset.dvd_prod_of_mem (fun r : FacS ↦ r.1) (Finset.mem_univ q₁.1)
            rw [hq_eq] at hdvd
            exact dvd_iff_isRoot.mp hdvd⟩
          invFun := fun b ↦ ⟨⟨X - C b.1, by
            rw [Multiset.mem_toFinset]
            have hmem_rt := Multiset.mem_toFinset.mp b.2
            have hdvd : X - C b.1 ∣ ψ_m :=
              dvd_iff_isRoot.mpr ((mem_roots hψ_mon.ne_zero).mp hmem_rt)
            obtain ⟨r, hr_mem, hr_assoc⟩ :=
              UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hψ_mon.ne_zero
                (irreducible_X_sub_C b.1) hdvd
            have hr_eq : r = X - C b.1 :=
              eq_of_monic_of_associated (hFacS_mon ⟨r, Multiset.mem_toFinset.mpr hr_mem⟩)
                (monic_X_sub_C b.1) hr_assoc.symm
            exact hr_eq ▸ hr_mem⟩, natDegree_X_sub_C b.1⟩
          left_inv := fun q₁ ↦ by
            apply Subtype.ext
            apply Subtype.ext
            simp only [map_neg, sub_neg_eq_add]
            exact ((hFacS_mon q₁.1).eq_X_add_C q₁.2).symm
          right_inv := fun b ↦ by
            apply Subtype.ext
            simp }
      exact (Fintype.card_congr eqv).trans (Fintype.card_coe _)
  exact hcard2

private lemma card_places_infty_ge {F K : Type*} [Field F] [Finite F]
    [Field K] [Algebra F K] [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K]
    (hK_ff : TauCeti.IsFunctionField F K) [FiniteDimensional (RatFunc F) K]
    [Algebra.IsIntegral (RatFunc F) K]
    {F₀ : (F[X])[X]} (hF₀_mon : F₀.Monic)
    {y : K} (hy_gen : (RatFunc F)⟮y⟯ = ⊤)
    (hmin_eq : minpoly (RatFunc F) y = F₀.map (algebraMap F[X] (RatFunc F)))
    (hF₀_coeff_deg : ∀ j ≤ F₀.natDegree, (F₀.coeff j).natDegree ≤ F₀.natDegree - j)
    {T : Finset F} (hT_card : T.card = F₀.natDegree)
    (hF₀_top : MvPolynomial.homogeneousComponent F₀.natDegree (Bivariate.equivMvPolynomial F F₀) =
      Bivariate.equivMvPolynomial F (∏ u ∈ T, (X + C (C u * X)))) :
    F₀.natDegree ≤ Nat.card {P : TauCeti.Place F K // P.degree = 1 ∧
      P.restrict F (RatFunc F) = TauCeti.Place.infty F} := by
  classical
  let _ := hK_ff
  let _ : Fintype F := Fintype.ofFinite F
  set d := F₀.natDegree
  let P_inf := TauCeti.Place.infty F
  have hPinf_deg : P_inf.degree = 1 := TauCeti.Place.degree_infty F
  let e_inf : F ≃ₐ[F] P_inf.ResidueField := P_inf.residueFieldEquivOfDegreeEqOne hPinf_deg
  let t_rat : RatFunc F := (RatFunc.X : RatFunc F)⁻¹
  have ht_ord : P_inf.ord t_rat = 1 := TauCeti.Place.ord_infty_inv_X
  let x : K := algebraMap (RatFunc F) K RatFunc.X
  have hx_ne0 : x ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (RatFunc F) K).injective).mpr RatFunc.X_ne_zero
  let w : K := y / x
  have hw_gen : (RatFunc F)⟮w⟯ = ⊤ := by
    have hy_eq : y = algebraMap (RatFunc F) K RatFunc.X * w := by
      change y = x * (y / x)
      exact (mul_div_cancel₀ y hx_ne0).symm
    rw [eq_top_iff, ← hy_gen]
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro z rfl
    rw [hy_eq]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.mem_adjoin_simple_self _ w)
  have hF₀_rat_ev : Polynomial.aeval y (F₀.map (algebraMap F[X] (RatFunc F))) = 0 := by
    rw [← hmin_eq]; exact minpoly.aeval _ _
  have hF₀_rat_mon : (F₀.map (algebraMap F[X] (RatFunc F))).Monic := hF₀_mon.map _
  have hcoeff_int : ∀ j ≤ d, ∃ r_j : P_inf.integers,
      (r_j : RatFunc F) = t_rat ^ (d - j) * algebraMap F[X] (RatFunc F) (F₀.coeff j) ∧
      IsLocalRing.residue P_inf.integers r_j = e_inf ((F₀.coeff j).coeff (d - j)) := by
    intro j hj
    set p_j := F₀.coeff j
    have hp_deg : p_j.natDegree ≤ d - j := hF₀_coeff_deg j hj
    let c_j : F := p_j.coeff (d - j)
    let f_j : RatFunc F := t_rat ^ (d - j) * algebraMap F[X] (RatFunc F) p_j
    have hf_diff : f_j - algebraMap F (RatFunc F) c_j =
        t_rat ^ (d - j) * algebraMap F[X] (RatFunc F) (p_j - C c_j * X ^ (d - j)) := by
      have hC_alg : algebraMap F (RatFunc F) c_j =
          algebraMap F[X] (RatFunc F) (C c_j) := by
        rw [RatFunc.algebraMap_eq_C, RatFunc.algebraMap_C]
      have hpow_eq : t_rat ^ (d - j) * algebraMap F[X] (RatFunc F) (C c_j * X ^ (d - j)) =
          algebraMap F (RatFunc F) c_j := by
        rw [map_mul, map_pow, RatFunc.algebraMap_X, ← hC_alg]
        dsimp only [t_rat]
        rw [inv_pow, mul_comm (algebraMap F (RatFunc F) c_j), ← mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero), one_mul]
      rw [map_sub, mul_sub, hpow_eq]
    have hp_rem_deg :
        (p_j - C c_j * X ^ (d - j) ≠ 0 ∧ (p_j - C c_j * X ^ (d - j)).natDegree < d - j) ∨
          p_j - C c_j * X ^ (d - j) = 0 := by
      by_cases h0 : p_j - C c_j * X ^ (d - j) = 0
      · exact Or.inr h0
      · by_cases hdj0 : d - j = 0
        · right
          have hp0 : p_j.natDegree = 0 := by omega
          have heq : p_j = C c_j := by
            rw [eq_C_of_natDegree_eq_zero hp0]; dsimp only [c_j]; rw [hdj0]
          simp [hdj0, heq]
        · left
          refine ⟨h0, ?_⟩
          have hdj_pos : 1 ≤ d - j := Nat.pos_of_ne_zero hdj0
          have hle_sub : (p_j - C c_j * X ^ (d - j)).natDegree ≤ d - j - 1 := by
            refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
            rw [coeff_sub, coeff_C_mul_X_pow]
            rcases eq_or_ne m (d - j) with rfl | hne
            · simp [c_j]
            · rw [ite_eq_right hne, sub_zero]
              have hm_gt : d - j < m := by omega
              exact coeff_eq_zero_of_natDegree_lt (hp_deg.trans_lt hm_gt)
          exact Nat.lt_of_le_of_lt hle_sub (Nat.sub_lt hdj_pos zero_lt_one)
    have hdiff_ord : 1 ≤ P_inf.ord (f_j - algebraMap F (RatFunc F) c_j) ∨
        f_j - algebraMap F (RatFunc F) c_j = 0 := by
      rcases hp_rem_deg with ⟨hrem_ne, hlt⟩ | hzero
      · left
        have hrem_rat_ne : algebraMap F[X] (RatFunc F) (p_j - C c_j * X ^ (d - j)) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr hrem_ne
        have hord_rem : P_inf.ord (algebraMap F[X] (RatFunc F) (p_j - C c_j * X ^ (d - j))) =
            -((p_j - C c_j * X ^ (d - j)).natDegree : ℤ) := by
          rw [TauCeti.Place.ord_infty, RatFunc.intDegree_polynomial]
        rw [hf_diff, P_inf.ord_mul (pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero)) hrem_rat_ne,
          P_inf.ord_pow, ht_ord, hord_rem]
        omega
      · right; rw [hf_diff, hzero, map_zero, mul_zero]
    have hf_mem : f_j ∈ P_inf.integers := by
      rcases hdiff_ord with hpos | hzero
      · have hdiff_mem : f_j - algebraMap F (RatFunc F) c_j ∈ P_inf.integers :=
          P_inf.mem_integers_iff_ord_nonneg.mpr (by omega)
        have hC_mem : algebraMap F (RatFunc F) c_j ∈ P_inf.integers :=
          P_inf.algebraMap_mem_integers c_j
        simpa using add_mem hdiff_mem hC_mem
      · have hf_eq_C : f_j = algebraMap F (RatFunc F) c_j := sub_eq_zero.mp hzero
        rw [hf_eq_C]
        exact P_inf.algebraMap_mem_integers c_j
    refine ⟨⟨f_j, hf_mem⟩, rfl, ?_⟩
    have hres_diff : IsLocalRing.residue P_inf.integers
        (⟨f_j, hf_mem⟩ - algebraMap F P_inf.integers c_j) = 0 := by
      rcases hdiff_ord with hpos | hzero
      · have hdiff_ne : f_j - algebraMap F (RatFunc F) c_j ≠ 0 := by
          intro h0
          rw [h0, P_inf.ord_zero] at hpos
          omega
        exact (P_inf.residue_eq_zero_iff_ord_pos hdiff_ne).mpr hpos
      · have hsub0 : (⟨f_j, hf_mem⟩ - algebraMap F P_inf.integers c_j : P_inf.integers) = 0 :=
          Subtype.ext (by
            change f_j - algebraMap F (RatFunc F) c_j = 0
            exact hzero)
        rw [hsub0, map_zero]
    rw [map_sub, sub_eq_zero] at hres_diff
    rw [hres_diff, TauCeti.Place.residueFieldEquivOfDegreeEqOne_apply]
    rfl
  choose r_coeff hr_coe hr_res using hcoeff_int
  let F₀_inf_int : P_inf.integers[X] :=
    ∑ j ∈ Finset.range (d + 1), monomial j (if hj : j ≤ d then r_coeff j hj else 0)
  have hF₀_inf_deg_le : F₀_inf_int.natDegree ≤ d :=
    (natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦
      (natDegree_monomial_le _).trans (by rw [Finset.mem_range] at hj; omega))
  have hF₀_inf_mon : F₀_inf_int.Monic := by
    rw [Monic, leadingCoeff]
    have hdeg_inf : F₀_inf_int.natDegree = d := by
      refine le_antisymm hF₀_inf_deg_le ?_
      refine le_natDegree_of_ne_zero ?_
      dsimp only [F₀_inf_int]
      rw [finsetSum_coeff, Finset.sum_eq_single d (fun j _ hj ↦ by simp [coeff_monomial, hj])
        (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h),
        coeff_monomial_same, dite_eq_left (le_refl d)]
      intro h0
      have h1 := congrArg Subtype.val h0
      have hlc : F₀.coeff d = 1 := hF₀_mon.leadingCoeff
      rw [hr_coe d le_rfl, Nat.sub_self, pow_zero, one_mul, hlc, map_one] at h1
      exact one_ne_zero h1
    rw [hdeg_inf]
    dsimp only [F₀_inf_int]
    rw [finsetSum_coeff, Finset.sum_eq_single d (fun j _ hj ↦ by simp [coeff_monomial, hj])
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h),
      coeff_monomial_same, dite_eq_left (le_refl d)]
    ext
    have hlc : F₀.coeff d = 1 := hF₀_mon.leadingCoeff
    rw [hr_coe d le_rfl, Nat.sub_self, pow_zero, one_mul, hlc, map_one,
      OneMemClass.coe_one]
  have hF₀_inf_eval :
      (F₀_inf_int.map (algebraMap P_inf.integers (RatFunc F))).aeval w = 0 := by
    have hsum_eq : (F₀_inf_int.map (algebraMap P_inf.integers (RatFunc F))).aeval w =
        (x⁻¹) ^ d * Polynomial.aeval y (F₀.map (algebraMap F[X] (RatFunc F))) := by
      dsimp only [F₀_inf_int]
      rw [Polynomial.map_sum, map_sum]
      simp only [Polynomial.map_monomial, aeval_monomial]
      have hterm : ∀ j ∈ Finset.range (d + 1),
          algebraMap (RatFunc F) K
            (algebraMap P_inf.integers (RatFunc F)
              (if hj : j ≤ d then r_coeff j hj else 0)) * w ^ j =
            (x⁻¹) ^ d * (algebraMap (RatFunc F) K
              (algebraMap F[X] (RatFunc F) (F₀.coeff j)) * y ^ j) := by
        intro j hj
        have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [dite_eq_left hj_le, ValuationSubring.algebraMap_apply, hr_coe j hj_le,
          map_mul, map_pow, show algebraMap (RatFunc F) K t_rat = x⁻¹ from by
            dsimp only [t_rat, x]; rw [map_inv₀]]
        dsimp only [w]
        rw [div_pow]
        have hd_eq : (d - j) + j = d := Nat.sub_add_cancel hj_le
        calc (x⁻¹) ^ (d - j) * algebraMap (RatFunc F) K
              (algebraMap F[X] (RatFunc F) (F₀.coeff j)) * (y ^ j / x ^ j)
            = ((x⁻¹) ^ (d - j) * (x⁻¹) ^ j) *
                (algebraMap (RatFunc F) K (algebraMap F[X] (RatFunc F) (F₀.coeff j)) * y ^ j) := by
              rw [div_eq_mul_inv, inv_pow]; ring
          _ = (x⁻¹) ^ d * (algebraMap (RatFunc F) K
                (algebraMap F[X] (RatFunc F) (F₀.coeff j)) * y ^ j) := by
              rw [← pow_add, hd_eq]
      have hLHS : ∑ j ∈ Finset.range (d + 1),
          algebraMap (RatFunc F) K (algebraMap P_inf.integers (RatFunc F)
            (if hj : j ≤ d then r_coeff j hj else 0)) * w ^ j =
          (x⁻¹) ^ d * ∑ j ∈ Finset.range (d + 1),
            (algebraMap (RatFunc F) K
              (algebraMap F[X] (RatFunc F) (F₀.coeff j)) * y ^ j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl hterm
      have heval_rhs : Polynomial.aeval y (F₀.map (algebraMap F[X] (RatFunc F))) =
          ∑ j ∈ Finset.range (d + 1),
            algebraMap (RatFunc F) K (algebraMap F[X] (RatFunc F) (F₀.coeff j)) * y ^ j := by
        rw [Polynomial.aeval_def, eval₂_eq_sum_range, hF₀_mon.natDegree_map]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [coeff_map]
      rw [heval_rhs]
      exact hLHS
    rw [hsum_eq, hF₀_rat_ev, mul_zero]
  have hw_deg : (minpoly (RatFunc F) w).natDegree = d := by
    have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := RatFunc F) w)
    rw [hw_gen, IntermediateField.finrank_top'] at h1
    have h2 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := RatFunc F) y)
    rw [hy_gen, IntermediateField.finrank_top', hmin_eq, hF₀_mon.natDegree_map _] at h2
    omega
  have hF₀_inf_min : F₀_inf_int.map (algebraMap P_inf.integers (RatFunc F)) =
      minpoly (RatFunc F) w := by
    have hdiv := minpoly.dvd (RatFunc F) w hF₀_inf_eval
    have hdeg_le : (F₀_inf_int.map (algebraMap P_inf.integers (RatFunc F))).natDegree ≤
        (minpoly (RatFunc F) w).natDegree := by
      rw [hF₀_inf_mon.natDegree_map, hw_deg]
      exact hF₀_inf_deg_le
    exact eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic (Algebra.IsIntegral.isIntegral (R := RatFunc F) w))
      (hF₀_inf_mon.map _) hdiv hdeg_le
  have hF₀_inf_res : F₀_inf_int.map (IsLocalRing.residue P_inf.integers) =
      (∏ u ∈ T, (X + C u : F[X])).map e_inf.toRingHom := by
    have hprod_F : (∏ u ∈ T, (X + C u : F[X])) =
        ∑ j ∈ Finset.range (d + 1), monomial j ((F₀.coeff j).coeff (d - j)) := by
      have htop_coeff : ∀ j ≤ d,
          ((∏ u ∈ T, (X + C (C u * X))).coeff j).coeff (d - j) =
            (F₀.coeff j).coeff (d - j) := by
        intro j hj
        let s : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) (d - j) + Finsupp.single 1 j
        have h1 := congrArg (fun p : MvPolynomial (Fin 2) F ↦ p.coeff s) hF₀_top
        have hdeg_sum : s.degree = d := by
          change (s.sum fun _ n ↦ n) = d
          dsimp only [s]
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
          omega
        rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left hdeg_sum,
          coeff_equivMvPolynomial, coeff_equivMvPolynomial] at h1
        have h0 : s 0 = d - j := by simp [s]
        have h1' : s 1 = j := by simp [s]
        rw [h0, h1'] at h1
        exact h1.symm
      have hprod_deg : (∏ u ∈ T, (X + C u : F[X])).natDegree = d := by
        rw [natDegree_prod_of_monic T _ fun u _ ↦ monic_X_add_C u]
        simp_rw [natDegree_X_add_C]
        simpa using hT_card
      have hprod_coeff : ∀ j ≤ d, (∏ u ∈ T, (X + C u : F[X])).coeff j =
          (F₀.coeff j).coeff (d - j) := fun j hj ↦ by
        rw [← htop_coeff j hj]
        have htop := mul_X_add_C_top_coeff T j (hT_card.symm ▸ hj)
        rw [hT_card] at htop
        exact htop.symm
      ext j
      rw [finsetSum_coeff]
      by_cases hj : j ≤ d
      · rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [coeff_monomial, hj'])
          (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) h),
          coeff_monomial_same, hprod_coeff j hj]
      · rw [Finset.sum_eq_zero (fun j' hj' ↦ coeff_monomial_of_ne _ (by
            rw [Finset.mem_range] at hj'; omega)), coeff_eq_zero_of_natDegree_lt (by omega)]
    rw [hprod_F]
    dsimp only [F₀_inf_int]
    rw [Polynomial.map_sum, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Polynomial.map_monomial, Polynomial.map_monomial, dite_eq_left hj_le, hr_res j hj_le]
    rfl
  let γ_inf : T → P_inf.ResidueField[X] := fun u ↦ (X + C (u : F)).map e_inf.toRingHom
  have hγ_mon : ∀ u : T, (γ_inf u).Monic := fun u ↦ (monic_X_add_C _).map _
  have hγ_irr : ∀ u : T, Irreducible (γ_inf u) := fun u ↦ by
    have h1 : Irreducible (X + C (u : F)) := by
      simpa only [sub_neg_eq_add, map_neg] using irreducible_X_sub_C (-(u : F))
    exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv e_inf.toRingEquiv).toMulEquiv).mpr h1
  have hγ_inj : Function.Injective γ_inf := fun u₁ u₂ h ↦ by
    have h1 := Polynomial.map_injective e_inf.toRingHom e_inf.injective h
    have h0 := congrArg (fun p : F[X] ↦ p.coeff 0) h1
    simp only [coeff_add, coeff_X_zero, coeff_C_zero, zero_add] at h0
    exact Subtype.ext h0
  have hγ_prod : ∏ u : T, γ_inf u = F₀_inf_int.map (IsLocalRing.residue P_inf.integers) := by
    rw [hF₀_inf_res, ← Polynomial.map_prod, Finset.prod_coe_sort T (fun u ↦ X + C u)]
  obtain ⟨eInf, heInf⟩ := TauCeti.Place.exists_equiv_restrict_eq_of_prod_eq_map_residue
    (k := F) (k' := F) (F := RatFunc F) (F' := K) (TauCeti.IsFunctionField.ratFunc F)
    P_inf hw_gen hF₀_inf_min hγ_mon hγ_irr hγ_inj hγ_prod
  have hdeg_inf_iff : ∀ Q : {Q : TauCeti.Place F K // Q.restrict F (RatFunc F) = P_inf},
      Q.1.degree = 1 := fun Q ↦ by
    have hdegQ := TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) Q.1
    rw [Q.2, hPinf_deg, one_mul] at hdegQ
    have hrel := heInf (eInf.symm Q)
    rw [Equiv.apply_symm_apply] at hrel
    rw [hdegQ, hrel]
    have hnat : (γ_inf (eInf.symm Q)).natDegree = 1 := by
      dsimp only [γ_inf]
      rw [natDegree_map_eq_of_injective e_inf.injective, natDegree_X_add_C]
    exact hnat
  have hcard_inf : Nat.card {Q : TauCeti.Place F K // Q.degree = 1 ∧
      Q.restrict F (RatFunc F) = P_inf} = T.card := by
    have heq_sub : Nat.card {Q : TauCeti.Place F K // Q.degree = 1 ∧
        Q.restrict F (RatFunc F) = P_inf} =
        Nat.card {Q : TauCeti.Place F K // Q.restrict F (RatFunc F) = P_inf} :=
      Nat.card_congr
        { toFun := fun Q ↦ ⟨Q.1, Q.2.2⟩
          invFun := fun Q ↦ ⟨Q.1, hdeg_inf_iff Q, Q.2⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl }
    rw [heq_sub, ← Nat.card_congr eInf, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hcard_inf, hT_card]

/-- **Partial Rédei Curve Rational Places**: if `F₀ ∈ F[Y][X]` is monic and irreducible of
`X`-degree `d ≥ 2` dividing `Q = (X^q - X) /ₘ H(X, Y)`, then for the curve function field
`K = Frac(F[Y, X] / (F₀))` with constant field `F`:
1. `2 * genus F K ≤ (d - 1) * (d - 2)`;
2. the total number of degree-one places of `K` satisfies the Hasse–Weil bound;
3. `K` has at least `d` degree-one places over `infty F` and at least `d` degree-one places over
   `adicOfIrreducible (X - C m)` for every `m ∉ partialDirectionSet S g`;
4. when `d = 2`, `K` has `q + 1` degree-one places, and over any `m` where `(2 : F) ≠ 0` and
   the `X`-discriminant `Δ(m) = B₁(m)^2 - 4 B₀(m)` is a nonzero square, `K` has `2` degree-one
   places over `m`. -/
lemma partialRedei_curve_places {F : Type u} [Field F] [Fintype F]
    {S : Finset F} (hS2 : 2 ≤ S.card) (hS_lt : S.card < Fintype.card F) (g : F → F)
    {F₀ : (F[X])[X]} (hF₀_mon : F₀.Monic) (hF₀_irr : Irreducible F₀) (hF₀_deg : 2 ≤ F₀.natDegree)
    (hF₀_dvd : F₀ ∣ (X ^ Fintype.card F - X) /ₘ (partialRedeiH S g))
    (hm_nonempty : ∃ m : F, m ∉ partialDirectionSet (S : Set F) g) :
    let q := Fintype.card F
    let d := F₀.natDegree
    ∃ (K : Type u) (_ : Field K) (_ : Algebra F K) (_ : Algebra (RatFunc F) K)
      (_ : IsScalarTower F (RatFunc F) K) (_ : TauCeti.IsFunctionField F K)
      (_ : IsIntegrallyClosedIn F K) (_ : FiniteDimensional (RatFunc F) K)
      (_ : Algebra.IsSeparable (RatFunc F) K) (_ : Algebra.IsIntegral (RatFunc F) K),
      2 * TauCeti.genus F K ≤ (d - 1) * (d - 2) ∧
      (Nat.card {P : TauCeti.Place F K | P.degree = 1} : ℝ) ≤
        q + 1 + ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.sqrt q ∧
      d ≤ Nat.card {P : TauCeti.Place F K // P.degree = 1 ∧
        P.restrict F (RatFunc F) = TauCeti.Place.infty F} ∧
      (∀ m : F, m ∉ partialDirectionSet (S : Set F) g →
        d ≤ Nat.card {P : TauCeti.Place F K // P.degree = 1 ∧
          P.restrict F (RatFunc F) = TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C m)}) ∧
      (d = 2 → Nat.card {P : TauCeti.Place F K | P.degree = 1} = q + 1) ∧
      (d = 2 → (2 : F) ≠ 0 →
        let B₁ := F₀.coeff 1
        let B₀ := F₀.coeff 0
        let Δ := B₁ ^ 2 - 4 * B₀
        ∃ a₂ : F, a₂ ≠ 0 ∧ IsSquare a₂ ∧ Δ.natDegree = 2 ∧ Δ.leadingCoeff = a₂ ∧
        ∀ m : F, Δ.eval m ≠ 0 → IsSquare (Δ.eval m) →
        Nat.card {P : TauCeti.Place F K // P.degree = 1 ∧
          P.restrict F (RatFunc F) =
            TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C m)} = 2) := by
  classical
  set q := Fintype.card F
  set d := F₀.natDegree
  set f := Bivariate.equivMvPolynomial F F₀
  have hf_abs : f.IsAbsolutelyIrreducible :=
    isAbsolutelyIrreducible_of_irreducible_dvd_Q hS2 hS_lt g hF₀_mon hF₀_irr hF₀_deg hF₀_dvd
  have hf_irr : Irreducible f := hf_abs.irreducible
  obtain ⟨T, _, hT_card, hF₀_coeff_deg, hF₀_top⟩ :=
    prod_X_add_C_eval_one_deg' g hF₀_mon hF₀_irr hF₀_deg hF₀_dvd hS2 hS_lt
  have hf_tot : f.totalDegree = d := by
    have hle : f.totalDegree ≤ d := totalDegree_le_of_coeff_deg_le hF₀_coeff_deg le_rfl
    have hge : d ≤ f.totalDegree := by
      let s : Fin 2 →₀ ℕ := Finsupp.single 1 d
      have hs_coeff : f.coeff s = 1 := by
        dsimp only [f]
        rw [coeff_equivMvPolynomial]
        simp only [s, Finsupp.single_apply, ↓reduceIte, one_ne_zero]
        have hlc : F₀.coeff d = 1 := hF₀_mon.leadingCoeff
        simp [hlc]
      have hmem : s ∈ f.support :=
        MvPolynomial.mem_support_iff.mpr (by rw [hs_coeff]; exact one_ne_zero)
      simpa [s] using MvPolynomial.le_totalDegree hmem
    omega
  have hprime_f : (Ideal.span {f}).IsPrime :=
    (Ideal.span_singleton_prime hf_irr.ne_zero).mpr hf_irr.prime
  have _ : IsDomain (MvPolynomial (Fin 2) F ⧸ Ideal.span {f}) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr hprime_f
  let R := MvPolynomial (Fin 2) F ⧸ Ideal.span {f}
  let K := FractionRing R
  let π : MvPolynomial (Fin 2) F →ₐ[F] K :=
    (IsScalarTower.toAlgHom F R K).comp (Ideal.Quotient.mkₐ F (Ideal.span {f}))
  let x : K := π (MvPolynomial.X 0)
  let y : K := π (MvPolynomial.X 1)
  have haeval_eq_π : ∀ g : MvPolynomial (Fin 2) F, MvPolynomial.aeval ![x, y] g = π g := fun g ↦
    AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp [x, y]) g
  have hker_π : ∀ g : MvPolynomial (Fin 2) F, π g = 0 ↔ f ∣ g := fun g ↦ by
    change algebraMap R K (Ideal.Quotient.mk (Ideal.span {f}) g) = 0 ↔ f ∣ g
    rw [map_eq_zero_iff _ (IsFractionRing.injective R K), Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
  have hf_xy : MvPolynomial.aeval ![x, y] f = 0 := by rw [haeval_eq_π, hker_π]
  have hx_trans : Transcendental F x := by
    intro halg
    obtain ⟨p, hp0, hp_ev⟩ := halg
    let g₁ : MvPolynomial (Fin 2) F := Polynomial.aeval (MvPolynomial.X 0) p
    have hg_eq : (Bivariate.equivMvPolynomial F).symm g₁ = C p := by
      have hcomp : ((Bivariate.equivMvPolynomial F).symm.toAlgHom.comp
          (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F))) =
          (CAlgHom (R := F)).comp (AlgHom.id F F[X]) := by
        ext; simp [Bivariate.equivMvPolynomial_symm_X_0]
      simpa [g₁] using AlgHom.congr_fun hcomp p
    have hg0 : π g₁ = 0 := by
      rw [← haeval_eq_π]
      have hcomp : (MvPolynomial.aeval ![x, y]).comp
          (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F)) =
          Polynomial.aeval x := by ext; simp
      simpa [g₁] using (AlgHom.congr_fun hcomp p).trans hp_ev
    have hdvd_f : F₀ ∣ C p := by
      have h1 := map_dvd (Bivariate.equivMvPolynomial F).symm ((hker_π g₁).mp hg0)
      simpa [f, hg_eq] using h1
    have hle := Polynomial.natDegree_le_of_dvd hdvd_f (C_ne_zero.mpr hp0)
    rw [natDegree_C] at hle
    omega
  have hgen_xy : F⟮x, y⟯ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    obtain ⟨pa, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨pb, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hmem : ∀ p : MvPolynomial (Fin 2) F, π p ∈ F⟮x, y⟯ := fun p ↦ by
      rw [← haeval_eq_π]
      induction p using MvPolynomial.induction_on with
      | C c => rw [MvPolynomial.aeval_C]; exact IntermediateField.algebraMap_mem _ c
      | add p₁ p₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
      | mul_X p₁ i hp₁ =>
        rw [map_mul, MvPolynomial.aeval_X]
        refine mul_mem hp₁ ?_
        fin_cases i
        · exact IntermediateField.mem_adjoin_pair_left F x y
        · exact IntermediateField.mem_adjoin_pair_right F x y
    exact div_mem (hmem pa) (hmem pb)
  have hK_ff : TauCeti.IsFunctionField F K :=
    TauCeti.isFunctionField_of_aeval_eq_zero hf_abs.ne_zero hx_trans hgen_xy hf_xy
  have hK_ex : IsIntegrallyClosedIn F K := by
    have _ := TauCeti.isDomain_tensorProduct_of_irreducible_map (AlgebraicClosure F)
      hf_abs.irreducible_map_algebraicClosure hx_trans hgen_xy hf_xy
    exact TauCeti.algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mp
      (TauCeti.algebraicClosure_eq_bot_of_isDomain_tensorProduct (AlgebraicClosure F))
  let _ : Algebra (RatFunc F) K := TauCeti.ratFuncAlgebraOfTranscendental hx_trans
  have _ : IsScalarTower F (RatFunc F) K :=
    TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental hx_trans
  have hx_X : algebraMap (RatFunc F) K RatFunc.X = x :=
    TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X hx_trans
  have hy_gen : (RatFunc F)⟮y⟯ = ⊤ := by
    rw [eq_top_iff]
    have hle : F⟮x, y⟯ ≤ ((RatFunc F)⟮y⟯).restrictScalars F := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro z (rfl | rfl)
      · rw [← hx_X]; exact IntermediateField.algebraMap_mem _ RatFunc.X
      · exact IntermediateField.mem_adjoin_simple_self _ y
    intro z _
    exact hle (hgen_xy ▸ IntermediateField.mem_top)
  obtain ⟨m₀, hm₀⟩ := hm_nonempty
  have hF₀_dvd_Q : F₀ ∣ (X ^ q - X) /ₘ (partialRedeiH S g) := hF₀_dvd
  have hF₀_m₀_dvd : F₀.map (evalRingHom m₀) ∣ X ^ q - X := by
    have hspec := (coeff_partialRedeiQ_deg_and_top hS2 hS_lt g).2.2.1 m₀ hm₀
    refine dvd_trans (map_dvd (evalRingHom m₀) hF₀_dvd_Q) ?_
    exact ⟨(partialRedeiH S g).map (evalRingHom m₀), by rw [mul_comm, ← hspec.2]⟩
  have hpderiv1_ne : MvPolynomial.pderiv 1 f ≠ 0 := by
    intro h0
    have hder0 : F₀.derivative = 0 := by
      have h1 := Bivariate.pderiv_one_equivMvPolynomial (R := F) F₀
      rw [← show f = Bivariate.equivMvPolynomial F F₀ from rfl, h0] at h1
      exact (Bivariate.equivMvPolynomial F).injective (by rw [map_zero]; exact h1.symm)
    have hsep_m₀ : (F₀.map (evalRingHom m₀)).Separable := by
      have hXq_sep : (X ^ q - X : F[X]).Separable := by
        have hprod : (X ^ q - X : F[X]) = ∏ c : F, (X - C c) := by
          rw [prod_X_sub_C_eq_X_pow_natCard_sub_X, Nat.card_eq_fintype_card]
        rw [hprod]
        exact separable_prod' (fun a _ b _ hab ↦ isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))) fun _ _ ↦ separable_X_sub_C
      exact hXq_sep.of_dvd hF₀_m₀_dvd
    have hmap_der : (F₀.map (evalRingHom m₀)).derivative = 0 := by
      rw [derivative_map, hder0, Polynomial.map_zero]
    have hnat_m₀ : (F₀.map (evalRingHom m₀)).natDegree = d := hF₀_mon.natDegree_map _
    have hdeg_pos : 0 < (F₀.map (evalRingHom m₀)).natDegree := by omega
    have hder_ne : (F₀.map (evalRingHom m₀)).derivative ≠ 0 := fun hder_eq ↦ by
      have hcop := hsep_m₀
      rw [Separable, hder_eq] at hcop
      have hunit : IsUnit (F₀.map (evalRingHom m₀)) := isCoprime_zero_right.mp hcop
      exact (by omega : (F₀.map (evalRingHom m₀)).natDegree ≠ 0) (natDegree_eq_zero_of_isUnit hunit)
    exact hder_ne hmap_der
  have hp1_ne : MvPolynomial.aeval ![algebraMap (RatFunc F) K RatFunc.X, y]
      (MvPolynomial.pderiv 1 f) ≠ 0 := by
    rw [hx_X, haeval_eq_π]
    intro h0
    have hdvd : f ∣ MvPolynomial.pderiv 1 f := (hker_π _).mp h0
    obtain ⟨u, hu⟩ := hdvd
    have hu0 : u ≠ 0 := fun h ↦ hpderiv1_ne (by rw [hu, h, mul_zero])
    have hdeg_le : f.totalDegree ≤ (MvPolynomial.pderiv 1 f).totalDegree := by
      rw [hu, MvPolynomial.totalDegree_mul_of_isDomain hf_abs.ne_zero hu0]; omega
    have hp1_deg : (MvPolynomial.pderiv 1 f).totalDegree ≤ f.totalDegree - 1 :=
      MvPolynomial.totalDegree_pderiv_le 1 f
    omega
  have hfin_sep := TauCeti.finiteDimensional_and_isSeparable_of_aeval_pderiv_one_ne_zero
    hy_gen (by rwa [hx_X]) hp1_ne
  let _ : FiniteDimensional (RatFunc F) K := hfin_sep.1
  let _ : Algebra.IsSeparable (RatFunc F) K := hfin_sep.2
  have _ : Algebra.IsIntegral (RatFunc F) K := Algebra.IsIntegral.of_finite (RatFunc F) K
  have hF₀_rat_irr : Irreducible (F₀.map (algebraMap F[X] (RatFunc F))) :=
    (hF₀_irr.isPrimitive (by omega)).irreducible_iff_irreducible_map_fraction_map.mp hF₀_irr
  have hF₀_rat_mon : (F₀.map (algebraMap F[X] (RatFunc F))).Monic := hF₀_mon.map _
  have hF₀_rat_ev : Polynomial.aeval y (F₀.map (algebraMap F[X] (RatFunc F))) = 0 := by
    rw [Bivariate.aeval_map_eq_aeval_equivMvPolynomial, RatFunc.algebraMap_X, hx_X]
    simpa [f] using hf_xy
  have hmin_eq : minpoly (RatFunc F) y = F₀.map (algebraMap F[X] (RatFunc F)) :=
    (minpoly.eq_of_irreducible_of_monic hF₀_rat_irr hF₀_rat_ev hF₀_rat_mon).symm
  have hgenus_le : 2 * TauCeti.genus F K ≤ (d - 1) * (d - 2) := by
    have hg : TauCeti.genus F K ≤ (d - 1) * (d - 2) / 2 := by
      rw [← hf_tot]
      exact TauCeti.genus_le_totalDegree_sub_one_mul_totalDegree_sub_two_div_two
        hK_ff hK_ex hgen_xy hf_abs.ne_zero hf_xy
    omega
  have hHW := TauCeti.abs_natCard_rationalPlaces_sub_le_two_mul_genus_mul_sqrt hK_ff hK_ex
  have hHW_upper : (Nat.card {P : TauCeti.Place F K | P.degree = 1} : ℝ) ≤
      q + 1 + ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.sqrt q := by
    have hq_eq : Nat.card F = q := Nat.card_eq_fintype_card
    rw [hq_eq] at hHW
    have h1 := (abs_le.mp hHW).2
    have hgenus_real : (2 * TauCeti.genus F K : ℝ) ≤ ((d : ℝ) - 1) * ((d : ℝ) - 2) := by
      have hcast : (2 * TauCeti.genus F K : ℝ) ≤ (((d - 1) * (d - 2) : ℕ) : ℝ) := by
        exact_mod_cast hgenus_le
      have hd1 : 1 ≤ d := by omega
      have hsub : (((d - 1) * (d - 2) : ℕ) : ℝ) = ((d : ℝ) - 1) * ((d : ℝ) - 2) := by
        rw [Nat.cast_mul, Nat.cast_sub hd1, Nat.cast_sub hF₀_deg]; norm_num
      rwa [hsub] at hcast
    have hmul : (2 * TauCeti.genus F K : ℝ) * Real.sqrt q ≤
        ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.sqrt q :=
      mul_le_mul_of_nonneg_right hgenus_real (Real.sqrt_nonneg _)
    linarith
  have hd2_eq : d = 2 → Nat.card {P : TauCeti.Place F K | P.degree = 1} = q + 1 := by
    intro hd2
    have hg0 : TauCeti.genus F K = 0 := by rw [hd2] at hgenus_le; omega
    have hq_eq : Nat.card F = q := Nat.card_eq_fintype_card
    rw [hq_eq, hg0] at hHW
    simp only [Nat.cast_zero, mul_zero, zero_mul, abs_nonpos_iff, sub_eq_zero] at hHW
    exact Nat.cast_injective (by push_cast at hHW ⊢; exact hHW)
  have hplaces_inf : d ≤ Nat.card {P : TauCeti.Place F K // P.degree = 1 ∧
      P.restrict F (RatFunc F) = TauCeti.Place.infty F} :=
    card_places_infty_ge hK_ff hF₀_mon hy_gen hmin_eq hF₀_coeff_deg hT_card hF₀_top
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, hK_ff, hK_ex,
    inferInstance, inferInstance, inferInstance, hgenus_le, hHW_upper, hplaces_inf, ?_, hd2_eq, ?_⟩
  · intro m hm
    have hF₀_m_dvd : F₀.map (evalRingHom m) ∣ X ^ q - X := by
      have hspec := (coeff_partialRedeiQ_deg_and_top hS2 hS_lt g).2.2.1 m hm
      refine dvd_trans (map_dvd (evalRingHom m) hF₀_dvd_Q) ?_
      exact ⟨(partialRedeiH S g).map (evalRingHom m), by rw [mul_comm, ← hspec.2]⟩
    have hXq_F : (X ^ q - X : F[X]) = ∏ c : F, (X - C c) := by
      rw [prod_X_sub_C_eq_X_pow_natCard_sub_X, Nat.card_eq_fintype_card]
    have hXq_sep : (X ^ q - X : F[X]).Separable := by
      rw [hXq_F]
      exact separable_prod' (fun a _ b _ hab ↦ isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))) fun _ _ ↦ separable_X_sub_C
    have hm_sep : (F₀.map (evalRingHom m)).Separable := hXq_sep.of_dvd hF₀_m_dvd
    rw [card_places_over_separable hK_ff hF₀_mon hy_gen hmin_eq m hm_sep]
    have hsplits_Xq : (X ^ q - X : F[X]).Splits := by
      rw [hXq_F]
      exact Splits.prod fun c _ ↦ Splits.X_sub_C c
    have hXq_ne : (X ^ q - X : F[X]) ≠ 0 := by
      rw [hXq_F]
      exact Finset.prod_ne_zero_iff.mpr fun c _ ↦ X_sub_C_ne_zero c
    have hsplits : (F₀.map (evalRingHom m)).Splits := hsplits_Xq.of_dvd hXq_ne hF₀_m_dvd
    have hroot_sum : (F₀.map (evalRingHom m)).roots.card = d := by
      rw [hsplits.natDegree_eq_card_roots.symm, hF₀_mon.natDegree_map]
    have hnodup : (F₀.map (evalRingHom m)).roots.Nodup :=
      Polynomial.nodup_roots hm_sep
    rw [Multiset.toFinset_card_of_nodup hnodup, hroot_sum]
  · intro hd2 h2 B₁ B₀ Δ
    have hT2 : T.card = 2 := by rw [hT_card]; exact hd2
    obtain ⟨u₁, u₂, hu_ne, rfl⟩ := Finset.card_eq_two.mp hT2
    have hprod_expand : (X + C (C u₁ * X)) * (X + C (C u₂ * X)) =
        X ^ 2 + C (C (u₁ + u₂) * X) * X + C (C (u₁ * u₂) * X ^ 2) := by
      have hc_add : (C (C (u₁ + u₂) * X) : (F[X])[X]) = C (C u₁ * X) + C (C u₂ * X) := by
        rw [← C_add, ← add_mul, ← map_add]
      have hc_mul : (C (C (u₁ * u₂) * X ^ 2) : (F[X])[X]) =
          C (C u₁ * X) * C (C u₂ * X) := by
        rw [← C_mul]
        congr 1
        rw [map_mul]
        ring
      rw [hc_add, hc_mul]
      ring
    have hcoeff1_eq : B₁.coeff 1 = u₁ + u₂ := by
      let s : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
      have h1 := congrArg (fun p : MvPolynomial (Fin 2) F ↦ p.coeff s) hF₀_top
      have hdeg_sum : s.degree = d := by
        change (s.sum fun _ n ↦ n) = d
        dsimp only [s]
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
        omega
      rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left hdeg_sum,
        coeff_equivMvPolynomial, coeff_equivMvPolynomial] at h1
      have h0 : s 0 = 1 := by simp [s]
      have h1' : s 1 = 1 := by simp [s]
      rw [h0, h1', Finset.prod_pair hu_ne, hprod_expand] at h1
      have hrhs : (((X ^ 2 + C (C (u₁ + u₂) * X) * X + C (C (u₁ * u₂) * X ^ 2)) :
          (F[X])[X]).coeff 1).coeff 1 = u₁ + u₂ := by
        rw [coeff_add, coeff_add, coeff_add, coeff_add, coeff_X_pow,
          ite_eq_right (by decide : (1 : ℕ) ≠ 2), coeff_zero, zero_add,
          coeff_C_mul_X, ite_eq_left rfl, coeff_C_succ, coeff_zero, add_zero,
          coeff_C_mul_X, ite_eq_left rfl]
      rw [hrhs] at h1
      exact h1
    have hcoeff0_eq : B₀.coeff 2 = u₁ * u₂ := by
      let s : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 0
      have h1 := congrArg (fun p : MvPolynomial (Fin 2) F ↦ p.coeff s) hF₀_top
      have hdeg_sum : s.degree = d := by
        change (s.sum fun _ n ↦ n) = d
        dsimp only [s]
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
        omega
      rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left hdeg_sum,
        coeff_equivMvPolynomial, coeff_equivMvPolynomial] at h1
      have h0 : s 0 = 2 := by simp [s]
      have h1' : s 1 = 0 := by simp [s]
      rw [h0, h1', Finset.prod_pair hu_ne, hprod_expand] at h1
      have hrhs : (((X ^ 2 + C (C (u₁ + u₂) * X) * X + C (C (u₁ * u₂) * X ^ 2)) :
          (F[X])[X]).coeff 0).coeff 2 = u₁ * u₂ := by
        rw [coeff_add, coeff_add, coeff_add, coeff_add, coeff_X_pow,
          ite_eq_right (by decide : (0 : ℕ) ≠ 2), coeff_zero, zero_add,
          coeff_C_mul_X, ite_eq_right (by decide : (0 : ℕ) ≠ 1), coeff_zero, zero_add,
          coeff_C_zero, coeff_C_mul_X_pow, ite_eq_left rfl]
      rw [hrhs] at h1
      exact h1
    have hB1_deg : B₁.natDegree ≤ 1 := by
      have h1 := hF₀_coeff_deg 1 (by omega)
      change B₁.natDegree ≤ d - 1 at h1
      omega
    have hB0_deg : B₀.natDegree ≤ 2 := by
      have h0 := hF₀_coeff_deg 0 (by omega)
      change B₀.natDegree ≤ d - 0 at h0
      omega
    have hΔ_deg_le : Δ.natDegree ≤ 2 := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_pow_le).trans (by omega)
      · exact (natDegree_mul_le).trans (by rw [natDegree_ofNat, zero_add]; exact hB0_deg)
    have hΔ_c2 : Δ.coeff 2 = (u₁ - u₂) ^ 2 := by
      dsimp only [Δ]
      rw [coeff_sub, sq B₁, coeff_mul]
      have hanti : (Finset.antidiagonal 2 : Finset (ℕ × ℕ)) = {(0, 2), (1, 1), (2, 0)} := by
        decide
      rw [hanti]
      have hsum : ∑ p ∈ ({(0, 2), (1, 1), (2, 0)} : Finset (ℕ × ℕ)),
          B₁.coeff p.1 * B₁.coeff p.2 = B₁.coeff 1 * B₁.coeff 1 := by
        have hc1_2 : B₁.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hc1_2]
      rw [hsum, hcoeff1_eq, coeff_ofNat_mul, hcoeff0_eq]
      ring
    have ha2_ne : (u₁ - u₂) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hu_ne)
    have hΔ_deg : Δ.natDegree = 2 :=
      le_antisymm hΔ_deg_le (le_natDegree_of_ne_zero (hΔ_c2 ▸ ha2_ne))
    refine ⟨(u₁ - u₂) ^ 2, ha2_ne, ⟨u₁ - u₂, sq _⟩, hΔ_deg, ?_, ?_⟩
    · rw [leadingCoeff, hΔ_deg, hΔ_c2]
    · intro m hΔ_ne hΔ_sq
      obtain ⟨w, hw⟩ := hΔ_sq
      have hw_sq : w ^ 2 = Δ.eval m := by rw [sq]; exact hw.symm
      have hw_ne : w ≠ 0 := fun h0 ↦ hΔ_ne (by rw [← hw_sq, h0, zero_pow two_ne_zero])
      let r₁ : F := (-B₁.eval m + w) / 2
      let r₂ : F := (-B₁.eval m - w) / 2
      have hr_ne : r₁ ≠ r₂ := by
        intro h
        have hdiff : r₁ - r₂ = w := by dsimp only [r₁, r₂]; field_simp [h2]; ring
        rw [h, sub_self] at hdiff
        exact hw_ne hdiff.symm
      have hF₀m_eq : F₀.map (evalRingHom m) = (X - C r₁) * (X - C r₂) := by
        have hF₀_mon_m : (F₀.map (evalRingHom m)).Monic := hF₀_mon.map _
        have hF₀_deg_m : (F₀.map (evalRingHom m)).natDegree = 2 := by
          rw [hF₀_mon.natDegree_map]; exact hd2
        have hc2 : (F₀.map (evalRingHom m)).coeff 2 = 1 := by
          rw [← hF₀_deg_m]; exact hF₀_mon_m.leadingCoeff
        have hc1 : (F₀.map (evalRingHom m)).coeff 1 = B₁.eval m := by simp [B₁]
        have hc0 : (F₀.map (evalRingHom m)).coeff 0 = B₀.eval m := by simp [B₀]
        have hsum : r₁ + r₂ = -B₁.eval m := by
          dsimp only [r₁, r₂]; field_simp [h2]; ring
        have hprod : r₁ * r₂ = B₀.eval m := by
          dsimp only [r₁, r₂, Δ] at hw_sq ⊢
          rw [eval_sub, eval_pow, eval_mul, eval_ofNat] at hw_sq
          field_simp [h2]
          linear_combination -hw_sq
        have hpoly : F₀.map (evalRingHom m) = X ^ 2 + C (B₁.eval m) * X + C (B₀.eval m) := by
          ext j
          rcases lt_trichotomy j 2 with hj2 | rfl | hj2
          · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
            · rw [hc0]; simp
            · rw [hc1]; simp
          · rw [hc2]; simp
          · rw [coeff_eq_zero_of_natDegree_lt (hF₀_deg_m ▸ hj2)]
            have hj_gt2 : 2 < j := hj2
            rw [coeff_add, coeff_add, coeff_X_pow, ite_eq_right (by omega : j ≠ 2), zero_add,
              coeff_C_mul_X, ite_eq_right (by omega : j ≠ 1), coeff_C,
              ite_eq_right (by omega : j ≠ 0), add_zero]
        rw [hpoly, ← neg_neg (B₁.eval m), ← hsum, ← hprod, map_neg, map_add, map_mul]
        ring
      have hm_sep : (F₀.map (evalRingHom m)).Separable := by
        rw [hF₀m_eq]
        exact (separable_X_sub_C.mul separable_X_sub_C)
          (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hr_ne)))
      rw [card_places_over_separable hK_ff hF₀_mon hy_gen hmin_eq m hm_sep, hF₀m_eq, roots_mul
        (mul_ne_zero (X_sub_C_ne_zero r₁) (X_sub_C_ne_zero r₂)), roots_X_sub_C, roots_X_sub_C]
      have htofin : ({r₁} + {r₂} : Multiset F).toFinset = {r₁, r₂} := by
        ext z; simp
      rw [htofin, Finset.card_pair hr_ne]

/-- Over a finite field `F`, the degree-one places of a function field `K / F` over `RatFunc F`
partition by their restriction to `∞` and the finite linear places `adicOfIrreducible (X - C m)`. -/
lemma card_places_infty_add_sum_le {F K : Type*} [Field F] [Finite F]
    [Field K] [Algebra F K] [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K]
    (hK_ff : TauCeti.IsFunctionField F K)
    [Algebra.IsIntegral (RatFunc F) K] (M : Finset F) :
    Nat.card {P : TauCeti.Place F K // P.degree = 1 ∧
        P.restrict F (RatFunc F) = TauCeti.Place.infty F} +
      ∑ m ∈ M, Nat.card {P : TauCeti.Place F K // P.degree = 1 ∧
        P.restrict F (RatFunc F) = TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C m)} ≤
      Nat.card {P : TauCeti.Place F K | P.degree = 1} := by
  classical
  let _ := hK_ff
  have hfin : {P : TauCeti.Place F K | P.degree = 1}.Finite :=
    (TauCeti.Place.finite_setOf_degree_le hK_ff 1).subset fun P hP ↦
      le_of_eq (Set.mem_ofPred_eq.mp hP)
  let S_all : Finset (TauCeti.Place F K) := hfin.toFinset
  have hS_all_card : S_all.card = Nat.card {P : TauCeti.Place F K | P.degree = 1} := by
    let eqv : S_all ≃ {P : TauCeti.Place F K | P.degree = 1} :=
      { toFun := fun P ↦ ⟨P.1, hfin.mem_toFinset.mp P.2⟩
        invFun := fun P ↦ ⟨P.1, hfin.mem_toFinset.mpr P.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    rw [← Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_coe]
  let S_inf : Finset (TauCeti.Place F K) :=
    S_all.filter fun P ↦ P.restrict F (RatFunc F) = TauCeti.Place.infty F
  let S_fin : F → Finset (TauCeti.Place F K) := fun m ↦
    S_all.filter fun P ↦ P.restrict F (RatFunc F) =
      TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C m)
  have hdisj_inf : ∀ m ∈ M, Disjoint S_inf (S_fin m) := fun m _ ↦
    Finset.disjoint_filter.mpr fun P _ h1 h2 ↦
      TauCeti.Place.adicOfIrreducible_ne_infty (irreducible_X_sub_C m) (h2.symm.trans h1)
  have hdisj_fin : Set.PairwiseDisjoint (M : Set F) S_fin := fun m₁ _ m₂ _ hmne ↦
    Finset.disjoint_filter.mpr fun P _ h1 h2 ↦
      hmne (TauCeti.Place.adicOfIrreducible_X_sub_C_injective (h1.symm.trans h2))
  have hsub_all : S_inf ∪ M.biUnion S_fin ⊆ S_all :=
    Finset.union_subset (Finset.filter_subset _ _)
      (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
  have hdisj_union : Disjoint S_inf (M.biUnion S_fin) :=
    Finset.disjoint_left.mpr fun P h1 h2 ↦ by
      obtain ⟨m, hm, hm2⟩ := Finset.mem_biUnion.mp h2
      exact Finset.disjoint_left.mp (hdisj_inf m hm) h1 hm2
  have hcard_sum : S_inf.card + ∑ m ∈ M, (S_fin m).card ≤ S_all.card := by
    calc S_inf.card + ∑ m ∈ M, (S_fin m).card
        = S_inf.card + (M.biUnion S_fin).card := by
          rw [Finset.card_biUnion hdisj_fin]
      _ = (S_inf ∪ M.biUnion S_fin).card :=
          (Finset.card_union_of_disjoint hdisj_union).symm
      _ ≤ S_all.card := Finset.card_le_card hsub_all
  have hcard_inf : S_inf.card = Nat.card {P : TauCeti.Place F K // P.degree = 1 ∧
      P.restrict F (RatFunc F) = TauCeti.Place.infty F} := by
    let eqv : S_inf ≃ {P : TauCeti.Place F K // P.degree = 1 ∧
        P.restrict F (RatFunc F) = TauCeti.Place.infty F} :=
      { toFun := fun P ↦ ⟨P.1, by
          have hP := Finset.mem_filter.mp P.2
          exact ⟨hfin.mem_toFinset.mp hP.1, hP.2⟩⟩
        invFun := fun P ↦ ⟨P.1, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr P.2.1, P.2.2⟩⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    rw [← Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hcard_m : ∀ m : F, (S_fin m).card = Nat.card {P : TauCeti.Place F K // P.degree = 1 ∧
      P.restrict F (RatFunc F) = TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C m)} :=
    fun m ↦ by
      let eqv : S_fin m ≃ {P : TauCeti.Place F K // P.degree = 1 ∧
          P.restrict F (RatFunc F) = TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C m)} :=
        { toFun := fun P ↦ ⟨P.1, by
            have hP := Finset.mem_filter.mp P.2
            exact ⟨hfin.mem_toFinset.mp hP.1, hP.2⟩⟩
          invFun := fun P ↦ ⟨P.1, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr P.2.1, P.2.2⟩⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl }
      rw [← Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [← hcard_inf, ← hS_all_card]
  simpa [hcard_m] using hcard_sum

/-- When `M = Finset.univ` (all `m : F`), the degree-one places over `∞` together with those
over all finite places `X - C m` account for **every** degree-one place of `K`. -/
lemma card_places_infty_add_sum_univ_eq {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K]
    (hK_ff : TauCeti.IsFunctionField F K) [FiniteDimensional (RatFunc F) K]
    [Algebra.IsIntegral (RatFunc F) K] :
    Nat.card {P : TauCeti.Place F K // P.degree = 1 ∧
        P.restrict F (RatFunc F) = TauCeti.Place.infty F} +
      ∑ m : F, Nat.card {P : TauCeti.Place F K // P.degree = 1 ∧
        P.restrict F (RatFunc F) = TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C m)} =
      Nat.card {P : TauCeti.Place F K | P.degree = 1} := by
  classical
  let _ := hK_ff
  have hle := card_places_infty_add_sum_le hK_ff (Finset.univ : Finset F)
  have hfin : {P : TauCeti.Place F K | P.degree = 1}.Finite :=
    (TauCeti.Place.finite_setOf_degree_le hK_ff 1).subset fun P hP ↦
      le_of_eq (Set.mem_ofPred_eq.mp hP)
  let S_all : Finset (TauCeti.Place F K) := hfin.toFinset
  have hS_all_card : S_all.card = Nat.card {P : TauCeti.Place F K | P.degree = 1} := by
    let eqv : S_all ≃ {P : TauCeti.Place F K | P.degree = 1} :=
      { toFun := fun P ↦ ⟨P.1, hfin.mem_toFinset.mp P.2⟩
        invFun := fun P ↦ ⟨P.1, hfin.mem_toFinset.mpr P.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    rw [← Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_coe]
  let S_inf : Finset (TauCeti.Place F K) :=
    S_all.filter fun P ↦ P.restrict F (RatFunc F) = TauCeti.Place.infty F
  let S_fin : F → Finset (TauCeti.Place F K) := fun m ↦
    S_all.filter fun P ↦ P.restrict F (RatFunc F) =
      TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C m)
  have hdisj_inf : ∀ m ∈ (Finset.univ : Finset F), Disjoint S_inf (S_fin m) := fun m _ ↦
    Finset.disjoint_filter.mpr fun P _ h1 h2 ↦
      TauCeti.Place.adicOfIrreducible_ne_infty (irreducible_X_sub_C m) (h2.symm.trans h1)
  have hdisj_fin : Set.PairwiseDisjoint ((Finset.univ : Finset F) : Set F) S_fin :=
    fun m₁ _ m₂ _ hmne ↦ Finset.disjoint_filter.mpr fun P _ h1 h2 ↦
      hmne (TauCeti.Place.adicOfIrreducible_X_sub_C_injective (h1.symm.trans h2))
  have hdisj_union : Disjoint S_inf (Finset.univ.biUnion S_fin) :=
    Finset.disjoint_left.mpr fun P h1 h2 ↦ by
      obtain ⟨m, hm, hm2⟩ := Finset.mem_biUnion.mp h2
      exact Finset.disjoint_left.mp (hdisj_inf m hm) h1 hm2
  have hcov : S_all ⊆ S_inf ∪ Finset.univ.biUnion S_fin := fun P hP ↦ by
    have hP1 : P.degree = 1 := hfin.mem_toFinset.mp hP
    have hres_deg1 : (P.restrict F (RatFunc F)).degree = 1 := by
      have hdiv := TauCeti.Place.degree_restrict_le F (RatFunc F) P
      have hpos : 1 ≤ (P.restrict F (RatFunc F)).degree := by
        let _ : Module.Finite F (P.restrict F (RatFunc F)).ResidueField :=
          TauCeti.Place.finiteDimensional_residueField (P.restrict F (RatFunc F))
            (TauCeti.IsFunctionField.ratFunc F)
        exact TauCeti.Place.one_le_degree (k := F) (P := P.restrict F (RatFunc F))
      omega
    rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hres_deg1 with
      hinf | ⟨m, hm⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, hinf⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨m, Finset.mem_univ m, Finset.mem_filter.mpr ⟨hP, hm⟩⟩)
  have hge : S_all.card ≤ S_inf.card + ∑ m : F, (S_fin m).card := by
    calc S_all.card
        ≤ (S_inf ∪ Finset.univ.biUnion S_fin).card := Finset.card_le_card hcov
      _ = S_inf.card + (Finset.univ.biUnion S_fin).card :=
          Finset.card_union_of_disjoint hdisj_union
      _ = S_inf.card + ∑ m : F, (S_fin m).card := by
          rw [Finset.card_biUnion hdisj_fin]
  have hcard_inf : S_inf.card = Nat.card {P : TauCeti.Place F K // P.degree = 1 ∧
      P.restrict F (RatFunc F) = TauCeti.Place.infty F} := by
    let eqv : S_inf ≃ {P : TauCeti.Place F K // P.degree = 1 ∧
        P.restrict F (RatFunc F) = TauCeti.Place.infty F} :=
      { toFun := fun P ↦ ⟨P.1, by
          have hP := Finset.mem_filter.mp P.2
          exact ⟨hfin.mem_toFinset.mp hP.1, hP.2⟩⟩
        invFun := fun P ↦ ⟨P.1, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr P.2.1, P.2.2⟩⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    rw [← Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hcard_m : ∀ m : F, (S_fin m).card = Nat.card {P : TauCeti.Place F K // P.degree = 1 ∧
      P.restrict F (RatFunc F) = TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C m)} :=
    fun m ↦ by
      let eqv : S_fin m ≃ {P : TauCeti.Place F K // P.degree = 1 ∧
          P.restrict F (RatFunc F) = TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C m)} :=
        { toFun := fun P ↦ ⟨P.1, by
            have hP := Finset.mem_filter.mp P.2
            exact ⟨hfin.mem_toFinset.mp hP.1, hP.2⟩⟩
          invFun := fun P ↦ ⟨P.1, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr P.2.1, P.2.2⟩⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl }
      rw [← Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hge' : Nat.card {P : TauCeti.Place F K | P.degree = 1} ≤
      Nat.card {P : TauCeti.Place F K // P.degree = 1 ∧
          P.restrict F (RatFunc F) = TauCeti.Place.infty F} +
        ∑ m : F, Nat.card {P : TauCeti.Place F K // P.degree = 1 ∧
          P.restrict F (RatFunc F) = TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C m)} := by
    rw [← hS_all_card, ← hcard_inf]
    simpa [hcard_m] using hge
  exact le_antisymm hle hge'

end PartialCurvePlaces

end FiniteField
