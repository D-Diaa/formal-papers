module

public import PaperLib.FieldTheory.DifferentialGalois.LiouvilleTheorem
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import PaperLib.FieldTheory.DifferentialGalois.ElementaryExtension
import PaperLib.FieldTheory.RatFunc.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.RatFunc.IntermediateField
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.RingTheory.Derivation.Localization

/-!
# Elementary Integrability Witnesses over $\overline{\mathbb{Q}}(X)$

This module applies the Rosenlicht--Liouville integration theorem to concrete differential rational
function fields over `AlgebraicClosure ℚ`:

- `Derivation.not_ratFunc_inv_X_mem_range_algClosRat`: `X⁻¹` does not lie in the image of `d/dX`
  on `RatFunc (AlgebraicClosure ℚ)`.
- `Derivation.hasElementaryIntegral_ratFunc_inv_X`: `X⁻¹` admits an elementary integral over
  `(RatFunc (AlgebraicClosure ℚ), d/dX)`.
- `Derivation.not_hasElementaryIntegral_exp_X_sq`: `T` (modeling `e^{X^2}`) has no elementary
  integral in the exponential extension
  `(RatFunc (RatFunc (AlgebraicClosure ℚ)), expRatFuncDerivation (2 * X))`.
-/

public section

open scoped Polynomial LaurentPolynomial
noncomputable section

namespace Derivation

section Helpers

private lemma isAlgClosed_of_ringEquiv {K L : Type*} [Field K] [Field L]
    [IsAlgClosed K] (e : K ≃+* L) : IsAlgClosed L := by
  apply IsAlgClosed.of_exists_root
  intro p _ hp_irr
  have hp_deg : (p.map e.symm.toRingHom).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective e.symm.injective]
    exact (Polynomial.degree_pos_of_irreducible hp_irr).ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (p.map e.symm.toRingHom) hp_deg
  refine ⟨e x, ?_⟩
  apply e.symm.injective
  simp only [map_zero, Polynomial.IsRoot.def] at hx ⊢
  change e.symm.toRingHom (Polynomial.eval₂ (RingHom.id L) (e x) p) = 0
  rw [Polynomial.hom_eval₂, RingHom.comp_id, ← Polynomial.eval_map]
  exact (congrArg (fun z ↦ Polynomial.eval z (p.map e.symm.toRingHom))
    (e.symm_apply_apply x)).trans hx

private lemma ratFunc_num_denom_deriv {C : Type*} [Field C] {f g : RatFunc C}
    (h : (Polynomial.derivative' : Derivation C C[X] C[X]).localization
      (nonZeroDivisors C[X]) (RatFunc C) f = g) :
    algebraMap C[X] (RatFunc C)
        (f.denom * Polynomial.derivative f.num - f.num * Polynomial.derivative f.denom) =
      algebraMap C[X] (RatFunc C) f.denom ^ 2 * g := by
  rw [(RatFunc.num_div_denom f).symm, Derivation.leibniz_div] at h
  simp only [Derivation.localization_algebraMap, Polynomial.derivative'_apply, smul_eq_mul] at h
  have h1 : algebraMap C[X] (RatFunc C) f.denom ^ 2 *
      ((algebraMap C[X] (RatFunc C) f.denom)⁻¹ ^ 2 *
        (algebraMap C[X] (RatFunc C) f.denom *
            algebraMap C[X] (RatFunc C) (Polynomial.derivative f.num) -
          algebraMap C[X] (RatFunc C) f.num *
            algebraMap C[X] (RatFunc C) (Polynomial.derivative f.denom))) =
      algebraMap C[X] (RatFunc C) f.denom ^ 2 * g := by rw [h]
  field_simp [RatFunc.algebraMap_ne_zero f.denom_ne_zero] at h1
  rw [map_sub, map_mul, map_mul]
  linear_combination h1

private theorem ratFunc_inv_X_not_mem_range_of_charZero {C : Type*} [Field C] [CharZero C]
    (f : RatFunc C) :
    (Polynomial.derivative' : Derivation C C[X] C[X]).localization
      (nonZeroDivisors C[X]) (RatFunc C) f ≠ (RatFunc.X : RatFunc C)⁻¹ := by
  classical
  intro hf
  let p : C[X] := f.num
  let q : C[X] := f.denom
  have h1 := congrArg (fun x : RatFunc C ↦ x * RatFunc.X) (ratFunc_num_denom_deriv hf)
  rw [mul_assoc, inv_mul_cancel₀ RatFunc.X_ne_zero, mul_one, ← RatFunc.algebraMap_X] at h1
  have hmul : algebraMap C[X] (RatFunc C)
      ((q * Polynomial.derivative p - p * Polynomial.derivative q) * Polynomial.X - q ^ 2) = 0 := by
    rw [map_sub, map_mul, map_pow]
    linear_combination h1
  have hpoly : (q * Polynomial.derivative p - p * Polynomial.derivative q) * Polynomial.X = q ^ 2 :=
    sub_eq_zero.mp ((IsFractionRing.injective C[X] (RatFunc C)) (hmul.trans (map_zero _).symm))
  have hex : ∃ n : ℕ, q.coeff n ≠ 0 := by
    by_contra! hall
    exact f.denom_ne_zero (by ext n; simpa using hall n)
  let k : ℕ := Nat.find hex
  have hk_dvd : Polynomial.X ^ k ∣ q :=
    Polynomial.X_pow_dvd_iff.mpr fun j hj ↦ not_not.mp (Nat.find_min hex hj)
  obtain ⟨r, hr⟩ := hk_dvd
  have hr0_ne : r.coeff 0 ≠ 0 := by
    have hqk := congrArg (fun g : C[X] ↦ g.coeff k) hr
    have hcoeff : (Polynomial.X ^ k * r).coeff k = r.coeff 0 := by
      simpa using Polynomial.coeff_X_pow_mul r k 0
    exact (hqk.trans hcoeff) ▸ Nat.find_spec hex
  rcases eq_or_ne k 0 with hk0 | hk0
  · rw [hk0, pow_zero, one_mul] at hr
    rw [hr] at hpoly
    have hc0 := congrArg (fun g : C[X] ↦ g.coeff 0) hpoly
    rw [mul_comm, Polynomial.coeff_X_mul_zero, sq, Polynomial.coeff_mul,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at hc0
    exact mul_ne_zero hr0_ne hr0_ne hc0.symm
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hXq : Polynomial.X ∣ q := ⟨Polynomial.X ^ m * r, by rw [hr, hm, pow_succ', mul_assoc]⟩
    have hp0_ne : p.coeff 0 ≠ 0 := fun hp0 ↦ Polynomial.not_isUnit_X_add_C (0 : C) <| by
      simpa using f.isCoprime_num_denom.isUnit_of_dvd' (Polynomial.X_dvd_iff.mpr hp0) hXq
    have hderiv_q : Polynomial.derivative q = Polynomial.C (k : C) * Polynomial.X ^ (k - 1) * r +
        Polynomial.X ^ k * Polynomial.derivative r := by
      rw [hr, Polynomial.derivative_mul, Polynomial.derivative_X_pow]
    have hk1 : Polynomial.X ^ (k - 1) * Polynomial.X = (Polynomial.X : C[X]) ^ k := by
      rw [← pow_succ, show k - 1 + 1 = k by omega]
    have hfactor : Polynomial.X ^ k *
        (Polynomial.X * (r * Polynomial.derivative p - p * Polynomial.derivative r) -
          Polynomial.C (k : C) * p * r) = Polynomial.X ^ k * (Polynomial.X ^ k * r ^ 2) :=
      calc Polynomial.X ^ k *
            (Polynomial.X * (r * Polynomial.derivative p - p * Polynomial.derivative r) -
              Polynomial.C (k : C) * p * r)
          = (Polynomial.X ^ k * r * Polynomial.derivative p -
              p * (Polynomial.C (k : C) * Polynomial.X ^ (k - 1) * r +
                Polynomial.X ^ k * Polynomial.derivative r)) * Polynomial.X := by rw [← hk1]; ring
        _ = (q * Polynomial.derivative p - p * Polynomial.derivative q) * Polynomial.X := by
            rw [← hderiv_q, ← hr]
        _ = Polynomial.X ^ k * (Polynomial.X ^ k * r ^ 2) := by rw [hpoly, hr]; ring
    have hc0 := congrArg (fun g : C[X] ↦ g.coeff 0)
      (mul_left_cancel₀ (pow_ne_zero k Polynomial.X_ne_zero) hfactor)
    have hXk0 : ((Polynomial.X : C[X]) ^ k * r ^ 2).coeff 0 = 0 := by
      rw [hm, pow_succ', mul_assoc, Polynomial.coeff_X_mul_zero]
    rw [hXk0, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, zero_sub,
      mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, neg_eq_zero] at hc0
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hk0) (mul_ne_zero hp0_ne hr0_ne) hc0

private lemma log_deriv_mul {k E : Type*} [CommSemiring k] [Field E] [Algebra k E]
    (D : Derivation k E E) {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x * y) / (x * y) = D x / x + D y / y := by
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp [hx, hy]
  ring

private lemma log_deriv_div {k E : Type*} [CommRing k] [Field E] [Algebra k E]
    (D : Derivation k E E) {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x / y) / (x / y) = D x / x - D y / y := by
  rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, inv_pow]
  field_simp [hx, hy]

private lemma log_deriv_zpow {k E : Type*} [CommRing k] [Field E] [Algebra k E]
    (D : Derivation k E E) {x : E} (hx : x ≠ 0) (m : ℤ) :
    D (x ^ m) / x ^ m = (m : E) * (D x / x) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hxn : x ^ (n : ℤ) ≠ 0 := zpow_ne_zero n hx
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← ih, zpow_add₀ hx, zpow_one,
      D.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp [hx, hxn]
    ring
  | pred n ih =>
    have hxn : x ^ (-(n : ℤ)) ≠ 0 := zpow_ne_zero _ hx
    push_cast at ih
    rw [sub_eq_add_neg, Int.cast_add, Int.cast_neg, Int.cast_natCast,
      show ((-1 : ℤ) : E) = -1 by simp, add_mul, neg_one_mul, ← ih, zpow_add₀ hx, zpow_neg_one,
      D.leibniz, D.leibniz_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp [hx, hxn]
    ring

private lemma exists_monic_irr_list_prod {F : Type*} [Field F] :
    ∀ r : F[X], r ≠ 0 →
      ∃ (a : F) (L : List F[X]), a ≠ 0 ∧ (∀ p ∈ L, p.Monic ∧ Irreducible p) ∧
        r = Polynomial.C a * L.prod := by
  classical
  intro r
  induction r using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    intro hr0
    exact absurd rfl hr0
  | h₂ u hu =>
    intro _
    have hdeg0 : u.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr
      (Polynomial.isUnit_iff_degree_eq_zero.mp hu).le
    refine ⟨u.coeff 0, [], fun h0 ↦ hu.ne_zero ?_, fun _ h ↦ by simp at h, ?_⟩
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, h0, map_zero]
    · rw [List.prod_nil, mul_one]
      exact Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  | h₃ r p hr_ne hprime ih =>
    intro _
    obtain ⟨a, L, ha0, hL, hr_eq⟩ := ih hr_ne
    let p₀ := normalize p
    have hp_irr : Irreducible p := hprime.irreducible
    have hp₀_monic : p₀.Monic := Polynomial.monic_normalize hp_irr.ne_zero
    have hp₀_irr : Irreducible p₀ := (associated_normalize p).irreducible hp_irr
    have hp_eq : p = Polynomial.C p.leadingCoeff * p₀ := by
      obtain ⟨u, hu⟩ := associated_normalize p
      have hu_deg : (u : F[X]).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
      obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hu_deg
      have hp₀_eq : p * Polynomial.C c = p₀ := by rw [hc]; exact hu
      have hlc_mul : p.leadingCoeff * c = 1 := by
        have h1 := congrArg Polynomial.leadingCoeff hp₀_eq
        rw [hp₀_monic.leadingCoeff, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C] at h1
        exact h1
      rw [← hp₀_eq, mul_comm p (Polynomial.C c), ← mul_assoc, ← Polynomial.C_mul, hlc_mul,
        map_one, one_mul]
    refine ⟨p.leadingCoeff * a, p₀ :: L,
      mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp_irr.ne_zero) ha0, ?_, ?_⟩
    · rintro q hq
      rcases List.mem_cons.mp hq with rfl | hqL
      · exact ⟨hp₀_monic, hp₀_irr⟩
      · exact hL q hqL
    · rw [List.prod_cons, Polynomial.C_mul, hr_eq]
      calc p * (Polynomial.C a * L.prod)
          = (Polynomial.C p.leadingCoeff * p₀) * (Polynomial.C a * L.prod) := by rw [← hp_eq]
        _ = Polynomial.C p.leadingCoeff * Polynomial.C a * (p₀ * L.prod) := by ring

private lemma expRatFunc_log_deriv_poly_decomp {k F : Type*} [CommRing k] [Field F] [Algebra k F]
    {D_F : Derivation k F F} {a₀ : F} :
    ∀ {r : F[X]}, r ≠ 0 →
      ∃ (a : F) (L : List F[X]), a ≠ 0 ∧ (∀ p ∈ L, p.Monic ∧ Irreducible p) ∧
        r = Polynomial.C a * L.prod ∧
        (expRatFuncDerivation D_F a₀ (algebraMap F[X] (RatFunc F) r) /
            algebraMap F[X] (RatFunc F) r =
          algebraMap F (RatFunc F) (D_F a / a) +
            (L.map fun p ↦ expRatFuncDerivation D_F a₀ (algebraMap F[X] (RatFunc F) p) /
              algebraMap F[X] (RatFunc F) p).sum) := by
  intro r hr0
  obtain ⟨a, L, ha0, hL, hr_eq⟩ := exists_monic_irr_list_prod r hr0
  refine ⟨a, L, ha0, hL, hr_eq, ?_⟩
  let D_rat := expRatFuncDerivation D_F a₀
  have hprod_ne : algebraMap F[X] (RatFunc F) L.prod ≠ 0 := by
    refine RatFunc.algebraMap_ne_zero (List.prod_ne_zero fun h0 ↦ ?_)
    exact (hL 0 h0).2.ne_zero rfl
  have ha_ne : algebraMap F (RatFunc F) a ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  have hL_log : D_rat (algebraMap F[X] (RatFunc F) L.prod) /
        algebraMap F[X] (RatFunc F) L.prod =
      (L.map fun p ↦ D_rat (algebraMap F[X] (RatFunc F) p) /
        algebraMap F[X] (RatFunc F) p).sum := by
    clear hr_eq hr0
    induction L with
    | nil => simp [D_rat.map_one_eq_zero]
    | cons p ps ih =>
      have hp_irr : Irreducible p := (hL p (List.mem_cons_self ..)).2
      have hps_prop : ∀ q ∈ ps, q.Monic ∧ Irreducible q := fun q hq ↦
        hL q (List.mem_cons_of_mem _ hq)
      have hps_ne : algebraMap F[X] (RatFunc F) ps.prod ≠ 0 := by
        refine RatFunc.algebraMap_ne_zero (List.prod_ne_zero fun h0 ↦ ?_)
        exact (hps_prop 0 h0).2.ne_zero rfl
      rw [List.prod_cons, map_mul, log_deriv_mul D_rat (RatFunc.algebraMap_ne_zero hp_irr.ne_zero)
        hps_ne, ih hps_prop hps_ne, List.map_cons, List.sum_cons]
  rw [hr_eq, map_mul, ← Polynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply F F[X] (RatFunc F),
    log_deriv_mul D_rat ha_ne hprod_ne, hL_log, expRatFuncDerivation_extends, map_div₀]

private lemma localization_mem_integers {k F : Type*} [CommRing k] [Field F] [Algebra k F]
    {D_poly : Derivation k F[X] F[X]} {q : F[X]} (hq : Irreducible q) {x : RatFunc F}
    (hx : x ∈ (TauCeti.Place.adicOfIrreducible hq).integers) :
    D_poly.localization (nonZeroDivisors F[X]) (RatFunc F) x ∈
      (TauCeti.Place.adicOfIrreducible hq).integers := by
  let D_rat := D_poly.localization (nonZeroDivisors F[X]) (RatFunc F)
  let P := TauCeti.Place.adicOfIrreducible hq
  change x ∈ P.integers at hx
  rw [P.mem_integers_iff_ord_nonneg, ← not_lt, TauCeti.Place.ord_adicOfIrreducible_neg_iff hq] at hx
  have hden_ne : algebraMap F[X] (RatFunc F) x.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero x.denom_ne_zero
  have hdx : D_rat x =
      algebraMap F[X] (RatFunc F) (x.denom * D_poly x.num - x.num * D_poly x.denom) /
        algebraMap F[X] (RatFunc F) (x.denom ^ 2) := by
    conv_lhs => rw [← RatFunc.num_div_denom x]
    rw [D_rat.leibniz_div,
      D_poly.localization_algebraMap (nonZeroDivisors F[X]) (RatFunc F),
      D_poly.localization_algebraMap (nonZeroDivisors F[X]) (RatFunc F),
      smul_eq_mul, smul_eq_mul, smul_eq_mul, map_sub, map_mul, map_mul, map_pow]
    field_simp [hden_ne]
  rw [P.mem_integers_iff_ord_nonneg, hdx]
  set r := x.denom * D_poly x.num - x.num * D_poly x.denom
  rcases eq_or_ne r 0 with hr0 | hr0
  · simp [hr0]
  have hden2_ne : algebraMap F[X] (RatFunc F) (x.denom ^ 2) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero 2 x.denom_ne_zero)
  have hr_ne : algebraMap F[X] (RatFunc F) r ≠ 0 := RatFunc.algebraMap_ne_zero hr0
  rw [P.ord_div hr_ne hden2_ne, TauCeti.Place.ord_adicOfIrreducible_algebraMap hq,
    TauCeti.Place.ord_adicOfIrreducible_algebraMap hq]
  have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq
  have hndvd : ¬ q ∣ x.denom ^ 2 := fun h ↦ hx (hq_prime.dvd_of_dvd_pow h)
  rw [multiplicity_eq_zero_of_not_dvd hndvd]
  omega

private lemma ord_nonneg_and_sum_eq_zero_of_not_dvd {k F : Type*} [CommRing k] [Field F]
    [CharZero F] [Algebra k F] {D_F : Derivation k F F} {D_poly : Derivation k F[X] F[X]}
    {p : F[X]} (hp : Irreducible p) (hdp_ne : D_poly p ≠ 0) (hdp_ndvd : ¬ p ∣ D_poly p)
    {lhs g : RatFunc F} (hlhs : 0 ≤ (TauCeti.Place.adicOfIrreducible hp).ord lhs)
    {s : ℕ} {c : Fin s → D_F.constantSubfield} {w : Fin s → RatFunc F}
    (hw : ∀ j, w j ≠ 0)
    (hg : lhs = D_poly.localization (nonZeroDivisors F[X]) (RatFunc F) g +
        ∑ j : Fin s, algebraMap F (RatFunc F) (c j : F) *
          (D_poly.localization (nonZeroDivisors F[X]) (RatFunc F) (w j) / w j)) :
    0 ≤ (TauCeti.Place.adicOfIrreducible hp).ord g ∧
      ∑ j : Fin s, (c j : F) * ((TauCeti.Place.adicOfIrreducible hp).ord (w j) : F) = 0 := by
  let D_rat := D_poly.localization (nonZeroDivisors F[X]) (RatFunc F)
  let P := TauCeti.Place.adicOfIrreducible hp
  let π : RatFunc F := algebraMap F[X] (RatFunc F) p
  have hπ_ne : π ≠ 0 := RatFunc.algebraMap_ne_zero hp.ne_zero
  have hπ_unif : P.valuation.IsUniformizer π := TauCeti.Place.isUniformizer_adicOfIrreducible hp
  have hdπ_eq : D_rat π = algebraMap F[X] (RatFunc F) (D_poly p) :=
    D_poly.localization_algebraMap (nonZeroDivisors F[X]) (RatFunc F) p
  have hdπ_ne : D_rat π ≠ 0 := hdπ_eq ▸ RatFunc.algebraMap_ne_zero hdp_ne
  have hord_π : P.ord π = 1 := P.isUniformizer_iff_ord_eq_one.mp hπ_unif
  have hord_dπ : P.ord (D_rat π) = 0 := by
    rw [hdπ_eq, TauCeti.Place.ord_adicOfIrreducible_algebraMap hp,
      multiplicity_eq_zero_of_not_dvd hdp_ndvd, Nat.cast_zero]
  have hord_logπ : P.ord (D_rat π / π) = -1 := by
    rw [P.ord_div hdπ_ne hπ_ne, hord_dπ, hord_π]; norm_num
  have hC_mem : ∀ r : F, algebraMap F (RatFunc F) r ∈ P.integers :=
    fun r ↦ P.algebraMap_mem_integers r
  have hw_decomp : ∀ j : Fin s, ∃ (u : P.integersˣ),
      algebraMap F (RatFunc F) (c j : F) * (D_rat (w j) / w j) =
        algebraMap F (RatFunc F) ((c j : F) * (P.ord (w j) : F)) * (D_rat π / π) +
          algebraMap F (RatFunc F) (c j : F) *
            (D_rat ((u : P.integers) : RatFunc F) / ((u : P.integers) : RatFunc F)) ∧
      algebraMap F (RatFunc F) (c j : F) *
        (D_rat ((u : P.integers) : RatFunc F) / ((u : P.integers) : RatFunc F)) ∈ P.integers := by
    intro j
    obtain ⟨u, hu⟩ := P.exists_eq_zpow_mul_unit hπ_unif (hw j)
    have hu_ne : ((u : P.integers) : RatFunc F) ≠ 0 :=
      fun h0 ↦ u.ne_zero (Subtype.ext h0)
    have hu_inv : (((u⁻¹ : P.integersˣ) : P.integers) : RatFunc F) =
        ((u : P.integers) : RatFunc F)⁻¹ := by
      have h1 : ((u : P.integers) : RatFunc F) *
          (((u⁻¹ : P.integersˣ) : P.integers) : RatFunc F) = 1 := by
        have hmul := congrArg (fun x : P.integers ↦ (x : RatFunc F)) (Units.mul_inv u)
        simpa only [MulMemClass.coe_mul, OneMemClass.coe_one] using hmul
      exact eq_inv_of_mul_eq_one_right h1
    have hlog_u : D_rat ((u : P.integers) : RatFunc F) /
        ((u : P.integers) : RatFunc F) ∈ P.integers := by
      rw [div_eq_mul_inv, ← hu_inv, mul_comm]
      exact mul_mem (SetLike.coe_mem (u⁻¹ : P.integersˣ).val)
        (localization_mem_integers hp (SetLike.coe_mem u.val))
    have hlog_w : D_rat (w j) / w j =
        algebraMap F (RatFunc F) (P.ord (w j) : F) * (D_rat π / π) +
          D_rat ((u : P.integers) : RatFunc F) / ((u : P.integers) : RatFunc F) := by
      conv_lhs => rw [hu]
      rw [log_deriv_mul D_rat (zpow_ne_zero _ hπ_ne) hu_ne, log_deriv_zpow D_rat hπ_ne,
        _root_.map_intCast]
    refine ⟨u, ?_, mul_mem (hC_mem _) hlog_u⟩
    rw [hlog_w, mul_add, ← mul_assoc, ← map_mul]
  let u_of : Fin s → P.integersˣ := fun j ↦ (hw_decomp j).choose
  let S₀ : RatFunc F := ∑ j : Fin s, algebraMap F (RatFunc F) (c j : F) *
    (D_rat ((u_of j : P.integers) : RatFunc F) / ((u_of j : P.integers) : RatFunc F))
  let mC : F := ∑ j : Fin s, (c j : F) * (P.ord (w j) : F)
  have hS₀_mem : S₀ ∈ P.integers := sum_mem fun j _ ↦ (hw_decomp j).choose_spec.2
  have hsum_split : ∑ j : Fin s, algebraMap F (RatFunc F) (c j : F) * (D_rat (w j) / w j) =
      algebraMap F (RatFunc F) mC * (D_rat π / π) + S₀ := by
    have hterm : ∀ j : Fin s,
        algebraMap F (RatFunc F) (c j : F) * (D_rat (w j) / w j) =
          algebraMap F (RatFunc F) ((c j : F) * (P.ord (w j) : F)) * (D_rat π / π) +
            algebraMap F (RatFunc F) (c j : F) *
              (D_rat ((u_of j : P.integers) : RatFunc F) / ((u_of j : P.integers) : RatFunc F)) :=
      fun j ↦ (hw_decomp j).choose_spec.1
    simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum, mC, S₀]
  have hord_sum_ge : (-1 : ℤ) ≤
      P.ord (∑ j : Fin s, algebraMap F (RatFunc F) (c j : F) * (D_rat (w j) / w j)) := by
    rw [hsum_split]
    by_cases hsum0 : algebraMap F (RatFunc F) mC * (D_rat π / π) + S₀ = 0
    · rw [hsum0, P.ord_zero]; omega
    · refine le_trans ?_ (P.min_ord_le_ord_add hsum0)
      have h1 : (-1 : ℤ) ≤ P.ord (algebraMap F (RatFunc F) mC * (D_rat π / π)) := by
        by_cases hmC : mC = 0
        · rw [hmC, map_zero, zero_mul, P.ord_zero]; omega
        · rw [P.ord_mul ((_root_.map_ne_zero _).mpr hmC) (div_ne_zero hdπ_ne hπ_ne),
            P.ord_algebraMap, zero_add, hord_logπ]
      have h2 : (-1 : ℤ) ≤ P.ord S₀ :=
        le_trans (by omega) (P.mem_integers_iff_ord_nonneg.mp hS₀_mem)
      exact le_min h1 h2
  have hg_ge : 0 ≤ P.ord g := by
    change 0 ≤ P.ord lhs at hlhs
    change lhs =
      D_rat g + ∑ j : Fin s, algebraMap F (RatFunc F) (c j : F) * (D_rat (w j) / w j) at hg
    by_contra! hlt
    have hg_ne : g ≠ 0 := by rintro rfl; simp at hlt
    have hg_not_mem : g ∉ P.integers := by rwa [P.mem_integers_iff_ord_nonneg, not_le]
    obtain ⟨u_g, hu_g⟩ := P.exists_eq_zpow_mul_unit hπ_unif hg_ne
    have hug_ne : ((u_g : P.integers) : RatFunc F) ≠ 0 := fun h0 ↦ u_g.ne_zero (Subtype.ext h0)
    have hug_ord : P.ord ((u_g : P.integers) : RatFunc F) = 0 := by
      have h1 : 0 ≤ P.ord ((u_g : P.integers) : RatFunc F) :=
        P.mem_integers_iff_ord_nonneg.mp (SetLike.coe_mem u_g.val)
      have hinv_eq : (((u_g⁻¹ : P.integersˣ) : P.integers) : RatFunc F) =
          ((u_g : P.integers) : RatFunc F)⁻¹ :=
        eq_inv_of_mul_eq_one_right (by
          have hmul := congrArg (fun x : P.integers ↦ (x : RatFunc F)) (Units.mul_inv u_g)
          simpa only [MulMemClass.coe_mul, OneMemClass.coe_one] using hmul)
      have h2 : 0 ≤ P.ord (((u_g⁻¹ : P.integersˣ) : P.integers) : RatFunc F) :=
        P.mem_integers_iff_ord_nonneg.mp (SetLike.coe_mem (u_g⁻¹ : P.integersˣ).val)
      rw [hinv_eq, P.ord_inv] at h2
      omega
    let m : ℤ := P.ord g
    have hm_ne : (m : RatFunc F) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have hD_split : D_rat g = (m : RatFunc F) * π ^ (m - 1) * D_rat π *
          ((u_g : P.integers) : RatFunc F) +
        π ^ m * D_rat ((u_g : P.integers) : RatFunc F) := by
      conv_lhs => rw [hu_g]
      rw [D_rat.leibniz, D_rat.leibniz_zpow, smul_eq_mul, smul_eq_mul, zsmul_eq_mul]
      ring
    have hord_lead : P.ord ((m : RatFunc F) * π ^ (m - 1) * D_rat π *
          ((u_g : P.integers) : RatFunc F)) = m - 1 := by
      rw [P.ord_mul (mul_ne_zero (mul_ne_zero hm_ne (zpow_ne_zero _ hπ_ne)) hdπ_ne) hug_ne,
        P.ord_mul (mul_ne_zero hm_ne (zpow_ne_zero _ hπ_ne)) hdπ_ne,
        P.ord_mul hm_ne (zpow_ne_zero _ hπ_ne),
        show (m : RatFunc F) = algebraMap F (RatFunc F) (m : F) by simp,
        P.ord_algebraMap, P.ord_zpow, hord_π, hord_dπ, hug_ord]
      ring
    have hD_tail_ge : m ≤ P.ord (π ^ m * D_rat ((u_g : P.integers) : RatFunc F)) := by
      by_cases hDu0 : D_rat ((u_g : P.integers) : RatFunc F) = 0
      · rw [hDu0, mul_zero, P.ord_zero]; omega
      · rw [P.ord_mul (zpow_ne_zero _ hπ_ne) hDu0, P.ord_zpow, hord_π, mul_one]
        have hDu_mem := localization_mem_integers (D_poly := D_poly) hp (SetLike.coe_mem u_g.val)
        change D_rat ((u_g : P.integers) : RatFunc F) ∈ P.integers at hDu_mem
        have hDu_nn := P.mem_integers_iff_ord_nonneg.mp hDu_mem
        omega
    have hD_ord : P.ord (D_rat g) = m - 1 := by
      rw [hD_split]
      by_cases htail0 : π ^ m * D_rat ((u_g : P.integers) : RatFunc F) = 0
      · rw [htail0, add_zero, hord_lead]
      · have hlt_ord : P.ord ((m : RatFunc F) * π ^ (m - 1) * D_rat π *
            ((u_g : P.integers) : RatFunc F)) <
            P.ord (π ^ m * D_rat ((u_g : P.integers) : RatFunc F)) := by omega
        have hlead_ne : (m : RatFunc F) * π ^ (m - 1) * D_rat π *
            ((u_g : P.integers) : RatFunc F) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero hm_ne (zpow_ne_zero _ hπ_ne)) hdπ_ne) hug_ne
        rw [P.ord_add_eq_min_of_ord_ne hlead_ne htail0 hlt_ord.ne, min_eq_left hlt_ord.le,
          hord_lead]
    have hD_ne : D_rat g ≠ 0 := by
      intro h0
      rw [h0, P.ord_zero] at hD_ord
      omega
    have hsum_ne : ∑ j : Fin s, algebraMap F (RatFunc F) (c j : F) * (D_rat (w j) / w j) ≠ 0 := by
      intro h0
      rw [hg, h0, add_zero] at hlhs
      omega
    have hlt_sides : P.ord (D_rat g) <
        P.ord (∑ j : Fin s, algebraMap F (RatFunc F) (c j : F) * (D_rat (w j) / w j)) := by
      omega
    have hord_lhs : P.ord lhs = P.ord (D_rat g) := by
      rw [hg, P.ord_add_eq_min_of_ord_ne hD_ne hsum_ne hlt_sides.ne, min_eq_left hlt_sides.le]
    omega
  have hmC_zero : mC = 0 := by
    by_contra hmC_ne
    have hDg_mem : D_rat g ∈ P.integers := localization_mem_integers hp
      (P.mem_integers_iff_ord_nonneg.mpr hg_ge)
    have hlhs_mem : lhs ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr hlhs
    have hrem_mem : algebraMap F (RatFunc F) mC * (D_rat π / π) ∈ P.integers := by
      have heq : algebraMap F (RatFunc F) mC * (D_rat π / π) = lhs - D_rat g - S₀ := by
        rw [hg, hsum_split]; ring
      rw [heq]
      exact sub_mem (sub_mem hlhs_mem hDg_mem) hS₀_mem
    have hrem_ord := P.mem_integers_iff_ord_nonneg.mp hrem_mem
    rw [P.ord_mul ((_root_.map_ne_zero _).mpr hmC_ne) (div_ne_zero hdπ_ne hπ_ne),
      P.ord_algebraMap, zero_add, hord_logπ] at hrem_ord
    omega
  exact ⟨hg_ge, hmC_zero⟩

private lemma expPoly_not_dvd {k F : Type*} [CommRing k] [Field F] [Algebra k F]
    {D_F : Derivation k F F} {a₀ : F}
    (ha₀ : ∀ m : ℕ, 1 ≤ m → ∀ r : F, r ≠ 0 → D_F r + (m : F) * a₀ * r ≠ 0)
    {p : F[X]} (hp_monic : p.Monic) (hp_irr : Irreducible p) (hp_neX : p ≠ Polynomial.X) :
    expPolyDerivation D_F a₀ p ≠ 0 ∧ ¬ p ∣ expPolyDerivation D_F a₀ p := by
  let D_poly : Derivation k F[X] F[X] := expPolyDerivation D_F a₀
  have hp_deg : 1 ≤ p.natDegree := hp_irr.natDegree_pos
  have hndvd : ¬ p ∣ D_poly p := by
    intro hdvd
    obtain ⟨q, hq⟩ := hdvd
    have hdeg_le : (D_poly p).natDegree ≤ p.natDegree := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
      dsimp only [D_poly]
      rw [coeff_expPolyDerivation, Polynomial.coeff_eq_zero_of_natDegree_lt hm, map_zero,
        mul_zero, add_zero]
    have hq_deg : q.natDegree = 0 := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · rw [hq, Polynomial.natDegree_mul hp_monic.ne_zero hq0] at hdeg_le
        omega
    let c_q : F := q.coeff 0
    have hq_eq : q = Polynomial.C c_q := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
    have hD_eq : D_poly p = Polynomial.C c_q * p := by rw [hq, hq_eq, mul_comm]
    have hlead := congrArg (fun r : F[X] ↦ r.coeff p.natDegree) hD_eq
    simp only [D_poly, coeff_expPolyDerivation, Polynomial.coeff_C_mul,
      show p.coeff p.natDegree = 1 from hp_monic.leadingCoeff, D_F.map_one_eq_zero,
      zero_add, mul_one] at hlead
    have hp0_ne : p.coeff 0 ≠ 0 := by
      intro hp0
      have hXp : Polynomial.X ∣ p := Polynomial.X_dvd_iff.mpr hp0
      have hassoc : Associated Polynomial.X p :=
        Polynomial.irreducible_X.associated_of_dvd hp_irr hXp
      exact hp_neX (Polynomial.eq_of_monic_of_associated Polynomial.monic_X hp_monic hassoc).symm
    have h0 := congrArg (fun r : F[X] ↦ r.coeff 0) hD_eq
    simp only [D_poly, coeff_expPolyDerivation, Nat.cast_zero, zero_mul, add_zero,
      Polynomial.coeff_C_mul, ← hlead] at h0
    refine ha₀ p.natDegree hp_deg (p.coeff 0)⁻¹ (inv_ne_zero hp0_ne) ?_
    rw [D_F.leibniz_inv, smul_eq_mul, h0]
    field_simp [hp0_ne]
    ring
  exact ⟨fun h0 ↦ hndvd (h0 ▸ dvd_zero p), hndvd⟩

private lemma laurentToRatFunc_injective {F : Type*} [Field F] :
    Function.Injective (laurentToRatFunc F) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  obtain ⟨n, q, hq⟩ := p.exists_T_pow
  have hq0 : algebraMap F[X] (RatFunc F) q = 0 := by
    rw [← laurentToRatFunc_toLaurent, hq, map_mul, hp, zero_mul]
  have hq_zero : q = 0 := IsFractionRing.injective F[X] (RatFunc F) (hq0.trans (map_zero _).symm)
  have hmul0 : p * LaurentPolynomial.T (n : ℤ) = 0 := by
    rw [← hq, hq_zero, map_zero]
  calc p = p * LaurentPolynomial.T (n : ℤ) * LaurentPolynomial.T (-(n : ℤ)) := by
        rw [LaurentPolynomial.mul_T_assoc, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
    _ = 0 := by rw [hmul0, zero_mul]

private lemma count_monic_irr_list_prod {F : Type*} [Field F] [DecidableEq F[X]]
    {L : List F[X]} (hL : ∀ q ∈ L, q.Monic ∧ Irreducible q)
    {p : F[X]} (hp_monic : p.Monic) (hp_irr : Irreducible p) {a : F} (ha : a ≠ 0) :
    (TauCeti.Place.adicOfIrreducible hp_irr).ord
        (algebraMap F[X] (RatFunc F) (Polynomial.C a * L.prod)) =
      (L.count p : ℤ) := by
  let P := TauCeti.Place.adicOfIrreducible hp_irr
  have hprod_ne : algebraMap F[X] (RatFunc F) L.prod ≠ 0 := by
    refine RatFunc.algebraMap_ne_zero (List.prod_ne_zero fun h0 ↦ ?_)
    exact (hL 0 h0).2.ne_zero rfl
  have ha_ne : algebraMap F (RatFunc F) a ≠ 0 := (_root_.map_ne_zero _).mpr ha
  rw [map_mul, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply F F[X] (RatFunc F),
    P.ord_mul ha_ne hprod_ne, P.ord_algebraMap, zero_add]
  clear ha ha_ne
  induction L with
  | nil => simp
  | cons q qs ih =>
    have hq := hL q (List.mem_cons_self ..)
    have hqs : ∀ r ∈ qs, r.Monic ∧ Irreducible r := fun r hr ↦ hL r (List.mem_cons_of_mem _ hr)
    have hqs_ne : algebraMap F[X] (RatFunc F) qs.prod ≠ 0 := by
      refine RatFunc.algebraMap_ne_zero (List.prod_ne_zero fun h0 ↦ ?_)
      exact (hqs 0 h0).2.ne_zero rfl
    rw [List.prod_cons, map_mul, P.ord_mul (RatFunc.algebraMap_ne_zero hq.2.ne_zero) hqs_ne,
      ih hqs hqs_ne, TauCeti.Place.ord_adicOfIrreducible_algebraMap_irreducible hp_irr hq.2]
    rw [List.count_cons]
    by_cases hqp : q = p
    · subst hqp
      rw [ite_eq_left (Associated.refl q)]
      norm_num
      ring
    · have hna : ¬ Associated p q := fun hass ↦
        hqp (Polynomial.eq_of_monic_of_associated hp_monic hq.1 hass).symm
      simp [hna, beq_iff_eq, hqp]

private lemma ratFunc_deriv_add_nat_mul_two_X_ne_zero {C : Type*} [Field C] [CharZero C] :
    ∀ m : ℕ, 1 ≤ m → ∀ r : RatFunc C, r ≠ 0 →
      (Polynomial.derivative' : Derivation C C[X] C[X]).localization
          (nonZeroDivisors C[X]) (RatFunc C) r +
        (m : RatFunc C) * (2 * RatFunc.X) * r ≠ 0 := by
  intro m hm r hr hzero
  let F := RatFunc C
  let D_F : Derivation C F F :=
    (Polynomial.derivative' : Derivation C C[X] C[X]).localization (nonZeroDivisors C[X]) F
  let a₀ : F := 2 * RatFunc.X
  let p : C[X] := r.num
  let q : C[X] := r.denom
  have hp0 : p ≠ 0 := RatFunc.num_ne_zero hr
  have hq0 : q ≠ 0 := r.denom_ne_zero
  have h1 := ratFunc_num_denom_deriv (eq_neg_of_add_eq_zero_left hzero)
  have hr_mul : algebraMap C[X] F q * r = algebraMap C[X] F p :=
    (congrArg (algebraMap C[X] F q * ·) (RatFunc.num_div_denom r).symm).trans
      (mul_div_cancel₀ _ (RatFunc.algebraMap_ne_zero hq0))
  have hmul : algebraMap C[X] F
      (q * Polynomial.derivative p - p * Polynomial.derivative q +
        2 * (m : C[X]) * Polynomial.X * p * q) = 0 := by
    have ha₀_eq : a₀ = algebraMap C[X] F (2 * Polynomial.X) := by
      dsimp only [a₀]; rw [_root_.map_mul, _root_.map_ofNat, RatFunc.algebraMap_X]
    rw [map_add, map_mul, map_mul, map_mul, map_mul, _root_.map_ofNat, _root_.map_natCast,
      RatFunc.algebraMap_X]
    have hsub := congrArg (fun z : F ↦ z + algebraMap C[X] F q ^ 2 * ((m : F) * a₀ * r)) h1
    rw [ha₀_eq, _root_.map_mul, _root_.map_ofNat, RatFunc.algebraMap_X] at hsub
    linear_combination h1 - (m : F) * 2 * (RatFunc.X : F) * algebraMap C[X] F q * hr_mul
  have hpoly : q * Polynomial.derivative p - p * Polynomial.derivative q +
      Polynomial.C (2 * (m : C)) * Polynomial.X * p * q = 0 := by
    have h2m : 2 * (m : C[X]) = Polynomial.C (2 * (m : C)) := by
      rw [_root_.map_mul, _root_.map_ofNat, Polynomial.C_eq_natCast]
    rw [← h2m]
    exact IsFractionRing.injective C[X] F (hmul.trans (map_zero _).symm)
  have h2m_ne : (2 * (m : C)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hlead_ne : Polynomial.C (2 * (m : C)) * Polynomial.X * p * q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr h2m_ne)
      Polynomial.X_ne_zero) hp0) hq0
  by_cases hdeg0 : p.natDegree = 0 ∧ q.natDegree = 0
  · rw [Polynomial.derivative_of_natDegree_zero hdeg0.1,
      Polynomial.derivative_of_natDegree_zero hdeg0.2, mul_zero, mul_zero, sub_self,
      zero_add] at hpoly
    exact hlead_ne hpoly
  · have hdeg_lt : (q * Polynomial.derivative p - p * Polynomial.derivative q).natDegree <
        p.natDegree + q.natDegree := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ ?_)
      · by_cases hp'0 : Polynomial.derivative p = 0
        · simp [hp'0]; omega
        · rw [Polynomial.natDegree_mul hq0 hp'0]
          have := Polynomial.natDegree_derivative_lt
            (fun h ↦ hp'0 (Polynomial.derivative_of_natDegree_zero h))
          omega
      · by_cases hq'0 : Polynomial.derivative q = 0
        · simp [hq'0]; omega
        · rw [Polynomial.natDegree_mul hp0 hq'0]
          have := Polynomial.natDegree_derivative_lt
            (fun h ↦ hq'0 (Polynomial.derivative_of_natDegree_zero h))
          omega
    have hdeg_eq := congrArg Polynomial.natDegree (eq_neg_of_add_eq_zero_right hpoly)
    have hdeg_rhs : (Polynomial.C (2 * (m : C)) * Polynomial.X * p * q).natDegree =
        p.natDegree + q.natDegree + 1 := by
      rw [Polynomial.natDegree_mul (mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr h2m_ne)
          Polynomial.X_ne_zero) hp0) hq0,
        Polynomial.natDegree_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr h2m_ne)
          Polynomial.X_ne_zero) hp0,
        Polynomial.natDegree_C_mul_X _ h2m_ne]
      omega
    rw [Polynomial.natDegree_neg, hdeg_rhs] at hdeg_eq
    omega

private lemma not_exists_ratFunc_deriv_add_two_X_mul_eq_one {C : Type*} [Field C] [CharZero C]
    (g : RatFunc C) :
    (Polynomial.derivative' : Derivation C C[X] C[X]).localization
        (nonZeroDivisors C[X]) (RatFunc C) g +
      2 * RatFunc.X * g ≠ 1 := by
  intro hg_eq
  let F := RatFunc C
  let D_F : Derivation C F F :=
    (Polynomial.derivative' : Derivation C C[X] C[X]).localization (nonZeroDivisors C[X]) F
  let p : C[X] := g.num
  let q : C[X] := g.denom
  have hq0 : q ≠ 0 := g.denom_ne_zero
  have hg_mul : algebraMap C[X] F q * g = algebraMap C[X] F p :=
    (congrArg (algebraMap C[X] F q * ·) (RatFunc.num_div_denom g).symm).trans
      (mul_div_cancel₀ _ (RatFunc.algebraMap_ne_zero hq0))
  have hD_sub : D_F g = 1 - 2 * RatFunc.X * g := eq_sub_of_add_eq hg_eq
  have h1 := ratFunc_num_denom_deriv hD_sub
  have hpoly : q * Polynomial.derivative p - p * Polynomial.derivative q +
      2 * Polynomial.X * p * q = q ^ 2 := by
    have h2 : algebraMap C[X] F (q * Polynomial.derivative p - p * Polynomial.derivative q +
          2 * Polynomial.X * p * q) = algebraMap C[X] F (q ^ 2) := by
      rw [map_add, map_mul, map_mul, map_mul, _root_.map_ofNat, RatFunc.algebraMap_X, map_pow]
      linear_combination h1 - 2 * (RatFunc.X : F) * algebraMap C[X] F q * hg_mul
    exact IsFractionRing.injective C[X] F h2
  have hq_dvd_pq' : q ∣ p * Polynomial.derivative q := by
    refine ⟨Polynomial.derivative p + 2 * Polynomial.X * p - q, ?_⟩
    linear_combination -hpoly
  have hq_dvd_q' : q ∣ Polynomial.derivative q := g.isCoprime_num_denom.symm.dvd_of_dvd_mul_left
    hq_dvd_pq'
  have hq_deg : q.natDegree = 0 := by
    by_contra hpos
    have hq'_ne : Polynomial.derivative q ≠ 0 := fun h0 ↦
      hpos (Polynomial.derivative_eq_zero.mp h0)
    have hlt := Polynomial.natDegree_derivative_lt hpos
    have hle := Polynomial.natDegree_le_of_dvd hq_dvd_q' hq'_ne
    omega
  obtain ⟨q₀, hq_eq⟩ := Polynomial.natDegree_eq_zero.mp hq_deg
  have hq₀_ne : q₀ ≠ 0 := fun h0 ↦ hq0 (by rw [← hq_eq, h0, map_zero])
  let p₀ : C[X] := Polynomial.C q₀⁻¹ * p
  have hg_poly : g = algebraMap C[X] F p₀ := by
    rw [← RatFunc.num_div_denom g]
    change algebraMap C[X] F p / algebraMap C[X] F q = algebraMap C[X] F (Polynomial.C q₀⁻¹ * p)
    rw [← hq_eq, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, _root_.map_inv₀]
    field_simp [(_root_.map_ne_zero (algebraMap C F)).mpr hq₀_ne]
  have hp₀_eq : Polynomial.derivative p₀ + 2 * Polynomial.X * p₀ = 1 := by
    apply IsFractionRing.injective C[X] F
    have hlin : algebraMap C[X] F (Polynomial.derivative p₀) = D_F (algebraMap C[X] F p₀) := by
      rw [(Polynomial.derivative' : Derivation C C[X] C[X]).localization_algebraMap
        (nonZeroDivisors C[X]) F p₀]
      rfl
    have h2 : algebraMap C[X] F (2 : C[X]) = 2 := _root_.map_ofNat (algebraMap C[X] F) 2
    have hrhs : algebraMap C[X] F (2 * Polynomial.X * p₀) =
        2 * RatFunc.X * algebraMap C[X] F p₀ := by
      rw [map_mul, map_mul (algebraMap C[X] F) 2 Polynomial.X, h2, RatFunc.algebraMap_X]
    rw [map_add, hlin, hrhs, map_one, ← hg_poly]
    exact hg_eq
  by_cases hp₀_zero : p₀ = 0
  · rw [hp₀_zero, Polynomial.derivative_zero, zero_add, mul_zero] at hp₀_eq
    exact zero_ne_one hp₀_eq
  · have h2X_eq : (2 * Polynomial.X : C[X]) = Polynomial.C 2 * Polynomial.X := by
      rw [(_root_.map_ofNat Polynomial.C 2).symm]
    have h2X_ne : (2 * Polynomial.X : C[X]) ≠ 0 := fun h0 ↦ by
      have h := congrArg (fun r : C[X] ↦ r.coeff 1) h0
      simp at h
    have hdeg_2Xp : (2 * Polynomial.X * p₀).natDegree = p₀.natDegree + 1 := by
      rw [Polynomial.natDegree_mul h2X_ne hp₀_zero, h2X_eq,
        Polynomial.natDegree_C_mul_X _ two_ne_zero]
      ring
    have hdeg_lt : (Polynomial.derivative p₀).natDegree < (2 * Polynomial.X * p₀).natDegree := by
      rw [hdeg_2Xp]
      by_cases hp'0 : Polynomial.derivative p₀ = 0
      · simp [hp'0]
      · exact (Polynomial.natDegree_derivative_lt fun h ↦
          hp'0 (Polynomial.derivative_of_natDegree_zero h)).trans (Nat.lt_succ_self _)
    have hdeg_sum := congrArg Polynomial.natDegree hp₀_eq
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hdeg_lt, Polynomial.natDegree_one]
      at hdeg_sum
    rw [hdeg_2Xp] at hdeg_sum
    omega

private theorem not_hasElementaryIntegral_exp_X_sq_of (C : Type*) [Field C] [CharZero C]
    [IsAlgClosed C] :
    ¬ HasElementaryIntegral
      (expRatFuncDerivation
        ((Polynomial.derivative' : Derivation C C[X] C[X]).localization
          (nonZeroDivisors C[X]) (RatFunc C))
        (2 * RatFunc.X))
      (RatFunc.X : RatFunc (RatFunc C)) := by
  classical
  let F := RatFunc C
  let D_F : Derivation C F F :=
    (Polynomial.derivative' : Derivation C C[X] C[X]).localization (nonZeroDivisors C[X]) F
  let a₀ : F := 2 * RatFunc.X
  let D_E : Derivation C (RatFunc F) (RatFunc F) := expRatFuncDerivation D_F a₀
  have hDF_eq : ∀ f : F, D_F f = RatFunc.deriv f := fun f ↦ by
    have hfn : ⇑D_F = RatFunc.deriv := by
      refine IsLocalization.eq_of_leibniz (nonZeroDivisors C[X])
        (fun x y ↦ by rw [D_F.leibniz, smul_eq_mul, smul_eq_mul])
        (fun x y ↦ by rw [RatFunc.deriv_mul, smul_eq_mul, smul_eq_mul]; ring)
        (fun p ↦ ?_)
      rw [(Polynomial.derivative' : Derivation C C[X] C[X]).localization_algebraMap
          (nonZeroDivisors C[X]) F p,
        Polynomial.derivative'_apply, RatFunc.deriv_algebraMap]
    exact congrFun hfn f
  have ha₀ : ∀ m : ℕ, 1 ≤ m → ∀ r : F, r ≠ 0 → D_F r + (m : F) * a₀ * r ≠ 0 :=
    ratFunc_deriv_add_nat_mul_two_X_ne_zero
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  have : CharZero (RatFunc F) :=
    charZero_of_injective_algebraMap (algebraMap F (RatFunc F)).injective
  let eC : C ≃+* D_E.constantSubfield :=
    RingEquiv.ofBijective
      ({ toFun := fun x ↦ ⟨algebraMap F (RatFunc F) (RatFunc.C x),
          mem_constantSubfield_iff.mpr (by
            rw [expRatFuncDerivation_extends, hDF_eq, RatFunc.deriv_C, map_zero])⟩
         map_one' := Subtype.ext (by simp)
         map_mul' := fun x y ↦ Subtype.ext (by simp)
         map_zero' := Subtype.ext (by simp)
         map_add' := fun x y ↦ Subtype.ext (by simp) } : C →+* D_E.constantSubfield)
      ⟨fun x y h ↦ RatFunc.C_injective ((algebraMap F (RatFunc F)).injective
          (congrArg Subtype.val h)),
        fun z ↦ by
          obtain ⟨c₀, hc₀, hc₀_eq⟩ := expRatFunc_no_new_constants D_F a₀ ha₀ z.2
          rw [mem_constantSubfield_iff, hDF_eq, RatFunc.deriv_eq_zero_iff] at hc₀
          obtain ⟨x, rfl⟩ := hc₀
          exact ⟨x, Subtype.ext hc₀_eq⟩⟩
  have h_algClosed : IsAlgClosed D_E.constantSubfield := isAlgClosed_of_ringEquiv eC
  intro hf
  obtain ⟨v, n, c, u, hu, hXT⟩ := liouville_elementary_integration D_E hf
  have hc_ex : ∀ i : Fin n, ∃ c₀ ∈ D_F.constantSubfield,
      algebraMap F (RatFunc F) c₀ = (c i : RatFunc F) := fun i ↦
    expRatFunc_no_new_constants D_F a₀ ha₀ (c i).2
  let c₀ : Fin n → D_F.constantSubfield := fun i ↦ ⟨(hc_ex i).choose, (hc_ex i).choose_spec.1⟩
  have hc₀_eq : ∀ i, (c i : RatFunc F) = algebraMap F (RatFunc F) (c₀ i : F) := fun i ↦
    (hc_ex i).choose_spec.2.symm
  let D_poly : Derivation C F[X] F[X] := expPolyDerivation D_F a₀
  have hD_E_loc : D_E = D_poly.localization (nonZeroDivisors F[X]) (RatFunc F) := by
    refine (D_poly.localization_unique (nonZeroDivisors F[X]) (RatFunc F) ?_).symm
    intro p
    exact D_poly.localization_algebraMap (nonZeroDivisors F[X]) (RatFunc F) p
  have hp_ndvd : ∀ {p : F[X]}, p.Monic → Irreducible p → p ≠ Polynomial.X →
      D_poly p ≠ 0 ∧ ¬ p ∣ D_poly p :=
    fun hm hi hx ↦ expPoly_not_dvd ha₀ hm hi hx
  have hv_ord : ∀ {p : F[X]}, p.Monic → ∀ hi : Irreducible p, p ≠ Polynomial.X →
      0 ≤ (TauCeti.Place.adicOfIrreducible hi).ord v ∧
        ∑ i : Fin n, (c₀ i : F) * ((TauCeti.Place.adicOfIrreducible hi).ord (u i) : F) = 0 := by
    intro p hm hi hx
    have hord_X : 0 ≤ (TauCeti.Place.adicOfIrreducible hi).ord (RatFunc.X : RatFunc F) := by
      rw [← RatFunc.algebraMap_X, TauCeti.Place.ord_adicOfIrreducible_algebraMap hi]
      exact Nat.cast_nonneg _
    refine ord_nonneg_and_sum_eq_zero_of_not_dvd hi (hp_ndvd hm hi hx).1
      (hp_ndvd hm hi hx).2 hord_X hu ?_
    rw [← hD_E_loc]
    simpa only [hc₀_eq] using hXT
  have hv_laur : ∃ v_laur : F[T;T⁻¹], laurentToRatFunc F v_laur = v := by
    by_cases hv0 : v = 0
    · exact ⟨0, by rw [map_zero, hv0]⟩
    let m₀ : ℕ := Int.toNat
      (-(TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X (R := F))).ord v)
    have hpoly_mul : ∃ v_poly : F[X], algebraMap F[X] (RatFunc F) v_poly = RatFunc.X ^ m₀ * v := by
      rw [← TauCeti.Place.forall_ord_adicOfIrreducible_nonneg_iff]
      intro q hq
      let P := TauCeti.Place.adicOfIrreducible hq
      rw [P.ord_mul (pow_ne_zero m₀ RatFunc.X_ne_zero) hv0, P.ord_pow]
      let p : F[X] := normalize q
      have hp_monic : p.Monic := Polynomial.monic_normalize hq.ne_zero
      have hp_irr : Irreducible p := (associated_normalize q).irreducible hq
      have hP_eq : P = TauCeti.Place.adicOfIrreducible hp_irr :=
        (TauCeti.Place.adicOfIrreducible_eq_adicOfIrreducible_iff hq hp_irr).mpr
          (associated_normalize q)
      by_cases hpX : p = Polynomial.X
      · have hPX : P = TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X (R := F)) := by
          rw [hP_eq]; congr 1
        rw [show P.ord (RatFunc.X : RatFunc F) = 1 by
          rw [hPX, TauCeti.Place.ord_adicOfIrreducible_X_self], mul_one, hPX]
        omega
      · have hna : ¬ Associated q Polynomial.X := fun ha ↦
          hpX (Polynomial.eq_of_monic_of_associated hp_monic Polynomial.monic_X
            ((associated_normalize q).symm.trans ha))
        rw [TauCeti.Place.ord_adicOfIrreducible_X_of_not_associated hq hna, mul_zero, zero_add,
          hP_eq]
        exact (hv_ord hp_monic hp_irr hpX).1
    obtain ⟨v_poly, hv_poly⟩ := hpoly_mul
    refine ⟨LaurentPolynomial.T (-(m₀ : ℤ)) * Polynomial.toLaurent v_poly, ?_⟩
    rw [map_mul, laurentToRatFunc_T, laurentToRatFunc_toLaurent, hv_poly, ← mul_assoc,
      ← zpow_natCast, ← zpow_add₀ RatFunc.X_ne_zero, neg_add_cancel, zpow_zero, one_mul]
  obtain ⟨v_laur, hv_laur⟩ := hv_laur
  have hnum_ex := fun i ↦ expRatFunc_log_deriv_poly_decomp (a₀ := a₀) (D_F := D_F)
    (RatFunc.num_ne_zero (hu i))
  have hden_ex := fun i ↦ expRatFunc_log_deriv_poly_decomp (a₀ := a₀) (D_F := D_F)
    (u i).denom_ne_zero
  let a_num : Fin n → F := fun i ↦ (hnum_ex i).choose
  let L_num : Fin n → List F[X] := fun i ↦ (hnum_ex i).choose_spec.choose
  let a_den : Fin n → F := fun i ↦ (hden_ex i).choose
  let L_den : Fin n → List F[X] := fun i ↦ (hden_ex i).choose_spec.choose
  let T : Finset F[X] := Finset.univ.biUnion fun i ↦ (L_num i).toFinset ∪ (L_den i).toFinset
  have hT_prop : ∀ p ∈ T, p.Monic ∧ Irreducible p := fun p hpT ↦ by
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hpT
    rcases Finset.mem_union.mp hi with hp1 | hp2
    · exact (hnum_ex i).choose_spec.choose_spec.2.1 p (List.mem_toFinset.mp hp1)
    · exact (hden_ex i).choose_spec.choose_spec.2.1 p (List.mem_toFinset.mp hp2)
  have he_ord : ∀ (i : Fin n) {p : F[X]} (hp_monic : p.Monic) (hp_irr : Irreducible p),
      (TauCeti.Place.adicOfIrreducible hp_irr).ord (u i) =
        ((L_num i).count p : ℤ) - ((L_den i).count p : ℤ) := by
    intro i p hp_monic hp_irr
    let P := TauCeti.Place.adicOfIrreducible hp_irr
    have hnum_ne := RatFunc.algebraMap_ne_zero (RatFunc.num_ne_zero (hu i))
    have hden_ne := RatFunc.algebraMap_ne_zero (u i).denom_ne_zero
    conv_lhs => rw [← RatFunc.num_div_denom (u i)]
    rw [P.ord_div hnum_ne hden_ne]
    have hc1 := count_monic_irr_list_prod (hnum_ex i).choose_spec.choose_spec.2.1 hp_monic hp_irr
      (hnum_ex i).choose_spec.choose_spec.1
    have hc2 := count_monic_irr_list_prod (hden_ex i).choose_spec.choose_spec.2.1 hp_monic hp_irr
      (hden_ex i).choose_spec.choose_spec.1
    rw [← (hnum_ex i).choose_spec.choose_spec.2.2.1] at hc1
    rw [← (hden_ex i).choose_spec.choose_spec.2.2.1] at hc2
    rw [hc1, hc2]
  let logTerm : F[X] → RatFunc F := fun p ↦
    D_E (algebraMap F[X] (RatFunc F) p) / algebraMap F[X] (RatFunc F) p
  have hlist_to_finset : ∀ (L : List F[X]), (∀ q ∈ L, q ∈ T) →
      (L.map logTerm).sum = ∑ p ∈ T, (L.count p : RatFunc F) * logTerm p := by
    intro L hLT
    induction L with
    | nil => simp
    | cons q qs ih =>
      have hqT : q ∈ T := hLT q (List.mem_cons_self ..)
      have hqs : ∀ r ∈ qs, r ∈ T := fun r hr ↦ hLT r (List.mem_cons_of_mem _ hr)
      rw [List.map_cons, List.sum_cons, ih hqs, ← Finset.add_sum_erase T _ hqT,
        ← Finset.add_sum_erase T _ hqT]
      have hrest : ∑ p ∈ T.erase q, ((q :: qs).count p : RatFunc F) * logTerm p =
          ∑ p ∈ T.erase q, (qs.count p : RatFunc F) * logTerm p := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hpq : p ≠ q := (Finset.mem_erase.mp hp).1
        rw [List.count_cons_of_ne hpq.symm]
      rw [hrest, List.count_cons_self, Nat.cast_succ, add_mul, one_mul]
      ring
  have hsum_decomp : ∑ i : Fin n, (c i : RatFunc F) * (D_E (u i) / u i) =
      algebraMap F (RatFunc F)
        (∑ i : Fin n, (c₀ i : F) * (D_F (a_num i / a_den i) / (a_num i / a_den i))) +
      ∑ p ∈ T, algebraMap F (RatFunc F)
        (∑ i : Fin n, (c₀ i : F) * (((L_num i).count p : F) - ((L_den i).count p : F))) *
        logTerm p := by
    have hterm : ∀ i : Fin n, (c i : RatFunc F) * (D_E (u i) / u i) =
        algebraMap F (RatFunc F) ((c₀ i : F) * (D_F (a_num i / a_den i) / (a_num i / a_den i))) +
        ∑ p ∈ T, algebraMap F (RatFunc F)
          ((c₀ i : F) * (((L_num i).count p : F) - ((L_den i).count p : F))) * logTerm p := by
      intro i
      have hnum_ne := RatFunc.algebraMap_ne_zero (RatFunc.num_ne_zero (hu i))
      have hden_ne := RatFunc.algebraMap_ne_zero (u i).denom_ne_zero
      have ha1_ne := (hnum_ex i).choose_spec.choose_spec.1
      have ha2_ne := (hden_ex i).choose_spec.choose_spec.1
      have hL1 : ∀ q ∈ L_num i, q ∈ T := fun q hq ↦
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_left _
          (List.mem_toFinset.mpr hq)⟩
      have hL2 : ∀ q ∈ L_den i, q ∈ T := fun q hq ↦
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_right _
          (List.mem_toFinset.mpr hq)⟩
      have hu_log : D_E (u i) / u i =
          algebraMap F (RatFunc F) (D_F (a_num i / a_den i) / (a_num i / a_den i)) +
          ∑ p ∈ T, (((L_num i).count p : RatFunc F) - ((L_den i).count p : RatFunc F)) *
            logTerm p := by
        conv_lhs => rw [← RatFunc.num_div_denom (u i)]
        rw [log_deriv_div D_E hnum_ne hden_ne, (hnum_ex i).choose_spec.choose_spec.2.2.2,
          (hden_ex i).choose_spec.choose_spec.2.2.2, hlist_to_finset _ hL1,
          hlist_to_finset _ hL2, log_deriv_div D_F ha1_ne ha2_ne, map_sub]
        have hsub : ∑ p ∈ T, ((L_num i).count p : RatFunc F) * logTerm p -
              ∑ p ∈ T, ((L_den i).count p : RatFunc F) * logTerm p =
            ∑ p ∈ T, (((L_num i).count p : RatFunc F) - ((L_den i).count p : RatFunc F)) *
              logTerm p := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ by ring
        linear_combination hsub
      rw [hc₀_eq i, hu_log, mul_add, ← map_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← mul_assoc, map_mul, map_sub, _root_.map_natCast, _root_.map_natCast]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, Finset.sum_comm,
      ← map_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_mul, ← map_sum]
  let k_X : F := ∑ i : Fin n,
    (c₀ i : F) * (((L_num i).count Polynomial.X : F) - ((L_den i).count Polynomial.X : F))
  let f₀ : F := ∑ i : Fin n, (c₀ i : F) * (D_F (a_num i / a_den i) / (a_num i / a_den i))
  have hsum_F : ∑ i : Fin n, (c i : RatFunc F) * (D_E (u i) / u i) =
      algebraMap F (RatFunc F) (f₀ + k_X * a₀) := by
    rw [hsum_decomp, map_add]
    congr 1
    have hX_log : logTerm Polynomial.X = algebraMap F (RatFunc F) a₀ := by
      dsimp only [logTerm]
      rw [RatFunc.algebraMap_X, expRatFuncDerivation_X, mul_div_cancel_right₀ _ RatFunc.X_ne_zero]
    have hvanish : ∀ p ∈ T, p ≠ Polynomial.X →
        ∑ i : Fin n, (c₀ i : F) * (((L_num i).count p : F) - ((L_den i).count p : F)) = 0 := by
      intro p hpT hpX
      have hp := hT_prop p hpT
      have hres := (hv_ord hp.1 hp.2 hpX).2
      have hcongr : ∑ i : Fin n, (c₀ i : F) *
            (((L_num i).count p : F) - ((L_den i).count p : F)) =
          ∑ i : Fin n, (c₀ i : F) *
            ((TauCeti.Place.adicOfIrreducible hp.2).ord (u i) : F) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [he_ord i hp.1 hp.2]
          push_cast
          rfl
      exact hcongr.trans hres
    by_cases hXT_mem : Polynomial.X ∈ T
    · rw [← Finset.add_sum_erase T _ hXT_mem]
      have herase : ∑ p ∈ T.erase Polynomial.X, algebraMap F (RatFunc F)
            (∑ i : Fin n, (c₀ i : F) *
              (((L_num i).count p : F) - ((L_den i).count p : F))) * logTerm p = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hmem := Finset.mem_erase.mp hp
        rw [hvanish p hmem.2 hmem.1, map_zero, zero_mul]
      rw [herase, add_zero, hX_log, ← map_mul]
    · have hT0 : ∑ p ∈ T, algebraMap F (RatFunc F)
            (∑ i : Fin n, (c₀ i : F) *
              (((L_num i).count p : F) - ((L_den i).count p : F))) * logTerm p = 0 := by
        refine Finset.sum_eq_zero fun p hpT ↦ ?_
        rw [hvanish p hpT (fun h ↦ hXT_mem (h ▸ hpT)), map_zero, zero_mul]
      have hkX0 : k_X = 0 := by
        dsimp only [k_X]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hni : Polynomial.X ∉ L_num i := fun h ↦ hXT_mem (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ i, Finset.mem_union_left _ (List.mem_toFinset.mpr h)⟩)
        have hdi : Polynomial.X ∉ L_den i := fun h ↦ hXT_mem (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ i, Finset.mem_union_right _ (List.mem_toFinset.mpr h)⟩)
        rw [List.count_eq_zero.mpr hni, List.count_eq_zero.mpr hdi]
        simp
      rw [hT0, hkX0, zero_mul, map_zero]
  have hlaur_eq : expLaurentDerivation D_F a₀ v_laur =
      LaurentPolynomial.T 1 - LaurentPolynomial.C (f₀ + k_X * a₀) := by
    apply laurentToRatFunc_injective
    rw [map_sub, laurentToRatFunc_T, zpow_one, laurentToRatFunc_C,
      ← expRatFuncDerivation_laurentToRatFunc, hv_laur]
    change D_E v = (RatFunc.X : RatFunc F) - algebraMap F (RatFunc F) (f₀ + k_X * a₀)
    calc D_E v = (RatFunc.X : RatFunc F) - ∑ i : Fin n, (c i : RatFunc F) * (D_E (u i) / u i) :=
          eq_sub_of_add_eq hXT.symm
      _ = (RatFunc.X : RatFunc F) - algebraMap F (RatFunc F) (f₀ + k_X * a₀) := by rw [hsum_F]
  let g : F := v_laur.coeff 1
  have hg_eq : D_F g + 2 * RatFunc.X * g = 1 := by
    have h1 := congrArg (fun q : F[T;T⁻¹] ↦ q.coeff 1) hlaur_eq
    rw [coeff_expLaurentDerivation] at h1
    simp only [AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
      LaurentPolynomial.T_apply, ↓reduceIte, LaurentPolynomial.C_apply, one_ne_zero, sub_zero,
      Int.cast_one, one_mul] at h1
    change D_F g + a₀ * g = 1 at h1
    exact h1
  exact not_exists_ratFunc_deriv_add_two_X_mul_eq_one g hg_eq

end Helpers

section Witnesses

/-- Proposition (`\label{prop:diffgal-liouville-witnesses}`, part 1): over `C = AlgebraicClosure ℚ`,
`X⁻¹` does not lie in the image of `d/dX` on `C(X)`. -/
theorem not_ratFunc_inv_X_mem_range_algClosRat (f : RatFunc (AlgebraicClosure ℚ)) :
    (Polynomial.derivative' :
      Derivation (AlgebraicClosure ℚ) (AlgebraicClosure ℚ)[X]
        (AlgebraicClosure ℚ)[X]).localization
      (nonZeroDivisors (AlgebraicClosure ℚ)[X]) (RatFunc (AlgebraicClosure ℚ)) f ≠
      (RatFunc.X : RatFunc (AlgebraicClosure ℚ))⁻¹ :=
  ratFunc_inv_X_not_mem_range_of_charZero f

/-- Proposition (`\label{prop:diffgal-liouville-witnesses}`, part 2): over `C = AlgebraicClosure ℚ`,
`X⁻¹` has an elementary integral with respect to `d/dX` on `C(X)`. -/
theorem hasElementaryIntegral_ratFunc_inv_X :
    HasElementaryIntegral
      ((Polynomial.derivative' :
        Derivation (AlgebraicClosure ℚ) (AlgebraicClosure ℚ)[X]
          (AlgebraicClosure ℚ)[X]).localization
        (nonZeroDivisors (AlgebraicClosure ℚ)[X]) (RatFunc (AlgebraicClosure ℚ)))
      (RatFunc.X : RatFunc (AlgebraicClosure ℚ))⁻¹ := by
  let C := AlgebraicClosure ℚ
  let D_F : Derivation C (RatFunc C) (RatFunc C) :=
    (Polynomial.derivative' : Derivation C C[X] C[X]).localization
      (nonZeroDivisors C[X]) (RatFunc C)
  let D_E : Derivation C (RatFunc (RatFunc C)) (RatFunc (RatFunc C)) :=
    primRatFuncDerivation D_F (RatFunc.X : RatFunc C)⁻¹
  have hDF_X : D_F (RatFunc.X : RatFunc C) = 1 := by
    dsimp only [D_F]
    rw [← RatFunc.algebraMap_X,
      (Polynomial.derivative' : Derivation C C[X] C[X]).localization_algebraMap
        (nonZeroDivisors C[X]) (RatFunc C) Polynomial.X]
    simp
  have hext : IsElementaryExtension D_F D_E := by
    refine IsElementaryExtension.of_single_step (primRatFuncDerivation_extends D_F _)
      (RatFunc.adjoin_X (K := RatFunc C)) (Or.inr (Or.inl ⟨RatFunc.X, RatFunc.X_ne_zero, ?_⟩))
    dsimp only [D_E]
    rw [primRatFuncDerivation_X, hDF_X, mul_one]
  refine HasElementaryIntegral.of_isElementaryExtension hext (g := RatFunc.X) ?_
  dsimp only [D_E]
  rw [primRatFuncDerivation_X]

/-- Proposition (`\label{prop:diffgal-liouville-witnesses}`, part 3): over
`F = AlgebraicClosure ℚ(X)` equipped with `D_F = d/dX` and exponential extension `E = F(T)`
with `D_E(T) = 2 * X * T` (modeling `T = e^{X^2}`), `T` has no elementary integral with respect
to `D_E`. -/
theorem not_hasElementaryIntegral_exp_X_sq :
    ¬ HasElementaryIntegral
      (expRatFuncDerivation
        ((Polynomial.derivative' :
          Derivation (AlgebraicClosure ℚ) (AlgebraicClosure ℚ)[X]
            (AlgebraicClosure ℚ)[X]).localization
          (nonZeroDivisors (AlgebraicClosure ℚ)[X]) (RatFunc (AlgebraicClosure ℚ)))
        (2 * RatFunc.X))
      (RatFunc.X : RatFunc (RatFunc (AlgebraicClosure ℚ))) :=
  not_hasElementaryIntegral_exp_X_sq_of (AlgebraicClosure ℚ)

end Witnesses

end Derivation
