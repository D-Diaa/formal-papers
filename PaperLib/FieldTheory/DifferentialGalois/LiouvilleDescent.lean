module

public import PaperLib.FieldTheory.DifferentialGalois.LiouvilleIntegration

import PaperLib.FieldTheory.RatFunc.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.RatFunc.Transcendental
import TauCeti.RingTheory.Derivation.Localization

/-!
# Logarithmic and Exponential Single-Step Liouville Descent

This module proves single-step logarithmic and exponential Liouville descent over differential
fields of characteristic zero with an algebraically closed constant subfield.

## Main declarations

- `Derivation.descent_logarithmic`: single-step logarithmic Liouville descent along
  `D_E t = u⁻¹ * D_F u`.
- `Derivation.descent_exponential`: single-step exponential Liouville descent along
  `t⁻¹ * D_E t = D_F u`.
-/

public section

open scoped Polynomial LaurentPolynomial IntermediateField TensorProduct
noncomputable section

namespace Derivation

section RatFuncHelpers

private lemma ratFuncDerivation_eq_of_C_of_X {k F : Type*} [CommRing k] [Field F] [Algebra k F]
    {D₁ D₂ : Derivation k (RatFunc F) (RatFunc F)}
    (hC : ∀ f : F, D₁ (algebraMap F (RatFunc F) f) = D₂ (algebraMap F (RatFunc F) f))
    (hX : D₁ RatFunc.X = D₂ RatFunc.X) :
    D₁ = D₂ := by
  ext z
  have hpoly : ∀ p : F[X],
      D₁ (algebraMap F[X] (RatFunc F) p) = D₂ (algebraMap F[X] (RatFunc F) p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | monomial n c =>
      rw [RatFunc.algebraMap_monomial, ← RatFunc.algebraMap_eq_C, D₁.leibniz, D₂.leibniz,
        D₁.leibniz_pow, D₂.leibniz_pow, hC, hX]
  exact congrFun (IsLocalization.eq_of_leibniz (nonZeroDivisors F[X])
    (fun x y ↦ by rw [D₁.leibniz, smul_eq_mul, smul_eq_mul])
    (fun x y ↦ by rw [D₂.leibniz, smul_eq_mul, smul_eq_mul]) hpoly) z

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

private lemma log_deriv_mul {k E : Type*} [CommSemiring k] [Field E] [Algebra k E]
    (D : Derivation k E E) {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x * y) / (x * y) = D x / x + D y / y := by
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp [hx, hy]
  ring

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
    · rw [hsum0, P.ord_zero]; norm_num
    · refine le_trans (le_min ?_ (P.mem_integers_iff_ord_nonneg.mp hS₀_mem |>.trans' (by omega)))
        (P.min_ord_le_ord_add hsum0)
      by_cases hm0 : mC = 0
      · simp [hm0]
      · rw [P.ord_mul ((_root_.map_ne_zero _).mpr hm0) (div_ne_zero hdπ_ne hπ_ne),
          P.ord_algebraMap, zero_add, hord_logπ]
  have hg_nonneg : 0 ≤ P.ord g := by
    by_contra hlt
    have hg0 : g ≠ 0 := by rintro rfl; simp at hlt
    obtain ⟨ug, hug⟩ := P.exists_eq_zpow_mul_unit hπ_unif hg0
    let k : ℤ := P.ord g
    have hk_neg : k < 0 := not_le.mp hlt
    have hk_ne : (k : F) ≠ 0 := Int.cast_ne_zero.mpr hk_neg.ne
    have hug_ne : ((ug : P.integers) : RatFunc F) ≠ 0 :=
      fun h0 ↦ ug.ne_zero (Subtype.ext h0)
    have hord_ug : P.ord ((ug : P.integers) : RatFunc F) = 0 :=
      (P.isUnit_iff_ord_eq_zero hug_ne).mp ug.isUnit
    have hd_ug_mem : D_rat ((ug : P.integers) : RatFunc F) ∈ P.integers :=
      localization_mem_integers hp (SetLike.coe_mem ug.val)
    have hDg_eq : D_rat g = π ^ (k - 1) *
        (algebraMap F (RatFunc F) (k : F) * ((ug : P.integers) : RatFunc F) * D_rat π +
          π * D_rat ((ug : P.integers) : RatFunc F)) := by
      conv_lhs => rw [hug]
      rw [D_rat.leibniz, smul_eq_mul, smul_eq_mul]
      have hzpow : D_rat (π ^ k) = (k : RatFunc F) * (D_rat π / π) * π ^ k := by
        have h1 := log_deriv_zpow D_rat hπ_ne k
        rw [div_eq_iff (zpow_ne_zero k hπ_ne)] at h1
        exact h1
      have hsplit : π ^ k = π ^ (k - 1) * π := by
        rw [← zpow_add_one₀ hπ_ne, sub_add_cancel]
      rw [hzpow]
      conv_lhs =>
        arg 1
        rw [hsplit]
      conv_lhs =>
        arg 2
        rw [hsplit]
      rw [_root_.map_intCast]
      field_simp [hπ_ne]
      ring
    have hA_ne : algebraMap F (RatFunc F) (k : F) * ((ug : P.integers) : RatFunc F) *
        D_rat π ≠ 0 :=
      mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).mpr hk_ne) hug_ne) hdπ_ne
    have hord_A : P.ord (algebraMap F (RatFunc F) (k : F) *
        ((ug : P.integers) : RatFunc F) * D_rat π) = 0 := by
      rw [P.ord_mul (mul_ne_zero ((_root_.map_ne_zero _).mpr hk_ne) hug_ne) hdπ_ne,
        P.ord_mul ((_root_.map_ne_zero _).mpr hk_ne) hug_ne, P.ord_algebraMap, hord_ug,
        hord_dπ, zero_add, zero_add]
    have hord_rhs : P.ord (algebraMap F (RatFunc F) (k : F) *
        ((ug : P.integers) : RatFunc F) * D_rat π +
        π * D_rat ((ug : P.integers) : RatFunc F)) = 0 := by
      by_cases hB0 : π * D_rat ((ug : P.integers) : RatFunc F) = 0
      · rw [hB0, add_zero, hord_A]
      · have hB_ord : 1 ≤ P.ord (π * D_rat ((ug : P.integers) : RatFunc F)) := by
          have hdug0 : D_rat ((ug : P.integers) : RatFunc F) ≠ 0 :=
            fun h0 ↦ hB0 (by rw [h0, mul_zero])
          rw [P.ord_mul hπ_ne hdug0, hord_π]
          linarith [P.mem_integers_iff_ord_nonneg.mp hd_ug_mem]
        rw [P.ord_add_eq_min_of_ord_ne hA_ne hB0 (by omega), hord_A]
        exact min_eq_left (by omega)
    have hDg_ne : D_rat g ≠ 0 := by
      rw [hDg_eq]
      refine mul_ne_zero (zpow_ne_zero _ hπ_ne) ?_
      intro h0
      have hne0 : algebraMap F (RatFunc F) (k : F) * ((ug : P.integers) : RatFunc F) * D_rat π +
          π * D_rat ((ug : P.integers) : RatFunc F) = 0 := h0
      have hA_ord_lt : P.ord (algebraMap F (RatFunc F) (k : F) *
          ((ug : P.integers) : RatFunc F) * D_rat π) ≠
          P.ord (π * D_rat ((ug : P.integers) : RatFunc F)) := by
        by_cases hB0 : π * D_rat ((ug : P.integers) : RatFunc F) = 0
        · rw [hB0, add_zero] at hne0
          exact absurd hne0 hA_ne
        · have hdug0 : D_rat ((ug : P.integers) : RatFunc F) ≠ 0 :=
            fun h1 ↦ hB0 (by rw [h1, mul_zero])
          rw [hord_A, P.ord_mul hπ_ne hdug0, hord_π]
          linarith [P.mem_integers_iff_ord_nonneg.mp hd_ug_mem]
      have hB_neg : π * D_rat ((ug : P.integers) : RatFunc F) =
          -(algebraMap F (RatFunc F) (k : F) * ((ug : P.integers) : RatFunc F) * D_rat π) :=
        eq_neg_of_add_eq_zero_right hne0
      exact hA_ord_lt (by rw [hB_neg, P.ord_neg])
    have hord_Dg : P.ord (D_rat g) = k - 1 := by
      have hnz : algebraMap F (RatFunc F) (k : F) * ((ug : P.integers) : RatFunc F) * D_rat π +
          π * D_rat ((ug : P.integers) : RatFunc F) ≠ 0 :=
        fun h0 ↦ hDg_ne (by rw [hDg_eq, h0, mul_zero])
      rw [hDg_eq, P.ord_mul (zpow_ne_zero _ hπ_ne) hnz, P.ord_zpow, hord_π, mul_one, hord_rhs,
        add_zero]
    have hord_eq := congrArg P.ord hg
    change P.ord lhs = P.ord (D_rat g +
      ∑ j : Fin s, algebraMap F (RatFunc F) (c j : F) * (D_rat (w j) / w j)) at hord_eq
    by_cases hS0 : ∑ j : Fin s, algebraMap F (RatFunc F) (c j : F) * (D_rat (w j) / w j) = 0
    · rw [hS0, add_zero, hord_Dg] at hord_eq
      change 0 ≤ P.ord lhs at hlhs
      omega
    · rw [P.ord_add_eq_min_of_ord_ne hDg_ne hS0 (by omega), hord_Dg,
        min_eq_left (by omega)] at hord_eq
      change 0 ≤ P.ord lhs at hlhs
      omega
  refine ⟨hg_nonneg, ?_⟩
  by_contra hmC_ne
  have hDg_mem : D_rat g ∈ P.integers :=
    localization_mem_integers hp (P.mem_integers_iff_ord_nonneg.mpr hg_nonneg)
  have hlhs_mem : lhs ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr hlhs
  have hdiff_mem : lhs - D_rat g ∈ P.integers := sub_mem hlhs_mem hDg_mem
  have hdiff_eq : lhs - D_rat g = algebraMap F (RatFunc F) mC * (D_rat π / π) + S₀ := by
    rw [← hsum_split]; linear_combination hg
  have hterm_mem : algebraMap F (RatFunc F) mC * (D_rat π / π) ∈ P.integers := by
    have heq : algebraMap F (RatFunc F) mC * (D_rat π / π) = (lhs - D_rat g) - S₀ := by
      linear_combination -hdiff_eq
    rw [heq]; exact sub_mem hdiff_mem hS₀_mem
  have hord_term := P.mem_integers_iff_ord_nonneg.mp hterm_mem
  rw [P.ord_mul ((_root_.map_ne_zero _).mpr hmC_ne) (div_ne_zero hdπ_ne hπ_ne),
    P.ord_algebraMap, zero_add, hord_logπ] at hord_term
  omega

private lemma exists_monic_irreducible_factorization_poly {F : Type*} [Field F] (q : F[X])
    (hq : q ≠ 0) :
    ∃ (u : F) (T : Finset F[X]) (e : F[X] → ℕ),
      u ≠ 0 ∧ (∀ p ∈ T, p.Monic ∧ Irreducible p) ∧
        q = Polynomial.C u * ∏ p ∈ T, p ^ e p := by
  classical
  induction hn : q.natDegree using Nat.strong_induction_on generalizing q with
  | _ d ih =>
    by_cases hd0 : q.natDegree = 0
    · refine ⟨q.coeff 0, ∅, fun _ ↦ 0, ?_, by simp, ?_⟩
      · intro h0; apply hq; rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, h0, map_zero]
      · rw [Finset.prod_empty, mul_one]; exact Polynomial.eq_C_of_natDegree_eq_zero hd0
    · have hnot_unit : ¬ IsUnit q := fun hu ↦ hd0 (Polynomial.natDegree_eq_zero_of_isUnit hu)
      obtain ⟨a, ha_irr, ha_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnot_unit hq
      let p : F[X] := normalize a
      have hp_monic : p.Monic := Polynomial.monic_normalize ha_irr.ne_zero
      have hp_irr : Irreducible p := (associated_normalize a).irreducible ha_irr
      have hp_dvd : p ∣ q := (associated_normalize a).dvd_iff_dvd_left.mp ha_dvd
      obtain ⟨b, rfl⟩ := hp_dvd
      have hb0 : b ≠ 0 := right_ne_zero_of_mul hq
      have hp_deg : 0 < p.natDegree := hp_irr.natDegree_pos
      have hb_lt : b.natDegree < d := by
        rw [← hn, Polynomial.natDegree_mul hp_monic.ne_zero hb0]; omega
      obtain ⟨u, T, e, hu0, hT, hb_eq⟩ := ih b.natDegree hb_lt b hb0 rfl
      by_cases hpT : p ∈ T
      · refine ⟨u, T, fun r ↦ if r = p then e p + 1 else e r, hu0, hT, ?_⟩
        have hprod : ∏ r ∈ T, r ^ (if r = p then e p + 1 else e r) =
            p * ∏ r ∈ T, r ^ e r := by
          rw [← Finset.mul_prod_erase T _ hpT, ← Finset.mul_prod_erase T _ hpT]
          simp only [ite_true, pow_succ', mul_assoc]
          congr 1; congr 1
          refine Finset.prod_congr rfl fun r hr ↦ ?_
          simp [(Finset.mem_erase.mp hr).1]
        rw [hprod]
        calc p * b = p * (Polynomial.C u * ∏ r ∈ T, r ^ e r) := by rw [hb_eq]
          _ = Polynomial.C u * (p * ∏ r ∈ T, r ^ e r) := by ring
      · refine ⟨u, insert p T, fun r ↦ if r = p then 1 else e r, hu0, fun r hr ↦ ?_, ?_⟩
        · rcases Finset.mem_insert.mp hr with rfl | hrT
          · exact ⟨hp_monic, hp_irr⟩
          · exact hT r hrT
        · rw [Finset.prod_insert hpT]
          simp only [ite_true, pow_one]
          have hprod : ∏ r ∈ T, r ^ (if r = p then 1 else e r) = ∏ r ∈ T, r ^ e r := by
            refine Finset.prod_congr rfl fun r hr ↦ ?_
            simp [show r ≠ p from fun h ↦ hpT (h ▸ hr)]
          rw [hprod]
          calc p * b = p * (Polynomial.C u * ∏ r ∈ T, r ^ e r) := by rw [hb_eq]
            _ = Polynomial.C u * (p * ∏ r ∈ T, r ^ e r) := by ring

private lemma exists_ratFunc_factorization_finset {F : Type*} [Field F] {s : ℕ}
    (w : Fin s → RatFunc F) (hw : ∀ j, w j ≠ 0) :
    ∃ (T : Finset F[X]) (u : Fin s → F) (e : Fin s → F[X] → ℤ),
      (∀ p ∈ T, p.Monic ∧ Irreducible p) ∧ (∀ j, u j ≠ 0) ∧
      (∀ j, w j = algebraMap F (RatFunc F) (u j) *
        ∏ p ∈ T, (algebraMap F[X] (RatFunc F) p) ^ (e j p)) ∧
      (∀ (j : Fin s) (p : F[X]) (hp : Irreducible p), p ∈ T →
        (TauCeti.Place.adicOfIrreducible hp).ord (w j) = e j p) := by
  classical
  have hnum := fun j ↦ exists_monic_irreducible_factorization_poly (w j).num
    (RatFunc.num_ne_zero (hw j))
  have hden := fun j ↦ exists_monic_irreducible_factorization_poly (w j).denom
    (w j).denom_ne_zero
  let un := fun j ↦ (hnum j).choose
  let Tn := fun j ↦ (hnum j).choose_spec.choose
  let en := fun j ↦ (hnum j).choose_spec.choose_spec.choose
  have hun : ∀ j, un j ≠ 0 := fun j ↦ (hnum j).choose_spec.choose_spec.choose_spec.1
  have hTn : ∀ j, ∀ p ∈ Tn j, p.Monic ∧ Irreducible p :=
    fun j ↦ (hnum j).choose_spec.choose_spec.choose_spec.2.1
  have hnum_eq : ∀ j, (w j).num = Polynomial.C (un j) * ∏ p ∈ Tn j, p ^ en j p :=
    fun j ↦ (hnum j).choose_spec.choose_spec.choose_spec.2.2
  let ud := fun j ↦ (hden j).choose
  let Td := fun j ↦ (hden j).choose_spec.choose
  let ed := fun j ↦ (hden j).choose_spec.choose_spec.choose
  have hud : ∀ j, ud j ≠ 0 := fun j ↦ (hden j).choose_spec.choose_spec.choose_spec.1
  have hTd : ∀ j, ∀ p ∈ Td j, p.Monic ∧ Irreducible p :=
    fun j ↦ (hden j).choose_spec.choose_spec.choose_spec.2.1
  have hden_eq : ∀ j, (w j).denom = Polynomial.C (ud j) * ∏ p ∈ Td j, p ^ ed j p :=
    fun j ↦ (hden j).choose_spec.choose_spec.choose_spec.2.2
  let T : Finset F[X] := Finset.univ.biUnion fun j ↦ Tn j ∪ Td j
  have hT : ∀ p ∈ T, p.Monic ∧ Irreducible p := by
    intro p hp
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hp
    rcases Finset.mem_union.mp hj with h | h
    · exact hTn j p h
    · exact hTd j p h
  let u : Fin s → F := fun j ↦ un j / ud j
  let e : Fin s → F[X] → ℤ := fun j p ↦
    (if p ∈ Tn j then (en j p : ℤ) else 0) - (if p ∈ Td j then (ed j p : ℤ) else 0)
  have hprod_sub : ∀ (A : Finset F[X]) (hA : A ⊆ T) (f : F[X] → ℕ),
      (∏ p ∈ T, (algebraMap F[X] (RatFunc F) p) ^
        (if p ∈ A then (f p : ℤ) else 0)) =
        algebraMap F[X] (RatFunc F) (∏ p ∈ A, p ^ f p) := by
    intro A hA f
    have h1 : ∏ p ∈ T, (algebraMap F[X] (RatFunc F) p) ^
        (if p ∈ A then (f p : ℤ) else 0) =
        ∏ p ∈ A, (algebraMap F[X] (RatFunc F) p) ^ (f p : ℤ) := by
      rw [← Finset.prod_subset hA]
      · refine Finset.prod_congr rfl fun p hp ↦ ?_; rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
      · intro p _ hpA; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpA, zpow_zero]
    rw [h1, map_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [zpow_natCast, map_pow]
  have hw_eq : ∀ j, w j = algebraMap F (RatFunc F) (u j) *
      ∏ p ∈ T, (algebraMap F[X] (RatFunc F) p) ^ (e j p) := fun j ↦ by
    have hsub_n : Tn j ⊆ T := fun p hp ↦
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_left _ hp⟩
    have hsub_d : Td j ⊆ T := fun p hp ↦
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_right _ hp⟩
    have hsplit : ∏ p ∈ T, (algebraMap F[X] (RatFunc F) p) ^ (e j p) =
        (∏ p ∈ T, (algebraMap F[X] (RatFunc F) p) ^
          (if p ∈ Tn j then (en j p : ℤ) else 0)) /
        (∏ p ∈ T, (algebraMap F[X] (RatFunc F) p) ^
          (if p ∈ Td j then (ed j p : ℤ) else 0)) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      exact zpow_sub₀ (RatFunc.algebraMap_ne_zero (hT p hp).2.ne_zero) _ _
    rw [hsplit, hprod_sub (Tn j) hsub_n (en j), hprod_sub (Td j) hsub_d (ed j),
      ← RatFunc.num_div_denom (w j), hnum_eq j, hden_eq j, map_mul, map_mul,
      ← Polynomial.algebraMap_eq]
    simp only [← IsScalarTower.algebraMap_apply F F[X] (RatFunc F)]
    dsimp only [u]
    rw [map_div₀]
    have hud_ne : algebraMap F (RatFunc F) (ud j) ≠ 0 :=
      (_root_.map_ne_zero _).mpr (hud j)
    have hpd_ne : algebraMap F[X] (RatFunc F) (∏ p ∈ Td j, p ^ ed j p) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp ↦
        pow_ne_zero _ (hTd j p hp).2.ne_zero)
    field_simp [hud_ne, hpd_ne]
  refine ⟨T, u, e, hT, fun j ↦ div_ne_zero (hun j) (hud j), hw_eq, fun j p hp hpT ↦ ?_⟩
  let P := TauCeti.Place.adicOfIrreducible hp
  have hp_monic : p.Monic := (hT p hpT).1
  have hprod_ne : ∏ r ∈ T, (algebraMap F[X] (RatFunc F) r) ^ (e j r) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r hr ↦
      zpow_ne_zero _ (RatFunc.algebraMap_ne_zero (hT r hr).2.ne_zero)
  have hu_ne : algebraMap F (RatFunc F) (u j) ≠ 0 :=
    (_root_.map_ne_zero _).mpr (div_ne_zero (hun j) (hud j))
  conv_lhs => rw [hw_eq j]
  rw [P.ord_mul hu_ne hprod_ne, P.ord_algebraMap, zero_add,
    P.ord_prod T fun r hr ↦ zpow_ne_zero _ (RatFunc.algebraMap_ne_zero (hT r hr).2.ne_zero)]
  have hterm : ∀ r ∈ T, P.ord ((algebraMap F[X] (RatFunc F) r) ^ (e j r)) =
      if r = p then e j r else 0 := fun r hr ↦ by
    rw [P.ord_zpow, TauCeti.Place.ord_adicOfIrreducible_algebraMap_irreducible hp (hT r hr).2]
    by_cases hrp : r = p
    · subst hrp; simp
    · have hna : ¬ Associated p r := fun ha ↦
        hrp (Polynomial.eq_of_monic_of_associated hp_monic (hT r hr).1 ha).symm
      simp [hrp, hna]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' T p, ite_eq_left_iff.mpr fun h ↦ absurd hpT h]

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


private def ratFuncEquivOfSimpleGen {F E : Type*} [Field F] [Field E] [Algebra F E]
    {t : E} (hgen : F⟮t⟯ = ⊤) (htrans : Transcendental F t) :
    RatFunc F ≃ₐ[F] E :=
  (RatFunc.algEquivOfTranscendental t htrans).trans
    ((IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv)

private lemma ratFuncEquivOfSimpleGen_X {F E : Type*} [Field F] [Field E] [Algebra F E]
    {t : E} (hgen : F⟮t⟯ = ⊤) (htrans : Transcendental F t) :
    ratFuncEquivOfSimpleGen hgen htrans RatFunc.X = t := by
  change ((RatFunc.algEquivOfTranscendental t htrans RatFunc.X : F⟮t⟯) : E) = t
  rw [RatFunc.algEquivOfTranscendental_X]

private lemma ratFunc_transport_of_nnc {k F E : Type*} [CommRing k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    {D_F : Derivation k F F} {D_E : Derivation k E E}
    (h_ext : ∀ f : F, D_E (algebraMap F E f) = algebraMap F E (D_F f))
    (h_nnc : HasNoNewConstants D_F D_E) {t : E} (hgen : F⟮t⟯ = ⊤)
    (htrans : Transcendental F t) (D_rat : Derivation k (RatFunc F) (RatFunc F))
    (hD_C : ∀ r : F,
      D_rat (algebraMap F (RatFunc F) r) = algebraMap F (RatFunc F) (D_F r))
    (hD_X : ratFuncEquivOfSimpleGen hgen htrans (D_rat RatFunc.X) = D_E t)
    {f : F} {g : E} {s : ℕ} {c : Fin s → D_E.constantSubfield} {w : Fin s → E}
    (hw : ∀ j, w j ≠ 0)
    (hg : algebraMap F E f = D_E g + ∑ j : Fin s, (c j : E) * (D_E (w j) / w j)) :
    (∀ z : RatFunc F,
      ratFuncEquivOfSimpleGen hgen htrans (D_rat z) =
        D_E (ratFuncEquivOfSimpleGen hgen htrans z)) ∧
    ∃ (c₀ : Fin s → D_F.constantSubfield) (g' : RatFunc F) (w' : Fin s → RatFunc F),
      (∀ j, w' j ≠ 0) ∧
      algebraMap F (RatFunc F) f = D_rat g' +
        ∑ j : Fin s, algebraMap F (RatFunc F) (c₀ j : F) * (D_rat (w' j) / w' j) := by
  let e : RatFunc F ≃ₐ[F] E := ratFuncEquivOfSimpleGen hgen htrans
  let e_k : RatFunc F ≃ₐ[k] E :=
    { toRingEquiv := e.toRingEquiv
      commutes' := fun r ↦ by
        rw [IsScalarTower.algebraMap_apply k F (RatFunc F), IsScalarTower.algebraMap_apply k F E]
        exact e.commutes _ }
  have he_C : ∀ r : F, e (algebraMap F (RatFunc F) r) = algebraMap F E r := fun r ↦ e.commutes r
  have he_conj : conjAlgEquiv e_k.symm D_E = D_rat := by
    refine ratFuncDerivation_eq_of_C_of_X (fun r ↦ ?_) ?_
    · change e.symm (D_E (e (algebraMap F (RatFunc F) r))) =
        D_rat (algebraMap F (RatFunc F) r)
      rw [he_C, h_ext, ← he_C, e.symm_apply_apply, hD_C]
    · change e.symm (D_E (e RatFunc.X)) = D_rat RatFunc.X
      rw [ratFuncEquivOfSimpleGen_X, ← hD_X, e.symm_apply_apply]
  have he_der : ∀ z : RatFunc F, e (D_rat z) = D_E (e z) := fun z ↦ by
    have h1 : D_rat z = e.symm (D_E (e z)) := by rw [← he_conj]; rfl
    rw [h1, e.apply_symm_apply]
  have hc_ex : ∀ j : Fin s, ∃ c₀ ∈ D_F.constantSubfield, algebraMap F E c₀ = (c j : E) :=
    fun j ↦ h_nnc (c j : E) (mem_constantSubring_iff.mpr (mem_constantSubfield_iff.mp (c j).2))
  let c₀ : Fin s → D_F.constantSubfield := fun j ↦ ⟨(hc_ex j).choose, (hc_ex j).choose_spec.1⟩
  have hc₀ : ∀ j, algebraMap F E (c₀ j : F) = (c j : E) := fun j ↦ (hc_ex j).choose_spec.2
  let g' : RatFunc F := e.symm g
  let w' : Fin s → RatFunc F := fun j ↦ e.symm (w j)
  have hw' : ∀ j, w' j ≠ 0 := fun j h0 ↦ hw j (e.symm.injective (h0.trans (map_zero _).symm))
  refine ⟨he_der, c₀, g', w', hw', ?_⟩
  apply e.injective
  rw [map_add, map_sum, he_C, hg, he_der, e.apply_symm_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, he_C, hc₀, map_div₀, he_der, e.apply_symm_apply]

private lemma sum_log_deriv_ratFunc_decomp {k F : Type*} [CommRing k] [Field F] [Algebra k F]
    {D_F : Derivation k F F} {D_rat : Derivation k (RatFunc F) (RatFunc F)}
    (hD_C : ∀ r : F, D_rat (algebraMap F (RatFunc F) r) = algebraMap F (RatFunc F) (D_F r))
    {s : ℕ} (c₀ : Fin s → D_F.constantSubfield) {w' : Fin s → RatFunc F} (hw' : ∀ j, w' j ≠ 0) :
    ∃ (T : Finset F[X]) (u : Fin s → F) (e_ord : Fin s → F[X] → ℤ),
      (∀ p ∈ T, p.Monic ∧ Irreducible p) ∧ (∀ j, u j ≠ 0) ∧
      (∀ (j : Fin s) (p : F[X]) (hp : Irreducible p), p ∈ T →
        (TauCeti.Place.adicOfIrreducible hp).ord (w' j) = e_ord j p) ∧
      ∑ j : Fin s, algebraMap F (RatFunc F) (c₀ j : F) * (D_rat (w' j) / w' j) =
        algebraMap F (RatFunc F) (∑ j : Fin s, (c₀ j : F) * (D_F (u j) / u j)) +
        ∑ p ∈ T, algebraMap F (RatFunc F) (∑ j : Fin s, (c₀ j : F) * (e_ord j p : F)) *
          (D_rat (algebraMap F[X] (RatFunc F) p) / algebraMap F[X] (RatFunc F) p) := by
  obtain ⟨T, u, e_ord, hT, hu, hw'_eq, hord_w'⟩ := exists_ratFunc_factorization_finset w' hw'
  refine ⟨T, u, e_ord, hT, hu, hord_w', ?_⟩
  have hterm : ∀ j : Fin s,
      algebraMap F (RatFunc F) (c₀ j : F) * (D_rat (w' j) / w' j) =
        algebraMap F (RatFunc F) ((c₀ j : F) * (D_F (u j) / u j)) +
          ∑ p ∈ T, algebraMap F (RatFunc F) ((c₀ j : F) * (e_ord j p : F)) *
            (D_rat (algebraMap F[X] (RatFunc F) p) / algebraMap F[X] (RatFunc F) p) := by
    intro j
    have hprod_ne : ∏ p ∈ T, (algebraMap F[X] (RatFunc F) p) ^ (e_ord j p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp ↦
        zpow_ne_zero _ (RatFunc.algebraMap_ne_zero (hT p hp).2.ne_zero)
    have hu_ne : algebraMap F (RatFunc F) (u j) ≠ 0 := (_root_.map_ne_zero _).mpr (hu j)
    conv_lhs => rw [hw'_eq j]
    rw [log_deriv_mul D_rat hu_ne hprod_ne,
      log_deriv_finset_prod D_rat T (fun p ↦ (algebraMap F[X] (RatFunc F) p) ^ (e_ord j p))
        (fun p hp ↦ zpow_ne_zero _ (RatFunc.algebraMap_ne_zero (hT p hp).2.ne_zero))]
    have hDu : D_rat (algebraMap F (RatFunc F) (u j)) / algebraMap F (RatFunc F) (u j) =
        algebraMap F (RatFunc F) (D_F (u j) / u j) := by
      rw [hD_C, map_div₀]
    have hTp : ∀ p ∈ T,
        D_rat ((algebraMap F[X] (RatFunc F) p) ^ (e_ord j p)) /
          (algebraMap F[X] (RatFunc F) p) ^ (e_ord j p) =
          algebraMap F (RatFunc F) (e_ord j p : F) *
            (D_rat (algebraMap F[X] (RatFunc F) p) / algebraMap F[X] (RatFunc F) p) := by
      intro p hp
      rw [log_deriv_zpow D_rat (RatFunc.algebraMap_ne_zero (hT p hp).2.ne_zero),
        _root_.map_intCast]
    rw [hDu, Finset.sum_congr rfl hTp, mul_add, ← map_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← mul_assoc, ← map_mul]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_comm, ← map_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_mul, ← map_sum]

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

end RatFuncHelpers

/-! ### Single-step logarithmic and exponential Liouville descent -/

section TranscendentalDescent

/-- Single-step logarithmic Liouville descent: in characteristic zero with
`[IsAlgClosed D_F.constantSubfield]`, if `E = F(t)` is generated by a logarithmic element
`D_E t = u₀⁻¹ * D_F u₀` and `(E, D_E)` introduces no new constants over `(F, D_F)`, then any
elementary integrability identity `algebraMap F E f = D_E g + ∑ j, c_j * (D_E w_j / w_j)` in `E`
descends to an elementary integrability identity for `f` in `F`. -/
theorem descent_logarithmic {k F E : Type*} [CommRing k] [Field F] [Field E] [CharZero F]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    {D_F : Derivation k F F} {D_E : Derivation k E E}
    (h_ext : ∀ f : F, D_E (algebraMap F E f) = algebraMap F E (D_F f))
    [IsAlgClosed D_F.constantSubfield]
    (h_nnc : HasNoNewConstants D_F D_E) {t : E} (hgen : F⟮t⟯ = ⊤)
    (ht : IsLogarithmicElemOver F D_F D_E t) {f : F} {g : E} {s : ℕ}
    {c : Fin s → D_E.constantSubfield} {w : Fin s → E} (hw : ∀ j, w j ≠ 0)
    (hg : algebraMap F E f = D_E g + ∑ j : Fin s, (c j : E) * (D_E (w j) / w j)) :
    ∃ (v : F) (n : ℕ) (c' : Fin n → D_F.constantSubfield) (u : Fin n → F),
      (∀ i, u i ≠ 0) ∧ f = D_F v + ∑ i : Fin n, (c' i : F) * (D_F (u i) / u i) := by
  classical
  by_cases halg : IsAlgebraic F t
  · have : FiniteDimensional F F⟮t⟯ :=
      IntermediateField.adjoin.finiteDimensional halg.isIntegral
    have : FiniteDimensional F E :=
      Module.Finite.equiv
        ((IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv).toLinearEquiv
    exact descent_algebraic h_ext hw hg
  · have htrans : Transcendental F t := halg
    obtain ⟨u₀, hu₀, hDt⟩ := ht
    let a₀ : F := u₀⁻¹ * D_F u₀
    let e := ratFuncEquivOfSimpleGen hgen htrans
    let D_rat : Derivation k (RatFunc F) (RatFunc F) := primRatFuncDerivation D_F a₀
    have hD_X : e (D_rat RatFunc.X) = D_E t := by
      dsimp only [D_rat]
      rw [primRatFuncDerivation_X, e.commutes, hDt]
    obtain ⟨he_der, c₀, g', w', hw', hg'⟩ := ratFunc_transport_of_nnc h_ext h_nnc hgen htrans
      D_rat (primRatFuncDerivation_extends D_F a₀) hD_X hw hg
    have ha₀ : ∀ r : F, D_F r ≠ a₀ := by
      intro r hr
      let z : RatFunc F := RatFunc.X - RatFunc.C r
      have hz_const : e z ∈ D_E.constantSubring := by
        rw [mem_constantSubring_iff, ← he_der]
        have hDz : D_rat z = 0 := by
          dsimp only [D_rat, z]
          rw [map_sub, primRatFuncDerivation_X, primRatFuncDerivation_C,
            ← RatFunc.algebraMap_eq_C, hr, sub_self]
        rw [hDz, map_zero]
      obtain ⟨c₁, _, hc₁⟩ := h_nnc (e z) hz_const
      have hz_eq : z = algebraMap F (RatFunc F) c₁ := by
        apply e.injective; rw [e.commutes, hc₁]
      have hX_eq : (RatFunc.X : RatFunc F) = RatFunc.C (c₁ + r) := by
        rw [map_add, ← RatFunc.algebraMap_eq_C, ← hz_eq, RatFunc.algebraMap_eq_C]
        ring
      have hdeg := congrArg RatFunc.intDegree hX_eq
      rw [RatFunc.intDegree_X, RatFunc.intDegree_C] at hdeg
      omega
    let D_poly : Derivation k F[X] F[X] := primPolyDerivation D_F a₀
    have hp_ndvd : ∀ p : F[X], p.Monic → Irreducible p → D_poly p ≠ 0 ∧ ¬ p ∣ D_poly p := by
      intro p hp_monic hp_irr
      have hp_deg : 0 < p.natDegree := hp_irr.natDegree_pos
      have hne : D_poly p ≠ 0 := by
        intro h0
        have hconst := ((primPoly_tfae D_F a₀).out 2 3).mp ha₀
        obtain ⟨c₁, _, hc₁⟩ := hconst p (mem_constantSubring_iff.mpr h0)
        have hd0 : p.natDegree = 0 := by rw [← hc₁, Polynomial.natDegree_C]
        omega
      have hlt : (D_poly p).natDegree < p.natDegree := by
        refine Nat.lt_of_le_of_lt (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_)
          (Nat.pred_lt hp_deg.ne')
        rw [Nat.pred_eq_sub_one] at hm
        have hm_ge : p.natDegree ≤ m := by omega
        dsimp only [D_poly]
        rw [coeff_primPolyDerivation]
        rcases eq_or_lt_of_le hm_ge with rfl | hgt
        · rw [show p.coeff p.natDegree = 1 from hp_monic.leadingCoeff, D_F.map_one_eq_zero,
            Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), mul_zero, zero_add]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, zero_add]
      exact ⟨hne, fun hdvd ↦ not_lt_of_ge (Polynomial.natDegree_le_of_dvd hdvd hne) hlt⟩
    have hg'_poly : ∃ g_poly : F[X], algebraMap F[X] (RatFunc F) g_poly = g' := by
      rw [← TauCeti.Place.forall_ord_adicOfIrreducible_nonneg_iff]
      intro q hq
      let p : F[X] := normalize q
      have hp_monic : p.Monic := Polynomial.monic_normalize hq.ne_zero
      have hp_irr : Irreducible p := (associated_normalize q).irreducible hq
      have hP_eq : TauCeti.Place.adicOfIrreducible hq = TauCeti.Place.adicOfIrreducible hp_irr :=
        (TauCeti.Place.adicOfIrreducible_eq_adicOfIrreducible_iff hq hp_irr).mpr
          (associated_normalize q)
      rw [hP_eq]
      exact (ord_nonneg_and_sum_eq_zero_of_not_dvd hp_irr (hp_ndvd p hp_monic hp_irr).1
        (hp_ndvd p hp_monic hp_irr).2 (by rw [TauCeti.Place.ord_algebraMap]) hw' hg').1
    obtain ⟨g_poly, hg_poly⟩ := hg'_poly
    obtain ⟨T, u, e_ord, hT, hu, hord_w', hsum_decomp⟩ :=
      sum_log_deriv_ratFunc_decomp (primRatFuncDerivation_extends D_F a₀) c₀ hw'
    have hsum_ord_zero : ∀ p ∈ T, ∑ j : Fin s, (c₀ j : F) * (e_ord j p : F) = 0 := by
      intro p hpT
      have hmp := hT p hpT
      have hres := (ord_nonneg_and_sum_eq_zero_of_not_dvd hmp.2 (hp_ndvd p hmp.1 hmp.2).1
        (hp_ndvd p hmp.1 hmp.2).2 (by rw [TauCeti.Place.ord_algebraMap]) hw' hg').2
      have hcongr : ∑ j : Fin s, (c₀ j : F) * (e_ord j p : F) =
          ∑ j : Fin s, (c₀ j : F) * ((TauCeti.Place.adicOfIrreducible hmp.2).ord (w' j) : F) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hord_w' j p hmp.2 hpT]
      exact hcongr.trans hres
    have hsum_w' : ∑ j : Fin s, algebraMap F (RatFunc F) (c₀ j : F) * (D_rat (w' j) / w' j) =
        algebraMap F (RatFunc F) (∑ j : Fin s, (c₀ j : F) * (D_F (u j) / u j)) := by
      have hT0 : ∑ p ∈ T,
          algebraMap F (RatFunc F) (∑ j : Fin s, (c₀ j : F) * (e_ord j p : F)) *
            (D_rat (algebraMap F[X] (RatFunc F) p) / algebraMap F[X] (RatFunc F) p) = 0 :=
        Finset.sum_eq_zero fun p hpT ↦ by rw [hsum_ord_zero p hpT, map_zero, zero_mul]
      rw [hsum_decomp, hT0, add_zero]
    let f₀ : F := f - ∑ j : Fin s, (c₀ j : F) * (D_F (u j) / u j)
    have hpoly_eq : D_poly g_poly = Polynomial.C f₀ := by
      have hrw : algebraMap F (RatFunc F) f₀ = D_rat g' := by
        dsimp only [f₀]
        rw [map_sub]
        linear_combination hg' + hsum_w'
      have h1 : algebraMap F[X] (RatFunc F) (D_poly g_poly) = D_rat g' := by
        rw [← hg_poly]; exact (primRatFuncDerivation_algebraMap D_F a₀ g_poly).symm
      rw [IsScalarTower.algebraMap_apply F F[X] (RatFunc F), Polynomial.algebraMap_eq, ← h1] at hrw
      exact (IsFractionRing.injective F[X] (RatFunc F) hrw).symm
    have hdeg_le : g_poly.natDegree ≤ 1 := by
      by_contra hgt
      have hd_ge : 2 ≤ g_poly.natDegree := by omega
      let d := g_poly.natDegree
      have hlc_ne : g_poly.coeff d ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr
          (Polynomial.ne_zero_of_natDegree_gt (Nat.lt_of_lt_of_le (by omega : 0 < 2) hd_ge))
      have hcd := congrArg (fun q : F[X] ↦ q.coeff d) hpoly_eq
      rw [coeff_primPolyDerivation,
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self d), mul_zero, add_zero,
        Polynomial.coeff_C_of_ne_zero (show d ≠ 0 by omega)] at hcd
      have hcd1 := congrArg (fun q : F[X] ↦ q.coeff (d - 1)) hpoly_eq
      rw [coeff_primPolyDerivation, show d - 1 + 1 = d by omega,
        Polynomial.coeff_C_of_ne_zero (show d - 1 ≠ 0 by omega)] at hcd1
      have hdlc0 : D_F ((d : F) * g_poly.coeff d) = 0 := by
        rw [D_F.leibniz, D_F.map_natCast, hcd, smul_zero, smul_zero, add_zero]
      have hd_ne : (d : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      refine ha₀ (-g_poly.coeff (d - 1) / ((d : F) * g_poly.coeff d)) ?_
      rw [D_F.leibniz_div_const _ _ hdlc0, map_neg, smul_eq_mul,
        show D_F (g_poly.coeff (d - 1)) = -a₀ * (d : F) * g_poly.coeff d by
          linear_combination hcd1]
      field_simp [hd_ne, hlc_ne]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdeg_le with hd0 | hd1
    · have hf₀ : D_F (g_poly.coeff 0) = f₀ := by
        have h0 := congrArg (fun q : F[X] ↦ q.coeff 0) hpoly_eq
        rw [coeff_primPolyDerivation,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g_poly.natDegree < 1),
          mul_zero, add_zero, Polynomial.coeff_C_zero] at h0
        exact h0
      refine ⟨g_poly.coeff 0, s, c₀, u, hu, ?_⟩
      linear_combination -hf₀
    · have hc1 : D_F (g_poly.coeff 1) = 0 := by
        have h1 := congrArg (fun q : F[X] ↦ q.coeff 1) hpoly_eq
        rw [coeff_primPolyDerivation,
          Polynomial.coeff_eq_zero_of_natDegree_lt (show g_poly.natDegree < 2 by omega),
          mul_zero, add_zero, Polynomial.coeff_C_of_ne_zero one_ne_zero] at h1
        exact h1
      have hc0 : D_F (g_poly.coeff 0) + a₀ * g_poly.coeff 1 = f₀ := by
        have h0 := congrArg (fun q : F[X] ↦ q.coeff 0) hpoly_eq
        simpa [D_poly] using h0
      let c_lead : D_F.constantSubfield := ⟨g_poly.coeff 1, mem_constantSubfield_iff.mpr hc1⟩
      refine ⟨g_poly.coeff 0, s + 1, Fin.cases c_lead c₀, Fin.cases u₀ u, Fin.cases hu₀ hu, ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ, c_lead]
      have ha₀_div : u₀⁻¹ * D_F u₀ = D_F u₀ / u₀ := (div_eq_inv_mul _ _).symm
      linear_combination -hc0 + g_poly.coeff 1 * ha₀_div

/-- Single-step exponential Liouville descent: in characteristic zero with
`[IsAlgClosed D_F.constantSubfield]`, if `E = F(t)` is generated by an exponential element
`t⁻¹ * D_E t = D_F u₀` and `(E, D_E)` introduces no new constants over `(F, D_F)`, then any
elementary integrability identity `algebraMap F E f = D_E g + ∑ j, c_j * (D_E w_j / w_j)` in `E`
descends to an elementary integrability identity for `f` in `F`. -/
theorem descent_exponential {k F E : Type*} [CommRing k] [Field F] [Field E] [CharZero F]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    {D_F : Derivation k F F} {D_E : Derivation k E E}
    (h_ext : ∀ f : F, D_E (algebraMap F E f) = algebraMap F E (D_F f))
    [IsAlgClosed D_F.constantSubfield]
    (h_nnc : HasNoNewConstants D_F D_E) {t : E} (hgen : F⟮t⟯ = ⊤)
    (ht : IsExponentialOfDerivOver F D_F D_E t) {f : F} {g : E} {s : ℕ}
    {c : Fin s → D_E.constantSubfield} {w : Fin s → E} (hw : ∀ j, w j ≠ 0)
    (hg : algebraMap F E f = D_E g + ∑ j : Fin s, (c j : E) * (D_E (w j) / w j)) :
    ∃ (v : F) (n : ℕ) (c' : Fin n → D_F.constantSubfield) (u : Fin n → F),
      (∀ i, u i ≠ 0) ∧ f = D_F v + ∑ i : Fin n, (c' i : F) * (D_F (u i) / u i) := by
  classical
  by_cases halg : IsAlgebraic F t
  · have : FiniteDimensional F F⟮t⟯ :=
      IntermediateField.adjoin.finiteDimensional halg.isIntegral
    have : FiniteDimensional F E :=
      Module.Finite.equiv
        ((IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv).toLinearEquiv
    exact descent_algebraic h_ext hw hg
  · have htrans : Transcendental F t := halg
    obtain ⟨ht0, u₀, hDt_inv⟩ := ht
    let a₀ : F := D_F u₀
    have hDt : D_E t = algebraMap F E a₀ * t := by
      calc D_E t = t * (t⁻¹ * D_E t) := by rw [← mul_assoc, mul_inv_cancel₀ ht0, one_mul]
        _ = algebraMap F E a₀ * t := by rw [hDt_inv, mul_comm]
    let e := ratFuncEquivOfSimpleGen hgen htrans
    let D_rat : Derivation k (RatFunc F) (RatFunc F) := expRatFuncDerivation D_F a₀
    have hD_X : e (D_rat RatFunc.X) = D_E t := by
      dsimp only [D_rat]
      rw [expRatFuncDerivation_X, map_mul, e.commutes, ratFuncEquivOfSimpleGen_X, hDt]
    obtain ⟨he_der, c₀, g', w', hw', hg'⟩ := ratFunc_transport_of_nnc h_ext h_nnc hgen htrans
      D_rat (expRatFuncDerivation_extends D_F a₀) hD_X hw hg
    have ha₀ : ∀ m : ℕ, 1 ≤ m → ∀ r : F, r ≠ 0 → D_F r + (m : F) * a₀ * r ≠ 0 := by
      intro m hm r hr hzero
      let z : RatFunc F := algebraMap F (RatFunc F) r * RatFunc.X ^ m
      have hz_const : e z ∈ D_E.constantSubring := by
        rw [mem_constantSubring_iff, ← he_der]
        have hDz : D_rat z = 0 := by
          dsimp only [D_rat, z]
          rw [Derivation.leibniz, expRatFuncDerivation_extends, Derivation.leibniz_pow,
            expRatFuncDerivation_X, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
          have hpow : (m : RatFunc F) * (RatFunc.X ^ (m - 1) *
              (algebraMap F (RatFunc F) a₀ * RatFunc.X)) =
              algebraMap F (RatFunc F) ((m : F) * a₀) * RatFunc.X ^ m := by
            have hm1 : RatFunc.X ^ (m - 1) * (RatFunc.X : RatFunc F) = RatFunc.X ^ m := by
              rw [← pow_succ, show m - 1 + 1 = m by omega]
            rw [map_mul, _root_.map_natCast]
            calc (m : RatFunc F) * (RatFunc.X ^ (m - 1) *
                    (algebraMap F (RatFunc F) a₀ * RatFunc.X))
                = (m : RatFunc F) * algebraMap F (RatFunc F) a₀ *
                    (RatFunc.X ^ (m - 1) * RatFunc.X) := by ring
              _ = (m : RatFunc F) * algebraMap F (RatFunc F) a₀ * RatFunc.X ^ m := by rw [hm1]
          rw [hpow, smul_eq_mul]
          have hsum : algebraMap F (RatFunc F) r *
              (algebraMap F (RatFunc F) ((m : F) * a₀) * RatFunc.X ^ m) +
              RatFunc.X ^ m * algebraMap F (RatFunc F) (D_F r) =
              algebraMap F (RatFunc F) (D_F r + (m : F) * a₀ * r) * RatFunc.X ^ m := by
            rw [map_add, map_mul, map_mul, map_mul, _root_.map_natCast]; ring
          rw [hsum, hzero, map_zero, zero_mul]
        rw [hDz, map_zero]
      obtain ⟨c₁, _, hc₁⟩ := h_nnc (e z) hz_const
      have hz_eq : z = algebraMap F (RatFunc F) c₁ := by
        apply e.injective; rw [e.commutes, hc₁]
      have hord := congrArg (TauCeti.Place.adicOfIrreducible Polynomial.irreducible_X).ord hz_eq
      rw [TauCeti.Place.ord_algebraMap,
        (TauCeti.Place.adicOfIrreducible Polynomial.irreducible_X).ord_mul
          ((_root_.map_ne_zero _).mpr hr) (pow_ne_zero m RatFunc.X_ne_zero),
        TauCeti.Place.ord_algebraMap, zero_add,
        (TauCeti.Place.adicOfIrreducible Polynomial.irreducible_X).ord_pow,
        TauCeti.Place.ord_adicOfIrreducible_X_self, mul_one] at hord
      omega
    have hp_ndvd : ∀ {p : F[X]}, p.Monic → Irreducible p → p ≠ Polynomial.X →
        expPolyDerivation D_F a₀ p ≠ 0 ∧ ¬ p ∣ expPolyDerivation D_F a₀ p :=
      fun hm hi hx ↦ expPoly_not_dvd ha₀ hm hi hx
    have hg'_laur : ∃ g_laur : F[T;T⁻¹], laurentToRatFunc F g_laur = g' := by
      by_cases hg0 : g' = 0
      · exact ⟨0, by rw [map_zero, hg0]⟩
      let m₀ : ℕ := Int.toNat
        (-(TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X (R := F))).ord g')
      have hpoly_mul : ∃ g_poly : F[X],
          algebraMap F[X] (RatFunc F) g_poly = RatFunc.X ^ m₀ * g' := by
        rw [← TauCeti.Place.forall_ord_adicOfIrreducible_nonneg_iff]
        intro q hq
        let P := TauCeti.Place.adicOfIrreducible hq
        rw [P.ord_mul (pow_ne_zero m₀ RatFunc.X_ne_zero) hg0, P.ord_pow]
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
          exact (ord_nonneg_and_sum_eq_zero_of_not_dvd hp_irr (hp_ndvd hp_monic hp_irr hpX).1
            (hp_ndvd hp_monic hp_irr hpX).2
            (by rw [TauCeti.Place.ord_algebraMap]) hw' hg').1
      obtain ⟨g_poly, hg_poly⟩ := hpoly_mul
      refine ⟨LaurentPolynomial.T (-(m₀ : ℤ)) * Polynomial.toLaurent g_poly, ?_⟩
      rw [map_mul, laurentToRatFunc_T, laurentToRatFunc_toLaurent, hg_poly, ← mul_assoc,
        ← zpow_natCast, ← zpow_add₀ RatFunc.X_ne_zero, neg_add_cancel, zpow_zero, one_mul]
    obtain ⟨g_laur, hg_laur⟩ := hg'_laur
    obtain ⟨T, u, e_ord, hT, hu, hord_w', hsum_decomp⟩ :=
      sum_log_deriv_ratFunc_decomp (expRatFuncDerivation_extends D_F a₀) c₀ hw'
    have hsum_ord_zero : ∀ p ∈ T, p ≠ Polynomial.X →
        ∑ j : Fin s, (c₀ j : F) * (e_ord j p : F) = 0 := by
      intro p hpT hpX
      have hmp := hT p hpT
      have hres := (ord_nonneg_and_sum_eq_zero_of_not_dvd hmp.2 (hp_ndvd hmp.1 hmp.2 hpX).1
        (hp_ndvd hmp.1 hmp.2 hpX).2 (by rw [TauCeti.Place.ord_algebraMap]) hw' hg').2
      have hcongr : ∑ j : Fin s, (c₀ j : F) * (e_ord j p : F) =
          ∑ j : Fin s, (c₀ j : F) * ((TauCeti.Place.adicOfIrreducible hmp.2).ord (w' j) : F) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hord_w' j p hmp.2 hpT]
      exact hcongr.trans hres
    let k_X : Fin s → ℤ := fun j ↦ if Polynomial.X ∈ T then e_ord j Polynomial.X else 0
    have hX_log : D_rat (algebraMap F[X] (RatFunc F) Polynomial.X) /
        algebraMap F[X] (RatFunc F) Polynomial.X = algebraMap F (RatFunc F) a₀ := by
      dsimp only [D_rat]
      rw [RatFunc.algebraMap_X, expRatFuncDerivation_X, mul_div_cancel_right₀ _ RatFunc.X_ne_zero]
    have hsum_w' : ∑ j : Fin s, algebraMap F (RatFunc F) (c₀ j : F) * (D_rat (w' j) / w' j) =
        algebraMap F (RatFunc F) (∑ j : Fin s, (c₀ j : F) * (D_F (u j) / u j) +
          (∑ j : Fin s, (c₀ j : F) * (k_X j : F)) * a₀) := by
      rw [hsum_decomp, map_add]
      congr 1
      by_cases hXT : Polynomial.X ∈ T
      · rw [← Finset.add_sum_erase T _ hXT]
        have herase : ∑ p ∈ T.erase Polynomial.X,
            algebraMap F (RatFunc F) (∑ j : Fin s, (c₀ j : F) * (e_ord j p : F)) *
              (D_rat (algebraMap F[X] (RatFunc F) p) / algebraMap F[X] (RatFunc F) p) = 0 := by
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hp_mem := Finset.mem_erase.mp hp
          rw [hsum_ord_zero p hp_mem.2 hp_mem.1, map_zero, zero_mul]
        have hk : ∑ j : Fin s, (c₀ j : F) * (e_ord j Polynomial.X : F) =
            ∑ j : Fin s, (c₀ j : F) * (k_X j : F) :=
          Finset.sum_congr rfl fun j _ ↦ by simp [k_X, hXT]
        rw [herase, add_zero, hX_log, ← map_mul, hk]
      · have hT0 : ∑ p ∈ T,
            algebraMap F (RatFunc F) (∑ j : Fin s, (c₀ j : F) * (e_ord j p : F)) *
              (D_rat (algebraMap F[X] (RatFunc F) p) / algebraMap F[X] (RatFunc F) p) = 0 := by
          refine Finset.sum_eq_zero fun p hpT ↦ ?_
          rw [hsum_ord_zero p hpT (fun h ↦ hXT (h ▸ hpT)), map_zero, zero_mul]
        rw [hT0]; simp [k_X, hXT]
    let c_sum : F := ∑ j : Fin s, (c₀ j : F) * (k_X j : F)
    have hc_sum_const : D_F c_sum = 0 := by
      dsimp only [c_sum]
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [D_F.leibniz, mem_constantSubfield_iff.mp (c₀ j).2, D_F.map_intCast, smul_zero,
        smul_zero, add_zero]
    have hcsum_deriv : c_sum * a₀ = D_F (c_sum * u₀) := by
      rw [D_F.leibniz, hc_sum_const, smul_zero, add_zero, smul_eq_mul, mul_comm]
    let f₁ : F := f - ∑ j : Fin s, (c₀ j : F) * (D_F (u j) / u j) - D_F (c_sum * u₀)
    have hlaur_eq : expLaurentDerivation D_F a₀ g_laur = LaurentPolynomial.C f₁ := by
      apply laurentToRatFunc_injective
      rw [← expRatFuncDerivation_laurentToRatFunc, hg_laur, laurentToRatFunc_C]
      change D_rat g' = algebraMap F (RatFunc F) f₁
      rw [show f₁ = f - (∑ j : Fin s, (c₀ j : F) * (D_F (u j) / u j) + c_sum * a₀) by
        dsimp only [f₁]; linear_combination hcsum_deriv]
      rw [map_sub]
      dsimp only [c_sum]
      linear_combination -hg' - hsum_w'
    have hcoeff0 : D_F (g_laur.coeff 0) = f₁ := by
      have h0 := congrArg (fun p : F[T;T⁻¹] ↦ p.coeff 0) hlaur_eq
      simpa using h0
    refine ⟨g_laur.coeff 0 + c_sum * u₀, s, c₀, u, hu, ?_⟩
    rw [map_add]
    linear_combination -hcoeff0

end TranscendentalDescent

end Derivation
