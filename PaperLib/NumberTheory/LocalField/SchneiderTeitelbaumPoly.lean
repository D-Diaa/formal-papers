module

public import PaperLib.NumberTheory.LocalField.HondaQuadraticModule
public import Mathlib.Algebra.Order.AddGroupWithTop
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.PadicVal.Defs
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Schneider--Teitelbaum Polynomials and Disc Taylor Expansions

This module defines the Schneider--Teitelbaum polynomials $P_n(X) \in K[X]$ attached to the
height-$2$ Honda formal group law $F_{p, 2}$ over a characteristic-zero field $K$ via
$\exp(X \log_{F_{p, 2}}(Z)) = \sum_{n \ge 0} P_n(X) Z^n$, proves their base-change, low-degree
($n < p^2$ and $n = p^2$), and binomial addition/scalar-multiplication identities, and constructs
the multi-index disc Taylor expansion polynomial $P_n((a + p^N y) \Omega)$ over $\mathbb{C}_p$.

## Main declarations

* `LubinTate.stGeneratingSeries`, `LubinTate.schneiderTeitelbaumPoly`,
  `LubinTate.map_schneiderTeitelbaumPoly`, `LubinTate.aeval_schneiderTeitelbaumPoly`,
  `LubinTate.eval_schneiderTeitelbaumPoly`, `LubinTate.schneiderTeitelbaumPoly_of_lt_sq`,
  `LubinTate.schneiderTeitelbaumPoly_sq`, `LubinTate.aeval_add_schneiderTeitelbaumPoly`,
  `LubinTate.aeval_nsmul_schneiderTeitelbaumPoly`
* `LubinTate.stMultiIndexSet`, `LubinTate.mem_stMultiIndexSet_iff`,
  `LubinTate.stDiscExpansionPoly`, `LubinTate.aeval_stDiscExpansionPoly`,
  `LubinTate.coeff_stDiscExpansionPoly`
-/

public section

namespace LubinTate

/-! ### 1. Power-series substitution helpers -/

section SubstHelpers

private lemma powerSeries_map_subst {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {a : PowerSeries R} (ha : PowerSeries.constantCoeff a = 0) (f : PowerSeries R) :
    PowerSeries.map φ (f.subst a) = (PowerSeries.map φ f).subst (PowerSeries.map φ a) := by
  ext n
  have ha' : PowerSeries.constantCoeff (PowerSeries.map φ a) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, ha, map_zero]
  rw [PowerSeries.coeff_map φ n (f.subst a), PowerSeries.coeff_subst_eq_sum_range f ha n,
    PowerSeries.coeff_subst_eq_sum_range (PowerSeries.map φ f) ha' n, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_map, smul_eq_mul, smul_eq_mul, map_mul, ← map_pow, PowerSeries.coeff_map]

private lemma constantCoeff_smul_log (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A]
    [Algebra ℚ A] (c : A) :
    PowerSeries.constantCoeff (c • (hondaQuadFormalGroup p A).log) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_smul,
    PowerSeries.coeff_zero_eq_constantCoeff, FormalGroup.constantCoeff_log, smul_zero]

private lemma exp_subst_add {A : Type*} [CommRing A] [Algebra ℚ A]
    {u v : PowerSeries A} (hu : PowerSeries.constantCoeff u = 0)
    (hv : PowerSeries.constantCoeff v = 0) :
    PowerSeries.subst (u + v) (PowerSeries.exp A) =
      PowerSeries.subst u (PowerSeries.exp A) * PowerSeries.subst v (PowerSeries.exp A) := by
  have hu' : PowerSeries.HasSubst u := .of_constantCoeff_zero' hu
  have hv' : PowerSeries.HasSubst v := .of_constantCoeff_zero' hv
  have huv : PowerSeries.HasSubst (u + v) := .add hu' hv'
  have hp := PowerSeries.hasSubst_pair hu hv
  have hhom := (FormalGroup.𝔾ₘ (R := A)).expHom.hom_subst hp
  have hga : MvPowerSeries.subst ![u, v] (FormalGroup.𝔾ₐ (R := A)).toPowerSeries = u + v := by
    simp [FormalGroup.𝔾ₐ_toPowerSeries, MvPowerSeries.subst_add hp, MvPowerSeries.subst_X hp]
  have hgm : MvPowerSeries.subst
      (fun i ↦ PowerSeries.subst (![u, v] i) (FormalGroup.𝔾ₘ (R := A)).exp)
      (FormalGroup.𝔾ₘ (R := A)).toPowerSeries =
      PowerSeries.subst u (FormalGroup.𝔾ₘ (R := A)).exp +
      PowerSeries.subst v (FormalGroup.𝔾ₘ (R := A)).exp +
      PowerSeries.subst u (FormalGroup.𝔾ₘ (R := A)).exp *
      PowerSeries.subst v (FormalGroup.𝔾ₘ (R := A)).exp := by
    have hq : MvPowerSeries.HasSubst (fun i : Fin 2 ↦
        PowerSeries.subst (![u, v] i) (FormalGroup.𝔾ₘ (R := A)).exp) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
        fin_cases i
        · exact PowerSeries.constantCoeff_subst_eq_zero hu _
            (FormalGroup.𝔾ₘ (R := A)).constantCoeff_exp
        · exact PowerSeries.constantCoeff_subst_eq_zero hv _
            (FormalGroup.𝔾ₘ (R := A)).constantCoeff_exp
    rw [FormalGroup.𝔾ₘ_toPowerSeries, MvPowerSeries.subst_add hq, MvPowerSeries.subst_add hq,
      MvPowerSeries.subst_mul hq, MvPowerSeries.subst_X hq, MvPowerSeries.subst_X hq]; rfl
  rw [FormalGroup.expHom_toPowerSeries, hga, hgm] at hhom
  have hexp_eq : PowerSeries.exp A = (FormalGroup.𝔾ₘ (R := A)).exp + 1 :=
    sub_eq_iff_eq_add.mp (FormalGroup.exp_𝔾ₘ (R := A)).symm
  rw [hexp_eq, PowerSeries.subst_add huv, PowerSeries.subst_add hu', PowerSeries.subst_add hv',
    hhom]; simp only [PowerSeries.subst_one]; ring

private lemma exp_subst_finset_sum {A : Type*} [CommRing A] [Algebra ℚ A] {ι : Type*}
    (s : Finset ι) (f : ι → PowerSeries A)
    (hf : ∀ i ∈ s, PowerSeries.constantCoeff (f i) = 0) :
    PowerSeries.subst (∑ i ∈ s, f i) (PowerSeries.exp A) =
      ∏ i ∈ s, PowerSeries.subst (f i) (PowerSeries.exp A) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    rw [PowerSeries.subst_zero_eq_C_constantCoeff, PowerSeries.constantCoeff_exp, map_one]; rfl
  | insert a s ha ih =>
    have hs0 : PowerSeries.constantCoeff (∑ i ∈ s, f i) = 0 :=
      (map_sum _ _ _).trans (Finset.sum_eq_zero fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      exp_subst_add (hf a (Finset.mem_insert_self a s)) hs0,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma exp_subst_smul_X_pow {K : Type*} [Field K] [CharZero K]
    (α : K) {q : ℕ} (hq : q ≠ 0) (d : ℕ) :
    PowerSeries.coeff d (PowerSeries.subst (α • PowerSeries.X ^ q) (PowerSeries.exp K)) =
      if q ∣ d then α ^ (d / q) * ((d / q).factorial : K)⁻¹ else 0 := by
  have h0 : PowerSeries.constantCoeff (α • (PowerSeries.X ^ q : PowerSeries K)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow,
      ite_eq_right (Ne.symm hq), smul_zero]
  rw [PowerSeries.coeff_subst_eq_sum_range (PowerSeries.exp K) h0 d]
  simp_rw [smul_pow, PowerSeries.coeff_smul, ← pow_mul, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_exp, one_div]
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hq), Finset.sum_eq_single k]
    · rw [ite_eq_left rfl, smul_eq_mul, smul_eq_mul, mul_one, eq_ratCast, Rat.cast_inv,
        Rat.cast_natCast, mul_comm]
    · intro j _ hj
      have hne : q * k ≠ q * j := fun h ↦ hj (mul_left_cancel₀ hq h.symm)
      rw [ite_eq_right hne, smul_zero, smul_zero]
    · intro hk; exfalso; rw [Finset.mem_range] at hk
      have : k ≤ k * q := Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hq); linarith
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : d ≠ q * j := fun h ↦ hdvd ⟨j, h⟩
    rw [ite_eq_right hne, smul_zero, smul_zero]

end SubstHelpers

/-! ### 2. Schneider--Teitelbaum polynomials -/

section PolynomialDef

/-- Generating series `exp(X * log_{F_{p,2}}(Z))` over `Polynomial K` for the
Schneider--Teitelbaum polynomials. -/
@[expose] noncomputable def stGeneratingSeries (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [CharZero K] : PowerSeries (Polynomial K) :=
  PowerSeries.subst
    (PowerSeries.C (Polynomial.X : Polynomial K) *
      PowerSeries.map Polynomial.C (hondaQuadFormalGroup p K).log)
    (PowerSeries.exp (Polynomial K))

/-- Definitional unfolding of `LubinTate.stGeneratingSeries`. -/
theorem stGeneratingSeries_def (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [CharZero K] :
    stGeneratingSeries p K =
      PowerSeries.subst
        (PowerSeries.C (Polynomial.X : Polynomial K) *
          PowerSeries.map Polynomial.C (hondaQuadFormalGroup p K).log)
        (PowerSeries.exp (Polynomial K)) := rfl

/-- The `n`-th Schneider--Teitelbaum polynomial `P_n(X) ∈ K[X]` attached to
`hondaQuadFormalGroup p K`. -/
@[expose] noncomputable def schneiderTeitelbaumPoly (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [CharZero K] (n : ℕ) : Polynomial K :=
  PowerSeries.coeff n (stGeneratingSeries p K)

/-- Definitional unfolding of `LubinTate.schneiderTeitelbaumPoly`. -/
theorem schneiderTeitelbaumPoly_def (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    schneiderTeitelbaumPoly p K n = PowerSeries.coeff n (stGeneratingSeries p K) := rfl

private lemma constantCoeff_stArg (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [CharZero K] :
    PowerSeries.constantCoeff
      (PowerSeries.C (Polynomial.X : Polynomial K) *
        PowerSeries.map Polynomial.C (hondaQuadFormalGroup p K).log) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    FormalGroup.constantCoeff_log, map_zero, mul_zero]

/-- Base change of `schneiderTeitelbaumPoly p K n` along a ring homomorphism `φ : K →+* L`
equals `schneiderTeitelbaumPoly p L n`. -/
@[simp, grind =]
theorem map_schneiderTeitelbaumPoly (p : ℕ) [Fact p.Prime] {K L : Type*} [Field K] [CharZero K]
    [Field L] [CharZero L] (φ : K →+* L) (n : ℕ) :
    (schneiderTeitelbaumPoly p K n).map φ = schneiderTeitelbaumPoly p L n := by
  rw [schneiderTeitelbaumPoly_def, schneiderTeitelbaumPoly_def]
  change (Polynomial.mapRingHom φ) (PowerSeries.coeff n (stGeneratingSeries p K)) = _
  rw [← PowerSeries.coeff_map, stGeneratingSeries_def, stGeneratingSeries_def,
    powerSeries_map_subst (Polynomial.mapRingHom φ) (constantCoeff_stArg p K), PowerSeries.map_exp]
  congr 2
  rw [map_mul, PowerSeries.map_C, Polynomial.coe_mapRingHom, Polynomial.map_X]
  congr 1; refine PowerSeries.ext fun m ↦ ?_
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map]
  simp only [Polynomial.coe_mapRingHom, Polynomial.map_C]
  rw [← PowerSeries.coeff_map, FormalGroup.map_log, map_hondaQuadFormalGroup]

/-- Applying `Polynomial.aeval x` to `stGeneratingSeries p K` yields
`exp(x * log_{F_{p,2}}(Z))` over `L`. -/
theorem map_aeval_stGeneratingSeries (p : ℕ) [Fact p.Prime] {K L : Type*} [Field K] [CharZero K]
    [Field L] [CharZero L] [Algebra K L] (x : L) :
    (stGeneratingSeries p K).map (Polynomial.aeval x).toRingHom =
      PowerSeries.subst (x • (hondaQuadFormalGroup p L).log) (PowerSeries.exp L) := by
  rw [stGeneratingSeries_def,
    powerSeries_map_subst (Polynomial.aeval x).toRingHom (constantCoeff_stArg p K),
    PowerSeries.map_exp]
  congr 1
  rw [map_mul, PowerSeries.map_C]
  change PowerSeries.C (Polynomial.aeval x Polynomial.X) *
    PowerSeries.map (Polynomial.aeval x).toRingHom
      (PowerSeries.map Polynomial.C (hondaQuadFormalGroup p K).log) = _
  rw [Polynomial.aeval_X, ← PowerSeries.algebraMap_eq, ← Algebra.smul_def]
  congr 1; refine PowerSeries.ext fun m ↦ ?_
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
  change Polynomial.aeval x (Polynomial.C (PowerSeries.coeff m (hondaQuadFormalGroup p K).log)) = _
  rw [Polynomial.aeval_C, ← PowerSeries.coeff_map, FormalGroup.map_log, map_hondaQuadFormalGroup]

/-- Evaluating `schneiderTeitelbaumPoly p K n` at `x : L` extracts the `n`-th coefficient of
`exp(x * log_{F_{p,2}}(Z))`. -/
theorem aeval_schneiderTeitelbaumPoly (p : ℕ) [Fact p.Prime] {K L : Type*} [Field K] [CharZero K]
    [Field L] [CharZero L] [Algebra K L] (x : L) (n : ℕ) :
    Polynomial.aeval x (schneiderTeitelbaumPoly p K n) =
      PowerSeries.coeff n
        (PowerSeries.subst (x • (hondaQuadFormalGroup p L).log) (PowerSeries.exp L)) := by
  rw [schneiderTeitelbaumPoly_def]
  change PowerSeries.coeff n ((stGeneratingSeries p K).map (Polynomial.aeval x).toRingHom) = _
  rw [map_aeval_stGeneratingSeries]

/-- Evaluating `schneiderTeitelbaumPoly p K n` at `x : K` extracts the `n`-th coefficient of
`exp(x * log_{F_{p,2}}(Z))`. -/
theorem eval_schneiderTeitelbaumPoly (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [CharZero K]
    (x : K) (n : ℕ) :
    (schneiderTeitelbaumPoly p K n).eval x =
      PowerSeries.coeff n
        (PowerSeries.subst (x • (hondaQuadFormalGroup p K).log) (PowerSeries.exp K)) := by
  rw [← congr_fun (Polynomial.coe_aeval_eq_eval x) _, aeval_schneiderTeitelbaumPoly]

/-- `schneiderTeitelbaumPoly p K 0 = 1`. -/
@[simp, grind =]
theorem schneiderTeitelbaumPoly_zero (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [CharZero K] :
    schneiderTeitelbaumPoly p K 0 = 1 := by
  rw [schneiderTeitelbaumPoly_def, stGeneratingSeries_def,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact (PowerSeries.constantCoeff_subst_of_constantCoeff_zero
    (constantCoeff_stArg p K) _).trans (by simp)

/-- `schneiderTeitelbaumPoly p K 1 = Polynomial.X`. -/
@[simp, grind =]
theorem schneiderTeitelbaumPoly_one (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [CharZero K] :
    schneiderTeitelbaumPoly p K 1 = Polynomial.X := by
  rw [schneiderTeitelbaumPoly_def, stGeneratingSeries_def,
    PowerSeries.coeff_one_subst (constantCoeff_stArg p K), PowerSeries.coeff_exp,
    Algebra.algebraMap_self, RingHom.id_apply, Nat.factorial_one, Nat.cast_one, div_one, map_one,
    one_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, FormalGroup.coeff_one_log, map_one,
    mul_one]

/-- For `n < p ^ 2`, `schneiderTeitelbaumPoly p K n` coincides with `X ^ n / n!`. -/
theorem schneiderTeitelbaumPoly_of_lt_sq (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [CharZero K] {n : ℕ} (hn : n < p ^ 2) :
    schneiderTeitelbaumPoly p K n = Polynomial.C ((n.factorial : K)⁻¹) * Polynomial.X ^ n := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  let arg : PowerSeries (Polynomial K) :=
    PowerSeries.C (Polynomial.X : Polynomial K) *
      PowerSeries.map Polynomial.C (hondaQuadFormalGroup p K).log
  have harg0 : PowerSeries.constantCoeff arg = 0 := constantCoeff_stArg p K
  rw [schneiderTeitelbaumPoly_def, stGeneratingSeries_def]
  change PowerSeries.coeff n (PowerSeries.subst arg (PowerSeries.exp (Polynomial K))) = _
  rw [PowerSeries.coeff_subst_eq_sum_range _ harg0 n, Finset.sum_eq_single n]
  · have hpow : PowerSeries.coeff n (arg ^ n) = Polynomial.X ^ n := by
      clear hn; induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, PowerSeries.coeff_mul, Finset.sum_eq_single (k, 1)]
        · rw [ih]; dsimp only [arg]
          rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_map, FormalGroup.coeff_one_log, map_one,
            mul_one, pow_succ]
        · rintro ⟨a, b⟩ hab hne
          have hsum : a + b = k + 1 := Finset.mem_antidiagonal.1 hab
          rcases lt_trichotomy b 1 with hb0 | rfl | hb1
          · obtain rfl : b = 0 := Nat.lt_one_iff.1 hb0
            rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, harg0, mul_zero]
          · exact False.elim (hne (Prod.ext (Nat.add_right_cancel hsum) rfl))
          · have ha : a < k := by omega
            have hdvd : PowerSeries.X ^ k ∣ arg ^ k :=
              pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 harg0) k
            rw [(PowerSeries.X_pow_dvd_iff.1 hdvd) a ha, zero_mul]
        · simp
    rw [hpow, PowerSeries.coeff_exp, Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply,
      IsScalarTower.algebraMap_apply ℚ K (Polynomial K), ← Polynomial.C_eq_algebraMap, eq_ratCast,
      Rat.cast_div, Rat.cast_one, Rat.cast_natCast, one_div, mul_comm]
  · intro k _ hk; rcases lt_or_gt_of_ne hk with hkn | hnk
    · have hpow_eq : PowerSeries.coeff n (arg ^ k) =
          PowerSeries.coeff n
            ((PowerSeries.C (Polynomial.X : Polynomial K) * PowerSeries.X) ^ k) := by
        have hdvd : PowerSeries.X ^ (p ^ 2) ∣
            arg ^ k - (PowerSeries.C (Polynomial.X : Polynomial K) * PowerSeries.X) ^ k := by
          have h1 : PowerSeries.X ^ (p ^ 2) ∣
              arg - PowerSeries.C (Polynomial.X : Polynomial K) * PowerSeries.X := by
            rw [PowerSeries.X_pow_dvd_iff]; intro m hm; dsimp only [arg]
            rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, PowerSeries.coeff_C_mul,
              PowerSeries.coeff_X]
            rcases eq_or_ne m 1 with rfl | hm1
            · simp
            · rw [ite_eq_right hm1, mul_zero, sub_zero,
                coeff_log_hondaQuadFormalGroup_eq_zero p K (fun j hj ↦ ?_), map_zero, mul_zero]
              rcases j with _ | j
              · exact hm1 (by simpa using hj.symm)
              · have hle : p ^ 2 ≤ p ^ (2 * (j + 1)) :=
                  Nat.pow_le_pow_right hp1.pos (Nat.le_mul_of_pos_right 2 (Nat.succ_pos j))
                linarith
          exact dvd_trans h1 (sub_dvd_pow_sub_pow _ _ k)
        exact sub_eq_zero.1 ((PowerSeries.X_pow_dvd_iff.1 hdvd) n hn)
      rw [hpow_eq, mul_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
        ite_eq_right hkn.ne', mul_zero, smul_zero]
    · have hdvd : PowerSeries.X ^ k ∣ arg ^ k :=
        pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 harg0) k
      rw [(PowerSeries.X_pow_dvd_iff.1 hdvd) n hnk, smul_zero]
  · simp

/-- At degree `p ^ 2`, `schneiderTeitelbaumPoly p K (p ^ 2)` equals
`X ^ (p ^ 2) / (p ^ 2)! + p⁻¹ * X`. -/
theorem schneiderTeitelbaumPoly_sq (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [CharZero K] :
    schneiderTeitelbaumPoly p K (p ^ 2) =
      Polynomial.C (((p ^ 2).factorial : K)⁻¹) * Polynomial.X ^ (p ^ 2) +
        Polynomial.C ((p : K)⁻¹) * Polynomial.X := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp2 : 1 < p ^ 2 := Nat.one_lt_pow (by decide) hp1
  let arg : PowerSeries (Polynomial K) :=
    PowerSeries.C (Polynomial.X : Polynomial K) *
      PowerSeries.map Polynomial.C (hondaQuadFormalGroup p K).log
  let a1 : PowerSeries (Polynomial K) :=
    PowerSeries.C (Polynomial.X : Polynomial K) * PowerSeries.X
  let a2 : PowerSeries (Polynomial K) :=
    PowerSeries.C (Polynomial.C ((p : K)⁻¹) * Polynomial.X) * PowerSeries.X ^ (p ^ 2)
  let L1 : PowerSeries (Polynomial K) := a1 + a2
  have harg0 : PowerSeries.constantCoeff arg = 0 := constantCoeff_stArg p K
  have h1 : PowerSeries.X ^ (p ^ 2 + 1) ∣ arg - L1 := by
    rw [PowerSeries.X_pow_dvd_iff]; intro m hm; dsimp only [arg, L1, a1, a2]
    rw [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    rcases eq_or_ne m 1 with rfl | hm1
    · simp [hp2.ne]
    · rw [ite_eq_right hm1, mul_zero, zero_add]
      rcases eq_or_ne m (p ^ 2) with rfl | hmp2
      · have hp2_eq : p ^ 2 = p ^ (2 * 1) := by ring
        rw [ite_eq_left rfl, mul_one, hp2_eq, coeff_log_hondaQuadFormalGroup_pow_mul, pow_one,
          eq_ratCast, Rat.cast_inv, Rat.cast_natCast]; ring
      · rw [ite_eq_right hmp2, mul_zero, sub_zero,
          coeff_log_hondaQuadFormalGroup_eq_zero p K (fun j hj ↦ ?_), map_zero, mul_zero]
        rcases j with _ | _ | j
        · exact hm1 (by simpa using hj.symm)
        · exact hmp2 (by simpa using hj.symm)
        · have hle : p ^ 4 ≤ p ^ (2 * (j + 2)) := Nat.pow_le_pow_right hp1.pos (by omega)
          have hlt4 : p ^ 2 < p ^ 4 := Nat.pow_lt_pow_right hp1 (by decide)
          linarith
  rw [schneiderTeitelbaumPoly_def, stGeneratingSeries_def]
  change PowerSeries.coeff (p ^ 2) (PowerSeries.subst arg (PowerSeries.exp (Polynomial K))) = _
  rw [PowerSeries.coeff_subst_eq_sum_range _ harg0 (p ^ 2)]
  have hpow_eq : ∀ k : ℕ,
      PowerSeries.coeff (p ^ 2) (arg ^ k) = PowerSeries.coeff (p ^ 2) (L1 ^ k) :=
    fun k ↦ sub_eq_zero.1 ((PowerSeries.X_pow_dvd_iff.1
      (dvd_trans h1 (sub_dvd_pow_sub_pow _ _ k))) (p ^ 2) (Nat.lt_succ_self _))
  have hL1_coeff : ∀ k ≤ p ^ 2, PowerSeries.coeff (p ^ 2) (L1 ^ k) =
      if k = p ^ 2 then Polynomial.X ^ (p ^ 2)
      else if k = 1 then Polynomial.C ((p : K)⁻¹) * Polynomial.X else 0 := by
    intro k hk; dsimp only [L1]; rw [add_pow, map_sum]
    have hterm : ∀ j ∈ Finset.range (k + 1),
        PowerSeries.coeff (p ^ 2)
            (a1 ^ j * a2 ^ (k - j) * (k.choose j : PowerSeries (Polynomial K))) =
          if j + (k - j) * p ^ 2 = p ^ 2 then
            Polynomial.X ^ j * (Polynomial.C ((p : K)⁻¹) * Polynomial.X) ^ (k - j) *
              (k.choose j : Polynomial K)
          else 0 := by
      intro j _; dsimp only [a1, a2]
      rw [mul_pow, mul_pow, ← map_pow, ← map_pow, ← pow_mul, mul_mul_mul_comm, ← map_mul,
        ← pow_add, ← map_natCast (PowerSeries.C (R := Polynomial K)),
        mul_right_comm _ (PowerSeries.X ^ _) (PowerSeries.C _),
        ← map_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      by_cases hd : j + (k - j) * p ^ 2 = p ^ 2
      · have hd' : j + p ^ 2 * (k - j) = p ^ 2 := by linarith
        rw [ite_eq_left hd, ite_eq_left hd'.symm, mul_one]
      · have hd' : j + p ^ 2 * (k - j) ≠ p ^ 2 := fun h ↦ hd (by linarith)
        rw [ite_eq_right hd, ite_eq_right (Ne.symm hd'), mul_zero]
    rw [Finset.sum_congr rfl hterm]
    rcases eq_or_ne k (p ^ 2) with rfl | hkp2
    · rw [ite_eq_left rfl, Finset.sum_eq_single (p ^ 2)]
      · simp
      · intro j hj hjp2; rw [Finset.mem_range] at hj
        have hne : j + (p ^ 2 - j) * p ^ 2 ≠ p ^ 2 := by
          rcases eq_or_ne (p ^ 2 - j) 1 with h1 | hgt1
          · rw [h1, one_mul]; omega
          · have : 2 * p ^ 2 ≤ (p ^ 2 - j) * p ^ 2 := Nat.mul_le_mul_right _ (by omega)
            linarith
        rw [ite_eq_right hne]
      · intro hp2mem; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) hp2mem
    · rw [ite_eq_right hkp2]
      rcases eq_or_ne k 1 with rfl | hk1
      · rw [ite_eq_left rfl, Finset.sum_eq_single 0]
        · simp
        · intro j hj hj0; rw [Finset.mem_range] at hj
          obtain rfl : j = 1 := by omega
          simp [hp2.ne]
        · intro h0mem; exact absurd (Finset.mem_range.2 (by decide)) h0mem
      · rw [ite_eq_right hk1]
        refine Finset.sum_eq_zero fun j hj ↦ ?_; rw [Finset.mem_range] at hj
        have hne : j + (k - j) * p ^ 2 ≠ p ^ 2 := by
          rcases hsub : k - j with _ | _ | d
          · omega
          · omega
          · have : 2 * p ^ 2 ≤ (d + 2) * p ^ 2 := Nat.mul_le_mul_right _ (by omega)
            linarith
        rw [ite_eq_right hne]
  have hsum : ∑ k ∈ Finset.range (p ^ 2 + 1),
      PowerSeries.coeff k (PowerSeries.exp (Polynomial K)) • PowerSeries.coeff (p ^ 2) (arg ^ k) =
      PowerSeries.coeff (p ^ 2) (PowerSeries.exp (Polynomial K)) • Polynomial.X ^ (p ^ 2) +
      PowerSeries.coeff 1 (PowerSeries.exp (Polynomial K)) •
        (Polynomial.C ((p : K)⁻¹) * Polynomial.X) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 (Nat.lt_succ_self (p ^ 2))),
      hpow_eq (p ^ 2), hL1_coeff (p ^ 2) le_rfl, ite_eq_left rfl]
    congr 1; rw [Finset.sum_eq_single 1]
    · rw [hpow_eq 1, hL1_coeff 1 hp2.le, ite_eq_right hp2.ne, ite_eq_left rfl]
    · intro k hk hne1; rw [Finset.mem_erase, Finset.mem_range] at hk
      rw [hpow_eq k, hL1_coeff k (by omega), ite_eq_right hk.1, ite_eq_right hne1, smul_zero]
    · intro h1mem; exfalso; apply h1mem
      rw [Finset.mem_erase, Finset.mem_range]; exact ⟨hp2.ne, by omega⟩
  rw [hsum, PowerSeries.coeff_exp, PowerSeries.coeff_exp, Algebra.smul_def,
    Algebra.algebraMap_self, RingHom.id_apply, IsScalarTower.algebraMap_apply ℚ K (Polynomial K),
    ← Polynomial.C_eq_algebraMap, eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast,
    one_div, Nat.factorial_one, Nat.cast_one, div_one, map_one, one_smul, mul_comm]

/-- Addition law for Schneider--Teitelbaum polynomials:
`P_n(x + y) = ∑_{i=0}^n P_i(x) P_{n - i}(y)`. -/
theorem aeval_add_schneiderTeitelbaumPoly (p : ℕ) [Fact p.Prime] {K L : Type*} [Field K]
    [CharZero K] [Field L] [CharZero L] [Algebra K L] (x y : L) (n : ℕ) :
    Polynomial.aeval (x + y) (schneiderTeitelbaumPoly p K n) =
      ∑ i ∈ Finset.range (n + 1),
        Polynomial.aeval x (schneiderTeitelbaumPoly p K i) *
          Polynomial.aeval y (schneiderTeitelbaumPoly p K (n - i)) := by
  rw [aeval_schneiderTeitelbaumPoly, add_smul,
    exp_subst_add (constantCoeff_smul_log p x) (constantCoeff_smul_log p y),
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only; rw [aeval_schneiderTeitelbaumPoly, aeval_schneiderTeitelbaumPoly]

/-- Multiplication law by a natural number `m` for Schneider--Teitelbaum polynomials:
`P_n(m • x) = ∑_{l_0 + ⋯ + l_{m-1} = n} ∏_{i < m} P_{l_i}(x)`. -/
theorem aeval_nsmul_schneiderTeitelbaumPoly (p : ℕ) [Fact p.Prime] {K L : Type*} [Field K]
    [CharZero K] [Field L] [CharZero L] [Algebra K L] (m : ℕ) (x : L) (n : ℕ) :
    Polynomial.aeval (m • x) (schneiderTeitelbaumPoly p K n) =
      ∑ l ∈ Finset.finsuppAntidiag (Finset.range m) n,
        ∏ i ∈ Finset.range m, Polynomial.aeval x (schneiderTeitelbaumPoly p K (l i)) := by
  have hpow : PowerSeries.subst ((m • x) • (hondaQuadFormalGroup p L).log) (PowerSeries.exp L) =
      (PowerSeries.subst (x • (hondaQuadFormalGroup p L).log) (PowerSeries.exp L)) ^ m := by
    induction m with
    | zero =>
      simp only [zero_smul, pow_zero]
      rw [PowerSeries.subst_zero_eq_C_constantCoeff, PowerSeries.constantCoeff_exp, map_one]; rfl
    | succ m ih =>
      rw [add_smul, one_smul, add_smul, pow_succ,
        exp_subst_add (constantCoeff_smul_log p (m • x)) (constantCoeff_smul_log p x), ih]
  rw [aeval_schneiderTeitelbaumPoly, hpow, PowerSeries.coeff_pow]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.prod_congr rfl fun i _ ↦
    (aeval_schneiderTeitelbaumPoly p x (l i)).symm

end PolynomialDef

/-! ### 3. Multi-index Taylor expansion on `p`-adic discs -/

section DiscExpansion

variable (p : ℕ) [Fact p.Prime]

/-- Finite set of finitely supported multi-indices `ν : ℕ →₀ ℕ` with weighted sum
`∑ j, ν j * (p ^ 2) ^ j = m`. -/
def stMultiIndexSet (m : ℕ) : Finset (ℕ →₀ ℕ) :=
  ((Finset.range (m + 1)).biUnion fun k ↦
    Finset.finsuppAntidiag (Finset.range (m + 1)) k).filter
    fun ν ↦ ν.sum (fun j c ↦ c * (p ^ 2) ^ j) = m

private lemma support_subset_range_of_sum_eq {m : ℕ} {ν : ℕ →₀ ℕ}
    (hm : ν.sum (fun j c ↦ c * (p ^ 2) ^ j) = m) : ν.support ⊆ Finset.range (m + 1) := by
  have hp2 : 1 < p ^ 2 := Nat.one_lt_pow (by decide) (Fact.out : p.Prime).one_lt
  intro j hj; rw [Finset.mem_range]
  have hlt : j < (p ^ 2) ^ j := Nat.lt_pow_self hp2
  have hle : (p ^ 2) ^ j ≤ ν j * (p ^ 2) ^ j :=
    Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hj))
  have hsum : ν j * (p ^ 2) ^ j ≤ m := by
    rw [← hm]; change ν j * (p ^ 2) ^ j ≤ ∑ i ∈ ν.support, ν i * (p ^ 2) ^ i
    exact Finset.single_le_sum (f := fun i ↦ ν i * (p ^ 2) ^ i) (fun _ _ ↦ Nat.zero_le _) hj
  omega

/-- Membership in `stMultiIndexSet p m` is characterized by `∑ j, ν j * (p ^ 2) ^ j = m`. -/
@[simp]
theorem mem_stMultiIndexSet_iff {m : ℕ} {ν : ℕ →₀ ℕ} :
    ν ∈ stMultiIndexSet p m ↔ ν.sum (fun j c ↦ c * (p ^ 2) ^ j) = m := by
  rw [stMultiIndexSet, Finset.mem_filter, and_iff_right_iff_imp]; intro hm
  have hsupp := support_subset_range_of_sum_eq p hm
  refine Finset.mem_biUnion.2 ⟨∑ j ∈ Finset.range (m + 1), ν j, Finset.mem_range.2 ?_,
    Finset.mem_finsuppAntidiag.2 ⟨rfl, hsupp⟩⟩
  have hle_sum : ∑ j ∈ Finset.range (m + 1), ν j ≤
      ∑ j ∈ Finset.range (m + 1), ν j * (p ^ 2) ^ j :=
    Finset.sum_le_sum fun j _ ↦
      Nat.le_mul_of_pos_right _ (pow_pos (sq_pos_of_pos (Fact.out : p.Prime).pos) j)
  have heq_sum : ∑ j ∈ Finset.range (m + 1), ν j * (p ^ 2) ^ j = m :=
    hm ▸ (Finset.sum_subset hsupp fun j _ hj ↦ by simp [Finsupp.notMem_support_iff.1 hj]).symm
  omega

/-- Disc Taylor expansion polynomial `stDiscExpansionPoly p a Ω N n ∈ ℂ_[p][Y]` such that
`P_n((a + p ^ N * y) * Ω) = eval y (stDiscExpansionPoly p a Ω N n)`. -/
@[expose] noncomputable def stDiscExpansionPoly (a Ω : ℂ_[p]) (N n : ℕ) : Polynomial ℂ_[p] :=
  ∑ m ∈ Finset.range (n + 1),
    ∑ ν ∈ stMultiIndexSet p m,
      Polynomial.C
        ((schneiderTeitelbaumPoly p ℂ_[p] (n - m)).eval (a * Ω) *
          (ν.prod fun j c ↦ ((p : ℂ_[p]) ^ ((N : ℤ) - (j : ℤ))) ^ c) *
          Ω ^ (ν.sum fun _ c ↦ c) /
          (ν.prod fun _ c ↦ (c.factorial : ℂ_[p]))) *
        Polynomial.X ^ (ν.sum fun _ c ↦ c)

/-- Definitional unfolding of `LubinTate.stDiscExpansionPoly`. -/
theorem stDiscExpansionPoly_def (a Ω : ℂ_[p]) (N n : ℕ) :
    stDiscExpansionPoly p a Ω N n =
      ∑ m ∈ Finset.range (n + 1),
        ∑ ν ∈ stMultiIndexSet p m,
          Polynomial.C
            ((schneiderTeitelbaumPoly p ℂ_[p] (n - m)).eval (a * Ω) *
              (ν.prod fun j c ↦ ((p : ℂ_[p]) ^ ((N : ℤ) - (j : ℤ))) ^ c) *
              Ω ^ (ν.sum fun _ c ↦ c) /
              (ν.prod fun _ c ↦ (c.factorial : ℂ_[p]))) *
            Polynomial.X ^ (ν.sum fun _ c ↦ c) := rfl

private lemma coeff_subst_log_eq_sum_multiIndex (Ω y : ℂ_[p]) (N m : ℕ) :
    PowerSeries.coeff m
        (PowerSeries.subst (((p : ℂ_[p]) ^ N * y * Ω) • (hondaQuadFormalGroup p ℂ_[p]).log)
          (PowerSeries.exp ℂ_[p])) =
      ∑ ν ∈ stMultiIndexSet p m,
        (ν.prod fun j c ↦ ((p : ℂ_[p]) ^ ((N : ℤ) - (j : ℤ))) ^ c) *
          Ω ^ (ν.sum fun _ c ↦ c) /
          (ν.prod fun _ c ↦ (c.factorial : ℂ_[p])) *
          y ^ (ν.sum fun _ c ↦ c) := by
  have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp2 : 1 < p ^ 2 := Nat.one_lt_pow (by decide) hp1
  set α : ℕ → ℂ_[p] := fun j ↦ (p : ℂ_[p]) ^ ((N : ℤ) - (j : ℤ)) * Ω * y
  let L : PowerSeries ℂ_[p] :=
    ∑ j ∈ Finset.range (m + 1), (p : ℂ_[p]) ^ (-(j : ℤ)) • PowerSeries.X ^ (p ^ (2 * j))
  have hdvd_log : PowerSeries.X ^ (m + 1) ∣ (hondaQuadFormalGroup p ℂ_[p]).log - L := by
    rw [PowerSeries.X_pow_dvd_iff]; intro k hk; rw [map_sub, map_sum, sub_eq_zero]
    by_cases hkj : ∃ j : ℕ, p ^ (2 * j) = k
    · obtain ⟨j, rfl⟩ := hkj
      have hj_lt : j < p ^ (2 * j) := by rw [pow_mul]; exact Nat.lt_pow_self hp2
      have hj_mem : j ∈ Finset.range (m + 1) := Finset.mem_range.2 (hj_lt.trans hk)
      rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by
        rw [PowerSeries.coeff_smul, PowerSeries.coeff_X_pow]
        split_ifs with heq
        · exact absurd (mul_left_cancel₀ (by decide : 2 ≠ 0)
            (Nat.pow_right_injective hp1 heq)).symm hj'
        · simp) (fun h ↦ absurd hj_mem h)]
      rw [coeff_log_hondaQuadFormalGroup_pow_mul, PowerSeries.coeff_smul,
        PowerSeries.coeff_X_pow, ite_eq_left rfl, smul_eq_mul, mul_one, zpow_neg, zpow_natCast,
        eq_ratCast, Rat.cast_pow, Rat.cast_inv, Rat.cast_natCast, inv_pow]
    · push Not at hkj; rw [coeff_log_hondaQuadFormalGroup_eq_zero p ℂ_[p] hkj, Finset.sum_eq_zero]
      intro j _; rw [PowerSeries.coeff_smul, PowerSeries.coeff_X_pow]
      split_ifs with heq <;> [exact absurd heq.symm (hkj j); simp]
  have hdvd_arg : PowerSeries.X ^ (m + 1) ∣
      ((p : ℂ_[p]) ^ N * y * Ω) • (hondaQuadFormalGroup p ℂ_[p]).log -
        ((p : ℂ_[p]) ^ N * y * Ω) • L := by
    obtain ⟨r, hr⟩ := hdvd_log; refine ⟨((p : ℂ_[p]) ^ N * y * Ω) • r, ?_⟩
    rw [← smul_sub, hr]; refine PowerSeries.ext fun d ↦ ?_; simp [smul_eq_mul, mul_comm]
  have hdvd_exp := PowerSeries.X_pow_dvd_subst_sub_subst
    (constantCoeff_smul_log p ((p : ℂ_[p]) ^ N * y * Ω)) hdvd_arg (PowerSeries.exp ℂ_[p])
  have hm_coeff : PowerSeries.coeff m
      (PowerSeries.subst (((p : ℂ_[p]) ^ N * y * Ω) • (hondaQuadFormalGroup p ℂ_[p]).log)
        (PowerSeries.exp ℂ_[p])) =
      PowerSeries.coeff m
        (PowerSeries.subst (((p : ℂ_[p]) ^ N * y * Ω) • L) (PowerSeries.exp ℂ_[p])) :=
    sub_eq_zero.1 ((PowerSeries.X_pow_dvd_iff.1 hdvd_exp) m (Nat.lt_succ_self m))
  have hsmul_L : ((p : ℂ_[p]) ^ N * y * Ω) • L =
      ∑ j ∈ Finset.range (m + 1), α j • PowerSeries.X ^ (p ^ (2 * j)) := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]; congr 1
    have hpow : (p : ℂ_[p]) ^ N * (p : ℂ_[p]) ^ (-(j : ℤ)) =
        (p : ℂ_[p]) ^ ((N : ℤ) - (j : ℤ)) := by
      rw [← zpow_natCast (p : ℂ_[p]) N, ← zpow_add₀ hp_ne, sub_eq_add_neg]
    dsimp only [α]; rw [← hpow]; ring
  have hprod : PowerSeries.subst (((p : ℂ_[p]) ^ N * y * Ω) • L) (PowerSeries.exp ℂ_[p]) =
      ∏ j ∈ Finset.range (m + 1),
        PowerSeries.subst (α j • PowerSeries.X ^ (p ^ (2 * j))) (PowerSeries.exp ℂ_[p]) := by
    rw [hsmul_L]; refine exp_subst_finset_sum _ _ fun j _ ↦ ?_
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow]
    simp [(pow_ne_zero _ hp1.ne_zero).symm]
  rw [hm_coeff, hprod, PowerSeries.coeff_prod]
  classical
  let P : (ℕ →₀ ℕ) → Prop := fun l : ℕ →₀ ℕ ↦ ∀ j ∈ Finset.range (m + 1), p ^ (2 * j) ∣ l j
  let S : Finset (ℕ →₀ ℕ) := (Finset.range (m + 1)).finsuppAntidiag m
  have hfilter :
      ∑ l ∈ S,
        ∏ j ∈ Finset.range (m + 1), PowerSeries.coeff (l j)
          (PowerSeries.subst (α j • (PowerSeries.X : PowerSeries ℂ_[p]) ^ (p ^ (2 * j)))
            (PowerSeries.exp ℂ_[p])) =
      ∑ l ∈ Finset.filter P S,
        ∏ j ∈ Finset.range (m + 1), PowerSeries.coeff (l j)
          (PowerSeries.subst (α j • (PowerSeries.X : PowerSeries ℂ_[p]) ^ (p ^ (2 * j)))
            (PowerSeries.exp ℂ_[p])) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := S) (p := P), add_eq_left]
    refine Finset.sum_eq_zero fun l hl ↦ ?_; rw [Finset.mem_filter] at hl
    obtain ⟨j, hj⟩ := not_forall.1 hl.2; rw [not_imp] at hj
    refine Finset.prod_eq_zero hj.1 ?_
    rw [exp_subst_smul_X_pow (α j) (pow_ne_zero _ hp1.ne_zero), ite_eq_right hj.2]
  rw [hfilter]
  let φ : (ℕ →₀ ℕ) → (ℕ →₀ ℕ) := fun ν ↦
    Finsupp.onFinset (Finset.range (m + 1)) (fun j ↦ if j < m + 1 then ν j * p ^ (2 * j) else 0)
      fun j hj ↦ by rw [Finset.mem_range]; by_contra h; simp [h] at hj
  let ψ : (ℕ →₀ ℕ) → (ℕ →₀ ℕ) := fun l ↦
    Finsupp.onFinset (Finset.range (m + 1)) (fun j ↦ if j < m + 1 then l j / p ^ (2 * j) else 0)
      fun j hj ↦ by rw [Finset.mem_range]; by_contra h; simp [h] at hj
  refine (Finset.sum_nbij' φ ψ ?_ ?_ ?_ ?_ ?_).symm
  · intro ν hν
    have hm_sum := (mem_stMultiIndexSet_iff p).1 hν
    have hsupp := support_subset_range_of_sum_eq p hm_sum
    rw [Finset.mem_filter, Finset.mem_finsuppAntidiag]
    refine ⟨⟨?_, Finsupp.support_onFinset_subset⟩, fun j hj ↦ ?_⟩
    · have hsum_eq : ∑ j ∈ Finset.range (m + 1), φ ν j =
          ∑ j ∈ Finset.range (m + 1), ν j * (p ^ 2) ^ j :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [Finsupp.onFinset_apply, ite_eq_left (Finset.mem_range.1 hj), pow_mul]
      rw [hsum_eq, ← Finsupp.sum_of_support_subset ν hsupp (fun j c ↦ c * (p ^ 2) ^ j)
        (fun _ _ ↦ Nat.zero_mul _), hm_sum]
    · rw [Finsupp.onFinset_apply, ite_eq_left (Finset.mem_range.1 hj)]; exact dvd_mul_left _ _
  · intro l hl
    rw [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hl; obtain ⟨⟨hsum, _⟩, hP⟩ := hl
    rw [mem_stMultiIndexSet_iff p,
      Finsupp.sum_of_support_subset (ψ l) Finsupp.support_onFinset_subset
        (fun j c ↦ c * (p ^ 2) ^ j) (fun _ _ ↦ Nat.zero_mul _)]
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans hsum
    rw [Finsupp.onFinset_apply, ite_eq_left (Finset.mem_range.1 hj), ← pow_mul]
    exact Nat.div_mul_cancel (hP j hj)
  · intro ν hν
    have hsupp := support_subset_range_of_sum_eq p ((mem_stMultiIndexSet_iff p).1 hν)
    ext j; rw [Finsupp.onFinset_apply]; split_ifs with hj
    · rw [Finsupp.onFinset_apply, ite_eq_left hj, Nat.mul_div_cancel _ (pow_pos hp1.pos _)]
    · exact (Finsupp.notMem_support_iff.1 fun hmem ↦ hj (Finset.mem_range.1 (hsupp hmem))).symm
  · intro l hl
    rw [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hl; obtain ⟨⟨_, hsupp⟩, hP⟩ := hl
    ext j; rw [Finsupp.onFinset_apply]; split_ifs with hj
    · rw [Finsupp.onFinset_apply, ite_eq_left hj,
        Nat.div_mul_cancel (hP j (Finset.mem_range.2 hj))]
    · exact (Finsupp.notMem_support_iff.1 fun hmem ↦ hj (Finset.mem_range.1 (hsupp hmem))).symm
  · intro ν hν
    have hsupp := support_subset_range_of_sum_eq p ((mem_stMultiIndexSet_iff p).1 hν)
    have hterm : ∀ j ∈ Finset.range (m + 1),
        PowerSeries.coeff (φ ν j)
          (PowerSeries.subst (α j • (PowerSeries.X : PowerSeries ℂ_[p]) ^ (p ^ (2 * j)))
            (PowerSeries.exp ℂ_[p])) =
        ((p : ℂ_[p]) ^ ((N : ℤ) - (j : ℤ))) ^ (ν j) * Ω ^ (ν j) * y ^ (ν j) *
          ((ν j).factorial : ℂ_[p])⁻¹ := by
      intro j hj
      rw [Finsupp.onFinset_apply, ite_eq_left (Finset.mem_range.1 hj),
        exp_subst_smul_X_pow (α j) (pow_ne_zero _ hp1.ne_zero),
        ite_eq_left (dvd_mul_left _ _), Nat.mul_div_cancel _ (pow_pos hp1.pos _)]
      dsimp only [α]; rw [mul_pow, mul_pow]
    have hsum_ν : (ν.sum fun _ c ↦ c) = ∑ j ∈ Finset.range (m + 1), ν j :=
      Finsupp.sum_of_support_subset ν hsupp (fun _ c ↦ c) (fun _ _ ↦ rfl)
    have hprod_p : (∏ j ∈ Finset.range (m + 1), ((p : ℂ_[p]) ^ ((N : ℤ) - (j : ℤ))) ^ (ν j)) =
        ν.prod fun j c ↦ ((p : ℂ_[p]) ^ ((N : ℤ) - (j : ℤ))) ^ c :=
      (Finsupp.prod_of_support_subset ν hsupp
        (fun j c ↦ ((p : ℂ_[p]) ^ ((N : ℤ) - (j : ℤ))) ^ c) (fun _ _ ↦ pow_zero _)).symm
    have hprod_f : (∏ j ∈ Finset.range (m + 1), ((ν j).factorial : ℂ_[p])) =
        ν.prod fun _ c ↦ (c.factorial : ℂ_[p]) :=
      (Finsupp.prod_of_support_subset ν hsupp
        (fun _ c ↦ (c.factorial : ℂ_[p])) (fun _ _ ↦ by simp)).symm
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, hprod_p, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      ← hsum_ν, Finset.prod_inv_distrib, hprod_f, div_eq_mul_inv]
    ring

/-- Disc Taylor expansion identity on `a + p ^ N * y`:
`P_n((a + p ^ N * y) * Ω) = eval y (stDiscExpansionPoly p a Ω N n)`. -/
theorem aeval_stDiscExpansionPoly (a Ω y : ℂ_[p]) (N n : ℕ) :
    (schneiderTeitelbaumPoly p ℂ_[p] n).eval ((a + (p : ℂ_[p]) ^ N * y) * Ω) =
      (stDiscExpansionPoly p a Ω N n).eval y := by
  rw [eval_schneiderTeitelbaumPoly]
  have hsplit : ((a + (p : ℂ_[p]) ^ N * y) * Ω) • (hondaQuadFormalGroup p ℂ_[p]).log =
      (a * Ω) • (hondaQuadFormalGroup p ℂ_[p]).log +
        ((p : ℂ_[p]) ^ N * y * Ω) • (hondaQuadFormalGroup p ℂ_[p]).log := by
    rw [← add_smul]; congr 1; ring
  rw [hsplit, exp_subst_add (constantCoeff_smul_log p (a * Ω))
    (constantCoeff_smul_log p ((p : ℂ_[p]) ^ N * y * Ω)), mul_comm, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, stDiscExpansionPoly_def,
    ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only
  rw [map_sum, ← eval_schneiderTeitelbaumPoly p (a * Ω) (n - m),
    coeff_subst_log_eq_sum_multiIndex, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X_pow]
  ring

private lemma polynomial_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ_[p]) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- The degree-`d` coefficient of `stDiscExpansionPoly p a Ω N n`. -/
theorem coeff_stDiscExpansionPoly (a Ω : ℂ_[p]) (N n d : ℕ) :
    (stDiscExpansionPoly p a Ω N n).coeff d =
      ∑ m ∈ Finset.range (n + 1),
        ∑ ν ∈ (stMultiIndexSet p m).filter (fun ν ↦ (ν.sum fun _ c ↦ c) = d),
          (schneiderTeitelbaumPoly p ℂ_[p] (n - m)).eval (a * Ω) *
            (ν.prod fun j c ↦ ((p : ℂ_[p]) ^ ((N : ℤ) - (j : ℤ))) ^ c) *
            Ω ^ d /
            (ν.prod fun _ c ↦ (c.factorial : ℂ_[p])) := by
  rw [stDiscExpansionPoly_def, polynomial_coeff_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [polynomial_coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hd₁ : (ν.sum fun _ c ↦ c) = d
  · rw [ite_eq_left hd₁.symm, ite_eq_left hd₁, hd₁, mul_one]
  · rw [ite_eq_right (Ne.symm hd₁), ite_eq_right hd₁, mul_zero]

end DiscExpansion

end LubinTate
