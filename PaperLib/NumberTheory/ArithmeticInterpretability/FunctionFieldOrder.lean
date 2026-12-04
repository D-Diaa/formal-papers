/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE file.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.NumberTheory.FunctionField
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict

/-!
# Valuation Orders, Product Formula, and Height on Function Fields

Given an algebraically closed base field `F` and a finite separable function field `L / F(X)`,
this file establishes:
- the inversion automorphism `invEquiv : F⟮X⟯ ≃ₐ[F] F⟮X⟯` sending `X ↦ X⁻¹` and its twisted
  field `InvField F L`;
- additive finite orders `ordFin` and infinite orders `ordInf` over the finite set `infPlaces`;
- the product formula `sum_ordFin_add_sum_ordInf_eq_zero` via relative ideal norms;
- the constant characterization `mem_range_algebraMap_of_ord_nonneg`;
- the height `ffHeight` and its basic functorial properties (`ffHeight_sub_const`,
  `ffHeight_mul_le`, `ffHeight_pow`, `ffHeight_eq_zero_iff`).
-/

@[expose] public section

noncomputable section

open Polynomial RatFunc IsDedekindDomain WithZero
open scoped Polynomial RatFunc nonZeroDivisors

namespace FunctionField

section InvEquiv

variable (F : Type*) [Field F]

/-- Polynomial evaluation at `X⁻¹` in `F⟮X⟯`. -/
def invPolyHom : F[X] →ₐ[F] F⟮X⟯ :=
  Polynomial.aeval (RatFunc.X⁻¹ : F⟮X⟯)

@[simp]
lemma invPolyHom_X : invPolyHom F Polynomial.X = (RatFunc.X : F⟮X⟯)⁻¹ := by
  simp [invPolyHom]

@[simp]
lemma invPolyHom_C (c : F) : invPolyHom F (Polynomial.C c) = RatFunc.C c := by
  simp [invPolyHom, RatFunc.algebraMap_eq_C]

/-- The reversed polynomial `∑_{i=0}^{deg p} p_i X^{deg p - i}`. -/
private def revPoly (p : F[X]) : F[X] :=
  ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ (p.natDegree - i)

private lemma revPoly_eval_zero (p : F[X]) : (revPoly F p).eval 0 = p.leadingCoeff := by
  rw [revPoly, ← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single p.natDegree]
  · simp only [Polynomial.coe_evalRingHom, Nat.sub_self, pow_zero, mul_one, Polynomial.eval_C]
    rfl
  · intro i hi hne
    have hlt : i < p.natDegree :=
      Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
    have hpos : p.natDegree - i ≠ 0 := Nat.sub_ne_zero_of_lt hlt
    simp [zero_pow hpos]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim

private lemma invPolyHom_mul_X_pow (p : F[X]) :
    invPolyHom F p * (RatFunc.X : F⟮X⟯) ^ p.natDegree =
      algebraMap F[X] F⟮X⟯ (revPoly F p) := by
  have hp_sum : p = ∑ i ∈ Finset.range (p.natDegree + 1),
      Polynomial.C (p.coeff i) * Polynomial.X ^ i :=
    Polynomial.as_sum_range_C_mul_X_pow p
  calc invPolyHom F p * (RatFunc.X : F⟮X⟯) ^ p.natDegree
      = invPolyHom F (∑ i ∈ Finset.range (p.natDegree + 1),
          Polynomial.C (p.coeff i) * Polynomial.X ^ i) *
          (RatFunc.X : F⟮X⟯) ^ p.natDegree := by rw [← hp_sum]
    _ = ∑ i ∈ Finset.range (p.natDegree + 1),
          invPolyHom F (Polynomial.C (p.coeff i) * Polynomial.X ^ i) *
            (RatFunc.X : F⟮X⟯) ^ p.natDegree := by rw [map_sum, Finset.sum_mul]
    _ = algebraMap F[X] F⟮X⟯ (revPoly F p) := by
        rw [revPoly, map_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hle : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hX : (RatFunc.X : F⟮X⟯) ≠ 0 := RatFunc.X_ne_zero
        rw [map_mul, map_pow, invPolyHom_C, invPolyHom_X, map_mul, map_pow, RatFunc.algebraMap_C,
          RatFunc.algebraMap_X, mul_assoc]
        congr 1
        have hpow : (RatFunc.X : F⟮X⟯) ^ p.natDegree =
            (RatFunc.X : F⟮X⟯) ^ i * (RatFunc.X : F⟮X⟯) ^ (p.natDegree - i) := by
          rw [← pow_add, Nat.add_sub_of_le hle]
        rw [hpow, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero i hX), one_mul]

/-- `invPolyHom F` is injective. -/
lemma invPolyHom_injective : Function.Injective (invPolyHom F) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hp0
  have h1 := invPolyHom_mul_X_pow F p
  rw [hp, zero_mul] at h1
  have hrev0 : revPoly F p = 0 :=
    (IsFractionRing.injective F[X] F⟮X⟯) (by rw [map_zero, ← h1])
  have hev : (revPoly F p).eval 0 = 0 := by rw [hrev0, Polynomial.eval_zero]
  rw [revPoly_eval_zero] at hev
  exact hp0 (Polynomial.leadingCoeff_eq_zero.mp hev)

/-- `invPolyHom F` maps nonzero polynomials to nonzero rational functions. -/
lemma invPolyHom_le_comap : F[X]⁰ ≤ F⟮X⟯⁰.comap (invPolyHom F) :=
  nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (invPolyHom_injective F)

/-- The `F`-algebra automorphism of `F⟮X⟯` sending `X` to `X⁻¹`. -/
def invEquiv : F⟮X⟯ ≃ₐ[F] F⟮X⟯ :=
  let φ : F⟮X⟯ →ₐ[F] F⟮X⟯ := RatFunc.liftAlgHom (invPolyHom F) (invPolyHom_le_comap F)
  have hcomp : φ.comp φ = AlgHom.id F F⟮X⟯ := by
    apply AlgHom.ext
    intro x
    change φ (φ x) = x
    rw [← RatFunc.num_div_denom x]
    have hpoly : ∀ p : F[X], φ (φ (algebraMap F[X] F⟮X⟯ p)) = algebraMap F[X] F⟮X⟯ p := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp [map_add, hp, hq]
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp only [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
        have hC : φ (RatFunc.C a) = RatFunc.C a := by
          rw [← RatFunc.algebraMap_eq_C, AlgHom.commutes]
        have hX : φ (RatFunc.X : F⟮X⟯) = (RatFunc.X : F⟮X⟯)⁻¹ := by
          have := RatFunc.liftAlgHom_apply_div' (invPolyHom F) (invPolyHom_le_comap F)
            Polynomial.X 1
          simpa [φ, RatFunc.algebraMap_X] using this
        rw [hC, hC, hX, map_inv₀, hX, inv_inv]
    rw [map_div₀, map_div₀, hpoly, hpoly]
  AlgEquiv.ofAlgHom φ φ hcomp hcomp

@[simp]
lemma invEquiv_symm : (invEquiv F).symm = invEquiv F := rfl

@[simp]
lemma invEquiv_invEquiv (x : F⟮X⟯) : invEquiv F (invEquiv F x) = x :=
  (invEquiv F).apply_symm_apply x

@[simp]
lemma invEquiv_algebraMap (p : F[X]) :
    invEquiv F (algebraMap F[X] F⟮X⟯ p) = invPolyHom F p := by
  have := RatFunc.liftAlgHom_apply_div' (invPolyHom F) (invPolyHom_le_comap F) p 1
  simpa [invEquiv] using this

@[simp]
lemma invEquiv_X : invEquiv F (RatFunc.X : F⟮X⟯) = (RatFunc.X : F⟮X⟯)⁻¹ := by
  rw [← RatFunc.algebraMap_X, invEquiv_algebraMap, invPolyHom_X, RatFunc.algebraMap_X]

/-- The prime ideal `(X)` of `F[X]` as a height-one prime. -/
def vX : HeightOneSpectrum F[X] where
  asIdeal := Ideal.span {Polynomial.X}
  isPrime := Ideal.span_singleton_prime Polynomial.X_ne_zero |>.mpr Polynomial.prime_X
  ne_bot := by simp [Polynomial.X_ne_zero]

@[simp]
lemma vX_asIdeal : (vX F).asIdeal = Ideal.span {Polynomial.X} := rfl

/-- The `X`-adic additive order on `F⟮X⟯` (returning `0` at `0`). -/
def ordX (h : F⟮X⟯) : ℤ :=
  @ite _ (h = 0) (Classical.propDecidable _) 0 (-WithZero.log ((vX F).valuation F⟮X⟯ h))

@[simp]
lemma ordX_zero : ordX F 0 = 0 :=
  ite_eq_left rfl

@[simp]
lemma ordX_one : ordX F 1 = 0 := by
  rw [ordX, ite_eq_right one_ne_zero, map_one, WithZero.log_one, neg_zero]

lemma ordX_mul {a b : F⟮X⟯} (ha : a ≠ 0) (hb : b ≠ 0) :
    ordX F (a * b) = ordX F a + ordX F b := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have hva : (vX F).valuation F⟮X⟯ a ≠ 0 := (Valuation.ne_zero_iff _).mpr ha
  have hvb : (vX F).valuation F⟮X⟯ b ≠ 0 := (Valuation.ne_zero_iff _).mpr hb
  rw [ordX, ite_eq_right hab, ordX, ite_eq_right ha, ordX, ite_eq_right hb, map_mul,
    WithZero.log_mul hva hvb, neg_add]

lemma ordX_div {a b : F⟮X⟯} (ha : a ≠ 0) (hb : b ≠ 0) :
    ordX F (a / b) = ordX F a - ordX F b := by
  have hab : a / b ≠ 0 := div_ne_zero ha hb
  have hva : (vX F).valuation F⟮X⟯ a ≠ 0 := (Valuation.ne_zero_iff _).mpr ha
  have hvb : (vX F).valuation F⟮X⟯ b ≠ 0 := (Valuation.ne_zero_iff _).mpr hb
  rw [ordX, ite_eq_right hab, ordX, ite_eq_right ha, ordX, ite_eq_right hb, map_div₀,
    WithZero.log_div hva hvb]
  omega

lemma ordX_pow {a : F⟮X⟯} (ha : a ≠ 0) (n : ℕ) :
    ordX F (a ^ n) = (n : ℤ) * ordX F a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ordX_mul F (pow_ne_zero n ha) ha, ih, Nat.cast_succ]
    ring

@[simp]
lemma ordX_X : ordX F (RatFunc.X : F⟮X⟯) = 1 := by
  rw [ordX, ite_eq_right RatFunc.X_ne_zero, ← RatFunc.algebraMap_X,
    HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_singleton (vX F) Polynomial.X_ne_zero rfl,
    WithZero.log_exp, neg_neg]

lemma ordX_algebraMap_of_eval_zero_ne_zero {q : F[X]} (hq : q.eval 0 ≠ 0) :
    ordX F (algebraMap F[X] F⟮X⟯ q) = 0 := by
  have hq0 : q ≠ 0 := fun h => hq (by rw [h, Polynomial.eval_zero])
  have hne : algebraMap F[X] F⟮X⟯ q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] F⟮X⟯)).mpr hq0
  have hnotmem : q ∉ (vX F).asIdeal := by
    rw [vX_asIdeal, Ideal.mem_span_singleton]
    rintro ⟨r, rfl⟩
    exact hq (by simp)
  rw [ordX, ite_eq_right hne,
    (HeightOneSpectrum.valuation_eq_one_iff_notMem (vX F)).mpr hnotmem,
    WithZero.log_one, neg_zero]

lemma ordX_invEquiv_algebraMap {p : F[X]} (hp : p ≠ 0) :
    ordX F (invEquiv F (algebraMap F[X] F⟮X⟯ p)) = -(p.natDegree : ℤ) := by
  have hmul := invPolyHom_mul_X_pow F p
  have hX : (RatFunc.X : F⟮X⟯) ^ p.natDegree ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have hrev_eval : (revPoly F p).eval 0 ≠ 0 := by
    rw [revPoly_eval_zero]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp
  have hinv_ne : invPolyHom F p ≠ 0 :=
    (map_ne_zero_iff _ (invPolyHom_injective F)).mpr hp
  have h1 : ordX F (invPolyHom F p * (RatFunc.X : F⟮X⟯) ^ p.natDegree) = 0 := by
    rw [hmul, ordX_algebraMap_of_eval_zero_ne_zero F hrev_eval]
  rw [ordX_mul F hinv_ne hX, ordX_pow F RatFunc.X_ne_zero, ordX_X, mul_one] at h1
  rw [invEquiv_algebraMap]
  omega

/-- Key degree/order duality on `F⟮X⟯`: `ord_X(invEquiv h) = -intDegree h`. -/
lemma ordX_invEquiv_eq_neg_intDegree {h : F⟮X⟯} (hh : h ≠ 0) :
    ordX F (invEquiv F h) = -RatFunc.intDegree h := by
  have hnum : h.num ≠ 0 := RatFunc.num_ne_zero hh
  have hden : h.denom ≠ 0 := h.denom_ne_zero
  have hnum' : invEquiv F (algebraMap F[X] F⟮X⟯ h.num) ≠ 0 := by
    rw [invEquiv_algebraMap]
    exact (map_ne_zero_iff _ (invPolyHom_injective F)).mpr hnum
  have hden' : invEquiv F (algebraMap F[X] F⟮X⟯ h.denom) ≠ 0 := by
    rw [invEquiv_algebraMap]
    exact (map_ne_zero_iff _ (invPolyHom_injective F)).mpr hden
  conv_lhs => rw [← RatFunc.num_div_denom h]
  rw [map_div₀, ordX_div F hnum' hden', ordX_invEquiv_algebraMap F hnum,
    ordX_invEquiv_algebraMap F hden, RatFunc.intDegree]
  omega

end InvEquiv

section OrdFin

variable {F L : Type*} [Field F] [Field L] [Algebra F[X] L] [Algebra F⟮X⟯ L]
  [IsScalarTower F[X] F⟮X⟯ L] [FunctionField F L] [Algebra.IsSeparable F⟮X⟯ L]

/-- Additive order of `f : L` at a finite place `v` of `ringOfIntegers F L` (`0` at `f = 0`). -/
def ordFin (v : HeightOneSpectrum (ringOfIntegers F L)) (f : L) : ℤ :=
  @ite _ (f = 0) (Classical.propDecidable _) 0 (-WithZero.log (v.valuation L f))

@[simp]
lemma ordFin_zero (v : HeightOneSpectrum (ringOfIntegers F L)) :
    ordFin (F := F) v 0 = 0 := ite_eq_left rfl

@[simp]
lemma ordFin_one (v : HeightOneSpectrum (ringOfIntegers F L)) :
    ordFin (F := F) v 1 = 0 := by
  rw [ordFin, ite_eq_right one_ne_zero, map_one, WithZero.log_one, neg_zero]

@[simp]
lemma ordFin_neg (v : HeightOneSpectrum (ringOfIntegers F L)) (f : L) :
    ordFin (F := F) v (-f) = ordFin (F := F) v f := by
  by_cases hf : f = 0
  · subst hf; simp
  · rw [ordFin, ite_eq_right (neg_ne_zero.mpr hf), ordFin, ite_eq_right hf, Valuation.map_neg]

lemma ordFin_mul (v : HeightOneSpectrum (ringOfIntegers F L)) {f g : L}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    ordFin (F := F) v (f * g) = ordFin (F := F) v f + ordFin (F := F) v g := by
  have hfg : f * g ≠ 0 := mul_ne_zero hf hg
  have hvf : v.valuation L f ≠ 0 := (Valuation.ne_zero_iff _).mpr hf
  have hvg : v.valuation L g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  rw [ordFin, ite_eq_right hfg, ordFin, ite_eq_right hf, ordFin, ite_eq_right hg, map_mul,
    WithZero.log_mul hvf hvg, neg_add]

@[simp]
lemma ordFin_inv (v : HeightOneSpectrum (ringOfIntegers F L)) (f : L) :
    ordFin (F := F) v f⁻¹ = -ordFin (F := F) v f := by
  by_cases hf : f = 0
  · subst hf; simp
  · have h := ordFin_mul (F := F) v (inv_ne_zero hf) hf
    rw [inv_mul_cancel₀ hf, ordFin_one] at h
    omega

lemma ordFin_div (v : HeightOneSpectrum (ringOfIntegers F L)) {f g : L}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    ordFin (F := F) v (f / g) = ordFin (F := F) v f - ordFin (F := F) v g := by
  rw [div_eq_mul_inv, ordFin_mul (F := F) v hf (inv_ne_zero hg), ordFin_inv]
  omega

lemma ordFin_pow (v : HeightOneSpectrum (ringOfIntegers F L)) {f : L} (hf : f ≠ 0) (n : ℕ) :
    ordFin (F := F) v (f ^ n) = (n : ℤ) * ordFin (F := F) v f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ordFin_mul (F := F) v (pow_ne_zero n hf) hf, ih, Nat.cast_succ]
    ring

lemma ordFin_add_ge_min (v : HeightOneSpectrum (ringOfIntegers F L)) {f g : L}
    (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f + g ≠ 0) :
    min (ordFin (F := F) v f) (ordFin (F := F) v g) ≤ ordFin (F := F) v (f + g) := by
  rw [ordFin, ite_eq_right hf, ordFin, ite_eq_right hg, ordFin, ite_eq_right hfg]
  have hle : v.valuation L (f + g) ≤ max (v.valuation L f) (v.valuation L g) :=
    Valuation.map_add _ f g
  have hvfg : v.valuation L (f + g) ≠ 0 := (Valuation.ne_zero_iff _).mpr hfg
  have hvf : v.valuation L f ≠ 0 := (Valuation.ne_zero_iff _).mpr hf
  have hvg : v.valuation L g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  rcases le_max_iff.mp hle with h1 | h2
  · have hlog := (WithZero.log_le_log hvfg hvf).mpr h1
    exact le_trans (min_le_left _ _) (neg_le_neg hlog)
  · have hlog := (WithZero.log_le_log hvfg hvg).mpr h2
    exact le_trans (min_le_right _ _) (neg_le_neg hlog)

lemma ordFin_add_eq_left_of_lt (v : HeightOneSpectrum (ringOfIntegers F L)) {f g : L}
    (hf : f ≠ 0) (hg : g ≠ 0) (hlt : ordFin (F := F) v f < ordFin (F := F) v g) :
    ordFin (F := F) v (f + g) = ordFin (F := F) v f := by
  have hvf : v.valuation L f ≠ 0 := (Valuation.ne_zero_iff _).mpr hf
  have hvg : v.valuation L g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  rw [ordFin, ite_eq_right hf, ordFin, ite_eq_right hg] at hlt
  have hlt_log : WithZero.log (v.valuation L g) < WithZero.log (v.valuation L f) := by omega
  have hval_lt : v.valuation L g < v.valuation L f :=
    (WithZero.log_lt_log hvg hvf).mp hlt_log
  have hfg : f + g ≠ 0 := by
    intro h0
    have hgf : g = -f := eq_neg_of_add_eq_zero_right h0
    rw [hgf, Valuation.map_neg] at hval_lt
    exact lt_irrefl _ hval_lt
  rw [ordFin, ite_eq_right hfg, ordFin, ite_eq_right hf, Valuation.map_add_eq_of_lt_left _ hval_lt]

lemma ordFin_algebraMap_eq_count (v : HeightOneSpectrum (ringOfIntegers F L))
    {a : ringOfIntegers F L} (ha : a ≠ 0) :
    ordFin (F := F) v (algebraMap (ringOfIntegers F L) L a) =
      ((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {a})).factors : ℤ) := by
  have haL : algebraMap (ringOfIntegers F L) L a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (ringOfIntegers F L) L)).mpr ha
  rw [ordFin, ite_eq_right haL, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_if_neg v ha, WithZero.log_exp, neg_neg]

lemma ordFin_algebraMap_nonneg (v : HeightOneSpectrum (ringOfIntegers F L))
    (a : ringOfIntegers F L) :
    0 ≤ ordFin (F := F) v (algebraMap (ringOfIntegers F L) L a) := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [ordFin_algebraMap_eq_count v ha]
    exact Int.natCast_nonneg _

lemma ordFin_algebraMap_pos_iff (v : HeightOneSpectrum (ringOfIntegers F L))
    {a : ringOfIntegers F L} (ha : a ≠ 0) :
    0 < ordFin (F := F) v (algebraMap (ringOfIntegers F L) L a) ↔ a ∈ v.asIdeal := by
  have haL : algebraMap (ringOfIntegers F L) L a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (ringOfIntegers F L) L)).mpr ha
  rw [ordFin, ite_eq_right haL, HeightOneSpectrum.valuation_of_algebraMap, neg_pos,
    ← WithZero.log_one (M := ℤ),
    WithZero.log_lt_log (v.intValuation_ne_zero a ha) one_ne_zero,
    HeightOneSpectrum.intValuation_lt_one_iff_mem]

lemma ordFin_nonneg_iff_valuation_le_one (v : HeightOneSpectrum (ringOfIntegers F L)) (f : L) :
    0 ≤ ordFin (F := F) v f ↔ v.valuation L f ≤ 1 := by
  by_cases hf : f = 0
  · subst hf; simp
  · have hvf : v.valuation L f ≠ 0 := (Valuation.ne_zero_iff _).mpr hf
    rw [ordFin, ite_eq_right hf, Left.nonneg_neg_iff, ← WithZero.log_one (M := ℤ),
      WithZero.log_le_log hvf one_ne_zero]

lemma ordFin_algebraMap_F [Algebra F L] [IsScalarTower F F[X] L]
    (v : HeightOneSpectrum (ringOfIntegers F L)) (c : F) :
    ordFin (F := F) v (algebraMap F L c) = 0 := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hmem : ∀ x : F, algebraMap F L x ∈ ringOfIntegers F L := fun x => by
      have : algebraMap F L x = algebraMap F[X] L (Polynomial.C x) := by
        rw [IsScalarTower.algebraMap_apply F F[X] L]; rfl
      rw [this]
      exact Subalgebra.algebraMap_mem (ringOfIntegers F L) (Polynomial.C x)
    have h1 : 0 ≤ ordFin (F := F) v (algebraMap F L c) :=
      ordFin_algebraMap_nonneg v ⟨algebraMap F L c, hmem c⟩
    have h2 : 0 ≤ ordFin (F := F) v (algebraMap F L c⁻¹) :=
      ordFin_algebraMap_nonneg v ⟨algebraMap F L c⁻¹, hmem c⁻¹⟩
    rw [map_inv₀, ordFin_inv] at h2
    omega

omit [Algebra.IsSeparable F⟮X⟯ L] in
private lemma exists_div_ringOfIntegers {f : L} (hf : f ≠ 0) :
    ∃ a b : ringOfIntegers F L, a ≠ 0 ∧ b ≠ 0 ∧
      algebraMap (ringOfIntegers F L) L a ≠ 0 ∧
      algebraMap (ringOfIntegers F L) L b ≠ 0 ∧
      f = algebraMap (ringOfIntegers F L) L a / algebraMap (ringOfIntegers F L) L b := by
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hfab⟩ := IsLocalization.surj (nonZeroDivisors (ringOfIntegers F L)) f
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbL : algebraMap (ringOfIntegers F L) L b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb0
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hfab
    exact mul_ne_zero hf hbL hfab
  have haL : algebraMap (ringOfIntegers F L) L a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ha0
  exact ⟨a, b, ha0, hb0, haL, hbL, eq_div_of_mul_eq hbL hfab⟩

lemma finite_support_ordFin_algebraMap {a : ringOfIntegers F L} (ha : a ≠ 0) :
    (Function.support fun v : HeightOneSpectrum (ringOfIntegers F L) =>
      ordFin (F := F) v (algebraMap (ringOfIntegers F L) L a)).Finite := by
  have hI : (Ideal.span {a} : Ideal (ringOfIntegers F L)) ≠ 0 := by
    simpa [Ideal.zero_eq_bot] using ha
  refine (Ideal.hasFiniteMulSupport hI).subset fun v hv => ?_
  simp only [Function.mem_support, ne_eq] at hv
  simp only [Function.mem_mulSupport, HeightOneSpectrum.maxPowDividing, ne_eq, Ideal.one_eq_top]
  rw [ordFin_algebraMap_eq_count v ha, Nat.cast_eq_zero] at hv
  intro htop
  have h1 : v.asIdeal = ⊤ := by
    have hle : v.asIdeal ^ ((Associates.mk v.asIdeal).count
        (Associates.mk (Ideal.span {a})).factors) ≤ v.asIdeal :=
      Ideal.pow_le_self hv
    rw [htop] at hle
    exact top_unique hle
  exact v.isPrime.ne_top h1

lemma finite_support_ordFin (f : L) :
    (Function.support fun v : HeightOneSpectrum (ringOfIntegers F L) =>
      ordFin (F := F) v f).Finite := by
  by_cases hf : f = 0
  · subst hf; simp
  · obtain ⟨a, b, ha0, hb0, haL, hbL, hf_eq⟩ := exists_div_ringOfIntegers (F := F) hf
    refine ((finite_support_ordFin_algebraMap (F := F) ha0).union
      (finite_support_ordFin_algebraMap (F := F) hb0)).subset fun v hv => ?_
    simp only [Function.mem_support, ne_eq] at hv
    rw [hf_eq, ordFin_div v haL hbL] at hv
    by_contra hnot
    simp only [Set.mem_union, Function.mem_support, not_or, not_ne_iff] at hnot
    omega

/-- The finite set of primes of `ringOfIntegers F L` lying over `(X)`. -/
def placesOverX : Finset (HeightOneSpectrum (ringOfIntegers F L)) :=
  have hX0 : algebraMap F[X] (ringOfIntegers F L) Polynomial.X ≠ 0 :=
    (map_ne_zero_iff _ (ringOfIntegers.algebraMap_injective F L)).mpr Polynomial.X_ne_zero
  (finite_support_ordFin_algebraMap (F := F) (L := L) hX0).toFinset

lemma mem_placesOverX_iff (v : HeightOneSpectrum (ringOfIntegers F L)) :
    v ∈ placesOverX (F := F) (L := L) ↔
      algebraMap F[X] (ringOfIntegers F L) Polynomial.X ∈ v.asIdeal := by
  have hX0 : algebraMap F[X] (ringOfIntegers F L) Polynomial.X ≠ 0 :=
    (map_ne_zero_iff _ (ringOfIntegers.algebraMap_injective F L)).mpr Polynomial.X_ne_zero
  rw [placesOverX, Set.Finite.mem_toFinset, Function.mem_support, ne_eq,
    ← ordFin_algebraMap_pos_iff v hX0]
  have hnn := ordFin_algebraMap_nonneg v (algebraMap F[X] (ringOfIntegers F L) Polynomial.X)
  omega

private lemma finite_support_pos_ordFin (f : L) :
    (Function.support fun v : HeightOneSpectrum (ringOfIntegers F L) =>
      max (0 : ℤ) (ordFin (F := F) v f)).Finite :=
  (finite_support_ordFin (F := F) f).subset fun v hv => by
    simp only [Function.mem_support, ne_eq] at hv ⊢
    intro h0; exact hv (by simp [h0])

private lemma finite_support_neg_ordFin (f : L) :
    (Function.support fun v : HeightOneSpectrum (ringOfIntegers F L) =>
      max (0 : ℤ) (-ordFin (F := F) v f)).Finite :=
  (finite_support_ordFin (F := F) f).subset fun v hv => by
    simp only [Function.mem_support, ne_eq] at hv ⊢
    intro h0; exact hv (by simp [h0])

private lemma finite_support_neg_ordFin_toNat (f : L) :
    (Function.support fun v : HeightOneSpectrum (ringOfIntegers F L) =>
      (max (0 : ℤ) (-ordFin (F := F) v f)).toNat).Finite :=
  (finite_support_ordFin (F := F) f).subset fun v hv => by
    simp only [Function.mem_support, ne_eq] at hv ⊢
    intro h0; exact hv (by simp [h0])

end OrdFin

section ProductFormula

variable {F L : Type*} [Field F] [IsAlgClosed F] [Field L] [Algebra F L] [Algebra F[X] L]
  [Algebra F⟮X⟯ L] [IsScalarTower F F[X] L] [IsScalarTower F F⟮X⟯ L]
  [IsScalarTower F[X] F⟮X⟯ L] [FunctionField F L] [Algebra.IsSeparable F⟮X⟯ L]

attribute [local instance] FractionRing.liftAlgebra

local instance ringOfIntegers_faithfulSMul :
    FaithfulSMul F[X] (ringOfIntegers F L) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr (ringOfIntegers.algebraMap_injective F L)

local instance ringOfIntegers_isTorsionFree :
    Module.IsTorsionFree F[X] (ringOfIntegers F L) :=
  Module.IsTorsionFree.of_smul_eq_zero fun {p x} h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    exact h.imp (fun hp => ringOfIntegers.algebraMap_injective F L (by simpa using hp)) id

omit [IsAlgClosed F] [Algebra F L] [IsScalarTower F F[X] L] [IsScalarTower F F⟮X⟯ L]
  [Algebra.IsSeparable F⟮X⟯ L] in
private lemma fractionRing_algebraMap_comm :
    RingHom.comp (algebraMap (FractionRing F[X]) (FractionRing (ringOfIntegers F L)))
      (FractionRing.algEquiv F[X] F⟮X⟯).symm.toRingEquiv.toRingHom =
    RingHom.comp (FractionRing.algEquiv (ringOfIntegers F L) L).symm.toRingEquiv.toRingHom
      (algebraMap F⟮X⟯ L) := by
  apply IsFractionRing.ringHom_ext (A := F[X])
  intro q
  change algebraMap (FractionRing F[X]) (FractionRing (ringOfIntegers F L))
      ((FractionRing.algEquiv F[X] F⟮X⟯).symm (algebraMap F[X] F⟮X⟯ q)) =
    (FractionRing.algEquiv (ringOfIntegers F L) L).symm (algebraMap F⟮X⟯ L (algebraMap F[X] F⟮X⟯ q))
  rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply F[X] F⟮X⟯ L,
    IsScalarTower.algebraMap_apply F[X] (ringOfIntegers F L) L, AlgEquiv.commutes,
    ← IsScalarTower.algebraMap_apply F[X] (ringOfIntegers F L)
      (FractionRing (ringOfIntegers F L)),
    IsScalarTower.algebraMap_apply F[X] (FractionRing F[X])
      (FractionRing (ringOfIntegers F L))]

omit [IsAlgClosed F] [Algebra F L] [IsScalarTower F F[X] L] [IsScalarTower F F⟮X⟯ L] in
private lemma finiteDimensional_fractionRing :
    FiniteDimensional (FractionRing F[X]) (FractionRing (ringOfIntegers F L)) :=
  Module.Finite.of_isLocalization F[X] (ringOfIntegers F L) F[X]⁰

omit [IsAlgClosed F] [Algebra F L] [Algebra F[X] L] [IsScalarTower F F[X] L]
  [IsScalarTower F F⟮X⟯ L] [IsScalarTower F[X] F⟮X⟯ L] in
private lemma norm_div_eq {x y : L} (hy : y ≠ 0) :
    Algebra.norm F⟮X⟯ (x / y) = Algebra.norm F⟮X⟯ x / Algebra.norm F⟮X⟯ y := by
  have hny : Algebra.norm F⟮X⟯ y ≠ 0 := (Algebra.norm_eq_zero_iff (R := F⟮X⟯)).not.mpr hy
  rw [eq_div_iff hny, ← map_mul, div_mul_cancel₀ _ hy]

private lemma ideal_span_singleton_prod {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → R) :
    Ideal.span {∏ i ∈ s, f i} = ∏ i ∈ s, Ideal.span {f i} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ideal.span_singleton_one, Ideal.one_eq_top]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih,
      Ideal.span_singleton_mul_span_singleton]

omit [IsAlgClosed F] [Algebra F L] [IsScalarTower F F[X] L] [IsScalarTower F F⟮X⟯ L] in
private lemma under_ne_bot (v : HeightOneSpectrum (ringOfIntegers F L)) :
    v.asIdeal.under F[X] ≠ ⊥ := by
  have : FiniteDimensional (FractionRing F[X]) (FractionRing (ringOfIntegers F L)) :=
    finiteDimensional_fractionRing (F := F) (L := L)
  have hne : ∃ x ∈ v.asIdeal, x ≠ 0 := by
    by_contra hall
    push Not at hall
    exact v.ne_bot (eq_bot_iff.mpr fun x hx => Ideal.mem_bot.mpr (hall x hx))
  obtain ⟨x, hx_mem, hx0⟩ := hne
  have hnorm0 : Algebra.intNorm F[X] (ringOfIntegers F L) x ≠ 0 :=
    Algebra.intNorm_ne_zero.mpr hx0
  intro hbot
  have hdvd : x ∣ algebraMap F[X] (ringOfIntegers F L)
      (Algebra.intNorm F[X] (ringOfIntegers F L) x) :=
    Algebra.dvd_algebraMap_intNorm_self F[X] (ringOfIntegers F L) x
  have hmem : Algebra.intNorm F[X] (ringOfIntegers F L) x ∈ v.asIdeal.under F[X] :=
    Ideal.mem_comap.mpr (Ideal.mem_of_dvd v.asIdeal hdvd hx_mem)
  rw [hbot, Ideal.mem_bot] at hmem
  exact hnorm0 hmem

omit [Algebra F L] [IsScalarTower F F[X] L] [IsScalarTower F F⟮X⟯ L] in
private lemma exists_root_under (v : HeightOneSpectrum (ringOfIntegers F L)) :
    ∃ c : F, v.asIdeal.under F[X] = Ideal.span {Polynomial.X - Polynomial.C c} := by
  set p := v.asIdeal.under F[X]
  have hp_prime : p.IsPrime := Ideal.IsPrime.under F[X] v.asIdeal
  have hp_ne_bot : p ≠ ⊥ := under_ne_bot v
  set g := Submodule.IsPrincipal.generator p
  have hg_span : p = Ideal.span {g} := (Submodule.IsPrincipal.span_singleton_generator p).symm
  have hg0 : g ≠ 0 := fun h => hp_ne_bot (by rw [hg_span, h, Ideal.span_singleton_zero])
  have hg_prime : Prime g :=
    (Ideal.span_singleton_prime hg0).mp (hg_span ▸ hp_prime)
  have hg_irred : Irreducible g := hg_prime.irreducible
  have hg_deg : g.degree ≠ 0 := by
    intro h0
    have hunit : IsUnit g := by
      have : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_degree_eq_zero h0
      rw [this]
      exact (Polynomial.isUnit_C).mpr
        (isUnit_iff_ne_zero.mpr fun hc => hg0 (by rw [this, hc, map_zero]))
    exact hg_irred.not_isUnit hunit
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root g hg_deg
  have hdvd : Polynomial.X - Polynomial.C c ∣ g := Polynomial.dvd_iff_isRoot.mpr hc
  have hnotunit : ¬ IsUnit (Polynomial.X - Polynomial.C c) := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    simp at this
  obtain ⟨u, hu⟩ := hdvd
  rcases hg_irred.isUnit_or_isUnit hu with h1 | h2
  · exact (hnotunit h1).elim
  · refine ⟨c, ?_⟩
    rw [hg_span, hu]
    exact Ideal.span_singleton_mul_right_unit h2 _

omit [IsScalarTower F F⟮X⟯ L] in
private lemma surjective_algebraMap_quotient (v : HeightOneSpectrum (ringOfIntegers F L)) :
    Function.Surjective (algebraMap F (ringOfIntegers F L ⧸ v.asIdeal)) := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  let : Field (ringOfIntegers F L ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  obtain ⟨c, hc⟩ := exists_root_under v
  set p := v.asIdeal.under F[X]
  have : p.IsMaximal := (Ideal.IsPrime.under F[X] v.asIdeal).isMaximal (under_ne_bot v)
  let : Field (F[X] ⧸ p) := Ideal.Quotient.field p
  have : Module.Finite (F[X] ⧸ p) (ringOfIntegers F L ⧸ v.asIdeal) := by
    have : Module.Finite F[X] (ringOfIntegers F L ⧸ v.asIdeal) :=
      Module.Finite.of_surjective
        (Ideal.Quotient.mkₐ F[X] v.asIdeal).toLinearMap Ideal.Quotient.mk_surjective
    exact Module.Finite.of_restrictScalars_finite F[X] (F[X] ⧸ p) _
  have hsurj_F_p : Function.Surjective (algebraMap F (F[X] ⧸ p)) := by
    intro x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨q.eval c, ?_⟩
    change Ideal.Quotient.mk p (Polynomial.C (q.eval c)) = Ideal.Quotient.mk p q
    rw [Ideal.Quotient.eq]
    have hdvd : Polynomial.X - Polynomial.C c ∣ Polynomial.C (q.eval c) - q := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub,
        Polynomial.eval_C, sub_self]
    rw [hc, Ideal.mem_span_singleton]
    exact hdvd
  have hsurj_p_v :
      Function.Surjective (algebraMap (F[X] ⧸ p) (ringOfIntegers F L ⧸ v.asIdeal)) := by
    intro y
    have hint : IsIntegral (F[X] ⧸ p) y := Algebra.IsIntegral.isIntegral y
    let eF : F ≃+* (F[X] ⧸ p) :=
      RingEquiv.ofBijective (algebraMap F (F[X] ⧸ p))
        ⟨(algebraMap F (F[X] ⧸ p)).injective, hsurj_F_p⟩
    set m := minpoly (F[X] ⧸ p) y
    have hm_irred : Irreducible m := minpoly.irreducible hint
    set mF := m.map eF.symm.toRingHom
    have hmF_deg : mF.degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_injective eF.symm.injective]
      intro hd
      exact (minpoly.natDegree_pos hint).ne'
        (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hd.le)
    obtain ⟨rF, hrF⟩ := IsAlgClosed.exists_root mF hmF_deg
    have hr : m.IsRoot (eF rF) := by
      rw [Polynomial.IsRoot] at hrF ⊢
      have hev : Polynomial.eval (eF.symm (eF rF)) (Polynomial.map eF.symm.toRingHom m) =
          eF.symm (Polynomial.eval (eF rF) m) :=
        Polynomial.eval_map_apply (p := m) eF.symm.toRingHom (eF rF)
      rw [RingEquiv.symm_apply_apply] at hev
      exact eF.symm.injective (by rw [map_zero, ← hrF, hev])
    have hlin : Polynomial.X - Polynomial.C (eF rF) ∣ m := Polynomial.dvd_iff_isRoot.mpr hr
    obtain ⟨u, hu⟩ := hlin
    have hnu : ¬ IsUnit (Polynomial.X - Polynomial.C (eF rF)) := fun h => by
      have := Polynomial.natDegree_eq_zero_of_isUnit h; simp at this
    rcases hm_irred.isUnit_or_isUnit hu with h1 | h2
    · exact (hnu h1).elim
    · have h0 : Polynomial.aeval y (Polynomial.X - Polynomial.C (eF rF)) = 0 := by
        have hmy : Polynomial.aeval y m = 0 := minpoly.aeval _ y
        rw [hu, map_mul] at hmy
        have hu_ne : Polynomial.aeval y u ≠ 0 := by
          obtain ⟨u', hu'⟩ := h2
          have : Polynomial.aeval y u * Polynomial.aeval y (↑u'⁻¹ : (F[X] ⧸ p)[X]) = 1 := by
            rw [← map_mul, ← hu', Units.mul_inv, map_one]
          intro hz; rw [hz, zero_mul] at this; exact zero_ne_one this
        exact (mul_eq_zero.mp hmy).resolve_right hu_ne
      simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at h0
      exact ⟨eF rF, h0.symm⟩
  intro y
  obtain ⟨z, rfl⟩ := hsurj_p_v y
  obtain ⟨a, rfl⟩ := hsurj_F_p z
  exact ⟨a, IsScalarTower.algebraMap_apply F (F[X] ⧸ p) (ringOfIntegers F L ⧸ v.asIdeal) a⟩

omit [IsScalarTower F F⟮X⟯ L] in
private lemma inertiaDeg_eq_one (v : HeightOneSpectrum (ringOfIntegers F L)) :
    v.asIdeal.inertiaDeg F[X] = 1 := by
  set p := v.asIdeal.under F[X]
  have : v.asIdeal.IsMaximal := v.isMaximal
  have : p.IsMaximal := (Ideal.IsPrime.under F[X] v.asIdeal).isMaximal (under_ne_bot v)
  let : Field (F[X] ⧸ p) := Ideal.Quotient.field p
  let : Field (ringOfIntegers F L ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  rw [Ideal.inertiaDeg_eq_of_isMaximal p v.asIdeal]
  have hsurj : Function.Surjective
      (algebraMap (F[X] ⧸ p) (ringOfIntegers F L ⧸ v.asIdeal)) := by
    intro y
    obtain ⟨a, rfl⟩ := surjective_algebraMap_quotient v y
    exact ⟨algebraMap F (F[X] ⧸ p) a,
      (IsScalarTower.algebraMap_apply F (F[X] ⧸ p) (ringOfIntegers F L ⧸ v.asIdeal) a).symm⟩
  let e : (F[X] ⧸ p) ≃ₗ[F[X] ⧸ p] (ringOfIntegers F L ⧸ v.asIdeal) :=
    LinearEquiv.ofBijective (Algebra.linearMap (F[X] ⧸ p) (ringOfIntegers F L ⧸ v.asIdeal))
      ⟨(algebraMap (F[X] ⧸ p) (ringOfIntegers F L ⧸ v.asIdeal)).injective, hsurj⟩
  rw [← e.finrank_eq, Module.finrank_self]

omit [IsScalarTower F F⟮X⟯ L] in
private lemma relNorm_heightOneSpectrum (v : HeightOneSpectrum (ringOfIntegers F L)) :
    Ideal.relNorm F[X] v.asIdeal = v.asIdeal.under F[X] := by
  set p := v.asIdeal.under F[X]
  have : v.asIdeal.IsMaximal := v.isMaximal
  have : p.IsMaximal := (Ideal.IsPrime.under F[X] v.asIdeal).isMaximal (under_ne_bot v)
  have : Algebra.IsSeparable (FractionRing F[X]) (FractionRing (ringOfIntegers F L)) :=
    Algebra.IsSeparable.of_equiv_equiv
      (FractionRing.algEquiv F[X] F⟮X⟯).symm.toRingEquiv
      (FractionRing.algEquiv (ringOfIntegers F L) L).symm.toRingEquiv
      (fractionRing_algebraMap_comm (F := F) (L := L))
  rw [Ideal.relNorm_eq_pow_of_isMaximal (R := F[X]) (S := ringOfIntegers F L) v.asIdeal p,
    inertiaDeg_eq_one v, pow_one]

omit [IsScalarTower F F⟮X⟯ L] in
private lemma intNorm_associated_prod_linear {a : ringOfIntegers F L} (ha : a ≠ 0) :
    ∃ (s : Finset (HeightOneSpectrum (ringOfIntegers F L)))
      (c : HeightOneSpectrum (ringOfIntegers F L) → F)
      (u : F[X]ˣ),
      (∀ v, v.asIdeal.under F[X] = Ideal.span {Polynomial.X - Polynomial.C (c v)}) ∧
      (∀ v, ordFin (F := F) v (algebraMap (ringOfIntegers F L) L a) ≠ 0 → v ∈ s) ∧
      Algebra.intNorm F[X] (ringOfIntegers F L) a =
        (u : F[X]) * ∏ v ∈ s, (Polynomial.X - Polynomial.C (c v)) ^
          (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {a})).factors := by
  choose c hc using fun v : HeightOneSpectrum (ringOfIntegers F L) => exists_root_under v
  have hI : (Ideal.span {a} : Ideal (ringOfIntegers F L)) ≠ 0 := by
    simpa [Ideal.zero_eq_bot] using ha
  have hfin := Ideal.hasFiniteMulSupport hI
  set s := hfin.toFinset
  have hfact := Ideal.finprod_heightOneSpectrum_factorization hI
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := s) (fun _ h => hfin.mem_toFinset.mpr h)] at hfact
  have hnorm : Ideal.span {Algebra.intNorm F[X] (ringOfIntegers F L) a} =
      Ideal.span {∏ v ∈ s, (Polynomial.X - Polynomial.C (c v)) ^
        ((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {a})).factors)} := by
    conv_lhs => rw [← Ideal.relNorm_singleton F[X] a, ← hfact, map_prod]
    rw [ideal_span_singleton_prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [HeightOneSpectrum.maxPowDividing, map_pow, relNorm_heightOneSpectrum v, hc v,
      Ideal.span_singleton_pow]
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hnorm
  refine ⟨s, c, u⁻¹, hc, fun v hv => ?_, ?_⟩
  · rw [ordFin_algebraMap_eq_count v ha, Nat.cast_ne_zero] at hv
    refine hfin.mem_toFinset.mpr ?_
    simp only [Function.mem_mulSupport, HeightOneSpectrum.maxPowDividing, ne_eq, Ideal.one_eq_top]
    intro htop
    exact v.isPrime.ne_top (top_unique (htop ▸ Ideal.pow_le_self hv))
  · rw [mul_comm, ← hu, mul_assoc, Units.mul_inv, mul_one]

omit [IsScalarTower F F⟮X⟯ L] in
private lemma sum_ordFin_algebraMap_eq_natDegree {a : ringOfIntegers F L} (ha : a ≠ 0) :
    (∑ᶠ v : HeightOneSpectrum (ringOfIntegers F L),
      ordFin (F := F) v (algebraMap (ringOfIntegers F L) L a)) =
      ((Algebra.intNorm F[X] (ringOfIntegers F L) a).natDegree : ℤ) := by
  obtain ⟨s, c, u, _, hsub, heq⟩ := intNorm_associated_prod_linear (F := F) ha
  rw [finsum_eq_sum_of_support_subset _ (s := s) (fun v hv => hsub v hv)]
  have hlin_ne : ∀ v ∈ s, (Polynomial.X - Polynomial.C (c v)) ^
      (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {a})).factors ≠ 0 :=
    fun v _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero (c v))
  have hprod_ne : ∏ v ∈ s, (Polynomial.X - Polynomial.C (c v)) ^
      (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {a})).factors ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hlin_ne
  rw [heq, Polynomial.natDegree_mul u.ne_zero hprod_ne,
    Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, zero_add,
    Polynomial.natDegree_prod s _ hlin_ne, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one,
    ordFin_algebraMap_eq_count v ha]

omit [IsScalarTower F F⟮X⟯ L] in
/-- Sum of finite orders of any nonzero `f : L` equals `intDegree (norm f)`. -/
theorem sum_ordFin_eq_intDegree {f : L} (hf : f ≠ 0) :
    (∑ᶠ v : HeightOneSpectrum (ringOfIntegers F L), ordFin (F := F) v f) =
      RatFunc.intDegree (Algebra.norm F⟮X⟯ f) := by
  obtain ⟨a, b, ha0, hb0, haL, hbL, hf_eq⟩ := exists_div_ringOfIntegers (F := F) hf
  have hsum : (∑ᶠ v : HeightOneSpectrum (ringOfIntegers F L), ordFin (F := F) v f) =
      (∑ᶠ v, ordFin (F := F) v (algebraMap (ringOfIntegers F L) L a)) -
      (∑ᶠ v, ordFin (F := F) v (algebraMap (ringOfIntegers F L) L b)) := by
    have hfun : (fun v : HeightOneSpectrum (ringOfIntegers F L) => ordFin (F := F) v f) =
        fun v => ordFin (F := F) v (algebraMap (ringOfIntegers F L) L a) -
          ordFin (F := F) v (algebraMap (ringOfIntegers F L) L b) := by
      ext v
      rw [hf_eq, ordFin_div v haL hbL]
    rw [hfun]
    exact finsum_sub_distrib (finite_support_ordFin_algebraMap ha0)
      (finite_support_ordFin_algebraMap hb0)
  rw [hsum, sum_ordFin_algebraMap_eq_natDegree ha0, sum_ordFin_algebraMap_eq_natDegree hb0,
    hf_eq, norm_div_eq hbL,
    ← Algebra.algebraMap_intNorm (A := F[X]) (K := F⟮X⟯) (L := L) a,
    ← Algebra.algebraMap_intNorm (A := F[X]) (K := F⟮X⟯) (L := L) b]
  have hna : algebraMap F[X] F⟮X⟯ (Algebra.intNorm F[X] (ringOfIntegers F L) a) ≠ 0 := by
    rw [Algebra.algebraMap_intNorm (L := L)]
    exact (Algebra.norm_eq_zero_iff (R := F⟮X⟯)).not.mpr haL
  have hnb : algebraMap F[X] F⟮X⟯ (Algebra.intNorm F[X] (ringOfIntegers F L) b) ≠ 0 := by
    rw [Algebra.algebraMap_intNorm (L := L)]
    exact (Algebra.norm_eq_zero_iff (R := F⟮X⟯)).not.mpr hbL
  rw [RatFunc.intDegree_div hna hnb, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]

omit [IsScalarTower F F⟮X⟯ L] in
private lemma sum_placesOverX_algebraMap_eq_ordX {a : ringOfIntegers F L} (ha : a ≠ 0) :
    (∑ v ∈ placesOverX (F := F) (L := L),
      ordFin (F := F) v (algebraMap (ringOfIntegers F L) L a)) =
      ordX F (algebraMap F[X] F⟮X⟯ (Algebra.intNorm F[X] (ringOfIntegers F L) a)) := by
  classical
  obtain ⟨s, c, u, hc, hsub, heq⟩ := intNorm_associated_prod_linear (F := F) ha
  have hX_mem : ∀ v : HeightOneSpectrum (ringOfIntegers F L),
      v ∈ placesOverX (F := F) (L := L) ↔ c v = 0 := by
    intro v
    rw [mem_placesOverX_iff]
    change Polynomial.X ∈ v.asIdeal.under F[X] ↔ c v = 0
    rw [hc v, Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot,
      Polynomial.eval_X]
  have hlin_ne : ∀ v ∈ s, (algebraMap F[X] F⟮X⟯ (Polynomial.X - Polynomial.C (c v))) ^
      (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {a})).factors ≠ 0 :=
    fun v _ => pow_ne_zero _ ((map_ne_zero_iff _ (IsFractionRing.injective F[X] F⟮X⟯)).mpr
      (Polynomial.X_sub_C_ne_zero (c v)))
  have hu_eval : (u : F[X]).eval 0 ≠ 0 := by
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    intro h0
    rw [hC, Polynomial.eval_C] at h0
    exact u.ne_zero (by rw [hC, h0, map_zero])
  have hu_ne : algebraMap F[X] F⟮X⟯ (u : F[X]) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] F⟮X⟯)).mpr u.ne_zero
  have hprod_ne : ∏ v ∈ s, (algebraMap F[X] F⟮X⟯ (Polynomial.X - Polynomial.C (c v))) ^
      (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {a})).factors ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hlin_ne
  rw [heq, map_mul, map_prod]
  simp_rw [map_pow]
  rw [ordX_mul F hu_ne hprod_ne, ordX_algebraMap_of_eval_zero_ne_zero F hu_eval, zero_add]
  have hord_prod : ∀ (t : Finset (HeightOneSpectrum (ringOfIntegers F L)))
      (f : HeightOneSpectrum (ringOfIntegers F L) → F⟮X⟯),
      (∀ v ∈ t, f v ≠ 0) → ordX F (∏ v ∈ t, f v) = ∑ v ∈ t, ordX F (f v) := by
    intro t
    induction t using Finset.cons_induction with
    | empty => intro _ _; simp
    | cons x t hx ih =>
      intro f hf
      rw [Finset.prod_cons, Finset.sum_cons,
        ordX_mul F (hf x (Finset.mem_cons_self _ _))
          (Finset.prod_ne_zero_iff.mpr fun y hy => hf y (Finset.mem_cons_of_mem hy)),
        ih f (fun y hy => hf y (Finset.mem_cons_of_mem hy))]
  rw [hord_prod s _ hlin_ne]
  have hterm : ∀ v ∈ s,
      ordX F ((algebraMap F[X] F⟮X⟯ (Polynomial.X - Polynomial.C (c v))) ^
        (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {a})).factors) =
      if v ∈ placesOverX (F := F) (L := L) then
        ordFin (F := F) v (algebraMap (ringOfIntegers F L) L a) else 0 := by
    intro v _
    have hne : algebraMap F[X] F⟮X⟯ (Polynomial.X - Polynomial.C (c v)) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective F[X] F⟮X⟯)).mpr
        (Polynomial.X_sub_C_ne_zero (c v))
    rw [ordX_pow F hne, ordFin_algebraMap_eq_count v ha]
    by_cases hv : v ∈ placesOverX (F := F) (L := L)
    · rw [ite_eq_left hv, (hX_mem v).mp hv, map_zero, sub_zero, RatFunc.algebraMap_X, ordX_X,
        mul_one]
    · rw [ite_eq_right hv]
      have hcv : c v ≠ 0 := mt (hX_mem v).mpr hv
      have hev : (Polynomial.X - Polynomial.C (c v)).eval 0 ≠ 0 := by simp [hcv]
      rw [ordX_algebraMap_of_eval_zero_ne_zero F hev, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  symm
  refine Finset.sum_subset (fun v hv => (Finset.mem_filter.mp hv).2) fun v hv hvnot => ?_
  by_contra hnz
  exact hvnot (Finset.mem_filter.mpr ⟨hsub v hnz, hv⟩)

omit [IsScalarTower F F⟮X⟯ L] in
/-- Sum of orders at primes over `(X)` equals `ord_X (norm f)`. -/
theorem sum_placesOverX_eq_ordX {f : L} (hf : f ≠ 0) :
    (∑ v ∈ placesOverX (F := F) (L := L), ordFin (F := F) v f) =
      ordX F (Algebra.norm F⟮X⟯ f) := by
  obtain ⟨a, b, ha0, hb0, haL, hbL, hf_eq⟩ := exists_div_ringOfIntegers (F := F) hf
  have hna : algebraMap F[X] F⟮X⟯ (Algebra.intNorm F[X] (ringOfIntegers F L) a) ≠ 0 := by
    rw [Algebra.algebraMap_intNorm (L := L)]
    exact (Algebra.norm_eq_zero_iff (R := F⟮X⟯)).not.mpr haL
  have hnb : algebraMap F[X] F⟮X⟯ (Algebra.intNorm F[X] (ringOfIntegers F L) b) ≠ 0 := by
    rw [Algebra.algebraMap_intNorm (L := L)]
    exact (Algebra.norm_eq_zero_iff (R := F⟮X⟯)).not.mpr hbL
  calc (∑ v ∈ placesOverX (F := F) (L := L), ordFin (F := F) v f)
      = ∑ v ∈ placesOverX (F := F) (L := L),
          (ordFin (F := F) v (algebraMap (ringOfIntegers F L) L a) -
            ordFin (F := F) v (algebraMap (ringOfIntegers F L) L b)) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [hf_eq, ordFin_div v haL hbL]
    _ = (∑ v ∈ placesOverX (F := F) (L := L),
          ordFin (F := F) v (algebraMap (ringOfIntegers F L) L a)) -
        (∑ v ∈ placesOverX (F := F) (L := L),
          ordFin (F := F) v (algebraMap (ringOfIntegers F L) L b)) := Finset.sum_sub_distrib _ _
    _ = ordX F (algebraMap F[X] F⟮X⟯ (Algebra.intNorm F[X] (ringOfIntegers F L) a)) -
        ordX F (algebraMap F[X] F⟮X⟯ (Algebra.intNorm F[X] (ringOfIntegers F L) b)) := by
        rw [sum_placesOverX_algebraMap_eq_ordX ha0, sum_placesOverX_algebraMap_eq_ordX hb0]
    _ = ordX F (Algebra.norm F⟮X⟯ f) := by
        rw [hf_eq, norm_div_eq hbL,
          ← Algebra.algebraMap_intNorm (A := F[X]) (K := F⟮X⟯) (L := L) a,
          ← Algebra.algebraMap_intNorm (A := F[X]) (K := F⟮X⟯) (L := L) b,
          ordX_div F hna hnb]

end ProductFormula

section InvFieldSection

/-- A type wrapper around `L` whose `F⟮X⟯`-algebra structure is twisted by `X ↦ X⁻¹`,
so infinite places of `L` become finite places over `(X)` in `InvField F L`. -/
structure InvField (F L : Type*) where
  /-- Underlying element of `L`. -/
  val : L

@[ext]
lemma InvField.ext {F L : Type*} {x y : InvField F L} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp_all

variable {F L : Type*} [Field F] [Field L]

instance : Field (InvField F L) where
  zero := ⟨0⟩
  one := ⟨1⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  mul x y := ⟨x.val * y.val⟩
  inv x := ⟨x.val⁻¹⟩
  div x y := ⟨x.val / y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  npow n x := ⟨x.val ^ n⟩
  zpow n x := ⟨x.val ^ n⟩
  qsmul q x := ⟨q • x.val⟩
  nnqsmul q x := ⟨q • x.val⟩
  natCast n := ⟨n⟩
  intCast n := ⟨n⟩
  ratCast q := ⟨q⟩
  nnratCast q := ⟨q⟩
  add_assoc _ _ _ := InvField.ext (add_assoc _ _ _)
  zero_add _ := InvField.ext (zero_add _)
  add_zero _ := InvField.ext (add_zero _)
  add_comm _ _ := InvField.ext (add_comm _ _)
  neg_add_cancel _ := InvField.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := InvField.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := InvField.ext (zero_nsmul _)
  nsmul_succ _ _ := InvField.ext (succ_nsmul _ _)
  zsmul_zero' _ := InvField.ext (zero_zsmul _)
  zsmul_succ' n a := InvField.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := InvField.ext (SubNegMonoid.zsmul_neg' n a.val)
  mul_assoc _ _ _ := InvField.ext (mul_assoc _ _ _)
  one_mul _ := InvField.ext (one_mul _)
  mul_one _ := InvField.ext (mul_one _)
  mul_comm _ _ := InvField.ext (mul_comm _ _)
  left_distrib _ _ _ := InvField.ext (left_distrib _ _ _)
  right_distrib _ _ _ := InvField.ext (right_distrib _ _ _)
  zero_mul _ := InvField.ext (zero_mul _)
  mul_zero _ := InvField.ext (mul_zero _)
  npow_zero _ := InvField.ext (pow_zero _)
  npow_succ _ _ := InvField.ext (pow_succ _ _)
  natCast_zero := InvField.ext Nat.cast_zero
  natCast_succ n := InvField.ext (Nat.cast_succ n)
  intCast_ofNat n := InvField.ext (Int.cast_natCast n)
  intCast_negSucc n := InvField.ext (Int.cast_negSucc n)
  exists_pair_ne := ⟨⟨0⟩, ⟨1⟩, fun h => zero_ne_one (congr_arg InvField.val h)⟩
  mul_inv_cancel _ ha := InvField.ext (mul_inv_cancel₀ fun h => ha (InvField.ext h))
  inv_zero := InvField.ext inv_zero
  div_eq_mul_inv _ _ := InvField.ext (div_eq_mul_inv _ _)
  zpow_zero' _ := InvField.ext (zpow_zero _)
  zpow_succ' n a := InvField.ext (DivInvMonoid.zpow_succ' n a.val)
  zpow_neg' n a := InvField.ext (DivInvMonoid.zpow_neg' n a.val)
  ratCast_def q := InvField.ext (Rat.cast_def q)
  qsmul_def q a := InvField.ext (DivisionRing.qsmul_def q a.val)
  nnratCast_def q := InvField.ext (NNRat.cast_def q)
  nnqsmul_def q a := InvField.ext (DivisionSemiring.nnqsmul_def q a.val)

/-- Ring equivalence between `L` and `InvField F L`. -/
def invFieldEquiv : L ≃+* InvField F L where
  toFun x := ⟨x⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

omit [Field F] in
@[simp]
lemma invFieldEquiv_val (x : L) : (invFieldEquiv (F := F) x).val = x := rfl

omit [Field F] in
@[simp]
lemma invFieldEquiv_symm_apply (x : InvField F L) :
    (invFieldEquiv (F := F)).symm x = x.val := rfl

variable [Algebra F L] [Algebra F[X] L] [Algebra F⟮X⟯ L]
  [IsScalarTower F F[X] L] [IsScalarTower F F⟮X⟯ L] [IsScalarTower F[X] F⟮X⟯ L]

instance : Algebra F (InvField F L) :=
  ((invFieldEquiv (F := F) (L := L)).toRingHom.comp (algebraMap F L)).toAlgebra

instance : Algebra F⟮X⟯ (InvField F L) :=
  ((invFieldEquiv (F := F) (L := L)).toRingHom.comp
    ((algebraMap F⟮X⟯ L).comp (invEquiv F).toRingHom)).toAlgebra

instance : Algebra F[X] (InvField F L) :=
  ((algebraMap F⟮X⟯ (InvField F L)).comp (algebraMap F[X] F⟮X⟯)).toAlgebra

instance : IsScalarTower F F⟮X⟯ (InvField F L) :=
  IsScalarTower.of_algebraMap_eq' <| by
    ext c
    change algebraMap F L c = algebraMap F⟮X⟯ L (invEquiv F (algebraMap F F⟮X⟯ c))
    rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply F F⟮X⟯ L]

instance : IsScalarTower F[X] F⟮X⟯ (InvField F L) :=
  IsScalarTower.of_algebraMap_eq' rfl

instance : IsScalarTower F F[X] (InvField F L) :=
  IsScalarTower.of_algebraMap_eq' <| by
    ext c
    change algebraMap F L c =
      algebraMap F⟮X⟯ L (invEquiv F (algebraMap F[X] F⟮X⟯ (algebraMap F F[X] c)))
    rw [← IsScalarTower.algebraMap_apply F F[X] F⟮X⟯, AlgEquiv.commutes,
      ← IsScalarTower.algebraMap_apply F F⟮X⟯ L]

omit [Algebra F L] [Algebra F[X] L] [IsScalarTower F F[X] L]
  [IsScalarTower F F⟮X⟯ L] [IsScalarTower F[X] F⟮X⟯ L] in
lemma invFieldEquiv_algebraMap_ratFunc (h : F⟮X⟯) :
    algebraMap F⟮X⟯ (InvField F L) (invEquiv F h) =
      invFieldEquiv (F := F) (algebraMap F⟮X⟯ L h) := by
  change (⟨algebraMap F⟮X⟯ L (invEquiv F (invEquiv F h))⟩ : InvField F L) = _
  rw [invEquiv_invEquiv]
  rfl

omit [Algebra F L] [Algebra F[X] L] [IsScalarTower F F[X] L]
  [IsScalarTower F F⟮X⟯ L] [IsScalarTower F[X] F⟮X⟯ L] in
instance [FunctionField F L] : FunctionField F (InvField F L) := by
  let b := Module.finBasis F⟮X⟯ L
  let f : (Fin (Module.finrank F⟮X⟯ L) → F⟮X⟯) →ₗ[F⟮X⟯] InvField F L :=
    { toFun := fun v => ∑ i, v i • invFieldEquiv (F := F) (b i)
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [Finset.smul_sum, smul_smul] }
  exact Module.Finite.of_surjective f (fun y => by
    refine ⟨fun i => invEquiv F (b.repr y.val i), ?_⟩
    apply invFieldEquiv.symm.injective
    have hsum : (invFieldEquiv (F := F)).symm
        (∑ i, invEquiv F (b.repr y.val i) • invFieldEquiv (F := F) (b i)) =
        ∑ i, algebraMap F⟮X⟯ L (invEquiv F (invEquiv F (b.repr y.val i))) * b i := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def]
      rfl
    change (invFieldEquiv (F := F)).symm
        (∑ i, invEquiv F (b.repr y.val i) • invFieldEquiv (F := F) (b i)) = y.val
    rw [hsum]
    simp_rw [invEquiv_invEquiv, ← Algebra.smul_def]
    exact b.sum_repr y.val)

omit [Algebra F L] [Algebra F[X] L] [IsScalarTower F F[X] L]
  [IsScalarTower F F⟮X⟯ L] [IsScalarTower F[X] F⟮X⟯ L] in
instance [Algebra.IsSeparable F⟮X⟯ L] : Algebra.IsSeparable F⟮X⟯ (InvField F L) :=
  Algebra.IsSeparable.of_equiv_equiv (invEquiv F).toRingEquiv (invFieldEquiv (F := F) (L := L))
    (RingHom.ext fun h => invFieldEquiv_algebraMap_ratFunc (L := L) h)

omit [Algebra F L] [Algebra F[X] L] [IsScalarTower F F[X] L]
  [IsScalarTower F F⟮X⟯ L] [IsScalarTower F[X] F⟮X⟯ L] in
lemma norm_invFieldEquiv (f : L) :
    Algebra.norm F⟮X⟯ (invFieldEquiv (F := F) f) = invEquiv F (Algebra.norm F⟮X⟯ f) := by
  have h := Algebra.norm_eq_of_equiv_equiv (invEquiv F).toRingEquiv
    (invFieldEquiv (F := F) (L := L))
    (RingHom.ext fun x => invFieldEquiv_algebraMap_ratFunc (L := L) x) f
  calc Algebra.norm F⟮X⟯ (invFieldEquiv (F := F) f)
      = invEquiv F (invEquiv F (Algebra.norm F⟮X⟯ (invFieldEquiv (F := F) f))) :=
          (invEquiv_invEquiv F _).symm
    _ = invEquiv F (Algebra.norm F⟮X⟯ f) := by rw [h]; rfl

end InvFieldSection

section OrdInfSection

variable {F L : Type*} [Field F] [Field L] [Algebra F⟮X⟯ L] [FunctionField F L]
  [Algebra.IsSeparable F⟮X⟯ L]

/-- The finite set of infinite places of `L / F(X)`. -/
def infPlaces : Finset (HeightOneSpectrum (ringOfIntegers F (InvField F L))) :=
  placesOverX (F := F) (L := InvField F L)

/-- Additive order of `f : L` at an infinite place `w`. -/
def ordInf (w : HeightOneSpectrum (ringOfIntegers F (InvField F L))) (f : L) : ℤ :=
  ordFin (F := F) (L := InvField F L) w (invFieldEquiv (F := F) f)

@[simp]
lemma ordInf_zero (w : HeightOneSpectrum (ringOfIntegers F (InvField F L))) :
    ordInf (F := F) (L := L) w 0 = 0 := by
  simp [ordInf]

@[simp]
lemma ordInf_one (w : HeightOneSpectrum (ringOfIntegers F (InvField F L))) :
    ordInf (F := F) (L := L) w 1 = 0 := by
  simp [ordInf]

@[simp]
lemma ordInf_neg (w : HeightOneSpectrum (ringOfIntegers F (InvField F L))) (f : L) :
    ordInf (F := F) (L := L) w (-f) = ordInf (F := F) (L := L) w f := by
  simp [ordInf]

lemma ordInf_mul (w : HeightOneSpectrum (ringOfIntegers F (InvField F L))) {f g : L}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    ordInf (F := F) (L := L) w (f * g) =
      ordInf (F := F) (L := L) w f + ordInf (F := F) (L := L) w g := by
  rw [ordInf, map_mul, ordFin_mul w ((map_ne_zero_iff _ invFieldEquiv.injective).mpr hf)
    ((map_ne_zero_iff _ invFieldEquiv.injective).mpr hg)]
  rfl

@[simp]
lemma ordInf_inv (w : HeightOneSpectrum (ringOfIntegers F (InvField F L))) (f : L) :
    ordInf (F := F) (L := L) w f⁻¹ = -ordInf (F := F) (L := L) w f := by
  rw [ordInf, map_inv₀, ordFin_inv]
  rfl

lemma ordInf_div (w : HeightOneSpectrum (ringOfIntegers F (InvField F L))) {f g : L}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    ordInf (F := F) (L := L) w (f / g) =
      ordInf (F := F) (L := L) w f - ordInf (F := F) (L := L) w g := by
  rw [ordInf, map_div₀, ordFin_div w ((map_ne_zero_iff _ invFieldEquiv.injective).mpr hf)
    ((map_ne_zero_iff _ invFieldEquiv.injective).mpr hg)]
  rfl

lemma ordInf_pow (w : HeightOneSpectrum (ringOfIntegers F (InvField F L))) {f : L}
    (hf : f ≠ 0) (n : ℕ) :
    ordInf (F := F) (L := L) w (f ^ n) = (n : ℤ) * ordInf (F := F) (L := L) w f := by
  rw [ordInf, map_pow, ordFin_pow w ((map_ne_zero_iff _ invFieldEquiv.injective).mpr hf)]
  rfl

lemma ordInf_add_ge_min (w : HeightOneSpectrum (ringOfIntegers F (InvField F L))) {f g : L}
    (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f + g ≠ 0) :
    min (ordInf (F := F) (L := L) w f) (ordInf (F := F) (L := L) w g) ≤
      ordInf (F := F) (L := L) w (f + g) := by
  rw [ordInf, ordInf, ordInf, map_add]
  exact ordFin_add_ge_min w ((map_ne_zero_iff _ invFieldEquiv.injective).mpr hf)
    ((map_ne_zero_iff _ invFieldEquiv.injective).mpr hg)
    ((map_ne_zero_iff _ invFieldEquiv.injective).mpr hfg)

lemma ordInf_add_eq_left_of_lt (w : HeightOneSpectrum (ringOfIntegers F (InvField F L)))
    {f g : L} (hf : f ≠ 0) (hg : g ≠ 0)
    (hlt : ordInf (F := F) (L := L) w f < ordInf (F := F) (L := L) w g) :
    ordInf (F := F) (L := L) w (f + g) = ordInf (F := F) (L := L) w f := by
  rw [ordInf, ordInf, map_add]
  exact ordFin_add_eq_left_of_lt w ((map_ne_zero_iff _ invFieldEquiv.injective).mpr hf)
    ((map_ne_zero_iff _ invFieldEquiv.injective).mpr hg) hlt

lemma ordInf_algebraMap_F [Algebra F L] [IsScalarTower F F⟮X⟯ L]
    (w : HeightOneSpectrum (ringOfIntegers F (InvField F L))) (c : F) :
    ordInf (F := F) (L := L) w (algebraMap F L c) = 0 :=
  ordFin_algebraMap_F (F := F) (L := InvField F L) w c

end OrdInfSection

section InfinitePlacesAndHeight

variable {F L : Type*} [Field F] [IsAlgClosed F] [Field L] [Algebra F L] [Algebra F[X] L]
  [Algebra F⟮X⟯ L] [IsScalarTower F F[X] L] [IsScalarTower F F⟮X⟯ L]
  [IsScalarTower F[X] F⟮X⟯ L] [FunctionField F L] [Algebra.IsSeparable F⟮X⟯ L]

local instance ringOfIntegers_faithfulSMul' :
    FaithfulSMul F[X] (ringOfIntegers F L) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr (ringOfIntegers.algebraMap_injective F L)

local instance ringOfIntegers_isTorsionFree' :
    Module.IsTorsionFree F[X] (ringOfIntegers F L) :=
  Module.IsTorsionFree.of_smul_eq_zero fun {p x} h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    exact h.imp (fun hp => ringOfIntegers.algebraMap_injective F L (by simpa using hp)) id

/-- The Product Formula for a finite separable function field `L / F(X)` with `F` algebraically
closed: the sum of orders of any nonzero `f : L` over all finite and infinite places is `0`. -/
theorem sum_ordFin_add_sum_ordInf_eq_zero {f : L} (hf : f ≠ 0) :
    (∑ᶠ v : HeightOneSpectrum (ringOfIntegers F L), ordFin (F := F) v f) +
      (∑ w ∈ infPlaces (F := F) (L := L), ordInf (F := F) (L := L) w f) = 0 := by
  have hf' : invFieldEquiv (F := F) f ≠ 0 :=
    (map_ne_zero_iff _ invFieldEquiv.injective).mpr hf
  have hnorm0 : Algebra.norm F⟮X⟯ f ≠ 0 := (Algebra.norm_eq_zero_iff (R := F⟮X⟯)).not.mpr hf
  rw [sum_ordFin_eq_intDegree hf, infPlaces]
  change RatFunc.intDegree (Algebra.norm F⟮X⟯ f) +
    (∑ w ∈ placesOverX (F := F) (L := InvField F L),
      ordFin (F := F) (L := InvField F L) w (invFieldEquiv (F := F) f)) = 0
  rw [sum_placesOverX_eq_ordX (F := F) (L := InvField F L) hf',
    norm_invFieldEquiv f, ordX_invEquiv_eq_neg_intDegree F hnorm0, add_neg_cancel]

omit [IsAlgClosed F] [Algebra F L] [IsScalarTower F F[X] L] [IsScalarTower F F⟮X⟯ L] in
private lemma nonempty_heightOneSpectrum :
    Nonempty (HeightOneSpectrum (ringOfIntegers F L)) := by
  have hX_not_unit : ¬ IsUnit (algebraMap F[X] (ringOfIntegers F L) Polynomial.X) := by
    intro hu
    have h1 : IsUnit (Algebra.intNorm F[X] (ringOfIntegers F L)
        (algebraMap F[X] (ringOfIntegers F L) Polynomial.X)) := hu.map _
    have hnorm : algebraMap F[X] F⟮X⟯
        (Algebra.intNorm F[X] (ringOfIntegers F L)
          (algebraMap F[X] (ringOfIntegers F L) Polynomial.X)) =
        (RatFunc.X : F⟮X⟯) ^ Module.finrank F⟮X⟯ L := by
      rw [Algebra.algebraMap_intNorm (L := L),
        ← IsScalarTower.algebraMap_apply F[X] (ringOfIntegers F L) L,
        IsScalarTower.algebraMap_apply F[X] F⟮X⟯ L,
        RatFunc.algebraMap_X, Algebra.norm_algebraMap]
    have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit h1
    have hdeg_rat : RatFunc.intDegree (algebraMap F[X] F⟮X⟯
        (Algebra.intNorm F[X] (ringOfIntegers F L)
          (algebraMap F[X] (ringOfIntegers F L) Polynomial.X))) = 0 := by
      rw [RatFunc.intDegree_polynomial, hdeg0, Nat.cast_zero]
    rw [hnorm] at hdeg_rat
    have hpow_deg : ∀ n : ℕ, RatFunc.intDegree ((RatFunc.X : F⟮X⟯) ^ n) = (n : ℤ) := by
      intro n
      rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial,
        Polynomial.natDegree_X_pow]
    rw [hpow_deg] at hdeg_rat
    exact (Module.finrank_pos (R := F⟮X⟯) (M := L)).ne' (Int.ofNat_eq_zero.mp hdeg_rat)
  have hne_top : Ideal.span {algebraMap F[X] (ringOfIntegers F L) Polynomial.X} ≠ ⊤ := by
    rw [ne_eq, Ideal.span_singleton_eq_top]
    exact hX_not_unit
  obtain ⟨M, hM_max, hle⟩ := Ideal.exists_le_maximal _ hne_top
  have hM_ne_bot : M ≠ ⊥ := by
    intro hbot
    have hmem : algebraMap F[X] (ringOfIntegers F L) Polynomial.X ∈ M :=
      hle (Ideal.subset_span (Set.mem_singleton _))
    rw [hbot, Ideal.mem_bot] at hmem
    exact Polynomial.X_ne_zero (ringOfIntegers.algebraMap_injective F L (by simp [hmem]))
  exact ⟨⟨M, hM_max.isPrime, hM_ne_bot⟩⟩

/-- Constant characterization: an element of `L` with nonnegative order at all finite and infinite
places lies in the constant field `F`. -/
theorem mem_range_algebraMap_of_ord_nonneg {f : L}
    (hfin : ∀ v : HeightOneSpectrum (ringOfIntegers F L), 0 ≤ ordFin (F := F) v f)
    (hinf : ∀ w ∈ infPlaces (F := F) (L := L), 0 ≤ ordInf (F := F) (L := L) w f) :
    f ∈ Set.range (algebraMap F L) := by
  classical
  have hval : ∀ v : HeightOneSpectrum (ringOfIntegers F L), v.valuation L f ≤ 1 :=
    fun v => (ordFin_nonneg_iff_valuation_le_one v f).mp (hfin v)
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one L f hval
  obtain ⟨v₀⟩ := nonempty_heightOneSpectrum (F := F) (L := L)
  obtain ⟨c, hc⟩ := surjective_algebraMap_quotient v₀ (Ideal.Quotient.mk v₀.asIdeal a)
  refine ⟨c, ?_⟩
  by_contra hne
  set g := f - algebraMap F L c
  have hg0 : g ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hg_int : g = algebraMap (ringOfIntegers F L) L
      (a - algebraMap F (ringOfIntegers F L) c) := by
    rw [map_sub, ha, ← IsScalarTower.algebraMap_apply F (ringOfIntegers F L) L]
  have ha_sub_ne : a - algebraMap F (ringOfIntegers F L) c ≠ 0 :=
    fun h => hg0 (by rw [hg_int, h, map_zero])
  have ha_sub_mem : a - algebraMap F (ringOfIntegers F L) c ∈ v₀.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
    change Ideal.Quotient.mk v₀.asIdeal a - algebraMap F (ringOfIntegers F L ⧸ v₀.asIdeal) c = 0
    rw [hc, sub_self]
  have hpos : 0 < ordFin (F := F) v₀ g :=
    hg_int ▸ (ordFin_algebraMap_pos_iff v₀ ha_sub_ne).mpr ha_sub_mem
  have hfin_g : ∀ v : HeightOneSpectrum (ringOfIntegers F L), 0 ≤ ordFin (F := F) v g :=
    fun v => hg_int ▸ ordFin_algebraMap_nonneg v _
  have hinf_g : ∀ w ∈ infPlaces (F := F) (L := L), 0 ≤ ordInf (F := F) (L := L) w g := by
    intro w hw
    by_cases hf0 : f = 0
    · simp only [g, hf0, zero_sub, ordInf_neg, ordInf_algebraMap_F, le_refl]
    · by_cases hc0 : c = 0
      · simp only [g, hc0, map_zero, sub_zero]
        exact hinf w hw
      · have hne_c : -algebraMap F L c ≠ 0 :=
          neg_ne_zero.mpr ((map_ne_zero_iff _ (algebraMap F L).injective).mpr hc0)
        have hmin := ordInf_add_ge_min w hf0 hne_c (by simpa [g, sub_eq_add_neg] using hg0)
        rw [ordInf_neg, ordInf_algebraMap_F] at hmin
        exact le_trans (le_min (hinf w hw) le_rfl) (by simpa [g, sub_eq_add_neg] using hmin)
  have hfin_sum : ordFin (F := F) v₀ g ≤
      ∑ᶠ v : HeightOneSpectrum (ringOfIntegers F L), ordFin (F := F) v g := by
    have hsupp := finite_support_ordFin (F := F) g
    set s := insert v₀ hsupp.toFinset
    rw [finsum_eq_sum_of_support_subset _ (s := s) (fun v hv => Finset.mem_insert_of_mem
      (hsupp.mem_toFinset.mpr hv))]
    exact Finset.single_le_sum (fun v _ => hfin_g v) (Finset.mem_insert_self v₀ _)
  have hinf_sum : 0 ≤ ∑ w ∈ infPlaces (F := F) (L := L), ordInf (F := F) (L := L) w g :=
    Finset.sum_nonneg hinf_g
  have hpf := sum_ordFin_add_sum_ordInf_eq_zero (F := F) hg0
  omega

omit [IsAlgClosed F] [Algebra F L] [IsScalarTower F F[X] L] [IsScalarTower F F⟮X⟯ L] in
/-- The height (degree of the divisor of poles) of `f : L`. -/
def ffHeight (f : L) : ℕ :=
  (∑ᶠ v : HeightOneSpectrum (ringOfIntegers F L),
    (max 0 (-ordFin (F := F) v f)).toNat) +
  ∑ w ∈ infPlaces (F := F) (L := L), (max 0 (-ordInf (F := F) (L := L) w f)).toNat

omit [IsAlgClosed F] [Algebra F L] [IsScalarTower F F[X] L] [IsScalarTower F F⟮X⟯ L] in
lemma ffHeight_coe (f : L) :
    (ffHeight (F := F) f : ℤ) =
      (∑ᶠ v : HeightOneSpectrum (ringOfIntegers F L), max (0 : ℤ) (-ordFin (F := F) v f)) +
      ∑ w ∈ infPlaces (F := F) (L := L), max (0 : ℤ) (-ordInf (F := F) (L := L) w f) := by
  classical
  rw [ffHeight, Nat.cast_add, Nat.cast_sum]
  congr 1
  · have h1 := finite_support_neg_ordFin_toNat (F := F) f
    have h2 := finite_support_neg_ordFin (F := F) f
    set s := h1.toFinset ∪ h2.toFinset
    rw [finsum_eq_sum_of_support_subset _ (s := s)
        (fun v hv => Finset.mem_union_left _ (h1.mem_toFinset.mpr hv)),
      finsum_eq_sum_of_support_subset _ (s := s)
        (fun v hv => Finset.mem_union_right _ (h2.mem_toFinset.mpr hv)),
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => Int.toNat_of_nonneg (le_max_left _ _)
  · refine Finset.sum_congr rfl fun w _ => Int.toNat_of_nonneg (le_max_left _ _)

/-- By the Product Formula, the height equals the sum of zero orders. -/
theorem ffHeight_eq_sum_pos (f : L) :
    (ffHeight (F := F) f : ℤ) =
      (∑ᶠ v : HeightOneSpectrum (ringOfIntegers F L), max (0 : ℤ) (ordFin (F := F) v f)) +
      ∑ w ∈ infPlaces (F := F) (L := L), max (0 : ℤ) (ordInf (F := F) (L := L) w f) := by
  by_cases hf : f = 0
  · subst hf; simp [ffHeight]
  · rw [ffHeight_coe]
    have hpf := sum_ordFin_add_sum_ordInf_eq_zero (F := F) hf
    have hfin_split :
        (∑ᶠ v : HeightOneSpectrum (ringOfIntegers F L), ordFin (F := F) v f) =
        (∑ᶠ v, max (0 : ℤ) (ordFin (F := F) v f)) -
        (∑ᶠ v, max (0 : ℤ) (-ordFin (F := F) v f)) := by
      rw [← finsum_sub_distrib (finite_support_pos_ordFin f) (finite_support_neg_ordFin f)]
      congr 1; ext v; omega
    have hinf_split :
        (∑ w ∈ infPlaces (F := F) (L := L), ordInf (F := F) (L := L) w f) =
        (∑ w ∈ infPlaces (F := F) (L := L), max (0 : ℤ) (ordInf (F := F) (L := L) w f)) -
        (∑ w ∈ infPlaces (F := F) (L := L), max (0 : ℤ) (-ordInf (F := F) (L := L) w f)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => by omega
    omega

omit [IsAlgClosed F] [Algebra F L] [IsScalarTower F F[X] L] [IsScalarTower F F⟮X⟯ L] in
@[simp]
lemma ffHeight_zero : ffHeight (F := F) (L := L) 0 = 0 := by
  simp [ffHeight]

omit [IsAlgClosed F] in
@[simp]
lemma ffHeight_algebraMap (c : F) : ffHeight (F := F) (algebraMap F L c) = 0 := by
  simp [ffHeight, ordFin_algebraMap_F, ordInf_algebraMap_F]

omit [IsAlgClosed F] [Algebra F L] [IsScalarTower F F[X] L] [IsScalarTower F F⟮X⟯ L] in
@[simp]
lemma ffHeight_neg (f : L) : ffHeight (F := F) (-f) = ffHeight (F := F) f := by
  simp [ffHeight]

@[simp]
lemma ffHeight_inv (f : L) : ffHeight (F := F) f⁻¹ = ffHeight (F := F) f := by
  have h1 := ffHeight_coe (F := F) f⁻¹
  have h2 := ffHeight_eq_sum_pos (F := F) f
  simp only [ordFin_inv, ordInf_inv, neg_neg] at h1
  exact Int.ofNat.inj (h1.trans h2.symm)

theorem ffHeight_eq_zero_iff {f : L} :
    ffHeight (F := F) f = 0 ↔ f ∈ Set.range (algebraMap F L) := by
  classical
  constructor
  · intro h0
    have h0' : (ffHeight (F := F) f : ℤ) = 0 := by exact_mod_cast h0
    rw [ffHeight_coe] at h0'
    have h1 : 0 ≤ ∑ᶠ v : HeightOneSpectrum (ringOfIntegers F L),
        max (0 : ℤ) (-ordFin (F := F) v f) :=
      finsum_nonneg fun _ => le_max_left _ _
    have h2 : 0 ≤ ∑ w ∈ infPlaces (F := F) (L := L),
        max (0 : ℤ) (-ordInf (F := F) (L := L) w f) :=
      Finset.sum_nonneg fun _ _ => le_max_left _ _
    have hfin0 : (∑ᶠ v : HeightOneSpectrum (ringOfIntegers F L),
        max (0 : ℤ) (-ordFin (F := F) v f)) = 0 := by omega
    have hinf0 : (∑ w ∈ infPlaces (F := F) (L := L),
        max (0 : ℤ) (-ordInf (F := F) (L := L) w f)) = 0 := by omega
    apply mem_range_algebraMap_of_ord_nonneg
    · intro v
      have hsupp := finite_support_neg_ordFin (F := F) f
      set s := insert v hsupp.toFinset
      rw [finsum_eq_sum_of_support_subset _ (s := s)
        (fun x hx => Finset.mem_insert_of_mem (hsupp.mem_toFinset.mpr hx))] at hfin0
      have hvle := Finset.single_le_sum (s := s)
        (f := fun x => max (0 : ℤ) (-ordFin (F := F) x f))
        (fun _ _ => le_max_left _ _) (Finset.mem_insert_self v _)
      omega
    · intro w hw
      have hwle := Finset.single_le_sum
        (f := fun x => max (0 : ℤ) (-ordInf (F := F) (L := L) x f))
        (fun _ _ => le_max_left _ _) hw
      omega
  · rintro ⟨c, rfl⟩
    exact ffHeight_algebraMap c

omit [IsAlgClosed F] in
lemma ffHeight_sub_const (f : L) (c : F) :
    ffHeight (F := F) (f - algebraMap F L c) = ffHeight (F := F) f := by
  by_cases hc : c = 0
  · simp [hc]
  by_cases hf : f = 0
  · simp [hf]
  have hcL : -algebraMap F L c ≠ 0 :=
    neg_ne_zero.mpr ((map_ne_zero_iff _ (algebraMap F L).injective).mpr hc)
  have hfin_eq : ∀ v : HeightOneSpectrum (ringOfIntegers F L),
      max (0 : ℤ) (-ordFin (F := F) v (f - algebraMap F L c)) =
      max (0 : ℤ) (-ordFin (F := F) v f) := by
    intro v
    by_cases hneg : ordFin (F := F) v f < 0
    · have hlt : ordFin (F := F) v f < ordFin (F := F) v (-algebraMap F L c) := by
        rwa [ordFin_neg, ordFin_algebraMap_F]
      rw [sub_eq_add_neg, ordFin_add_eq_left_of_lt v hf hcL hlt]
    · have hge_f : 0 ≤ ordFin (F := F) v f := not_lt.mp hneg
      have hge : 0 ≤ ordFin (F := F) v (f - algebraMap F L c) := by
        by_cases h0 : f - algebraMap F L c = 0
        · simp [h0]
        · have hmin := ordFin_add_ge_min v hf hcL (by simpa [sub_eq_add_neg] using h0)
          rw [ordFin_neg, ordFin_algebraMap_F] at hmin
          exact le_trans (le_min hge_f le_rfl) (by simpa [sub_eq_add_neg] using hmin)
      omega
  have hinf_eq : ∀ w ∈ infPlaces (F := F) (L := L),
      max (0 : ℤ) (-ordInf (F := F) (L := L) w (f - algebraMap F L c)) =
      max (0 : ℤ) (-ordInf (F := F) (L := L) w f) := by
    intro w _
    by_cases hneg : ordInf (F := F) (L := L) w f < 0
    · have hlt : ordInf (F := F) (L := L) w f < ordInf (F := F) (L := L) w (-algebraMap F L c) := by
        rwa [ordInf_neg, ordInf_algebraMap_F]
      rw [sub_eq_add_neg, ordInf_add_eq_left_of_lt w hf hcL hlt]
    · have hge_f : 0 ≤ ordInf (F := F) (L := L) w f := not_lt.mp hneg
      have hge : 0 ≤ ordInf (F := F) (L := L) w (f - algebraMap F L c) := by
        by_cases h0 : f - algebraMap F L c = 0
        · simp [h0]
        · have hmin := ordInf_add_ge_min w hf hcL (by simpa [sub_eq_add_neg] using h0)
          rw [ordInf_neg, ordInf_algebraMap_F] at hmin
          exact le_trans (le_min hge_f le_rfl) (by simpa [sub_eq_add_neg] using hmin)
      omega
  zify
  rw [ffHeight_coe, ffHeight_coe]
  congr 1
  · congr 1; ext v; exact hfin_eq v
  · exact Finset.sum_congr rfl hinf_eq

omit [IsAlgClosed F] in
lemma ffHeight_one_sub (f : L) :
    ffHeight (F := F) (1 - f) = ffHeight (F := F) f := by
  have h : 1 - f = -(f - algebraMap F L 1) := by simp
  rw [h, ffHeight_neg, ffHeight_sub_const]

omit [IsAlgClosed F] [Algebra F L] [IsScalarTower F F[X] L] [IsScalarTower F F⟮X⟯ L] in
lemma ffHeight_mul_le (f g : L) :
    ffHeight (F := F) (f * g) ≤ ffHeight (F := F) f + ffHeight (F := F) g := by
  classical
  by_cases hf : f = 0
  · simp [hf]
  by_cases hg : g = 0
  · simp [hg]
  zify
  rw [ffHeight_coe, ffHeight_coe, ffHeight_coe]
  have h1 := finite_support_neg_ordFin (F := F) (f * g)
  have h2 := finite_support_neg_ordFin (F := F) f
  have h3 := finite_support_neg_ordFin (F := F) g
  set s := h1.toFinset ∪ h2.toFinset ∪ h3.toFinset
  rw [finsum_eq_sum_of_support_subset _ (s := s)
      (fun v hv => Finset.mem_union_left _ (Finset.mem_union_left _ (h1.mem_toFinset.mpr hv))),
    finsum_eq_sum_of_support_subset _ (s := s)
      (fun v hv => Finset.mem_union_left _ (Finset.mem_union_right _ (h2.mem_toFinset.mpr hv))),
    finsum_eq_sum_of_support_subset _ (s := s)
      (fun v hv => Finset.mem_union_right _ (h3.mem_toFinset.mpr hv))]
  have hfin_le :
      (∑ v ∈ s, max (0 : ℤ) (-ordFin (F := F) v (f * g))) ≤
      (∑ v ∈ s, max (0 : ℤ) (-ordFin (F := F) v f)) +
      (∑ v ∈ s, max (0 : ℤ) (-ordFin (F := F) v g)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [ordFin_mul v hf hg]
    omega
  have hinf_le :
      (∑ w ∈ infPlaces (F := F) (L := L), max (0 : ℤ) (-ordInf (F := F) (L := L) w (f * g))) ≤
      (∑ w ∈ infPlaces (F := F) (L := L), max (0 : ℤ) (-ordInf (F := F) (L := L) w f)) +
      (∑ w ∈ infPlaces (F := F) (L := L), max (0 : ℤ) (-ordInf (F := F) (L := L) w g)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [ordInf_mul w hf hg]
    omega
  omega

omit [IsAlgClosed F] in
lemma ffHeight_pow (f : L) (k : ℕ) :
    ffHeight (F := F) (f ^ k) = k * ffHeight (F := F) f := by
  classical
  by_cases hf : f = 0
  · subst hf
    cases k with
    | zero => rw [pow_zero, zero_mul, ← map_one (algebraMap F L), ffHeight_algebraMap]
    | succ k => simp
  · zify
    rw [ffHeight_coe, ffHeight_coe, mul_add]
    have h1 := finite_support_neg_ordFin (F := F) (f ^ k)
    have h2 := finite_support_neg_ordFin (F := F) f
    set s := h1.toFinset ∪ h2.toFinset
    rw [finsum_eq_sum_of_support_subset _ (s := s)
        (fun v hv => Finset.mem_union_left _ (h1.mem_toFinset.mpr hv)),
      finsum_eq_sum_of_support_subset _ (s := s)
        (fun v hv => Finset.mem_union_right _ (h2.mem_toFinset.mpr hv)),
      Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [ordFin_pow v hf k]
      have hk : (0 : ℤ) ≤ k := Int.natCast_nonneg k
      rcases le_or_gt 0 (ordFin (F := F) v f) with h | h
      · rw [max_eq_left (by nlinarith), max_eq_left (by omega), mul_zero]
      · rw [max_eq_right (by nlinarith), max_eq_right (by omega)]; ring
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [ordInf_pow w hf k]
      have hk : (0 : ℤ) ≤ k := Int.natCast_nonneg k
      rcases le_or_gt 0 (ordInf (F := F) (L := L) w f) with h | h
      · rw [max_eq_left (by nlinarith), max_eq_left (by omega), mul_zero]
      · rw [max_eq_right (by nlinarith), max_eq_right (by omega)]; ring

end InfinitePlacesAndHeight

end FunctionField
