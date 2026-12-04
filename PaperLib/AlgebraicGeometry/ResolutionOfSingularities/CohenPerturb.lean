/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CohenNormalization
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.PowerSeries.Trunc
import TauCeti.RingTheory.AdicCompletion.Principal
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Power-Series Perturbations and `p`-Basis Deformations

This module supplies the analytic and differential-calculus tools used in the proof of separating
Cohen normalization in positive characteristic:

1. **General adic power-series lifting** (`powerSeriesLiftOfComplete`): continuous lifting
   `R⟦X⟧ →+* S` of a homomorphism `φ : R →+* S` into an arbitrary `J`-adically complete ring `S`
   sending `X ↦ t ∈ J`, together with functoriality and truncation estimates modulo `J ^ n`.
2. **`p`-basis coordinate derivations and coefficient-field perturbations** (`pBasisDeriv`,
   `perturbCoeffField`): for a field `k` of characteristic `p` with `p`-basis `B` and `b₁ ∈ B`,
   a `k^p`-linear coordinate derivative `pBasisDeriv hB b₁ : k →ₗ[pPowSubfield k p 1] k` and,
   for any `δ`-adically complete `CharP p` ring `S` with `σ₀ : k →+* S`, a perturbed ring
   homomorphism `perturbCoeffField hB b₁ σ₀ δ : k →+* S` shifting `σ₀ b₁ ↦ σ₀ b₁ + δ`, fixing
   `σ₀ b` for `b ≠ b₁`, and admitting a first-order Taylor expansion modulo `δ ^ 2`.
3. **Bivariate derivations and first-order Taylor expansion** (`derivMap`,
   `exists_deriv_ne_zero_of_not_isPPow`, `taylor_powerSeriesLiftOfComplete`): an element of
   `k⟦X⟧⟦Y⟧` that is not a `p`-th power is detected by `∂/∂Y`, `∂/∂X`, or `∂_{b₁}`, and all
   three corresponding perturbations satisfy a uniform first-order Taylor expansion modulo `δ ^ 2`.
-/

public section

universe u v w

namespace AlgebraicGeometry

open PaperLib.Field Polynomial
open scoped PowerSeries

/-! ### Section 1: General adic power-series lifting -/

section PowerSeriesLiftComplete

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] (J : Ideal S)

private theorem eq_of_forall_sub_mem_pow [IsHausdorff J S] {x y : S}
    (h : ∀ n : ℕ, x - y ∈ J ^ n) : x = y := by
  rw [← sub_eq_zero]
  refine IsHausdorff.haus' (I := J) (x := x - y) fun n ↦ ?_
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
  exact h n

private theorem eq_of_forall_pow_dvd {δ : S} [IsHausdorff (Ideal.span {δ}) S] {x y : S}
    (h : ∀ n : ℕ, δ ^ n ∣ x - y) : x = y :=
  eq_of_forall_sub_mem_pow (Ideal.span {δ}) fun n ↦ by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact h n

private theorem coe_monomial_eq (d : ℕ) (r : R) :
    ((Polynomial.monomial d r : R[X]) : R⟦X⟧) = PowerSeries.C r * PowerSeries.X ^ d := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_pow, Polynomial.coe_X]

private theorem powerSeries_eq_trunc_add_tail (n : ℕ) (f : R⟦X⟧) :
    f = (PowerSeries.trunc n f : R⟦X⟧) +
      PowerSeries.X ^ n * PowerSeries.mk fun k ↦ PowerSeries.coeff (n + k) f := by
  ext m
  rw [map_add, Polynomial.coeff_coe, PowerSeries.coeff_trunc, PowerSeries.coeff_X_pow_mul']
  by_cases hm : m < n
  · simp [hm, not_le.mpr hm]
  · simp [hm, not_lt.mp hm, Nat.add_sub_of_le (not_lt.mp hm)]

private theorem pow_mk_eq_zero_of_mem_ideal {t : S} (ht : t ∈ J) {n k : ℕ} (hk : n ≤ k) :
    (Ideal.Quotient.mk (J ^ n) t) ^ k = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_le_pow_right hk (Ideal.pow_mem_pow ht k)

private theorem eval₂_trunc_coe_eq_ideal (φ : R →+* S) {t : S} (ht : t ∈ J)
    (n : ℕ) (P : R[X]) :
    Polynomial.eval₂RingHom ((Ideal.Quotient.mk (J ^ n)).comp φ)
        (Ideal.Quotient.mk (J ^ n) t) (PowerSeries.trunc n (P : R⟦X⟧)) =
      Polynomial.eval₂RingHom ((Ideal.Quotient.mk (J ^ n)).comp φ)
        (Ideal.Quotient.mk (J ^ n) t) P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.coe_add, map_add, map_add, map_add, hp, hq]
  | monomial d r =>
    by_cases hd : d < n
    · have htr : PowerSeries.trunc n ((Polynomial.monomial d r : R[X]) : R⟦X⟧) =
          Polynomial.monomial d r := by
        ext k
        simp only [PowerSeries.coeff_trunc, Polynomial.coeff_coe, Polynomial.coeff_monomial,
          Finsupp.single_apply]
        split_ifs with hk hdk <;> first | rfl | omega
      rw [htr]
    · have htr : PowerSeries.trunc n ((Polynomial.monomial d r : R[X]) : R⟦X⟧) = 0 := by
        ext k
        simp only [PowerSeries.coeff_trunc, Polynomial.coeff_coe, Polynomial.coeff_monomial,
          Finsupp.single_apply, Polynomial.coeff_zero]
        split_ifs with hk hdk <;> first | rfl | omega
      rw [htr, map_zero, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
        pow_mk_eq_zero_of_mem_ideal J ht (not_lt.mp hd), mul_zero]

private theorem trunc_mul_eq_trunc_mul_trunc' (n : ℕ) (f g : R⟦X⟧) :
    PowerSeries.trunc n (f * g) =
      PowerSeries.trunc n (((PowerSeries.trunc n f * PowerSeries.trunc n g : R[X]) : R⟦X⟧)) := by
  ext k
  simp only [PowerSeries.coeff_trunc]
  split_ifs with hk
  · rw [PowerSeries.coeff_mul, Polynomial.coe_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hij
    have h1 : ij.1 < n := by omega
    have h2 : ij.2 < n := by omega
    simp [Polynomial.coeff_coe, PowerSeries.coeff_trunc, h1, h2]
  · rfl

private noncomputable def powerSeriesEvalModOfIdeal (φ : R →+* S) {t : S} (ht : t ∈ J)
    (n : ℕ) : R⟦X⟧ →+* S ⧸ J ^ n where
  toFun f := Polynomial.eval₂RingHom ((Ideal.Quotient.mk (J ^ n)).comp φ)
    (Ideal.Quotient.mk (J ^ n) t) (PowerSeries.trunc n f)
  map_one' := by
    have h1 : (1 : R⟦X⟧) = ((1 : R[X]) : R⟦X⟧) := Polynomial.coe_one.symm
    rw [h1, eval₂_trunc_coe_eq_ideal J φ ht n 1, map_one]
  map_mul' f g := by
    rw [trunc_mul_eq_trunc_mul_trunc', eval₂_trunc_coe_eq_ideal J φ ht n, map_mul]
  map_zero' := by rw [map_zero, map_zero]
  map_add' f g := by rw [map_add, map_add]

private theorem powerSeriesEvalModOfIdeal_compat (φ : R →+* S) {t : S} (ht : t ∈ J)
    {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow J hmn).comp (powerSeriesEvalModOfIdeal J φ ht n) =
      powerSeriesEvalModOfIdeal J φ ht m := by
  ext f
  simp only [RingHom.comp_apply, powerSeriesEvalModOfIdeal, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk]
  have hcomp : ((Ideal.Quotient.factorPow J hmn).comp
      ((Ideal.Quotient.mk (J ^ n)).comp φ)) = (Ideal.Quotient.mk (J ^ m)).comp φ := rfl
  have hfac : Ideal.Quotient.factorPow J hmn (Ideal.Quotient.mk (J ^ n) t) =
      Ideal.Quotient.mk (J ^ m) t := rfl
  rw [Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂, hcomp, hfac,
    ← Polynomial.coe_eval₂RingHom, ← eval₂_trunc_coe_eq_ideal J φ ht m (PowerSeries.trunc n f)]
  congr 1
  ext k
  simp only [PowerSeries.coeff_trunc, Polynomial.coeff_coe]
  split_ifs with h1 h2 <;> first | rfl | omega

variable [IsAdicComplete J S]

/-- Continuous ring homomorphism `R⟦X⟧ →+* S` lifting `φ : R →+* S` and sending `X ↦ t` for any
element `t ∈ J` in a `J`-adically complete ring `S`. -/
noncomputable def powerSeriesLiftOfComplete (φ : R →+* S) {t : S} (ht : t ∈ J) : R⟦X⟧ →+* S :=
  IsAdicComplete.liftRingHom J (powerSeriesEvalModOfIdeal J φ ht)
    (powerSeriesEvalModOfIdeal_compat J φ ht)

theorem mk_powerSeriesLiftOfComplete (φ : R →+* S) {t : S} (ht : t ∈ J) (n : ℕ) (f : R⟦X⟧) :
    Ideal.Quotient.mk (J ^ n) (powerSeriesLiftOfComplete J φ ht f) =
      Polynomial.eval₂RingHom ((Ideal.Quotient.mk (J ^ n)).comp φ)
        (Ideal.Quotient.mk (J ^ n) t) (PowerSeries.trunc n f) :=
  IsAdicComplete.mk_liftRingHom J (powerSeriesEvalModOfIdeal J φ ht)
    (powerSeriesEvalModOfIdeal_compat J φ ht) n f

theorem powerSeriesLiftOfComplete_sub_trunc_mem_pow (φ : R →+* S) {t : S} (ht : t ∈ J)
    (n : ℕ) (f : R⟦X⟧) :
    powerSeriesLiftOfComplete J φ ht f - Polynomial.eval₂ φ t (PowerSeries.trunc n f) ∈ J ^ n := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, mk_powerSeriesLiftOfComplete,
    Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂, sub_self]

@[simp]
theorem powerSeriesLiftOfComplete_C (φ : R →+* S) {t : S} (ht : t ∈ J) (r : R) :
    powerSeriesLiftOfComplete J φ ht (PowerSeries.C r) = φ r :=
  eq_of_forall_sub_mem_pow J fun n ↦ by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, mk_powerSeriesLiftOfComplete,
      ← Polynomial.coe_C, eval₂_trunc_coe_eq_ideal J φ ht n, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C]
    simp

@[simp]
theorem powerSeriesLiftOfComplete_X (φ : R →+* S) {t : S} (ht : t ∈ J) :
    powerSeriesLiftOfComplete J φ ht PowerSeries.X = t :=
  eq_of_forall_sub_mem_pow J fun n ↦ by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, mk_powerSeriesLiftOfComplete,
      ← Polynomial.coe_X, eval₂_trunc_coe_eq_ideal J φ ht n, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, sub_self]

theorem powerSeriesLiftOfComplete_coe (φ : R →+* S) {t : S} (ht : t ∈ J) (P : R[X]) :
    powerSeriesLiftOfComplete J φ ht (P : R⟦X⟧) = Polynomial.eval₂ φ t P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.coe_add, map_add, Polynomial.eval₂_add, hp, hq]
  | monomial d r =>
    rw [coe_monomial_eq, Polynomial.eval₂_monomial, map_mul, map_pow,
      powerSeriesLiftOfComplete_C, powerSeriesLiftOfComplete_X]

theorem comp_powerSeriesLiftOfComplete {T : Type w} [CommRing T] (K : Ideal T)
    [IsAdicComplete K T] (ι : S →+* T) (hJK : J.map ι ≤ K) (φ : R →+* S) {t : S} (ht : t ∈ J) :
    ι.comp (powerSeriesLiftOfComplete J φ ht) =
      powerSeriesLiftOfComplete K (ι.comp φ) (hJK (Ideal.mem_map_of_mem ι ht)) := by
  ext f
  refine eq_of_forall_sub_mem_pow K fun n ↦ ?_
  have h1 := powerSeriesLiftOfComplete_sub_trunc_mem_pow J φ ht n f
  have h2 := powerSeriesLiftOfComplete_sub_trunc_mem_pow K (ι.comp φ)
    (hJK (Ideal.mem_map_of_mem ι ht)) n f
  have h1' : ι (powerSeriesLiftOfComplete J φ ht f -
      Polynomial.eval₂ φ t (PowerSeries.trunc n f)) ∈ K ^ n := by
    have hpow : (J ^ n).map ι ≤ K ^ n := by
      clear h1 h2
      rw [Ideal.map_pow]
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih hJK
    exact hpow (Ideal.mem_map_of_mem ι h1)
  rw [map_sub, Polynomial.hom_eval₂] at h1'
  simpa only [RingHom.comp_apply, sub_sub_sub_cancel_right] using sub_mem h1' h2

theorem powerSeriesLiftOfComplete_eq_powerSeriesLift {A : Type v} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] (φ : R →+* A) {t : A}
    (ht : t ∈ IsLocalRing.maximalIdeal A) :
    powerSeriesLiftOfComplete (IsLocalRing.maximalIdeal A) φ ht = powerSeriesLift φ ht := by
  ext f
  refine eq_of_forall_sub_mem_pow (IsLocalRing.maximalIdeal A) fun n ↦ ?_
  have hP (ψ : R⟦X⟧ →+* A) (hC : ∀ r, ψ (PowerSeries.C r) = φ r) (hX : ψ PowerSeries.X = t) :
      ψ (PowerSeries.trunc n f : R⟦X⟧) = Polynomial.eval₂ φ t (PowerSeries.trunc n f) := by
    induction PowerSeries.trunc n f using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.coe_add, map_add, Polynomial.eval₂_add, hp, hq]
    | monomial d r =>
      rw [coe_monomial_eq, Polynomial.eval₂_monomial, map_mul, map_pow, hC, hX]
  let g : R⟦X⟧ := PowerSeries.mk fun k ↦ PowerSeries.coeff (n + k) f
  have hf : f = (PowerSeries.trunc n f : R⟦X⟧) + PowerSeries.X ^ n * g :=
    powerSeries_eq_trunc_add_tail n f
  rw [hf, map_add, map_add, map_mul, map_mul, map_pow, map_pow,
    hP _ (powerSeriesLiftOfComplete_C _ φ ht) (powerSeriesLiftOfComplete_X _ φ ht),
    hP _ (powerSeriesLift_C φ ht) (powerSeriesLift_X φ ht),
    powerSeriesLiftOfComplete_X, powerSeriesLift_X, add_sub_add_left_eq_sub, ← mul_sub]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ht n)

end PowerSeriesLiftComplete

/-! ### Section 2: `p`-basis derivations and perturbed coefficient fields -/

section PBasisPerturb

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

private noncomputable def pPowEquiv (n : ℕ) : k ≃+* pPowSubfield k p n :=
  RingEquiv.ofBijective
    ((iterateFrobenius k p n).codRestrict (pPowSubfield k p n).toSubring fun x ↦
      (mem_pPowSubfield_iff (k := k) (p := p)).mpr ⟨x, rfl⟩)
    ⟨fun x y h ↦ (iterateFrobenius k p n).injective (congrArg Subtype.val h),
     fun ⟨y, hy⟩ ↦ by
      obtain ⟨x, hx⟩ := (mem_pPowSubfield_iff (k := k) (p := p)).mp hy
      exact ⟨x, Subtype.ext hx⟩⟩

private theorem coe_pPowEquiv (n : ℕ) (x : k) : ((pPowEquiv (k := k) (p := p) n x : _) : k) =
    x ^ (p ^ n) := rfl

private theorem coe_pPowEquiv_symm_pow (n : ℕ) (c : pPowSubfield k p n) :
    ((pPowEquiv (k := k) (p := p) n).symm c) ^ (p ^ n) = (c : k) := by
  have := congrArg Subtype.val ((pPowEquiv (k := k) (p := p) n).apply_symm_apply c)
  simpa only [coe_pPowEquiv] using this

private lemma finsupp_prod_add_mon {α S : Type*} [CommMonoid S] (f g : α →₀ ℕ) (v : α → S) :
    (f + g).prod (fun a e ↦ v a ^ e) =
      f.prod (fun a e ↦ v a ^ e) * g.prod (fun a e ↦ v a ^ e) :=
  Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)

private lemma finsupp_prod_smul_mon {α S : Type*} [CommMonoid S] (f : α →₀ ℕ) (n : ℕ) (v : α → S) :
    (n • f).prod (fun a e ↦ v a ^ e) = (f.prod fun a e ↦ v a ^ e) ^ n := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [Finsupp.prod, Finsupp.prod, Finsupp.support_smul_eq hn, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    simp only [Finsupp.smul_apply, smul_eq_mul, mul_comm n (f a), pow_mul]

/-- Decrement the exponent of `b₁` by `1` in a bounded monomial `m : PMonomial B q`. -/
private noncomputable def decPMonomial {B : Set k} [DecidableEq B] {q : ℕ} (b₁ : B)
    (m : PMonomial B q) : PMonomial B q :=
  ⟨m.1 - Finsupp.single b₁ 1, fun b ↦ by
    simp only [Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs <;> exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (m.2 b)⟩

/-- Coordinate derivative `∂ / ∂b₁` on `k` over `k^p` attached to a `p`-basis `B` and `b₁ ∈ B`. -/
noncomputable def pBasisDeriv {B : Set k} (hB : IsPBasis k p B) (b₁ : B) :
    k →ₗ[pPowSubfield k p 1] k := by
  classical
  exact (hB.pPowBasis 1).constr (pPowSubfield k p 1) fun m ↦
    if m.1 b₁ = 0 then 0 else (m.1 b₁ : k) * evalPMonomial (decPMonomial b₁ m)

private theorem pBasisDeriv_evalPMonomial {B : Set k} [DecidableEq B] (hB : IsPBasis k p B)
    (b₁ : B) (m : PMonomial B (p ^ 1)) :
    pBasisDeriv hB b₁ (evalPMonomial m) =
      if m.1 b₁ = 0 then 0 else (m.1 b₁ : k) * evalPMonomial (decPMonomial b₁ m) := by
  rw [← hB.pPowBasis_apply 1 m, pBasisDeriv, Module.Basis.constr_basis]
  by_cases h0 : m.1 b₁ = 0 <;> simp [h0, decPMonomial]

/-- Any element `a ∈ k \ k^p` has a nonvanishing `p`-basis coordinate derivative. -/
theorem exists_pBasisDeriv_ne_zero {B : Set k} (hB : IsPBasis k p B) {a : k}
    (ha : a ∉ pPowSubfield k p 1) : ∃ b₁ : B, pBasisDeriv hB b₁ a ≠ 0 := by
  classical
  let bas := hB.pPowBasis 1
  have hrepr : ∑ m ∈ (bas.repr a).support, (bas.repr a m) • bas m = a := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using bas.linearCombination_repr a
  have hex_m : ∃ m ∈ (bas.repr a).support, m.1 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply ha
    rw [← hrepr]
    refine sum_mem fun m hm ↦ ?_
    have hev : bas m = 1 := by rw [hB.pPowBasis_apply 1 m, evalPMonomial_def, hall m hm]; simp
    rw [hev, Algebra.smul_def, mul_one]
    exact (bas.repr a m).2
  obtain ⟨m₀, hm₀_supp, hm₀_ne⟩ := hex_m
  obtain ⟨b₁, hb₁_ne⟩ : ∃ b₁ : B, m₀.1 b₁ ≠ 0 := by
    by_contra hall; push Not at hall; exact hm₀_ne (Finsupp.ext hall)
  refine ⟨b₁, fun hzero ↦ ?_⟩
  rw [← hrepr, map_sum] at hzero
  let S := (bas.repr a).support.filter fun m ↦ m.1 b₁ ≠ 0
  have hsumS : ∑ m ∈ S, (bas.repr a m : k) * (m.1 b₁ : k) *
      evalPMonomial (decPMonomial b₁ m) = 0 := by
    rw [← hzero, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, hB.pPowBasis_apply 1 m, pBasisDeriv_evalPMonomial]
    by_cases h0 : m.1 b₁ = 0
    · simp [h0]
    · simp only [ne_eq, h0, not_false_eq_true, ↓reduceIte, Algebra.smul_def, mul_assoc]
      rfl
  have hdec_inj : Set.InjOn (decPMonomial b₁) (S : Set (PMonomial B (p ^ 1))) := by
    intro m₁ hm₁ m₂ hm₂ hEq
    have h1 : m₁.1 b₁ ≠ 0 := (Finset.mem_filter.mp hm₁).2
    have h2 : m₂.1 b₁ ≠ 0 := (Finset.mem_filter.mp hm₂).2
    have hval := congrArg Subtype.val hEq
    apply Subtype.ext; ext b
    have hb := DFunLike.congr_fun hval b
    simp only [decPMonomial, Finsupp.tsub_apply, Finsupp.single_apply] at hb
    split_ifs at hb with hbb
    · subst hbb; omega
    · simpa using hb
  have hnat_pow (d : ℕ) : (d : k) ^ p = (d : k) := by
    induction d with
    | zero => simp [zero_pow hp.out.ne_zero]
    | succ d ih => rw [Nat.cast_add, Nat.cast_one, add_pow_char, ih, one_pow]
  let c : PMonomial B (p ^ 1) → pPowSubfield k p 1 := fun m ↦
    ⟨(bas.repr a m : k) * (m.1 b₁ : k), mul_mem (bas.repr a m).2
      (mem_pPowSubfield_iff.mpr ⟨(m.1 b₁ : k), by
        let d := m.1 b₁
        change (d : k) ^ (p ^ 1) = (d : k)
        rw [pow_one, hnat_pow d]⟩)⟩
  let g : PMonomial B (p ^ 1) → pPowSubfield k p 1 := fun n ↦
    if h : ∃ m ∈ S, decPMonomial b₁ m = n then c h.choose else 0
  have hsum_img : ∑ n ∈ S.image (decPMonomial b₁), g n • bas n = 0 := by
    rw [Finset.sum_image (fun x hx y hy h ↦ hdec_inj hx hy h), ← hsumS]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hex : ∃ m' ∈ S, decPMonomial b₁ m' = decPMonomial b₁ m := ⟨m, hm, rfl⟩
    have hch : hex.choose = m := hdec_inj hex.choose_spec.1 hm hex.choose_spec.2
    simp only [g, hex, ↓reduceDIte, hch, c, Algebra.smul_def, bas, hB.pPowBasis_apply 1]
    rfl
  have hm₀S : m₀ ∈ S := Finset.mem_filter.mpr ⟨hm₀_supp, hb₁_ne⟩
  have hli := linearIndependent_iff'.mp bas.linearIndependent (S.image (decPMonomial b₁)) g hsum_img
    (decPMonomial b₁ m₀) (Finset.mem_image_of_mem _ hm₀S)
  have hex₀ : ∃ m' ∈ S, decPMonomial b₁ m' = decPMonomial b₁ m₀ := ⟨m₀, hm₀S, rfl⟩
  have hch₀ : hex₀.choose = m₀ := hdec_inj hex₀.choose_spec.1 hm₀S hex₀.choose_spec.2
  have hcm₀ : (bas.repr a m₀ : k) * (m₀.1 b₁ : k) = 0 := by
    have := congrArg Subtype.val hli
    simpa only [g, hex₀, ↓reduceDIte, hch₀, c, ZeroMemClass.coe_zero] using this
  rcases mul_eq_zero.mp hcm₀ with hrep0 | hnat0
  · exact Finsupp.mem_support_iff.mp hm₀_supp (Subtype.ext hrep0)
  · have hdvd : p ∣ m₀.1 b₁ := (CharP.cast_eq_zero_iff k p (m₀.1 b₁)).mp hnat0
    have hlt : m₀.1 b₁ < p := by simpa using m₀.2 b₁
    exact hb₁_ne (Nat.eq_zero_of_dvd_of_lt hdvd hlt)

section PerturbCoeffField

variable {B : Set k} (hB : IsPBasis k p B) (b₁ : B)
variable {S : Type v} [CommRing S] [CharP S p] (σ₀ : k →+* S) (δ : S)

private noncomputable def evalPerturb [DecidableEq B] (m : B →₀ ℕ) : S :=
  m.prod fun b e ↦ (if b = b₁ then σ₀ b₁.1 + δ else σ₀ b.1) ^ e

private theorem evalPerturb_add [DecidableEq B] (m₁ m₂ : B →₀ ℕ) :
    evalPerturb b₁ σ₀ δ (m₁ + m₂) =
      evalPerturb b₁ σ₀ δ m₁ * evalPerturb b₁ σ₀ δ m₂ :=
  finsupp_prod_add_mon m₁ m₂ _

private theorem evalPerturb_smul [DecidableEq B] (m : B →₀ ℕ) (n : ℕ) :
    evalPerturb b₁ σ₀ δ (n • m) = (evalPerturb b₁ σ₀ δ m) ^ n :=
  finsupp_prod_smul_mon m n _

private theorem evalPerturb_single [DecidableEq B] (b : B) (e : ℕ) :
    evalPerturb b₁ σ₀ δ (Finsupp.single b e) =
      (if b = b₁ then σ₀ b₁.1 + δ else σ₀ b.1) ^ e :=
  Finsupp.prod_single_index (pow_zero _)

private theorem dvd_evalPerturb_sub [DecidableEq B] (m : B →₀ ℕ) :
    δ ∣ evalPerturb b₁ σ₀ δ m - σ₀ (m.prod fun b e ↦ b.1 ^ e) := by
  induction m using Finsupp.induction_linear with
  | zero => simp [evalPerturb]
  | add m₁ m₂ ih₁ ih₂ =>
    rw [evalPerturb_add, finsupp_prod_add_mon, map_mul]
    have h : evalPerturb b₁ σ₀ δ m₁ * evalPerturb b₁ σ₀ δ m₂ -
        σ₀ (m₁.prod fun b e ↦ b.1 ^ e) * σ₀ (m₂.prod fun b e ↦ b.1 ^ e) =
        (evalPerturb b₁ σ₀ δ m₁ - σ₀ (m₁.prod fun b e ↦ b.1 ^ e)) *
          evalPerturb b₁ σ₀ δ m₂ +
        σ₀ (m₁.prod fun b e ↦ b.1 ^ e) *
          (evalPerturb b₁ σ₀ δ m₂ - σ₀ (m₂.prod fun b e ↦ b.1 ^ e)) := by ring
    rw [h]
    exact dvd_add (dvd_mul_of_dvd_left ih₁ _) (dvd_mul_of_dvd_right ih₂ _)
  | single b e =>
    rw [evalPerturb_single, Finsupp.prod_single_index (by simp), map_pow]
    split_ifs with hb
    · subst hb
      simpa using sub_dvd_pow_sub_pow (σ₀ b.1 + δ) (σ₀ b.1) e
    · simp

private theorem pow_two_dvd_add_pow_sub (a : S) (e : ℕ) :
    δ ^ 2 ∣ (a + δ) ^ e - a ^ e - (if e = 0 then 0 else (e : S) * a ^ (e - 1) * δ) := by
  induction e with
  | zero => simp
  | succ e ih =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    cases e with
    | zero => simp
    | succ e =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at ih
      obtain ⟨q, hq⟩ := ih
      have hexp : (a + δ) ^ (e + 1) =
          a ^ (e + 1) + ((e + 1 : ℕ) : S) * a ^ e * δ + δ ^ 2 * q := by
        linear_combination hq
      refine ⟨q * (a + δ) + ((e + 1 : ℕ) : S) * a ^ e, ?_⟩
      rw [pow_succ, hexp, pow_succ a (e + 1)]
      push_cast
      ring

private theorem pow_two_dvd_evalPerturb_sub [DecidableEq B] {q : ℕ} (m : PMonomial B q) :
    δ ^ 2 ∣ evalPerturb b₁ σ₀ δ m.1 - σ₀ (evalPMonomial m) -
      σ₀ (if m.1 b₁ = 0 then 0 else (m.1 b₁ : k) * evalPMonomial (decPMonomial b₁ m)) * δ := by
  let rest : B →₀ ℕ := m.1.erase b₁
  have hm_eq : m.1 = rest + Finsupp.single b₁ (m.1 b₁) := by
    ext b; by_cases h : b = b₁ <;> simp [rest, h]
  have hrest_eq : evalPerturb b₁ σ₀ δ rest = σ₀ (rest.prod fun b e ↦ b.1 ^ e) := by
    simp only [evalPerturb, Finsupp.prod, map_prod, map_pow]
    refine Finset.prod_congr rfl fun b hb ↦ ?_
    have hne : b ≠ b₁ := fun h ↦
      Finsupp.notMem_support_iff.mpr Finsupp.erase_same (h ▸ hb)
    simp [hne]
  have hev_m : evalPerturb b₁ σ₀ δ m.1 =
      σ₀ (rest.prod fun b e ↦ b.1 ^ e) * (σ₀ b₁.1 + δ) ^ (m.1 b₁) := by
    conv_lhs => rw [hm_eq]
    rw [evalPerturb_add, hrest_eq, evalPerturb_single]
    simp
  have hσ_m : σ₀ (evalPMonomial m) =
      σ₀ (rest.prod fun b e ↦ b.1 ^ e) * σ₀ b₁.1 ^ (m.1 b₁) := by
    rw [evalPMonomial_def]
    conv_lhs => rw [hm_eq]
    rw [finsupp_prod_add_mon, Finsupp.prod_single_index (by simp), map_mul, map_pow]
  have hlin : σ₀ (if m.1 b₁ = 0 then 0 else (m.1 b₁ : k) * evalPMonomial (decPMonomial b₁ m)) * δ =
      σ₀ (rest.prod fun b e ↦ b.1 ^ e) *
        (if m.1 b₁ = 0 then 0 else (m.1 b₁ : S) * σ₀ b₁.1 ^ (m.1 b₁ - 1) * δ) := by
    split_ifs with h0
    · simp
    · have hdec : (decPMonomial b₁ m).1 = rest + Finsupp.single b₁ (m.1 b₁ - 1) := by
        ext b; by_cases h : b = b₁ <;> simp [decPMonomial, rest, h]
      rw [evalPMonomial_def, hdec, finsupp_prod_add_mon,
        Finsupp.prod_single_index (by simp), map_mul, map_mul, map_natCast, map_pow]
      ring
  rw [hev_m, hσ_m, hlin]
  have hfac : σ₀ (rest.prod fun b e ↦ b.1 ^ e) * (σ₀ b₁.1 + δ) ^ (m.1 b₁) -
      σ₀ (rest.prod fun b e ↦ b.1 ^ e) * σ₀ b₁.1 ^ (m.1 b₁) -
      σ₀ (rest.prod fun b e ↦ b.1 ^ e) *
        (if m.1 b₁ = 0 then 0 else (m.1 b₁ : S) * σ₀ b₁.1 ^ (m.1 b₁ - 1) * δ) =
      σ₀ (rest.prod fun b e ↦ b.1 ^ e) *
        ((σ₀ b₁.1 + δ) ^ (m.1 b₁) - σ₀ b₁.1 ^ (m.1 b₁) -
          (if m.1 b₁ = 0 then 0 else (m.1 b₁ : S) * σ₀ b₁.1 ^ (m.1 b₁ - 1) * δ)) := by ring
  rw [hfac]
  exact dvd_mul_of_dvd_right (pow_two_dvd_add_pow_sub δ (σ₀ b₁.1) (m.1 b₁)) _

private noncomputable def perturbApprox [DecidableEq B] (n : ℕ) (x : k) : S :=
  ((hB.pPowBasis n).repr x).sum fun m c ↦
    iterateFrobenius S p n (σ₀ ((pPowEquiv n).symm c)) * evalPerturb b₁ σ₀ δ m.1

private theorem perturbApprox_zero_step [DecidableEq B] (x : k) :
    perturbApprox hB b₁ σ₀ δ 0 x = σ₀ x := by
  let bas := hB.pPowBasis 0
  let m₀ : PMonomial B (p ^ 0) := ⟨0, fun _ ↦ by simp⟩
  have huniq : ∀ m : PMonomial B (p ^ 0), m = m₀ := fun m ↦
    Subtype.ext (Finsupp.ext fun b ↦ Nat.lt_one_iff.mp (by simpa using m.2 b))
  have hev₀ : bas m₀ = 1 := by rw [hB.pPowBasis_apply 0 m₀, evalPMonomial_def]; simp [m₀]
  have hrepr : (bas.repr x m₀ : k) = x := by
    have h := bas.linearCombination_repr x
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
    by_cases hmem : m₀ ∈ (bas.repr x).support
    · have hsupp : (bas.repr x).support = {m₀} :=
        Finset.Subset.antisymm (fun m _ ↦ Finset.mem_singleton.mpr (huniq m))
          (Finset.singleton_subset_iff.mpr hmem)
      rw [hsupp, Finset.sum_singleton, hev₀, Algebra.smul_def, mul_one] at h
      exact h
    · have hsupp : (bas.repr x).support = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun m hm ↦ hmem (huniq m ▸ hm)
      rw [hsupp, Finset.sum_empty] at h
      rw [Finsupp.notMem_support_iff.mp hmem, ZeroMemClass.coe_zero, h]
  have hsym : (pPowEquiv (k := k) (p := p) 0).symm (bas.repr x m₀) = x := by
    have h := coe_pPowEquiv_symm_pow 0 (bas.repr x m₀)
    simpa only [pow_zero, pow_one, hrepr] using h
  simp only [perturbApprox, Finsupp.sum]
  by_cases hmem : m₀ ∈ (bas.repr x).support
  · have hsupp : (bas.repr x).support = {m₀} :=
      Finset.Subset.antisymm (fun m _ ↦ Finset.mem_singleton.mpr (huniq m))
        (Finset.singleton_subset_iff.mpr hmem)
    rw [hsupp, Finset.sum_singleton, hsym]
    simp [m₀, evalPerturb]
  · have hsupp : (bas.repr x).support = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun m hm ↦ hmem (huniq m ▸ hm)
    rw [hsupp, Finset.sum_empty]
    have hx0 : x = 0 := by rw [← hrepr, Finsupp.notMem_support_iff.mp hmem, ZeroMemClass.coe_zero]
    rw [hx0, map_zero]

private theorem perturbApprox_evalPMonomial [DecidableEq B] {n : ℕ} (m : PMonomial B (p ^ n)) :
    perturbApprox hB b₁ σ₀ δ n (evalPMonomial m) = evalPerturb b₁ σ₀ δ m.1 := by
  rw [perturbApprox, ← hB.pPowBasis_apply n m, Module.Basis.repr_self,
    Finsupp.sum_single_index (by simp), map_one, map_one, map_one, one_mul]

private theorem perturbApprox_add [DecidableEq B] (n : ℕ) (x y : k) :
    perturbApprox hB b₁ σ₀ δ n (x + y) =
      perturbApprox hB b₁ σ₀ δ n x + perturbApprox hB b₁ σ₀ δ n y := by
  simp only [perturbApprox, map_add]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun m c₁ c₂ ↦ by
    rw [map_add, map_add, map_add, add_mul])

private theorem perturbApprox_zero [DecidableEq B] (n : ℕ) : perturbApprox hB b₁ σ₀ δ n 0 = 0 := by
  simp [perturbApprox]

private theorem perturbApprox_one [DecidableEq B] (n : ℕ) : perturbApprox hB b₁ σ₀ δ n 1 = 1 := by
  have h1 : (1 : k) = evalPMonomial (⟨0, fun _ ↦ pow_pos hp.out.pos n⟩ : PMonomial B (p ^ n)) := by
    rw [evalPMonomial_def]; simp
  rw [h1, perturbApprox_evalPMonomial]
  simp [evalPerturb]

private theorem pow_dvd_perturbApprox_succ_sub [DecidableEq B] (n : ℕ) (x : k) :
    δ ^ (p ^ n) ∣ perturbApprox hB b₁ σ₀ δ (n + 1) x - perturbApprox hB b₁ σ₀ δ n x := by
  let bas₁ := hB.pPowBasis (n + 1)
  let bas₀ := hB.pPowBasis n
  let φ₁ := pPowEquiv (k := k) (p := p) (n + 1)
  let φ₀ := pPowEquiv (k := k) (p := p) n
  have hpn_pos : 0 < p ^ n := pow_pos hp.out.pos n
  let modPart : PMonomial B (p ^ (n + 1)) → PMonomial B (p ^ n) := fun m ↦
    ⟨m.1.mapRange (· % p ^ n) (Nat.zero_mod _), fun b ↦ by
      simp only [Finsupp.mapRange_apply]; exact Nat.mod_lt _ hpn_pos⟩
  let divPart : PMonomial B (p ^ (n + 1)) → B →₀ ℕ := fun m ↦
    m.1.mapRange (· / p ^ n) (Nat.zero_div _)
  have hdecomp (m : PMonomial B (p ^ (n + 1))) : m.1 = (modPart m).1 + p ^ n • divPart m := by
    ext b; simp [modPart, divPart, Nat.mod_add_div]
  let S₁ := (bas₁.repr x).support
  let coeff₀ (m₀ : PMonomial B (p ^ n)) : k :=
    ∑ m ∈ S₁ with modPart m = m₀,
      (φ₁.symm (bas₁.repr x m)) ^ p * (divPart m).prod (fun b e ↦ b.1 ^ e)
  have hx_eq : ∑ m₀ ∈ S₁.image modPart, φ₀ (coeff₀ m₀) • bas₀ m₀ = x := by
    have hsum1 : ∑ m ∈ S₁, (bas₁.repr x m) • bas₁ m = x := by
      simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using bas₁.linearCombination_repr x
    rw [← hsum1]
    have hsplit : ∑ m₀ ∈ S₁.image modPart, φ₀ (coeff₀ m₀) • bas₀ m₀ =
        ∑ m₀ ∈ S₁.image modPart, ∑ m ∈ S₁ with modPart m = m₀,
          (bas₁.repr x m) • bas₁ m := by
      refine Finset.sum_congr rfl fun m₀ _ ↦ ?_
      rw [Algebra.smul_def, hB.pPowBasis_apply n m₀]
      change (coeff₀ m₀) ^ (p ^ n) * evalPMonomial m₀ = _
      simp only [coeff₀, ← iterateFrobenius_def, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmod : modPart m = m₀ := (Finset.mem_filter.mp hm).2
      rw [map_mul, iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_succ',
        coe_pPowEquiv_symm_pow, ← hmod, Algebra.smul_def, hB.pPowBasis_apply (n + 1) m]
      change (bas₁.repr x m : k) * ((divPart m).prod fun b e ↦ b.1 ^ e) ^ (p ^ n) *
        evalPMonomial (modPart m) = (bas₁.repr x m : k) * evalPMonomial m
      rw [mul_assoc, mul_comm (((divPart m).prod _) ^ (p ^ n)), ← finsupp_prod_smul_mon,
        evalPMonomial_def, evalPMonomial_def, ← finsupp_prod_add_mon, ← hdecomp m]
    rw [hsplit]
    exact Finset.sum_fiberwise_of_maps_to (fun m hm ↦ Finset.mem_image_of_mem modPart hm) _
  have hrepr₀ (m₀ : PMonomial B (p ^ n)) :
      bas₀.repr x m₀ = if m₀ ∈ S₁.image modPart then φ₀ (coeff₀ m₀) else 0 := by
    have h := congrArg (fun z ↦ bas₀.repr z m₀) hx_eq.symm
    change bas₀.repr x m₀ = Finsupp.applyAddHom m₀ (bas₀.repr _) at h
    rw [map_sum, map_sum] at h
    rw [h]
    simp only [Finsupp.applyAddHom_apply, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  have happrox₀ : perturbApprox hB b₁ σ₀ δ n x =
      ∑ m ∈ S₁, iterateFrobenius S p (n + 1) (σ₀ (φ₁.symm (bas₁.repr x m))) *
        evalPerturb b₁ σ₀ δ (modPart m).1 *
        iterateFrobenius S p n (σ₀ ((divPart m).prod fun b e ↦ b.1 ^ e)) := by
    have hsum_img : perturbApprox hB b₁ σ₀ δ n x =
        ∑ m₀ ∈ S₁.image modPart,
          iterateFrobenius S p n (σ₀ (coeff₀ m₀)) * evalPerturb b₁ σ₀ δ m₀.1 := by
      simp only [perturbApprox, Finsupp.sum]
      have hsub : (bas₀.repr x).support ⊆ S₁.image modPart := fun m₀ hm₀ ↦ by
        by_contra hni
        have := hrepr₀ m₀
        simp only [hni, ↓reduceIte] at this
        exact Finsupp.mem_support_iff.mp hm₀ this
      rw [Finset.sum_subset hsub (fun m₀ _ hnm ↦ by
        rw [Finsupp.notMem_support_iff.mp hnm, map_zero, map_zero, map_zero, zero_mul])]
      refine Finset.sum_congr rfl fun m₀ hm₀ ↦ ?_
      rw [hrepr₀ m₀]
      simp only [hm₀, ↓reduceIte]
      rw [show (pPowEquiv n).symm (φ₀ (coeff₀ m₀)) = coeff₀ m₀ from φ₀.symm_apply_apply _]
    rw [hsum_img, ← Finset.sum_fiberwise_of_maps_to (g := modPart)
      (fun m hm ↦ Finset.mem_image_of_mem modPart hm)]
    refine Finset.sum_congr rfl fun m₀ _ ↦ ?_
    simp only [coeff₀, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmod : modPart m = m₀ := (Finset.mem_filter.mp hm).2
    rw [map_mul, map_mul, map_pow, iterateFrobenius_def, iterateFrobenius_def,
      ← pow_mul, ← pow_succ', iterateFrobenius_def, hmod]
    ring
  have happrox₁ : perturbApprox hB b₁ σ₀ δ (n + 1) x =
      ∑ m ∈ S₁, iterateFrobenius S p (n + 1) (σ₀ (φ₁.symm (bas₁.repr x m))) *
        evalPerturb b₁ σ₀ δ (modPart m).1 *
        iterateFrobenius S p n (evalPerturb b₁ σ₀ δ (divPart m)) := by
    simp only [perturbApprox, Finsupp.sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hdecomp m, evalPerturb_add, evalPerturb_smul, ← iterateFrobenius_def, mul_assoc]
  rw [happrox₁, happrox₀, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun m _ ↦ ?_
  rw [← mul_sub, ← map_sub, iterateFrobenius_def]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_evalPerturb_sub b₁ σ₀ δ (divPart m)) _) _

private theorem pow_dvd_perturbApprox_mul [DecidableEq B] (n : ℕ) (x y : k) :
    δ ^ (p ^ n) ∣
      perturbApprox hB b₁ σ₀ δ n x * perturbApprox hB b₁ σ₀ δ n y -
        perturbApprox hB b₁ σ₀ δ n (x * y) := by
  let bas := hB.pPowBasis n
  let φn := pPowEquiv (k := k) (p := p) n
  have hpn_pos : 0 < p ^ n := pow_pos hp.out.pos n
  let Sx := (bas.repr x).support
  let Sy := (bas.repr y).support
  let modSum : PMonomial B (p ^ n) × PMonomial B (p ^ n) → PMonomial B (p ^ n) := fun uv ↦
    ⟨(uv.1.1 + uv.2.1).mapRange (· % p ^ n) (Nat.zero_mod _), fun b ↦ by
      simp only [Finsupp.mapRange_apply]; exact Nat.mod_lt _ hpn_pos⟩
  let divSum : PMonomial B (p ^ n) × PMonomial B (p ^ n) → B →₀ ℕ := fun uv ↦
    (uv.1.1 + uv.2.1).mapRange (· / p ^ n) (Nat.zero_div _)
  have hdecomp (uv : PMonomial B (p ^ n) × PMonomial B (p ^ n)) :
      uv.1.1 + uv.2.1 = (modSum uv).1 + p ^ n • divSum uv := by
    ext b; simp [modSum, divSum, Nat.mod_add_div]
  let P := Sx ×ˢ Sy
  let coeffXY (r : PMonomial B (p ^ n)) : k :=
    ∑ uv ∈ P with modSum uv = r,
      φn.symm (bas.repr x uv.1) * φn.symm (bas.repr y uv.2) *
        (divSum uv).prod (fun b e ↦ b.1 ^ e)
  have hxy_eq : ∑ r ∈ P.image modSum, φn (coeffXY r) • bas r = x * y := by
    have hx : ∑ u ∈ Sx, (bas.repr x u) • bas u = x := by
      simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using bas.linearCombination_repr x
    have hy : ∑ v ∈ Sy, (bas.repr y v) • bas v = y := by
      simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using bas.linearCombination_repr y
    rw [← hx, ← hy, Finset.sum_mul_sum, ← Finset.sum_product']
    have hsplit : ∑ r ∈ P.image modSum, φn (coeffXY r) • bas r =
        ∑ r ∈ P.image modSum, ∑ uv ∈ P with modSum uv = r,
          (bas.repr x uv.1 • bas uv.1) * (bas.repr y uv.2 • bas uv.2) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Algebra.smul_def, hB.pPowBasis_apply n r]
      change (coeffXY r) ^ (p ^ n) * evalPMonomial r = _
      simp only [coeffXY, ← iterateFrobenius_def, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun uv huv ↦ ?_
      have hmod : modSum uv = r := (Finset.mem_filter.mp huv).2
      rw [map_mul, map_mul, iterateFrobenius_def, iterateFrobenius_def, iterateFrobenius_def,
        coe_pPowEquiv_symm_pow, coe_pPowEquiv_symm_pow, ← hmod,
        Algebra.smul_def, Algebra.smul_def, hB.pPowBasis_apply n uv.1, hB.pPowBasis_apply n uv.2]
      have hprod : ((divSum uv).prod fun b e ↦ b.1 ^ e) ^ (p ^ n) * evalPMonomial (modSum uv) =
          evalPMonomial uv.1 * evalPMonomial uv.2 := by
        rw [mul_comm, ← finsupp_prod_smul_mon, evalPMonomial_def, evalPMonomial_def,
          evalPMonomial_def, ← finsupp_prod_add_mon, ← hdecomp uv, finsupp_prod_add_mon]
      change (bas.repr x uv.1 : k) * (bas.repr y uv.2 : k) *
          ((divSum uv).prod fun b e ↦ b.1 ^ e) ^ (p ^ n) * evalPMonomial (modSum uv) =
        ((bas.repr x uv.1 : k) * evalPMonomial uv.1) *
          ((bas.repr y uv.2 : k) * evalPMonomial uv.2)
      rw [mul_assoc _ _ (evalPMonomial (modSum uv)), hprod]; ring
    rw [hsplit]
    exact Finset.sum_fiberwise_of_maps_to (fun uv huv ↦ Finset.mem_image_of_mem modSum huv) _
  have hreprXY (r : PMonomial B (p ^ n)) :
      bas.repr (x * y) r = if r ∈ P.image modSum then φn (coeffXY r) else 0 := by
    have h := congrArg (fun z ↦ bas.repr z r) hxy_eq.symm
    change bas.repr (x * y) r = Finsupp.applyAddHom r (bas.repr _) at h
    rw [map_sum, map_sum] at h
    rw [h]
    simp only [Finsupp.applyAddHom_apply, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  have happroxXY : perturbApprox hB b₁ σ₀ δ n (x * y) =
      ∑ uv ∈ P,
        iterateFrobenius S p n (σ₀ (φn.symm (bas.repr x uv.1))) *
        iterateFrobenius S p n (σ₀ (φn.symm (bas.repr y uv.2))) *
        evalPerturb b₁ σ₀ δ (modSum uv).1 *
        iterateFrobenius S p n (σ₀ ((divSum uv).prod fun b e ↦ b.1 ^ e)) := by
    have hsum_img : perturbApprox hB b₁ σ₀ δ n (x * y) =
        ∑ r ∈ P.image modSum,
          iterateFrobenius S p n (σ₀ (coeffXY r)) * evalPerturb b₁ σ₀ δ r.1 := by
      simp only [perturbApprox, Finsupp.sum]
      have hsub : (bas.repr (x * y)).support ⊆ P.image modSum := fun r hr ↦ by
        by_contra hni
        have := hreprXY r
        simp only [hni, ↓reduceIte] at this
        exact Finsupp.mem_support_iff.mp hr this
      rw [Finset.sum_subset hsub (fun r _ hnm ↦ by
        rw [Finsupp.notMem_support_iff.mp hnm, map_zero, map_zero, map_zero, zero_mul])]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [hreprXY r]
      simp only [hr, ↓reduceIte]
      rw [show (pPowEquiv n).symm (φn (coeffXY r)) = coeffXY r from φn.symm_apply_apply _]
    rw [hsum_img, ← Finset.sum_fiberwise_of_maps_to (g := modSum)
      (fun uv huv ↦ Finset.mem_image_of_mem modSum huv)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [coeffXY, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun uv huv ↦ ?_
    have hmod : modSum uv = r := (Finset.mem_filter.mp huv).2
    rw [map_mul, map_mul, map_mul, map_mul, hmod]; ring
  have hmul : perturbApprox hB b₁ σ₀ δ n x * perturbApprox hB b₁ σ₀ δ n y =
      ∑ uv ∈ P,
        iterateFrobenius S p n (σ₀ (φn.symm (bas.repr x uv.1))) *
        iterateFrobenius S p n (σ₀ (φn.symm (bas.repr y uv.2))) *
        evalPerturb b₁ σ₀ δ (modSum uv).1 *
        iterateFrobenius S p n (evalPerturb b₁ σ₀ δ (divSum uv)) := by
    simp only [perturbApprox, Finsupp.sum]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun uv _ ↦ ?_
    have hep : evalPerturb b₁ σ₀ δ uv.1.1 * evalPerturb b₁ σ₀ δ uv.2.1 =
        evalPerturb b₁ σ₀ δ (modSum uv).1 *
          iterateFrobenius S p n (evalPerturb b₁ σ₀ δ (divSum uv)) := by
      rw [← evalPerturb_add, hdecomp uv, evalPerturb_add, evalPerturb_smul, iterateFrobenius_def]
    calc iterateFrobenius S p n (σ₀ (φn.symm (bas.repr x uv.1))) * evalPerturb b₁ σ₀ δ uv.1.1 *
            (iterateFrobenius S p n (σ₀ (φn.symm (bas.repr y uv.2))) *
              evalPerturb b₁ σ₀ δ uv.2.1)
        = iterateFrobenius S p n (σ₀ (φn.symm (bas.repr x uv.1))) *
            iterateFrobenius S p n (σ₀ (φn.symm (bas.repr y uv.2))) *
            (evalPerturb b₁ σ₀ δ uv.1.1 * evalPerturb b₁ σ₀ δ uv.2.1) := by ring
      _ = _ := by rw [hep]; ring
  rw [hmul, happroxXY, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun uv _ ↦ ?_
  rw [← mul_sub, ← map_sub, iterateFrobenius_def]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_evalPerturb_sub b₁ σ₀ δ (divSum uv)) _) _

private theorem nat_le_prime_pow (n : ℕ) : n + 1 ≤ p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp2 : 2 ≤ p := hp.out.two_le
    calc n + 1 + 1 ≤ 2 * (n + 1) := by omega
      _ ≤ p * p ^ n := Nat.mul_le_mul hp2 ih
      _ = p ^ (n + 1) := (pow_succ' p n).symm

private theorem pow_dvd_perturbApprox_sub_of_le [DecidableEq B] (x : k) {m n : ℕ} (hmn : m ≤ n) :
    δ ^ (p ^ m) ∣ perturbApprox hB b₁ σ₀ δ n x - perturbApprox hB b₁ σ₀ δ m x := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have hstep : perturbApprox hB b₁ σ₀ δ (n + 1) x - perturbApprox hB b₁ σ₀ δ m x =
        (perturbApprox hB b₁ σ₀ δ (n + 1) x - perturbApprox hB b₁ σ₀ δ n x) +
        (perturbApprox hB b₁ σ₀ δ n x - perturbApprox hB b₁ σ₀ δ m x) := by ring
    rw [hstep]
    exact dvd_add
      ((pow_dvd_pow δ (Nat.pow_le_pow_right hp.out.pos hmn)).trans
        (pow_dvd_perturbApprox_succ_sub hB b₁ σ₀ δ n x))
      ih

variable [IsAdicComplete (Ideal.span {δ}) S]

private theorem exists_perturbCoeffField_limit [DecidableEq B] (x : k) :
    ∃ L : S, ∀ n : ℕ, δ ^ (p ^ n) ∣ L - perturbApprox hB b₁ σ₀ δ n x := by
  have hcauchy : ∀ {m n : ℕ}, m ≤ n →
      perturbApprox hB b₁ σ₀ δ m x ≡ perturbApprox hB b₁ σ₀ δ n x
        [SMOD (Ideal.span {δ} ^ m • (⊤ : Submodule S S))] := fun {m _} hmn ↦ by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, ← neg_sub, dvd_neg]
    exact (pow_dvd_pow δ (by have := nat_le_prime_pow (p := p) m; omega)).trans
      (pow_dvd_perturbApprox_sub_of_le hB b₁ σ₀ δ x hmn)
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := Ideal.span {δ}) (M := S) inferInstance
    (f := fun n ↦ perturbApprox hB b₁ σ₀ δ n x) hcauchy
  refine ⟨L, fun n ↦ ?_⟩
  have h1 := SModEq.sub_mem.mp (hL (p ^ n)).symm
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h1
  have hle : n ≤ p ^ n := by have := nat_le_prime_pow (p := p) n; omega
  have h2 := pow_dvd_perturbApprox_sub_of_le hB b₁ σ₀ δ x hle
  have heq : L - perturbApprox hB b₁ σ₀ δ n x =
      (L - perturbApprox hB b₁ σ₀ δ (p ^ n) x) +
      (perturbApprox hB b₁ σ₀ δ (p ^ n) x - perturbApprox hB b₁ σ₀ δ n x) := by ring
  rw [heq]
  exact dvd_add h1 h2

/-- Perturbed coefficient field homomorphism `k →+* S` in a `δ`-adically complete `CharP p` ring
`S`, shifting `σ₀ b₁ ↦ σ₀ b₁ + δ` and fixing `σ₀ b` for all `b ∈ B \ {b₁}`. -/
noncomputable def perturbCoeffField : k →+* S where
  toFun x := (@exists_perturbCoeffField_limit k _ p hp _ B hB b₁ S _ _ σ₀ δ _
    (Classical.decEq B) x).choose
  map_one' := by
    let _ : DecidableEq B := Classical.decEq B
    refine eq_of_forall_pow_dvd (δ := δ) fun n ↦ ?_
    have h := (exists_perturbCoeffField_limit hB b₁ σ₀ δ 1).choose_spec n
    rw [perturbApprox_one] at h
    exact (pow_dvd_pow δ (by have := nat_le_prime_pow (p := p) n; omega)).trans h
  map_zero' := by
    let _ : DecidableEq B := Classical.decEq B
    refine eq_of_forall_pow_dvd (δ := δ) fun n ↦ ?_
    have h := (exists_perturbCoeffField_limit hB b₁ σ₀ δ 0).choose_spec n
    rw [perturbApprox_zero] at h
    exact (pow_dvd_pow δ (by have := nat_le_prime_pow (p := p) n; omega)).trans h
  map_add' x y := by
    let _ : DecidableEq B := Classical.decEq B
    refine eq_of_forall_pow_dvd (δ := δ) fun n ↦ ?_
    have hxy := (exists_perturbCoeffField_limit hB b₁ σ₀ δ (x + y)).choose_spec n
    have hx := (exists_perturbCoeffField_limit hB b₁ σ₀ δ x).choose_spec n
    have hy := (exists_perturbCoeffField_limit hB b₁ σ₀ δ y).choose_spec n
    have heq : (exists_perturbCoeffField_limit hB b₁ σ₀ δ (x + y)).choose -
        ((exists_perturbCoeffField_limit hB b₁ σ₀ δ x).choose +
          (exists_perturbCoeffField_limit hB b₁ σ₀ δ y).choose) =
        ((exists_perturbCoeffField_limit hB b₁ σ₀ δ (x + y)).choose -
          perturbApprox hB b₁ σ₀ δ n (x + y)) -
        ((exists_perturbCoeffField_limit hB b₁ σ₀ δ x).choose -
          perturbApprox hB b₁ σ₀ δ n x) -
        ((exists_perturbCoeffField_limit hB b₁ σ₀ δ y).choose -
          perturbApprox hB b₁ σ₀ δ n y) := by
      rw [perturbApprox_add]; ring
    rw [heq]
    exact (pow_dvd_pow δ (by have := nat_le_prime_pow (p := p) n; omega)).trans
      (dvd_sub (dvd_sub hxy hx) hy)
  map_mul' x y := by
    let _ : DecidableEq B := Classical.decEq B
    refine eq_of_forall_pow_dvd (δ := δ) fun n ↦ ?_
    let Lxy := (exists_perturbCoeffField_limit hB b₁ σ₀ δ (x * y)).choose
    let Lx := (exists_perturbCoeffField_limit hB b₁ σ₀ δ x).choose
    let Ly := (exists_perturbCoeffField_limit hB b₁ σ₀ δ y).choose
    have hxy := (exists_perturbCoeffField_limit hB b₁ σ₀ δ (x * y)).choose_spec n
    have hx := (exists_perturbCoeffField_limit hB b₁ σ₀ δ x).choose_spec n
    have hy := (exists_perturbCoeffField_limit hB b₁ σ₀ δ y).choose_spec n
    have hmul := pow_dvd_perturbApprox_mul hB b₁ σ₀ δ n x y
    have heq : Lxy - Lx * Ly =
        (Lxy - perturbApprox hB b₁ σ₀ δ n (x * y)) -
        (perturbApprox hB b₁ σ₀ δ n x * perturbApprox hB b₁ σ₀ δ n y -
          perturbApprox hB b₁ σ₀ δ n (x * y)) -
        (Lx - perturbApprox hB b₁ σ₀ δ n x) * Ly -
        perturbApprox hB b₁ σ₀ δ n x * (Ly - perturbApprox hB b₁ σ₀ δ n y) := by ring
    change δ ^ n ∣ Lxy - Lx * Ly
    rw [heq]
    exact (pow_dvd_pow δ (by have := nat_le_prime_pow (p := p) n; omega)).trans
      (dvd_sub (dvd_sub (dvd_sub hxy hmul) (dvd_mul_of_dvd_left hx _))
        (dvd_mul_of_dvd_right hy _))

private theorem pow_dvd_perturbCoeffField_sub_approx [DecidableEq B] (n : ℕ) (x : k) :
    δ ^ (p ^ n) ∣ perturbCoeffField hB b₁ σ₀ δ x - perturbApprox hB b₁ σ₀ δ n x := by
  have heq : ∀ (d₁ d₂ : DecidableEq B),
      @perturbApprox k _ p hp _ B hB b₁ S _ _ σ₀ δ d₁ n x =
      @perturbApprox k _ p hp _ B hB b₁ S _ _ σ₀ δ d₂ n x := fun d₁ d₂ ↦ by
    have : d₁ = d₂ := Subsingleton.elim _ _
    subst this; rfl
  rw [heq _ (Classical.decEq B)]
  exact (@exists_perturbCoeffField_limit k _ p hp _ B hB b₁ S _ _ σ₀ δ _ (Classical.decEq B)
    x).choose_spec n

theorem dvd_perturbCoeffField_sub (x : k) :
    δ ∣ perturbCoeffField hB b₁ σ₀ δ x - σ₀ x := by
  classical
  have h := pow_dvd_perturbCoeffField_sub_approx hB b₁ σ₀ δ 0 x
  rwa [pow_zero, pow_one, perturbApprox_zero_step] at h

theorem pow_two_dvd_perturbCoeffField_sub (x : k) :
    δ ^ 2 ∣ perturbCoeffField hB b₁ σ₀ δ x - σ₀ x - σ₀ (pBasisDeriv hB b₁ x) * δ := by
  classical
  have h1 : δ ^ 2 ∣ perturbCoeffField hB b₁ σ₀ δ x - perturbApprox hB b₁ σ₀ δ 1 x :=
    (pow_dvd_pow δ (by simpa using hp.out.two_le)).trans
      (pow_dvd_perturbCoeffField_sub_approx hB b₁ σ₀ δ 1 x)
  let bas := hB.pPowBasis 1
  let φ₁ := pPowEquiv (k := k) (p := p) 1
  have hrepr : ∑ m ∈ (bas.repr x).support, (bas.repr x m) • bas m = x := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using bas.linearCombination_repr x
  have hσx : σ₀ x = ∑ m ∈ (bas.repr x).support,
      iterateFrobenius S p 1 (σ₀ (φ₁.symm (bas.repr x m))) * σ₀ (evalPMonomial m) := by
    conv_lhs => rw [← hrepr]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Algebra.smul_def, map_mul, hB.pPowBasis_apply 1 m, iterateFrobenius_def, ← map_pow]
    change σ₀ (bas.repr x m : k) * σ₀ (evalPMonomial m) = _
    rw [← coe_pPowEquiv_symm_pow 1 (bas.repr x m)]
  have hDx : σ₀ (pBasisDeriv hB b₁ x) * δ = ∑ m ∈ (bas.repr x).support,
      iterateFrobenius S p 1 (σ₀ (φ₁.symm (bas.repr x m))) *
        (σ₀ (if m.1 b₁ = 0 then 0 else (m.1 b₁ : k) * evalPMonomial (decPMonomial b₁ m)) * δ) := by
    conv_lhs => rw [← hrepr]
    rw [map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, Algebra.smul_def, map_mul, hB.pPowBasis_apply 1 m, pBasisDeriv_evalPMonomial,
      iterateFrobenius_def, ← map_pow, mul_assoc]
    change σ₀ (bas.repr x m : k) * _ = _
    rw [← coe_pPowEquiv_symm_pow 1 (bas.repr x m)]
  have h2 : δ ^ 2 ∣ perturbApprox hB b₁ σ₀ δ 1 x - σ₀ x - σ₀ (pBasisDeriv hB b₁ x) * δ := by
    rw [perturbApprox, Finsupp.sum, hσx, hDx, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun m _ ↦ ?_
    have hfac : iterateFrobenius S p 1 (σ₀ (φ₁.symm (bas.repr x m))) * evalPerturb b₁ σ₀ δ m.1 -
        iterateFrobenius S p 1 (σ₀ (φ₁.symm (bas.repr x m))) * σ₀ (evalPMonomial m) -
        iterateFrobenius S p 1 (σ₀ (φ₁.symm (bas.repr x m))) *
          (σ₀ (if m.1 b₁ = 0 then 0 else (m.1 b₁ : k) * evalPMonomial (decPMonomial b₁ m)) * δ) =
        iterateFrobenius S p 1 (σ₀ (φ₁.symm (bas.repr x m))) *
          (evalPerturb b₁ σ₀ δ m.1 - σ₀ (evalPMonomial m) -
            σ₀ (if m.1 b₁ = 0 then 0 else (m.1 b₁ : k) * evalPMonomial (decPMonomial b₁ m)) *
              δ) := by ring
    rw [hfac]
    exact dvd_mul_of_dvd_right (pow_two_dvd_evalPerturb_sub b₁ σ₀ δ m) _
  have heq : perturbCoeffField hB b₁ σ₀ δ x - σ₀ x - σ₀ (pBasisDeriv hB b₁ x) * δ =
      (perturbCoeffField hB b₁ σ₀ δ x - perturbApprox hB b₁ σ₀ δ 1 x) +
      (perturbApprox hB b₁ σ₀ δ 1 x - σ₀ x - σ₀ (pBasisDeriv hB b₁ x) * δ) := by ring
  rw [heq]
  exact dvd_add h1 h2

@[simp]
theorem perturbCoeffField_apply_self :
    perturbCoeffField hB b₁ σ₀ δ b₁.1 = σ₀ b₁.1 + δ := by
  classical
  refine eq_of_forall_pow_dvd (δ := δ) fun n ↦ ?_
  let m : PMonomial B (p ^ (n + 1)) := ⟨Finsupp.single b₁ 1, fun b' ↦ by
    simp only [Finsupp.single_apply]
    split_ifs
    · exact one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero n)
    · exact pow_pos hp.out.pos (n + 1)⟩
  have hmb : evalPMonomial m = b₁.1 := by rw [evalPMonomial_def]; simp [m]
  have happ : perturbApprox hB b₁ σ₀ δ (n + 1) b₁.1 = σ₀ b₁.1 + δ := by
    conv_lhs => rw [← hmb]
    rw [perturbApprox_evalPMonomial]
    simp [m, evalPerturb_single]
  have h := pow_dvd_perturbCoeffField_sub_approx hB b₁ σ₀ δ (n + 1) b₁.1
  rw [happ] at h
  exact (pow_dvd_pow δ (by have := nat_le_prime_pow (p := p) (n + 1); omega)).trans h

theorem perturbCoeffField_apply_of_ne {b : B} (hb : b ≠ b₁) :
    perturbCoeffField hB b₁ σ₀ δ b.1 = σ₀ b.1 := by
  classical
  refine eq_of_forall_pow_dvd (δ := δ) fun n ↦ ?_
  let m : PMonomial B (p ^ (n + 1)) := ⟨Finsupp.single b 1, fun b' ↦ by
    simp only [Finsupp.single_apply]
    split_ifs
    · exact one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero n)
    · exact pow_pos hp.out.pos (n + 1)⟩
  have hmb : evalPMonomial m = b.1 := by rw [evalPMonomial_def]; simp [m]
  have happ : perturbApprox hB b₁ σ₀ δ (n + 1) b.1 = σ₀ b.1 := by
    conv_lhs => rw [← hmb]
    rw [perturbApprox_evalPMonomial]
    simp [m, evalPerturb_single, hb]
  have h := pow_dvd_perturbCoeffField_sub_approx hB b₁ σ₀ δ (n + 1) b.1
  rw [happ] at h
  exact (pow_dvd_pow δ (by have := nat_le_prime_pow (p := p) (n + 1); omega)).trans h

theorem comp_perturbCoeffField {T : Type w} [CommRing T] [CharP T p] (ι : S →+* T)
    [IsAdicComplete (Ideal.span {ι δ}) T] :
    ι.comp (perturbCoeffField hB b₁ σ₀ δ) = perturbCoeffField hB b₁ (ι.comp σ₀) (ι δ) := by
  classical
  ext x
  rw [RingHom.comp_apply]
  refine eq_of_forall_pow_dvd (δ := ι δ) fun n ↦ ?_
  have hmap_ev (m : B →₀ ℕ) :
      ι (evalPerturb b₁ σ₀ δ m) = evalPerturb b₁ (ι.comp σ₀) (ι δ) m := by
    simp only [evalPerturb, Finsupp.prod, map_prod, map_pow]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp
  have hmap_app :
      ι (perturbApprox hB b₁ σ₀ δ n x) = perturbApprox hB b₁ (ι.comp σ₀) (ι δ) n x := by
    simp only [perturbApprox, Finsupp.sum, map_sum, map_mul, RingHom.map_iterateFrobenius,
      hmap_ev, RingHom.comp_apply]
  have h1 : (ι δ) ^ (p ^ n) ∣ ι (perturbCoeffField hB b₁ σ₀ δ x) -
      perturbApprox hB b₁ (ι.comp σ₀) (ι δ) n x := by
    rw [← hmap_app, ← map_sub]
    simpa only [map_pow] using map_dvd ι (pow_dvd_perturbCoeffField_sub_approx hB b₁ σ₀ δ n x)
  have h2 := pow_dvd_perturbCoeffField_sub_approx hB b₁ (ι.comp σ₀) (ι δ) n x
  have heq : ι (perturbCoeffField hB b₁ σ₀ δ x) - perturbCoeffField hB b₁ (ι.comp σ₀) (ι δ) x =
      (ι (perturbCoeffField hB b₁ σ₀ δ x) - perturbApprox hB b₁ (ι.comp σ₀) (ι δ) n x) -
      (perturbCoeffField hB b₁ (ι.comp σ₀) (ι δ) x -
        perturbApprox hB b₁ (ι.comp σ₀) (ι δ) n x) := by ring
  rw [heq]
  exact (pow_dvd_pow (ι δ) (by have := nat_le_prime_pow (p := p) n; omega)).trans (dvd_sub h1 h2)

end PerturbCoeffField

end PBasisPerturb

/-! ### Section 3: Derivations on `k⟦X⟧⟦Y⟧` and first-order Taylor expansion -/

section BivariateTaylor

/-- Coefficientwise application of an additive map `D : R →+ R` to power series `R⟦X⟧`. -/
noncomputable def derivMap {R : Type*} [CommRing R] (D : R →+ R) : R⟦X⟧ →+ R⟦X⟧ where
  toFun f := PowerSeries.mk fun n ↦ D (PowerSeries.coeff n f)
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp

@[simp]
theorem coeff_derivMap {R : Type*} [CommRing R] (D : R →+ R) (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (derivMap D f) = D (PowerSeries.coeff n f) := by
  simp [derivMap]

private theorem charP_powerSeries {R : Type*} [CommRing R] {p : ℕ} [CharP R p] :
    CharP R⟦X⟧ p :=
  ⟨fun k ↦ by
    rw [← map_natCast (PowerSeries.C (R := R)), ← map_zero (PowerSeries.C (R := R)),
      PowerSeries.C_injective.eq_iff, CharP.cast_eq_zero_iff R p k]⟩

private theorem coeff_pow_char_powerSeries {R : Type*} [CommRing R] {p : ℕ}
    [hp : Fact p.Prime] [CharP R p] (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (f ^ p) = if p ∣ n then (PowerSeries.coeff (n / p) f) ^ p else 0 := by
  have _ : CharP R⟦X⟧ p := charP_powerSeries
  have htrunc : ∀ m : ℕ, PowerSeries.coeff m (f ^ p) =
      PowerSeries.coeff m (((PowerSeries.trunc (m + 1) f : R[X]) : R⟦X⟧) ^ p) := fun m ↦ by
    conv_lhs => rw [powerSeries_eq_trunc_add_tail (m + 1) f]
    rw [add_pow_char, mul_pow, ← pow_mul, map_add, PowerSeries.coeff_X_pow_mul']
    have hlt : m < (m + 1) * p := by have := hp.out.one_le; nlinarith
    simp [not_le.mpr hlt]
  rw [htrunc n, ← Polynomial.coe_pow, Polynomial.coeff_coe]
  have hpoly : (PowerSeries.trunc (n + 1) f) ^ p =
      ∑ i ∈ Finset.range (n + 1),
        Polynomial.monomial (i * p) ((PowerSeries.coeff i f) ^ p) := by
    have htr_eq : PowerSeries.trunc (n + 1) f =
        ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (PowerSeries.coeff i f) := by
      ext j
      rw [PowerSeries.coeff_trunc]
      change _ = Polynomial.lcoeff R j _
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
        Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]
    rw [htr_eq, ← iterateFrobenius_one_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iterateFrobenius_one_apply, Polynomial.monomial_pow]
  rw [hpoly]
  change Polynomial.lcoeff R n _ = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have hq_lt : q < p * q + 1 := by have := hp.out.one_le; nlinarith
    rw [Finset.sum_eq_single q]
    · simp [mul_comm, Nat.mul_div_cancel_left q hp.out.pos]
    · intro i _ hiq
      have hne : i * p ≠ p * q := fun h ↦ hiq (Nat.eq_of_mul_eq_mul_left hp.out.pos (by linarith))
      simp [hne]
    · intro hni; exact (hni (Finset.mem_range.mpr hq_lt)).elim
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : i * p ≠ n := fun h ↦ hdvd ⟨i, by linarith⟩
    simp [hne]

/-- An element of `k⟦X⟧⟦Y⟧` that is not a `p`-th power is detected by `∂/∂Y`, `∂/∂X`, or a
`p`-basis derivation `∂_{b₁}`. -/
theorem exists_deriv_ne_zero_of_not_isPPow {k : Type u} [Field k] {p : ℕ}
    [hp : Fact p.Prime] [CharP k p] {B : Set k} (hB : IsPBasis k p B)
    {c : PowerSeries (PowerSeries k)} (hc : ¬ ∃ b : PowerSeries (PowerSeries k), b ^ p = c) :
    PowerSeries.derivative c ≠ 0 ∨
      derivMap PowerSeries.derivative.toAddMonoidHom c ≠ 0 ∨
      ∃ b₁ : B, derivMap (derivMap (pBasisDeriv hB b₁).toAddMonoidHom) c ≠ 0 := by
  classical
  have _ : CharP k⟦X⟧ p := charP_powerSeries
  by_contra hnone
  push Not at hnone
  obtain ⟨hY, hX, hB0⟩ := hnone
  have hY_zero : ∀ n, ¬ p ∣ n → PowerSeries.coeff n c = 0 := fun n hn ↦
    PowerSeries.coeff_eq_zero_of_derivative_eq_zero (p := p) hY hn
  have hX_zero : ∀ m l, ¬ p ∣ l → PowerSeries.coeff l (PowerSeries.coeff (p * m) c) = 0 := by
    intro m l hl
    have hdm : PowerSeries.derivative (PowerSeries.coeff (p * m) c) = 0 := by
      have := congrArg (PowerSeries.coeff (p * m)) hX
      simpa using this
    exact PowerSeries.coeff_eq_zero_of_derivative_eq_zero (p := p) hdm hl
  have hcoeff_mem : ∀ m l : ℕ,
      PowerSeries.coeff (p * l) (PowerSeries.coeff (p * m) c) ∈ pPowSubfield k p 1 := by
    intro m l
    by_contra hnot
    obtain ⟨b₁, hb₁⟩ := exists_pBasisDeriv_ne_zero hB hnot
    have h0 := congrArg (fun f ↦ PowerSeries.coeff (p * l) (PowerSeries.coeff (p * m) f)) (hB0 b₁)
    simp only [coeff_derivMap, LinearMap.toAddMonoidHom_coe, map_zero] at h0
    exact hb₁ h0
  choose r hr using fun m l ↦ mem_pPowSubfield_iff.mp (hcoeff_mem m l)
  let b : PowerSeries (PowerSeries k) := PowerSeries.mk fun m ↦ PowerSeries.mk fun l ↦ r m l
  refine hc ⟨b, ?_⟩
  ext m l
  rw [coeff_pow_char_powerSeries (p := p)]
  split_ifs with hm
  · obtain ⟨m', rfl⟩ := hm
    rw [Nat.mul_div_cancel_left m' hp.out.pos, coeff_pow_char_powerSeries (p := p)]
    split_ifs with hl
    · obtain ⟨l', rfl⟩ := hl
      rw [Nat.mul_div_cancel_left l' hp.out.pos]
      simpa [b] using hr m' l'
    · exact (hX_zero m' l hl).symm
  · rw [map_zero, hY_zero m hm, map_zero]

private theorem taylor_poly_helper {T : Type u} {S : Type v} [CommRing T] [CommRing S]
    (D : T →+ T) (ρ₀ ρ₁ : T →+* S) (ψ₀ ψ₁ : T⟦X⟧ →+* S) (t₀ t₁ δ : S) (c : ℕ)
    (hψ₀C : ∀ a, ψ₀ (PowerSeries.C a) = ρ₀ a) (hψ₀X : ψ₀ PowerSeries.X = t₀)
    (hψ₁C : ∀ a, ψ₁ (PowerSeries.C a) = ρ₁ a) (hψ₁X : ψ₁ PowerSeries.X = t₁)
    (ht_eq : t₁ = t₀ + (c : S) * δ)
    (h1 : ∀ a : T, δ ∣ ρ₁ a - ρ₀ a)
    (h2 : ∀ a : T, δ ^ 2 ∣ ρ₁ a - ρ₀ a - ρ₀ (D a) * δ) (P : T[X]) :
    δ ∣ ψ₁ (P : T⟦X⟧) - ψ₀ (P : T⟦X⟧) ∧
    δ ^ 2 ∣ ψ₁ (P : T⟦X⟧) - ψ₀ (P : T⟦X⟧) -
      ψ₀ (derivMap D (P : T⟦X⟧) + c • PowerSeries.derivative (P : T⟦X⟧)) * δ := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.coe_add, map_add ψ₁, map_add ψ₀, map_add (derivMap D),
      map_add PowerSeries.derivative, smul_add, add_add_add_comm, map_add ψ₀, add_mul]
    refine ⟨?_, ?_⟩
    · have : (ψ₁ p + ψ₁ q) - (ψ₀ p + ψ₀ q) = (ψ₁ p - ψ₀ p) + (ψ₁ q - ψ₀ q) := by ring
      rw [this]; exact dvd_add hp.1 hq.1
    · have : (ψ₁ p + ψ₁ q) - (ψ₀ p + ψ₀ q) -
          (ψ₀ (derivMap D p + c • PowerSeries.derivative p) * δ +
            ψ₀ (derivMap D q + c • PowerSeries.derivative q) * δ) =
          (ψ₁ p - ψ₀ p - ψ₀ (derivMap D p + c • PowerSeries.derivative p) * δ) +
          (ψ₁ q - ψ₀ q - ψ₀ (derivMap D q + c • PowerSeries.derivative q) * δ) := by ring
      rw [this]; exact dvd_add hp.2 hq.2
  | monomial d a =>
    have hψ₁ : ψ₁ ((Polynomial.monomial d a : T[X]) : T⟦X⟧) = ρ₁ a * t₁ ^ d := by
      rw [coe_monomial_eq, map_mul, map_pow, hψ₁C, hψ₁X]
    have hψ₀ : ψ₀ ((Polynomial.monomial d a : T[X]) : T⟦X⟧) = ρ₀ a * t₀ ^ d := by
      rw [coe_monomial_eq, map_mul, map_pow, hψ₀C, hψ₀X]
    have hdm : derivMap D ((Polynomial.monomial d a : T[X]) : T⟦X⟧) =
        PowerSeries.C (D a) * PowerSeries.X ^ d := by
      ext k
      rw [coeff_derivMap, Polynomial.coeff_coe, Polynomial.coeff_monomial, Finsupp.single_apply,
        ← coe_monomial_eq, Polynomial.coeff_coe, Polynomial.coeff_monomial, Finsupp.single_apply]
      split_ifs <;> simp
    have hD_mon : ψ₀ (derivMap D ((Polynomial.monomial d a : T[X]) : T⟦X⟧) +
        c • PowerSeries.derivative ((Polynomial.monomial d a : T[X]) : T⟦X⟧)) =
        ρ₀ (D a) * t₀ ^ d +
          if d = 0 then 0 else (c : S) * (d : S) * ρ₀ a * t₀ ^ (d - 1) := by
      rw [hdm, PowerSeries.derivative_coe, Polynomial.derivative_monomial, map_add, map_nsmul,
        map_mul, map_pow, hψ₀C, hψ₀X, coe_monomial_eq, map_mul, map_pow, hψ₀C, hψ₀X, map_mul,
        map_natCast, nsmul_eq_mul]
      split_ifs with hd
      · subst hd; simp
      · ring
    obtain ⟨q₁, hq₁⟩ := h1 a
    obtain ⟨q₂, hq₂⟩ := h2 a
    have ht_pow1 : δ ∣ t₁ ^ d - t₀ ^ d := by
      rw [ht_eq]
      have h := sub_dvd_pow_sub_pow (t₀ + (c : S) * δ) t₀ d
      rw [add_sub_cancel_left] at h
      exact (dvd_mul_left δ (c : S)).trans h
    have ht_pow2 : δ ^ 2 ∣ t₁ ^ d - t₀ ^ d -
        (if d = 0 then 0 else (c : S) * (d : S) * t₀ ^ (d - 1) * δ) := by
      rw [ht_eq]
      have h := pow_two_dvd_add_pow_sub ((c : S) * δ) t₀ d
      have hdvd : δ ^ 2 ∣ ((c : S) * δ) ^ 2 := ⟨(c : S) ^ 2, by ring⟩
      convert hdvd.trans h using 1
      split_ifs <;> ring
    refine ⟨?_, ?_⟩
    · rw [hψ₁, hψ₀]
      have : ρ₁ a * t₁ ^ d - ρ₀ a * t₀ ^ d =
          (ρ₁ a - ρ₀ a) * t₁ ^ d + ρ₀ a * (t₁ ^ d - t₀ ^ d) := by ring
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_left (h1 a) _) (dvd_mul_of_dvd_right ht_pow1 _)
    · rw [hψ₁, hψ₀, hD_mon]
      obtain ⟨u₁, hu₁⟩ := ht_pow1
      obtain ⟨u₂, hu₂⟩ := ht_pow2
      have hkey : ρ₁ a * t₁ ^ d - ρ₀ a * t₀ ^ d -
          (ρ₀ (D a) * t₀ ^ d +
            if d = 0 then 0 else (c : S) * (d : S) * ρ₀ a * t₀ ^ (d - 1)) * δ =
          (ρ₁ a - ρ₀ a) * (t₁ ^ d - t₀ ^ d) +
          (ρ₁ a - ρ₀ a - ρ₀ (D a) * δ) * t₀ ^ d +
          ρ₀ a * (t₁ ^ d - t₀ ^ d -
            (if d = 0 then 0 else (c : S) * (d : S) * t₀ ^ (d - 1) * δ)) := by
        split_ifs <;> ring
      rw [hkey, hq₂, hq₁, hu₂, hu₁]
      exact ⟨q₁ * u₁ + q₂ * t₀ ^ d + ρ₀ a * u₂, by ring⟩

private theorem taylor_tail_mem {T : Type u} {S : Type v} [CommRing T] [CommRing S] (J : Ideal S)
    (D : T →+ T) (ψ₀ : T⟦X⟧ →+* S) {t₀ δ : S} (ht₀ : t₀ ∈ J) (hδ : δ ∈ J)
    (hψ₀X : ψ₀ PowerSeries.X = t₀) (c n : ℕ) (g : T⟦X⟧) :
    ψ₀ (derivMap D (PowerSeries.X ^ (n + 1) * g) +
      c • PowerSeries.derivative (PowerSeries.X ^ (n + 1) * g)) * δ ∈ J ^ (n + 1) := by
  have hdm : derivMap D (PowerSeries.X ^ (n + 1) * g) =
      PowerSeries.X ^ (n + 1) * derivMap D g := by
    ext m
    rw [coeff_derivMap, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
    split_ifs <;> simp
  have hder : PowerSeries.derivative (PowerSeries.X ^ (n + 1) * g) =
      PowerSeries.X ^ n *
        (((n + 1 : ℕ) : T⟦X⟧) * g + PowerSeries.X * PowerSeries.derivative g) := by
    rw [Derivation.leibniz, PowerSeries.derivative_pow, PowerSeries.derivative_X,
      mul_one, Nat.add_sub_cancel, smul_eq_mul, smul_eq_mul, pow_succ]
    ring
  rw [hdm, hder, map_add, map_nsmul, map_mul, map_mul, map_pow, map_pow, hψ₀X, add_mul]
  refine add_mem ?_ ?_
  · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ht₀ (n + 1)))
  · rw [nsmul_eq_mul, pow_succ]
    let r := ψ₀ (((n + 1 : ℕ) : T⟦X⟧) * g + PowerSeries.X * PowerSeries.derivative g)
    have : ((c : S) * (t₀ ^ n * r)) * δ = t₀ ^ n * δ * ((c : S) * r) := by ring
    change ((c : S) * (t₀ ^ n * r)) * δ ∈ J ^ n * J
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul (Ideal.pow_mem_pow ht₀ n) hδ)

/-- Uniform first-order Taylor expansion for a single adic power-series lift into a Noetherian
`J`-adically complete ring. -/
theorem taylor_powerSeriesLiftOfComplete {T : Type u} {S : Type v}
    [CommRing T] [CommRing S] [IsNoetherianRing S] (J : Ideal S) [IsAdicComplete J S]
    (D : T →+ T) (ρ₀ ρ₁ : T →+* S) {t₀ t₁ δ : S} (ht₀ : t₀ ∈ J) (ht₁ : t₁ ∈ J) (hδ : δ ∈ J)
    (c : ℕ) (ht_eq : t₁ = t₀ + (c : S) * δ)
    (h1 : ∀ a : T, δ ∣ ρ₁ a - ρ₀ a)
    (h2 : ∀ a : T, δ ^ 2 ∣ ρ₁ a - ρ₀ a - ρ₀ (D a) * δ) (f : T⟦X⟧) :
    δ ∣ powerSeriesLiftOfComplete J ρ₁ ht₁ f - powerSeriesLiftOfComplete J ρ₀ ht₀ f ∧
    δ ^ 2 ∣ powerSeriesLiftOfComplete J ρ₁ ht₁ f - powerSeriesLiftOfComplete J ρ₀ ht₀ f -
      powerSeriesLiftOfComplete J ρ₀ ht₀ (derivMap D f + c • PowerSeries.derivative f) * δ := by
  let ψ₀ := powerSeriesLiftOfComplete J ρ₀ ht₀
  let ψ₁ := powerSeriesLiftOfComplete J ρ₁ ht₁
  let D_ext : T⟦X⟧ →+ T⟦X⟧ := derivMap D + c • PowerSeries.derivative.toAddMonoidHom
  have hclosed : ∀ (I : Ideal S) (x : S),
      (∀ n : ℕ, ∃ y ∈ I, x - y ∈ J ^ n) → x ∈ I := fun I x hx ↦ by
    have _ : IsHausdorff J (S ⧸ I) := IsHausdorff.of_le_jacobson J (S ⧸ I)
      (IsAdicComplete.le_jacobson J)
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    refine IsHausdorff.haus' (I := J) (x := Ideal.Quotient.mk I x) fun n ↦ ?_
    obtain ⟨y, hyI, hxy⟩ := hx n
    rw [SModEq.sub_mem, sub_zero]
    have hmk : Ideal.Quotient.mk I x = Ideal.Quotient.mk I (x - y) := by
      rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hyI, sub_zero]
    rw [hmk]
    have hsmul : x - y ∈ J ^ n • (⊤ : Submodule S S) := by
      simpa only [smul_eq_mul, Ideal.mul_top] using hxy
    have hmap := Submodule.map_smul'' (J ^ n) (⊤ : Submodule S S)
      (Ideal.Quotient.mkₐ S I).toLinearMap
    have hmem : (Ideal.Quotient.mkₐ S I).toLinearMap (x - y) ∈
        Submodule.map (Ideal.Quotient.mkₐ S I).toLinearMap (J ^ n • (⊤ : Submodule S S)) :=
      Submodule.mem_map_of_mem hsmul
    rw [hmap] at hmem
    exact Submodule.smul_mono le_rfl le_top hmem
  have hpoly (P : T[X]) := taylor_poly_helper D ρ₀ ρ₁ ψ₀ ψ₁ t₀ t₁ δ c
    (powerSeriesLiftOfComplete_C J ρ₀ ht₀) (powerSeriesLiftOfComplete_X J ρ₀ ht₀)
    (powerSeriesLiftOfComplete_C J ρ₁ ht₁) (powerSeriesLiftOfComplete_X J ρ₁ ht₁)
    ht_eq h1 h2 P
  constructor
  · rw [← Ideal.mem_span_singleton]
    refine hclosed (Ideal.span {δ}) _ fun n ↦ ?_
    let P : T[X] := PowerSeries.trunc (n + 1) f
    let g : T⟦X⟧ := PowerSeries.mk fun k ↦ PowerSeries.coeff (n + 1 + k) f
    have hf : f = (P : T⟦X⟧) + PowerSeries.X ^ (n + 1) * g :=
      powerSeries_eq_trunc_add_tail (n + 1) f
    refine ⟨ψ₁ (P : T⟦X⟧) - ψ₀ (P : T⟦X⟧), Ideal.mem_span_singleton.mpr (hpoly P).1, ?_⟩
    have hψ₁f : ψ₁ f = ψ₁ (P : T⟦X⟧) + t₁ ^ (n + 1) * ψ₁ g := by
      rw [hf, map_add, map_mul, map_pow, powerSeriesLiftOfComplete_X]
    have hψ₀f : ψ₀ f = ψ₀ (P : T⟦X⟧) + t₀ ^ (n + 1) * ψ₀ g := by
      rw [hf, map_add, map_mul, map_pow, powerSeriesLiftOfComplete_X]
    change ψ₁ f - ψ₀ f - (ψ₁ (P : T⟦X⟧) - ψ₀ (P : T⟦X⟧)) ∈ J ^ n
    rw [hψ₁f, hψ₀f]
    have hsub : (ψ₁ (P : T⟦X⟧) + t₁ ^ (n + 1) * ψ₁ g) - (ψ₀ (P : T⟦X⟧) + t₀ ^ (n + 1) * ψ₀ g) -
        (ψ₁ (P : T⟦X⟧) - ψ₀ (P : T⟦X⟧)) = t₁ ^ (n + 1) * ψ₁ g - t₀ ^ (n + 1) * ψ₀ g := by ring
    rw [hsub]
    exact sub_mem
      (Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (Nat.le_succ n) (Ideal.pow_mem_pow ht₁ _)))
      (Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (Nat.le_succ n) (Ideal.pow_mem_pow ht₀ _)))
  · rw [← Ideal.mem_span_singleton]
    refine hclosed (Ideal.span {δ ^ 2}) _ fun n ↦ ?_
    let P : T[X] := PowerSeries.trunc (n + 1) f
    let g : T⟦X⟧ := PowerSeries.mk fun k ↦ PowerSeries.coeff (n + 1 + k) f
    have hf : f = (P : T⟦X⟧) + PowerSeries.X ^ (n + 1) * g :=
      powerSeries_eq_trunc_add_tail (n + 1) f
    refine ⟨ψ₁ (P : T⟦X⟧) - ψ₀ (P : T⟦X⟧) - ψ₀ (D_ext (P : T⟦X⟧)) * δ,
      Ideal.mem_span_singleton.mpr (hpoly P).2, ?_⟩
    have hD_tail : ψ₀ (D_ext (PowerSeries.X ^ (n + 1) * g)) * δ ∈ J ^ (n + 1) :=
      taylor_tail_mem J D ψ₀ ht₀ hδ (powerSeriesLiftOfComplete_X J ρ₀ ht₀) c n g
    have hψ₁f : ψ₁ f = ψ₁ (P : T⟦X⟧) + t₁ ^ (n + 1) * ψ₁ g := by
      rw [hf, map_add, map_mul, map_pow, powerSeriesLiftOfComplete_X]
    have hψ₀f : ψ₀ f = ψ₀ (P : T⟦X⟧) + t₀ ^ (n + 1) * ψ₀ g := by
      rw [hf, map_add, map_mul, map_pow, powerSeriesLiftOfComplete_X]
    have hDf : ψ₀ (D_ext f) = ψ₀ (D_ext (P : T⟦X⟧)) + ψ₀ (D_ext (PowerSeries.X ^ (n + 1) * g)) := by
      rw [hf, map_add, map_add]
    have hgoal : ψ₁ f - ψ₀ f - ψ₀ (D_ext f) * δ -
        (ψ₁ (P : T⟦X⟧) - ψ₀ (P : T⟦X⟧) - ψ₀ (D_ext (P : T⟦X⟧)) * δ) =
        t₁ ^ (n + 1) * ψ₁ g - t₀ ^ (n + 1) * ψ₀ g -
          ψ₀ (D_ext (PowerSeries.X ^ (n + 1) * g)) * δ := by
      rw [hψ₁f, hψ₀f, hDf]; ring
    change ψ₁ f - ψ₀ f - ψ₀ (D_ext f) * δ -
      (ψ₁ (P : T⟦X⟧) - ψ₀ (P : T⟦X⟧) - ψ₀ (D_ext (P : T⟦X⟧)) * δ) ∈ J ^ n
    rw [hgoal]
    refine Ideal.pow_le_pow_right (Nat.le_succ n) (sub_mem (sub_mem ?_ ?_) hD_tail)
    · exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ht₁ (n + 1))
    · exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ht₀ (n + 1))

/-- Continuous bivariate power-series lift `k⟦X⟧⟦Y⟧ →+* S` sending `X ↦ u` and `Y ↦ v`. -/
noncomputable def bivariateLift {k : Type u} {S : Type v} [CommRing k] [CommRing S]
    (J : Ideal S) [IsAdicComplete J S] (σ : k →+* S) {u v : S} (hu : u ∈ J) (hv : v ∈ J) :
    PowerSeries (PowerSeries k) →+* S :=
  powerSeriesLiftOfComplete J (powerSeriesLiftOfComplete J σ hu) hv

@[simp]
theorem bivariateLift_CC {k : Type u} {S : Type v} [CommRing k] [CommRing S]
    (J : Ideal S) [IsAdicComplete J S] (σ : k →+* S) {u v : S} (hu : u ∈ J) (hv : v ∈ J) (x : k) :
    bivariateLift J σ hu hv (PowerSeries.C (PowerSeries.C x)) = σ x := by
  simp [bivariateLift]

@[simp]
theorem bivariateLift_CX {k : Type u} {S : Type v} [CommRing k] [CommRing S]
    (J : Ideal S) [IsAdicComplete J S] (σ : k →+* S) {u v : S} (hu : u ∈ J) (hv : v ∈ J) :
    bivariateLift J σ hu hv (PowerSeries.C PowerSeries.X) = u := by
  simp [bivariateLift]

@[simp]
theorem bivariateLift_X {k : Type u} {S : Type v} [CommRing k] [CommRing S]
    (J : Ideal S) [IsAdicComplete J S] (σ : k →+* S) {u v : S} (hu : u ∈ J) (hv : v ∈ J) :
    bivariateLift J σ hu hv PowerSeries.X = v := by
  simp [bivariateLift]

theorem comp_bivariateLift {k : Type u} {S : Type v} {T : Type w} [CommRing k] [CommRing S]
    [CommRing T] (J : Ideal S) (K : Ideal T) [IsAdicComplete J S] [IsAdicComplete K T]
    (ι : S →+* T) (hJK : J.map ι ≤ K) (σ : k →+* S) {u v : S} (hu : u ∈ J) (hv : v ∈ J) :
    ι.comp (bivariateLift J σ hu hv) =
      bivariateLift K (ι.comp σ) (hJK (Ideal.mem_map_of_mem ι hu))
        (hJK (Ideal.mem_map_of_mem ι hv)) := by
  rw [bivariateLift, bivariateLift, comp_powerSeriesLiftOfComplete J K ι hJK,
    comp_powerSeriesLiftOfComplete J K ι hJK]

theorem taylor_bivariateLift_Y {k : Type u} {S : Type v} [CommRing k] [CommRing S]
    [IsNoetherianRing S] (J : Ideal S) [IsAdicComplete J S] (σ : k →+* S)
    {u v δ : S} (hu : u ∈ J) (hv : v ∈ J) (hδ : δ ∈ J) (r : PowerSeries (PowerSeries k)) :
    δ ∣ bivariateLift J σ hu (add_mem hv hδ) r - bivariateLift J σ hu hv r ∧
    δ ^ 2 ∣ bivariateLift J σ hu (add_mem hv hδ) r - bivariateLift J σ hu hv r -
      bivariateLift J σ hu hv (PowerSeries.derivative r) * δ := by
  have h := taylor_powerSeriesLiftOfComplete J (0 : PowerSeries k →+ PowerSeries k)
    (powerSeriesLiftOfComplete J σ hu) (powerSeriesLiftOfComplete J σ hu)
    hv (add_mem hv hδ) hδ 1 (by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) r
  have h0 : derivMap (0 : PowerSeries k →+ PowerSeries k) r = 0 := by ext n; simp
  simpa [bivariateLift, h0] using h

theorem taylor_bivariateLift_X {k : Type u} {S : Type v} [CommRing k] [CommRing S]
    [IsNoetherianRing S] (J : Ideal S) [IsAdicComplete J S] (σ : k →+* S)
    {u v δ : S} (hu : u ∈ J) (hv : v ∈ J) (hδ : δ ∈ J) (r : PowerSeries (PowerSeries k)) :
    δ ∣ bivariateLift J σ (add_mem hu hδ) hv r - bivariateLift J σ hu hv r ∧
    δ ^ 2 ∣ bivariateLift J σ (add_mem hu hδ) hv r - bivariateLift J σ hu hv r -
      bivariateLift J σ hu hv (derivMap PowerSeries.derivative.toAddMonoidHom r) * δ := by
  have hinner (a : PowerSeries k) := taylor_powerSeriesLiftOfComplete J (0 : k →+ k) σ σ
    hu (add_mem hu hδ) hδ 1 (by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) a
  have h0 (a : PowerSeries k) : derivMap (0 : k →+ k) a = 0 := by ext n; simp
  have houter := taylor_powerSeriesLiftOfComplete J PowerSeries.derivative.toAddMonoidHom
    (powerSeriesLiftOfComplete J σ hu) (powerSeriesLiftOfComplete J σ (add_mem hu hδ))
    hv hv hδ 0 (by simp) (fun a ↦ (hinner a).1)
    (fun a ↦ by simpa [h0] using (hinner a).2) r
  simpa [bivariateLift] using houter

theorem taylor_bivariateLift_coeff {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {B : Set k} (hB : IsPBasis k p B) (b₁ : B) {S : Type v} [CommRing S] [IsNoetherianRing S]
    [CharP S p] (J : Ideal S) [IsAdicComplete J S] (σ₀ : k →+* S) {u v δ : S}
    (hu : u ∈ J) (hv : v ∈ J) (hδ : δ ∈ J) [IsAdicComplete (Ideal.span {δ}) S]
    (r : PowerSeries (PowerSeries k)) :
    δ ∣ bivariateLift J (perturbCoeffField hB b₁ σ₀ δ) hu hv r - bivariateLift J σ₀ hu hv r ∧
    δ ^ 2 ∣ bivariateLift J (perturbCoeffField hB b₁ σ₀ δ) hu hv r - bivariateLift J σ₀ hu hv r -
      bivariateLift J σ₀ hu hv
        (derivMap (derivMap (pBasisDeriv hB b₁).toAddMonoidHom) r) * δ := by
  let σ₁ := perturbCoeffField hB b₁ σ₀ δ
  have hinner (a : PowerSeries k) := taylor_powerSeriesLiftOfComplete J
    (pBasisDeriv hB b₁).toAddMonoidHom σ₀ σ₁ hu hu hδ 0 (by simp)
    (dvd_perturbCoeffField_sub hB b₁ σ₀ δ)
    (pow_two_dvd_perturbCoeffField_sub hB b₁ σ₀ δ) a
  have houter := taylor_powerSeriesLiftOfComplete J
    (derivMap (pBasisDeriv hB b₁).toAddMonoidHom)
    (powerSeriesLiftOfComplete J σ₀ hu) (powerSeriesLiftOfComplete J σ₁ hu)
    hv hv hδ 0 (by simp) (fun a ↦ (hinner a).1)
    (fun a ↦ by simpa using (hinner a).2) r
  simpa [bivariateLift] using houter

end BivariateTaylor

end AlgebraicGeometry
