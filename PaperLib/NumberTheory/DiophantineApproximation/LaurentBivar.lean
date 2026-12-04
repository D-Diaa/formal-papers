/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.RingTheory.Polynomial.Content

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Bivariate Polynomial Shifts, Gauss's Lemma, and Stabilizer Rigidity

This module develops foundational algebraic tools for bivariate polynomials `(R[X])[X]`
(viewed as $R[X][Y]$ with inner variable $X$ and outer variable $Y$) over commutative semirings,
commutative rings, and integral domains under standard Lean axioms:

## Main definitions

* `translateBivar`: the affine-multiplicative bivariate translation endomorphism
  $P(X, Y) \mapsto P(X + \Delta x, \lambda Y)$ on `(R[X])[X]`.

## Main results

* `translateBivar_def`, `translateBivar_C`, `translateBivar_X`, `coeff_translateBivar`,
  `evalEvalRingHom_comp_translateBivar`, `evalEval_translateBivar`, `translateBivar_comp`,
  `translateBivar_zero_one`: defining formula, generator and coefficient formulas, compatibility
  with `Polynomial.evalEval` / `Polynomial.evalEvalRingHom`, and group-action laws over a
  `CommSemiring`.
* `isPrimitive_translateBivar`, `natDegree_translateBivar`, `natDegree_coeff_translateBivar`:
  preservation of primitivity (for unit $\lambda$) and $X$- and $Y$-degrees (for nonzero
  $\lambda$).
* `associated_of_associated_map_fractionRing`, `associated_iff_fraction_map_associated`: lifting
  association of primitive polynomials from the fraction field back to a GCD integral domain via
  Gauss's lemma.
* `pow_natDegree_eq_one_of_associated_translateBivar`,
  `translateBivar_associated_eq_of_pow_eq_one`, `translateBivar_associated_eq`: stabilizer rigidity
  for non-$Y$-only polynomials under `translateBivar` up to associates over characteristic-zero
  domains (with root-of-unity exclusion) and strictly ordered domains.
* `coeff_natDegree_le_of_mul_map_C_of_monotone`, `coeff_natDegree_le_of_mul_map_C_of_antitone`,
  `natDegree_coeff_le_of_mul_map_C_of_monotone`, `natDegree_coeff_le_of_mul_map_C_of_antitone`:
  monotone forward and antitone backward $X$-degree propagation across multiplication by a
  univariate $Y$-factor `B.map Polynomial.C`.

## References

* M. Laurent, *Linear forms in two logarithms and interpolation determinants*, Acta Arith. (1994),
  DOI: 10.4064/aa-66-2-181-199.
* M. Laurent, M. Mignotte, and Y. Nesterenko, *Formes linéaires en deux logarithmes et
  déterminants d'interpolation*, J. Number Theory (1995), DOI: 10.1006/jnth.1995.1141.
* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Springer (2000),
  DOI: 10.1007/978-3-662-11569-5.
* S. Lang, *Algebra*, 3rd ed., Springer (2002), DOI: 10.1007/978-1-4613-0041-0.
-/

public section

open Polynomial Finset

namespace PaperLib.NumberTheory.DiophantineApproximation

/-! ### Affine-Multiplicative Bivariate Translation -/

/-- Affine-multiplicative translation $P(X, Y) \mapsto P(X + \Delta x, \lambda Y)$ on
`(R[X])[X]` over a commutative semiring `R`. -/
noncomputable def translateBivar {R : Type*} [CommSemiring R] (dx lam : R) :
    (R[X])[X] →+* (R[X])[X] :=
  Polynomial.eval₂RingHom
    (Polynomial.C.comp (Polynomial.compRingHom (Polynomial.X + Polynomial.C dx)))
    (Polynomial.C (Polynomial.C lam) * Polynomial.X)

/-- Unfolding formula for `translateBivar dx lam` as a bivariate evaluation ring homomorphism. -/
theorem translateBivar_def {R : Type*} [CommSemiring R] (dx lam : R) :
    translateBivar dx lam =
      Polynomial.eval₂RingHom
        (Polynomial.C.comp (Polynomial.compRingHom (Polynomial.X + Polynomial.C dx)))
        (Polynomial.C (Polynomial.C lam) * Polynomial.X) := by
  rw [translateBivar]

/-- Applying `translateBivar dx lam` to a $Y$-constant polynomial `Polynomial.C p` shifts `p` by
`X + Polynomial.C dx`. -/
@[simp]
theorem translateBivar_C {R : Type*} [CommSemiring R] (dx lam : R) (p : R[X]) :
    translateBivar dx lam (Polynomial.C p) =
      Polynomial.C (p.comp (Polynomial.X + Polynomial.C dx)) := by
  simp [translateBivar]

/-- Applying `translateBivar dx lam` to the outer indeterminate `Polynomial.X` yields
`Polynomial.C (Polynomial.C lam) * Polynomial.X`. -/
@[simp]
theorem translateBivar_X {R : Type*} [CommSemiring R] (dx lam : R) :
    translateBivar dx lam Polynomial.X = Polynomial.C (Polynomial.C lam) * Polynomial.X := by
  simp [translateBivar]

/-- The $k$-th $Y$-coefficient of `translateBivar dx lam P` is `Polynomial.C (lam ^ k)` times the
$X$-shifted coefficient `(P.coeff k).comp (Polynomial.X + Polynomial.C dx)`. -/
@[simp]
theorem coeff_translateBivar {R : Type*} [CommSemiring R] (dx lam : R) (P : (R[X])[X]) (k : ℕ) :
    (translateBivar dx lam P).coeff k =
      Polynomial.C (lam ^ k) * (P.coeff k).comp (Polynomial.X + Polynomial.C dx) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, Polynomial.add_comp, mul_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, translateBivar_C, translateBivar_X,
      mul_pow, ← map_pow, ← map_pow, ← mul_assoc, ← map_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; rw [mul_comm]
    · simp

/-- Composing bivariate evaluation `Polynomial.evalEvalRingHom x y` with `translateBivar dx lam`
equals `Polynomial.evalEvalRingHom (x + dx) (lam * y)`. -/
theorem evalEvalRingHom_comp_translateBivar {R : Type*} [CommSemiring R] (x y dx lam : R) :
    (Polynomial.evalEvalRingHom x y).comp (translateBivar dx lam) =
      Polynomial.evalEvalRingHom (x + dx) (lam * y) := by
  apply Polynomial.ringHom_ext
  · intro p
    rw [RingHom.comp_apply, translateBivar_C, Polynomial.coe_evalEvalRingHom,
      Polynomial.coe_evalEvalRingHom, Polynomial.evalEval_C, Polynomial.evalEval_C,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  · rw [RingHom.comp_apply, translateBivar_X, Polynomial.coe_evalEvalRingHom,
      Polynomial.coe_evalEvalRingHom, Polynomial.evalEval_mul, Polynomial.evalEval_C,
      Polynomial.evalEval_X, Polynomial.evalEval_X, Polynomial.eval_C]

/-- Evaluating `translateBivar dx lam P` at `(x, y)` via `Polynomial.evalEval` agrees with
evaluating `P` at `(x + dx, lam * y)`. -/
@[simp]
theorem evalEval_translateBivar {R : Type*} [CommSemiring R] (dx lam : R)
    (P : (R[X])[X]) (x y : R) :
    (translateBivar dx lam P).evalEval x y = P.evalEval (x + dx) (lam * y) := by
  rw [← Polynomial.coe_evalEvalRingHom, ← RingHom.comp_apply,
    evalEvalRingHom_comp_translateBivar, Polynomial.coe_evalEvalRingHom]

/-- Composition of two affine-multiplicative translations adds the $X$-shifts and multiplies the
$Y$-scalings. -/
@[simp]
theorem translateBivar_comp {R : Type*} [CommSemiring R] (dx₁ dx₂ lam₁ lam₂ : R)
    (P : (R[X])[X]) :
    translateBivar dx₁ lam₁ (translateBivar dx₂ lam₂ P) =
      translateBivar (dx₁ + dx₂) (lam₁ * lam₂) P := by
  ext k
  rw [coeff_translateBivar, coeff_translateBivar, coeff_translateBivar, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp,
    Polynomial.C_comp, add_assoc, ← map_add, ← mul_assoc, ← map_mul, mul_pow,
    mul_comm (lam₁ ^ k)]

/-- The trivial affine-multiplicative translation with shift `0` and scaling `1` is the identity. -/
@[simp]
theorem translateBivar_zero_one {R : Type*} [CommSemiring R] (P : (R[X])[X]) :
    translateBivar (0 : R) (1 : R) P = P := by
  ext k
  rw [coeff_translateBivar, one_pow, map_one, one_mul, map_zero, add_zero, Polynomial.comp_X]

/-- Translating and scaling by a unit `lam` preserves primitivity in `(R[X])[X]`. -/
theorem isPrimitive_translateBivar {R : Type*} [CommRing R] {dx lam : R} (hlam : IsUnit lam)
    {f : (R[X])[X]} (hf : f.IsPrimitive) :
    (translateBivar dx lam f).IsPrimitive := by
  obtain ⟨u, rfl⟩ := hlam
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd] at hf ⊢
  intro r hr
  obtain ⟨q, hq⟩ := hr
  have hinv := congr_arg (translateBivar (-dx) (u⁻¹ : Rˣ)) hq
  rw [translateBivar_comp, neg_add_cancel, Units.inv_mul, translateBivar_zero_one, map_mul,
    translateBivar_C] at hinv
  have hunit := hf (r.comp (Polynomial.X + Polynomial.C (-dx))) ⟨_, hinv⟩
  have hback := hunit.map (Polynomial.compRingHom (Polynomial.X + Polynomial.C dx))
  have hcomp :
      (Polynomial.compRingHom (Polynomial.X + Polynomial.C dx))
        (r.comp (Polynomial.X + Polynomial.C (-dx))) = r := by
    simp [Polynomial.comp_assoc]
  rwa [hcomp] at hback

private lemma natDegree_comp_X_add_C {R : Type*} [CommSemiring R] [IsDomain R] (p : R[X])
    (dx : R) :
    (p.comp (Polynomial.X + Polynomial.C dx)).natDegree = p.natDegree := by
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]

private lemma leadingCoeff_comp_X_add_C {R : Type*} [CommSemiring R] [IsDomain R] (p : R[X])
    (dx : R) :
    (p.comp (Polynomial.X + Polynomial.C dx)).leadingCoeff = p.leadingCoeff := by
  rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; exact Nat.one_ne_zero),
    Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]

/-- An affine-multiplicative translation with nonzero $Y$-scaling preserves the $Y$-degree of
every bivariate polynomial over an integral domain. -/
theorem natDegree_translateBivar {R : Type*} [CommSemiring R] [IsDomain R] {dx lam : R}
    (hlam : lam ≠ 0) (P : (R[X])[X]) :
    (translateBivar dx lam P).natDegree = P.natDegree := by
  by_cases hP : P = 0
  · subst hP; simp
  · apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      rw [coeff_translateBivar, Polynomial.coeff_eq_zero_of_natDegree_lt hk,
        Polynomial.zero_comp, mul_zero]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [coeff_translateBivar]
      refine mul_ne_zero (Polynomial.C_ne_zero.mpr (pow_ne_zero _ hlam)) ?_
      intro h0
      have hlc := congr_arg Polynomial.leadingCoeff h0
      rw [leadingCoeff_comp_X_add_C, Polynomial.leadingCoeff_zero] at hlc
      exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP) hlc

/-- An affine-multiplicative translation with nonzero $Y$-scaling preserves the $X$-degree of
each $Y$-coefficient of a bivariate polynomial over an integral domain. -/
theorem natDegree_coeff_translateBivar {R : Type*} [CommSemiring R] [IsDomain R] {dx lam : R}
    (hlam : lam ≠ 0) (P : (R[X])[X]) (k : ℕ) :
    ((translateBivar dx lam P).coeff k).natDegree = (P.coeff k).natDegree := by
  rw [coeff_translateBivar, Polynomial.natDegree_C_mul (pow_ne_zero k hlam),
    natDegree_comp_X_add_C]

/-! ### Gauss's Lemma and Associate Lifting over Fraction Fields -/

/-- Two primitive polynomials in `R[X]` over a GCD integral domain `R` that become associated over
a fraction field `K` are already associated in `R[X]`. -/
theorem associated_of_associated_map_fractionRing {R K : Type*}
    [CommRing R] [IsDomain R] [IsGCDMonoid R] [Field K] [Algebra R K] [IsFractionRing R K]
    {f g : R[X]} (hf : f.IsPrimitive) (hg : g.IsPrimitive)
    (hass : Associated (f.map (algebraMap R K)) (g.map (algebraMap R K))) :
    Associated f g :=
  associated_of_dvd_dvd
    ((hf.dvd_iff_fraction_map_dvd_fraction_map K).mpr hass.dvd)
    ((hg.dvd_iff_fraction_map_dvd_fraction_map K).mpr hass.symm.dvd)

/-- Two primitive polynomials in `R[X]` over a GCD integral domain `R` are associated in `R[X]`
if and only if their images in a fraction field `K` are associated. -/
theorem associated_iff_fraction_map_associated {R K : Type*}
    [CommRing R] [IsDomain R] [IsGCDMonoid R] [Field K] [Algebra R K] [IsFractionRing R K]
    {f g : R[X]} (hf : f.IsPrimitive) (hg : g.IsPrimitive) :
    Associated f g ↔ Associated (f.map (algebraMap R K)) (g.map (algebraMap R K)) :=
  ⟨fun h ↦ h.map (Polynomial.mapRingHom (algebraMap R K)),
    associated_of_associated_map_fractionRing hf hg⟩

/-! ### Stabilizer Rigidity Under Affine-Multiplicative Shifts -/

private lemma eq_of_associated_translateBivar {R : Type*} [CommRing R] [IsDomain R]
    {f : (R[X])[X]} (hf0 : f.coeff 0 ≠ 0) {dx lam : R}
    (hass : Associated (translateBivar dx lam f) f) :
    translateBivar dx lam f = f := by
  obtain ⟨u, hu⟩ := hass
  have hu_deg : (u : (R[X])[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
  have hu_eq : (u : (R[X])[X]) = Polynomial.C ((u : (R[X])[X]).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero hu_deg
  have hu0_unit : IsUnit ((u : (R[X])[X]).coeff 0) := by
    have h1 := u.isUnit
    rwa [hu_eq, Polynomial.isUnit_C] at h1
  have hu0_deg : ((u : (R[X])[X]).coeff 0).natDegree = 0 :=
    Polynomial.natDegree_eq_zero_of_isUnit hu0_unit
  set c : R := ((u : (R[X])[X]).coeff 0).coeff 0
  have hu_C : (u : (R[X])[X]) = Polynomial.C (Polynomial.C c) := by
    rw [hu_eq, Polynomial.eq_C_of_natDegree_eq_zero hu0_deg]
  have h0 :
      Polynomial.C c * (f.coeff 0).comp (Polynomial.X + Polynomial.C dx) = f.coeff 0 := by
    have hcoeff0 := congr_arg (fun p : (R[X])[X] ↦ p.coeff 0) hu
    rw [hu_C, mul_comm, Polynomial.coeff_C_mul, coeff_translateBivar, pow_zero, map_one,
      one_mul] at hcoeff0
    exact hcoeff0
  have hl := congr_arg Polynomial.leadingCoeff h0
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, leadingCoeff_comp_X_add_C] at hl
  have hc1 : c = 1 :=
    mul_right_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf0) (hl.trans (one_mul _).symm)
  rwa [hu_C, hc1, map_one, map_one, mul_one] at hu

private lemma eq_C_of_comp_X_add_C_eq {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {p : R[X]} {dx : R} (hdx : dx ≠ 0) (hp : p.comp (Polynomial.X + Polynomial.C dx) = p) :
    p.natDegree = 0 := by
  classical
  by_contra hpos
  set q : R[X] := p - Polynomial.C (p.eval 0)
  have hq_ne : q ≠ 0 := by
    intro h0
    have hp_eq : p = Polynomial.C (p.eval 0) := sub_eq_zero.mp h0
    rw [hp_eq, Polynomial.natDegree_C] at hpos
    exact hpos rfl
  have hroot : ∀ n : ℕ, q.IsRoot ((n : R) * dx) := by
    intro n
    induction n with
    | zero => simp [q, Polynomial.IsRoot]
    | succ n ih =>
      simp only [q, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at ih ⊢
      have hev := congr_arg (Polynomial.eval ((n : R) * dx)) hp
      simp only [Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C] at hev
      have hcast : ((n + 1 : ℕ) : R) * dx = (n : R) * dx + dx := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      rw [hcast, hev, ih]
  have hinj : Function.Injective (fun n : ℕ ↦ (n : R) * dx) := fun a b hab ↦
    Nat.cast_injective (mul_right_cancel₀ hdx hab)
  have hcard : (Finset.range (q.natDegree + 1)).card ≤ q.roots.card := by
    calc (Finset.range (q.natDegree + 1)).card
        = ((Finset.range (q.natDegree + 1)).image (fun n : ℕ ↦ (n : R) * dx)).card :=
            (Finset.card_image_of_injective _ hinj).symm
      _ ≤ q.roots.toFinset.card := Finset.card_le_card fun x hx ↦ by
            simp only [Finset.mem_image, Finset.mem_range] at hx
            rcases hx with ⟨n, _, rfl⟩
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne]
            exact hroot n
      _ ≤ q.roots.card := Multiset.toFinset_card_le _
  rw [Finset.card_range] at hcard
  have hle := hcard.trans (Polynomial.card_roots' q)
  omega

/-- If `translateBivar dx lam f` is associated to `f` in `(R[X])[X]` and `f.coeff 0 ≠ 0`, then
`lam ^ f.natDegree = 1`. -/
theorem pow_natDegree_eq_one_of_associated_translateBivar {R : Type*} [CommRing R] [IsDomain R]
    {f : (R[X])[X]} (hf0 : f.coeff 0 ≠ 0) {dx lam : R}
    (hass : Associated (translateBivar dx lam f) f) :
    lam ^ f.natDegree = 1 := by
  have heq := eq_of_associated_translateBivar hf0 hass
  set d := f.natDegree
  have hfd : f.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun h ↦ by simp [h] at hf0)
  have hd := congr_arg (fun p : (R[X])[X] ↦ p.coeff d) heq
  rw [coeff_translateBivar] at hd
  have hl := congr_arg Polynomial.leadingCoeff hd
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, leadingCoeff_comp_X_add_C] at hl
  exact mul_right_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hfd) (hl.trans (one_mul _).symm)

/-- Stabilizer rigidity under `translateBivar` over a characteristic-zero integral domain when
`lam` has no nontrivial roots of unity at positive exponents. -/
theorem translateBivar_associated_eq_of_pow_eq_one {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {f : (R[X])[X]} (hf_deg : 1 ≤ f.natDegree) (hf0 : f.coeff 0 ≠ 0)
    (hf_noY : ∀ g : R[X], g.map Polynomial.C ∣ f → g.natDegree = 0)
    {dx lam : R} (hlam : ∀ d : ℕ, 1 ≤ d → lam ^ d = 1 → lam = 1)
    (hass : Associated (translateBivar dx lam f) f) :
    dx = 0 ∧ lam = 1 := by
  have hpow : lam ^ f.natDegree = 1 :=
    pow_natDegree_eq_one_of_associated_translateBivar hf0 hass
  have hlam1 : lam = 1 := hlam f.natDegree hf_deg hpow
  have heq := eq_of_associated_translateBivar hf0 hass
  refine ⟨?_, hlam1⟩
  by_contra hdx
  have hconst : ∀ k, (f.coeff k).natDegree = 0 := fun k ↦ by
    have hk := congr_arg (fun p : (R[X])[X] ↦ p.coeff k) heq
    rw [coeff_translateBivar, hlam1, one_pow, map_one, one_mul] at hk
    exact eq_C_of_comp_X_add_C_eq hdx hk
  set g : R[X] := f.map (Polynomial.evalRingHom (0 : R))
  have hfg : g.map Polynomial.C = f := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
    have h0 := Polynomial.eq_C_of_natDegree_eq_zero (hconst k)
    conv_rhs => rw [h0]
    rw [h0, Polynomial.eval_C, Polynomial.coeff_C_zero]
  have hg_deg : g.natDegree = 0 := hf_noY g ⟨1, by rw [hfg, mul_one]⟩
  have hf_deg0 : f.natDegree = 0 := by
    rw [← hfg, Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective, hg_deg]
  omega

/-- Trivial stabilizer of a non-$Y$-only polynomial `f` in `(R[X])[X]` under positive
multiplicative scaling of $Y$ and additive shift of $X$ over a strictly ordered ring `R`. -/
theorem translateBivar_associated_eq {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R]
    {f : (R[X])[X]} (hf_deg : 1 ≤ f.natDegree) (hf0 : f.coeff 0 ≠ 0)
    (hf_noY : ∀ g : R[X], g.map Polynomial.C ∣ f → g.natDegree = 0)
    {dx lam : R} (hlam_pos : 0 < lam)
    (hass : Associated (translateBivar dx lam f) f) :
    dx = 0 ∧ lam = 1 := by
  refine translateBivar_associated_eq_of_pow_eq_one hf_deg hf0 hf_noY ?_ hass
  intro d hd hpow
  rcases lt_trichotomy lam 1 with hlt | heq | hgt
  · exfalso
    have hlt1 : lam ^ d < 1 := pow_lt_one₀ hlam_pos.le hlt (by omega)
    exact hlt1.ne hpow
  · exact heq
  · exfalso
    have hgt1 : 1 < lam ^ d := one_lt_pow₀ hgt (by omega)
    exact hgt1.ne' hpow

/-! ### Monotone Forward and Antitone Backward Degree Propagation -/

private lemma coeff_mul_map_C_eq_sum {R : Type*} [Ring R] (B : R[X]) (P : (R[X])[X]) (l : ℕ) :
    (B.map Polynomial.C * P).coeff l =
      ∑ j ∈ Finset.range (l + 1), Polynomial.C (B.coeff j) * P.coeff (l - j) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j m ↦ (B.map Polynomial.C).coeff j * P.coeff m)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.coeff_map]

private lemma sum_eq_zero_or_natDegree_le {R : Type*} [Ring R] (s : Finset ℕ) (F : ℕ → R[X])
    (D : ℤ) (hF : ∀ j ∈ s, F j = 0 ∨ ((F j).natDegree : ℤ) ≤ D) :
    (∑ j ∈ s, F j) = 0 ∨ ((∑ j ∈ s, F j).natDegree : ℤ) ≤ D := by
  classical
  by_cases hs : ∑ j ∈ s, F j = 0
  · exact Or.inl hs
  · right
    have hD0 : 0 ≤ D := by
      obtain ⟨j, hj, hnz⟩ : ∃ j ∈ s, F j ≠ 0 := by
        by_contra h
        push Not at h
        exact hs (Finset.sum_eq_zero h)
      have hj_le := (hF j hj).resolve_left hnz
      omega
    have hnat : (∑ j ∈ s, F j).natDegree ≤ D.toNat := by
      refine (Polynomial.natDegree_sum_le s F).trans (Finset.sup_le fun j hj ↦ ?_)
      dsimp only [Function.comp_apply]
      rcases hF j hj with hz | hle
      · rw [hz, Polynomial.natDegree_zero]
        exact Nat.zero_le _
      · omega
    omega

private lemma natDegree_le_of_eq_add_terms {R : Type*} [Ring R] {lhs t₁ t₂ : R[X]} {D : ℤ}
    (heq : lhs = t₁ + t₂) (hlhs : lhs ≠ 0)
    (ht₁ : t₁ = 0 ∨ (t₁.natDegree : ℤ) ≤ D) (ht₂ : t₂ = 0 ∨ (t₂.natDegree : ℤ) ≤ D) :
    (lhs.natDegree : ℤ) ≤ D := by
  have hD0 : 0 ≤ D := by
    rcases ht₁ with h1 | h1 <;> rcases ht₂ with h2 | h2
    · exfalso; rw [h1, h2, add_zero] at heq; exact hlhs heq
    · omega
    · omega
    · omega
  have hnat : lhs.natDegree ≤ D.toNat := by
    rw [heq]
    rcases ht₁ with h1 | h1 <;> rcases ht₂ with h2 | h2
    · exfalso; rw [h1, h2, add_zero] at heq; exact hlhs heq
    · rw [h1, zero_add]; omega
    · rw [h2, add_zero]; omega
    · exact (Polynomial.natDegree_add_le _ _).trans (max_le (by omega) (by omega))
  omega

/-- Forward $X$-degree propagation across multiplication by a univariate $Y$-factor
`B.map Polynomial.C` with `B.coeff 0 ≠ 0` under a monotone bound `f : ℕ → ℤ`. -/
theorem coeff_natDegree_le_of_mul_map_C_of_monotone {R : Type*} [Ring R] [IsDomain R]
    {B : R[X]} {P : (R[X])[X]} (hB0 : B.coeff 0 ≠ 0)
    {f : ℕ → ℤ} (hf : Monotone f) {n : ℕ}
    (hmul : ∀ l ≤ n, (B.map Polynomial.C * P).coeff l = 0 ∨
      (((B.map Polynomial.C * P).coeff l).natDegree : ℤ) ≤ f l) :
    ∀ k ≤ n, P.coeff k = 0 ∨ ((P.coeff k).natDegree : ℤ) ≤ f k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases hck : P.coeff k = 0
    · exact Or.inl hck
    · right
      have hcm := coeff_mul_map_C_eq_sum B P k
      rw [Finset.sum_range_succ'] at hcm
      simp only [Nat.sub_zero] at hcm
      have heq : Polynomial.C (B.coeff 0) * P.coeff k =
          (B.map Polynomial.C * P).coeff k +
            ∑ j ∈ Finset.range k,
              (-(Polynomial.C (B.coeff (j + 1)) * P.coeff (k - (j + 1)))) := by
        rw [hcm, Finset.sum_neg_distrib]
        abel
      have htail : (∑ j ∈ Finset.range k,
          (-(Polynomial.C (B.coeff (j + 1)) * P.coeff (k - (j + 1))))) = 0 ∨
          ((∑ j ∈ Finset.range k,
            (-(Polynomial.C (B.coeff (j + 1)) * P.coeff (k - (j + 1))))).natDegree : ℤ) ≤
            f k := by
        refine sum_eq_zero_or_natDegree_le _ _ (f k) fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        by_cases hbj : B.coeff (j + 1) = 0
        · left; simp [hbj]
        · rcases ih (k - (j + 1)) (by omega) (by omega) with hcz | hcdeg
          · left; simp [hcz]
          · right
            rw [Polynomial.natDegree_neg, Polynomial.natDegree_C_mul hbj]
            exact hcdeg.trans (hf (by omega))
      have hnz : Polynomial.C (B.coeff 0) * P.coeff k ≠ 0 :=
        mul_ne_zero (Polynomial.C_ne_zero.mpr hB0) hck
      rw [← Polynomial.natDegree_C_mul hB0]
      exact natDegree_le_of_eq_add_terms heq hnz (hmul k hk) htail

/-- Backward $X$-degree propagation across multiplication by a nonzero univariate $Y$-factor
`B.map Polynomial.C` when `P.natDegree ≤ e`, under an antitone bound `g : ℕ → ℤ`. -/
theorem coeff_natDegree_le_of_mul_map_C_of_antitone {R : Type*} [Ring R] [IsDomain R]
    {B : R[X]} {P : (R[X])[X]} (hB : B ≠ 0) {e : ℕ} (hP : P.natDegree ≤ e)
    {g : ℕ → ℤ} (hg : Antitone g)
    (hmul : ∀ k ≤ e, (B.map Polynomial.C * P).coeff (k + B.natDegree) = 0 ∨
      (((B.map Polynomial.C * P).coeff (k + B.natDegree)).natDegree : ℤ) ≤ g k) :
    ∀ k ≤ e, P.coeff k = 0 ∨ ((P.coeff k).natDegree : ℤ) ≤ g k := by
  set eB := B.natDegree
  have hBeB : B.coeff eB ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hB
  have hbwd : ∀ d ≤ e, P.coeff (e - d) = 0 ∨ ((P.coeff (e - d)).natDegree : ℤ) ≤ g (e - d) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro hd
      set k := e - d
      by_cases hck : P.coeff k = 0
      · exact Or.inl hck
      · right
        have hcm := coeff_mul_map_C_eq_sum B P (k + eB)
        have htrunc : ∑ j ∈ Finset.range (k + eB + 1),
            Polynomial.C (B.coeff j) * P.coeff (k + eB - j) =
            Polynomial.C (B.coeff eB) * P.coeff k +
              ∑ j ∈ Finset.range eB, Polynomial.C (B.coeff j) * P.coeff (k + eB - j) := by
          have hsub : Finset.range (eB + 1) ⊆ Finset.range (k + eB + 1) :=
            Finset.range_mono (by omega)
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_range_succ, add_comm]
            simp [show k + eB - eB = k by omega]
          · intro j hj hnot
            rw [Finset.mem_range] at hj hnot
            have hbz : B.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            simp [hbz]
        rw [htrunc] at hcm
        have heq : Polynomial.C (B.coeff eB) * P.coeff k =
            (B.map Polynomial.C * P).coeff (k + eB) +
              ∑ j ∈ Finset.range eB,
                (-(Polynomial.C (B.coeff j) * P.coeff (k + eB - j))) := by
          rw [hcm, Finset.sum_neg_distrib]
          abel
        have htail : (∑ j ∈ Finset.range eB,
            (-(Polynomial.C (B.coeff j) * P.coeff (k + eB - j)))) = 0 ∨
            ((∑ j ∈ Finset.range eB,
              (-(Polynomial.C (B.coeff j) * P.coeff (k + eB - j)))).natDegree : ℤ) ≤ g k := by
          refine sum_eq_zero_or_natDegree_le _ _ (g k) fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          by_cases hbj : B.coeff j = 0
          · left; simp [hbj]
          · by_cases hgt : e < k + eB - j
            · left
              have hpz : P.coeff (k + eB - j) = 0 :=
                Polynomial.coeff_eq_zero_of_natDegree_lt (hP.trans_lt hgt)
              simp [hpz]
            · set d' := e - (k + eB - j)
              have hd'_lt : d' < d := by omega
              have hk'_eq : e - d' = k + eB - j := by omega
              rcases ih d' hd'_lt (by omega) with hcz | hcdeg
              · rw [hk'_eq] at hcz
                left; simp [hcz]
              · rw [hk'_eq] at hcdeg
                right
                rw [Polynomial.natDegree_neg, Polynomial.natDegree_C_mul hbj]
                exact hcdeg.trans (hg (by omega))
        have hnz : Polynomial.C (B.coeff eB) * P.coeff k ≠ 0 :=
          mul_ne_zero (Polynomial.C_ne_zero.mpr hBeB) hck
        rw [← Polynomial.natDegree_C_mul hBeB]
        exact natDegree_le_of_eq_add_terms heq hnz (hmul k (by omega)) htail
  intro k hk
  have hres := hbwd (e - k) (by omega)
  rwa [show e - (e - k) = k by omega] at hres

/-- Natural-number forward $X$-degree propagation across multiplication by `B.map Polynomial.C`
with `B.coeff 0 ≠ 0` under a monotone bound `f : ℕ → ℕ`. -/
theorem natDegree_coeff_le_of_mul_map_C_of_monotone {R : Type*} [Ring R] [IsDomain R]
    {B : R[X]} {P : (R[X])[X]} (hB0 : B.coeff 0 ≠ 0)
    {f : ℕ → ℕ} (hf : Monotone f) {n : ℕ}
    (hmul : ∀ l ≤ n, ((B.map Polynomial.C * P).coeff l).natDegree ≤ f l) :
    ∀ k ≤ n, (P.coeff k).natDegree ≤ f k := by
  have hres := coeff_natDegree_le_of_mul_map_C_of_monotone hB0
    (f := fun l ↦ (f l : ℤ)) (fun _ _ h ↦ Int.ofNat_le.mpr (hf h))
    (fun l hl ↦ Or.inr (Int.ofNat_le.mpr (hmul l hl)))
  intro k hk
  rcases hres k hk with hz | hle
  · rw [hz, Polynomial.natDegree_zero]
    exact Nat.zero_le _
  · exact Int.ofNat_le.mp hle

/-- Natural-number backward $X$-degree propagation across multiplication by a nonzero univariate
$Y$-factor `B.map Polynomial.C` when `P.natDegree ≤ e`, under an antitone bound `g : ℕ → ℕ`. -/
theorem natDegree_coeff_le_of_mul_map_C_of_antitone {R : Type*} [Ring R] [IsDomain R]
    {B : R[X]} {P : (R[X])[X]} (hB : B ≠ 0) {e : ℕ} (hP : P.natDegree ≤ e)
    {g : ℕ → ℕ} (hg : Antitone g)
    (hmul : ∀ k ≤ e, ((B.map Polynomial.C * P).coeff (k + B.natDegree)).natDegree ≤ g k) :
    ∀ k ≤ e, (P.coeff k).natDegree ≤ g k := by
  have hres := coeff_natDegree_le_of_mul_map_C_of_antitone hB hP
    (g := fun k ↦ (g k : ℤ)) (fun _ _ h ↦ Int.ofNat_le.mpr (hg h))
    (fun k hk ↦ Or.inr (Int.ofNat_le.mpr (hmul k hk)))
  intro k hk
  rcases hres k hk with hz | hle
  · rw [hz, Polynomial.natDegree_zero]
    exact Nat.zero_le _
  · exact Int.ofNat_le.mp hle

/-! ### Non-Vacuity and Hypothesis Sharpness Witnesses -/

-- Non-vacuity: `X * Y + 1` in `(ℤ[X])[X]` is primitive, satisfies `isPrimitive_translateBivar`
-- at unit scaling `-1`, and satisfies all stabilizer-rigidity hypotheses.
example :
    let f : (ℤ[X])[X] := Polynomial.C (Polynomial.X : ℤ[X]) * Polynomial.X + 1
    f.IsPrimitive ∧
    (translateBivar (2 : ℤ) (-1 : ℤ) f).IsPrimitive ∧
    1 ≤ f.natDegree ∧
    f.coeff 0 ≠ 0 ∧
    (∀ g : ℤ[X], g.map Polynomial.C ∣ f → g.natDegree = 0) := by
  intro f
  have hf0 : f.coeff 0 = 1 := by
    dsimp only [f]
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X]
    simp
  have hf_prim : f.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r ⟨q, hq⟩
    have hc0 := congr_arg (fun p : (ℤ[X])[X] ↦ p.coeff 0) hq
    rw [Polynomial.coeff_C_mul, hf0] at hc0
    exact isUnit_iff_exists_inv.mpr ⟨q.coeff 0, hc0.symm⟩
  have hdeg : f.natDegree = 1 := by
    have hf1 : f.coeff 1 = Polynomial.X := by
      dsimp only [f]
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_one]
      simp
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      dsimp only [f]
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_one]
      split_ifs <;> simp_all
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hf1]; exact Polynomial.X_ne_zero)
  refine ⟨hf_prim, isPrimitive_translateBivar isUnit_neg_one hf_prim, ?_, ?_, ?_⟩
  · omega
  · rw [hf0]; exact one_ne_zero
  · intro g ⟨h, hh⟩
    have hev := congr_arg (Polynomial.map (Polynomial.evalRingHom (0 : ℤ))) hh
    rw [Polynomial.map_mul, Polynomial.map_map] at hev
    have hcomp : (Polynomial.evalRingHom (0 : ℤ)).comp Polynomial.C = RingHom.id ℤ := by
      ext a; simp
    rw [hcomp, Polynomial.map_id] at hev
    have hf_ev0 : f.map (Polynomial.evalRingHom (0 : ℤ)) = 1 := by
      dsimp only [f]
      simp
    rw [hf_ev0] at hev
    exact Polynomial.natDegree_eq_zero_of_isUnit (isUnit_iff_exists_inv.mpr ⟨_, hev.symm⟩)

-- Non-vacuity of `associated_of_associated_map_fractionRing`: `2X + 3` and `-2X - 3` in `ℤ[X]`.
example :
    let f : ℤ[X] := 2 * Polynomial.X + 3
    let g : ℤ[X] := -2 * Polynomial.X - 3
    f.IsPrimitive ∧ g.IsPrimitive ∧ Associated f g := by
  intro f g
  have hfg : f * (-1) = g := by ring
  have hf_prim : f.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r ⟨q, hq⟩
    have hc0 : 3 = r * q.coeff 0 := by
      simpa [f] using congr_arg (fun p : ℤ[X] ↦ p.coeff 0) hq
    have hc1 : 2 = r * q.coeff 1 := by
      simpa [f] using congr_arg (fun p : ℤ[X] ↦ p.coeff 1) hq
    exact isUnit_iff_exists_inv.mpr ⟨q.coeff 0 - q.coeff 1, by linarith⟩
  have hg_prim : g.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r ⟨q, hq⟩
    have hc0 : -3 = r * q.coeff 0 := by
      simpa [g] using congr_arg (fun p : ℤ[X] ↦ p.coeff 0) hq
    have hc1 : -2 = r * q.coeff 1 := by
      simpa [g] using congr_arg (fun p : ℤ[X] ↦ p.coeff 1) hq
    exact isUnit_iff_exists_inv.mpr ⟨q.coeff 1 - q.coeff 0, by linarith⟩
  have hass : Associated (f.map (algebraMap ℤ ℚ)) (g.map (algebraMap ℤ ℚ)) :=
    ⟨-1, by simpa [← Polynomial.map_neg] using congr_arg (Polynomial.map (algebraMap ℤ ℚ)) hfg⟩
  exact ⟨hf_prim, hg_prim, associated_of_associated_map_fractionRing hf_prim hg_prim hass⟩

-- Sharpness of `hf0 : f.coeff 0 ≠ 0` in `pow_natDegree_eq_one_of_associated_translateBivar`.
example :
    let f : (ℚ[X])[X] := Polynomial.X
    Associated (translateBivar (0 : ℚ) (2 : ℚ) f) f ∧ (2 : ℚ) ^ f.natDegree ≠ 1 := by
  intro f
  let u : (ℚ[X])[X]ˣ :=
    ⟨Polynomial.C (Polynomial.C (2⁻¹ : ℚ)), Polynomial.C (Polynomial.C (2 : ℚ)),
      by rw [← map_mul, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one, map_one],
      by rw [← map_mul, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one, map_one]⟩
  refine ⟨⟨u, ?_⟩, ?_⟩
  · change translateBivar (0 : ℚ) (2 : ℚ) f * Polynomial.C (Polynomial.C (2⁻¹ : ℚ)) = f
    rw [translateBivar_X, mul_right_comm, ← map_mul, ← map_mul,
      mul_inv_cancel₀ two_ne_zero, map_one, map_one, one_mul]
  · simp [f]

-- Sharpness of `hlam_pos` in `translateBivar_associated_eq`: `X * Y^2 + 1` fixed at `lam = -1`.
example :
    let f : (ℤ[X])[X] := Polynomial.C (Polynomial.X : ℤ[X]) * Polynomial.X ^ 2 + 1
    1 ≤ f.natDegree ∧ f.coeff 0 ≠ 0 ∧
    (∀ g : ℤ[X], g.map Polynomial.C ∣ f → g.natDegree = 0) ∧
    Associated (translateBivar (0 : ℤ) (-1 : ℤ) f) f ∧ (-1 : ℤ) ≠ 1 := by
  intro f
  have htr : translateBivar (0 : ℤ) (-1 : ℤ) f = f := by
    dsimp only [f]
    rw [map_add, map_mul, map_pow, map_one, translateBivar_C, translateBivar_X]
    simp only [map_neg, map_one, map_zero, add_zero, Polynomial.comp_X]
    ring
  have hf2 : f.coeff 2 = Polynomial.X := by
    dsimp only [f]
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_one]
    simp
  refine ⟨?_, ?_, ?_, ?_, by decide⟩
  · exact (by decide : 1 ≤ 2).trans
      (Polynomial.le_natDegree_of_ne_zero (by rw [hf2]; exact Polynomial.X_ne_zero))
  · dsimp only [f]
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_one]
    simp
  · intro g ⟨h, hh⟩
    have hev := congr_arg (Polynomial.map (Polynomial.evalRingHom (0 : ℤ))) hh
    rw [Polynomial.map_mul, Polynomial.map_map] at hev
    have hcomp : (Polynomial.evalRingHom (0 : ℤ)).comp Polynomial.C = RingHom.id ℤ := by
      ext a; simp
    rw [hcomp, Polynomial.map_id] at hev
    have hf_ev0 : f.map (Polynomial.evalRingHom (0 : ℤ)) = 1 := by
      dsimp only [f]; simp
    rw [hf_ev0] at hev
    exact Polynomial.natDegree_eq_zero_of_isUnit (isUnit_iff_exists_inv.mpr ⟨_, hev.symm⟩)
  · rw [htr]

-- Sharpness of `hf_noY` in `translateBivar_associated_eq`: `Y - 1` fixed by `dx = 1`.
example :
    let f : (ℤ[X])[X] := Polynomial.X - 1
    1 ≤ f.natDegree ∧ f.coeff 0 ≠ 0 ∧ 0 < (1 : ℤ) ∧
    Associated (translateBivar (1 : ℤ) (1 : ℤ) f) f ∧ (1 : ℤ) ≠ 0 := by
  intro f
  have htr : translateBivar (1 : ℤ) (1 : ℤ) f = f := by
    simp [f]
  refine ⟨?_, ?_, one_pos, ?_, one_ne_zero⟩
  · simpa [f] using (Polynomial.natDegree_X_sub_C (1 : ℤ[X])).ge
  · simp [f]
  · rw [htr]

-- Sharpness of `1 ≤ f.natDegree` in `translateBivar_associated_eq`: `X` fixed by `lam = 2`.
example :
    let f : (ℤ[X])[X] := Polynomial.C (Polynomial.X : ℤ[X])
    f.coeff 0 ≠ 0 ∧ (∀ g : ℤ[X], g.map Polynomial.C ∣ f → g.natDegree = 0) ∧
    0 < (2 : ℤ) ∧ Associated (translateBivar (0 : ℤ) (2 : ℤ) f) f ∧ (2 : ℤ) ≠ 1 := by
  intro f
  have htr : translateBivar (0 : ℤ) (2 : ℤ) f = f := by
    simp [f]
  refine ⟨?_, ?_, two_pos, ?_, by decide⟩
  · simp [f]
  · intro g ⟨h, hh⟩
    have hdeg := congr_arg Polynomial.natDegree hh
    have hne : f ≠ 0 := by simp [f]
    rw [Polynomial.natDegree_C] at hdeg
    by_contra hg0
    have hg_ne : g.map Polynomial.C ≠ 0 := fun hz ↦ by
      rw [hz, zero_mul] at hh; exact hne hh
    have hh_ne : h ≠ 0 := fun hz ↦ by rw [hz, mul_zero] at hh; exact hne hh
    rw [Polynomial.natDegree_mul hg_ne hh_ne,
      Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective] at hdeg
    omega
  · rw [htr]

-- Sharpness of `[CharZero R]` in `translateBivar_associated_eq_of_pow_eq_one`: over `ZMod 2`,
-- `(X^2 + X) * Y + 1` is invariant under `dx = 1`, `lam = 1`.
example :
    let f : ((ZMod 2)[X])[X] := Polynomial.C (Polynomial.X ^ 2 + Polynomial.X) * Polynomial.X + 1
    1 ≤ f.natDegree ∧ f.coeff 0 ≠ 0 ∧
    (∀ g : (ZMod 2)[X], g.map Polynomial.C ∣ f → g.natDegree = 0) ∧
    Associated (translateBivar (1 : ZMod 2) (1 : ZMod 2) f) f ∧ (1 : ZMod 2) ≠ 0 := by
  intro f
  have hinv : (Polynomial.X ^ 2 + Polynomial.X : (ZMod 2)[X]).comp (Polynomial.X + 1) =
      Polynomial.X ^ 2 + Polynomial.X := by
    rw [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp]
    have h2 : (2 : ZMod 2) = 0 := rfl
    have h2X : (2 : (ZMod 2)[X]) = 0 := by
      rw [← Polynomial.C_ofNat, h2, map_zero]
    calc (Polynomial.X + 1 : (ZMod 2)[X]) ^ 2 + (Polynomial.X + 1)
        = Polynomial.X ^ 2 + Polynomial.X + 2 * (Polynomial.X + 1) := by ring
      _ = Polynomial.X ^ 2 + Polynomial.X := by rw [h2X, zero_mul, add_zero]
  have htr : translateBivar (1 : ZMod 2) (1 : ZMod 2) f = f := by
    dsimp only [f]
    rw [map_add, map_mul, map_one, translateBivar_C, translateBivar_X, map_one, Polynomial.C_1,
      one_mul, hinv]
  refine ⟨?_, ?_, ?_, ?_, one_ne_zero⟩
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    dsimp only [f]
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_one]
    simp only [one_ne_zero, ↓reduceIte, add_zero]
    intro hz
    have h1 := congr_arg (fun p : (ZMod 2)[X] ↦ p.coeff 1) hz
    simp at h1
  · dsimp only [f]
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_one]
    simp
  · intro g ⟨h, hh⟩
    have hev := congr_arg (Polynomial.map (Polynomial.evalRingHom (0 : ZMod 2))) hh
    rw [Polynomial.map_mul, Polynomial.map_map] at hev
    have hcomp : (Polynomial.evalRingHom (0 : ZMod 2)).comp Polynomial.C = RingHom.id (ZMod 2) := by
      ext a; simp
    rw [hcomp, Polynomial.map_id] at hev
    have hf_ev0 : f.map (Polynomial.evalRingHom (0 : ZMod 2)) = 1 := by
      dsimp only [f]; simp
    rw [hf_ev0] at hev
    exact @Polynomial.natDegree_eq_zero_of_isUnit (ZMod 2) _ ⟨by decide⟩ g
      (isUnit_iff_exists_inv.mpr ⟨_, hev.symm⟩)
  · rw [htr]

-- Sharpness of primitivity in `associated_of_associated_map_fractionRing`: `2X + 2` vs `X + 1`.
example :
    let f : ℤ[X] := 2 * Polynomial.X + 2
    let g : ℤ[X] := Polynomial.X + 1
    Associated (f.map (algebraMap ℤ ℚ)) (g.map (algebraMap ℤ ℚ)) ∧ ¬ Associated f g := by
  intro f g
  let u : ℚ[X]ˣ :=
    ⟨Polynomial.C (2⁻¹ : ℚ), Polynomial.C (2 : ℚ),
      by rw [← map_mul, inv_mul_cancel₀ two_ne_zero, map_one],
      by rw [← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]⟩
  refine ⟨⟨u, ?_⟩, ?_⟩
  · change f.map (algebraMap ℤ ℚ) * Polynomial.C (2⁻¹ : ℚ) = g.map (algebraMap ℤ ℚ)
    have hf_map : f.map (algebraMap ℤ ℚ) =
        Polynomial.C (2 : ℚ) * g.map (algebraMap ℤ ℚ) := by
      simp only [f, g, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat,
        Polynomial.map_X, Polynomial.map_one, Polynomial.C_ofNat]
      ring
    rw [hf_map, mul_right_comm, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one, one_mul]
  · rintro ⟨w, hw⟩
    have hw_deg : (w : ℤ[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit w.isUnit
    have hw_eq : (w : ℤ[X]) = Polynomial.C ((w : ℤ[X]).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hw_deg
    have hc := congr_arg (fun p : ℤ[X] ↦ p.coeff 0) hw
    rw [hw_eq, mul_comm, Polynomial.coeff_C_mul] at hc
    have h0 : ((w : ℤ[X]).coeff 0) * 2 = 1 := by simpa [f, g] using hc
    omega

-- Sharpness of `hB0 : B.coeff 0 ≠ 0` in forward degree propagation.
example :
    let B : ℤ[X] := Polynomial.X
    let P : (ℤ[X])[X] := Polynomial.C (Polynomial.X ^ 3)
    let f : ℕ → ℕ := fun l ↦ 3 * l
    Monotone f ∧ (∀ l ≤ 1, ((B.map Polynomial.C * P).coeff l).natDegree ≤ f l) ∧
    f 0 < (P.coeff 0).natDegree := by
  intro B P f
  refine ⟨fun _ _ h ↦ Nat.mul_le_mul_left 3 h, ?_, ?_⟩
  · intro l hl
    have hmul : B.map Polynomial.C * P = Polynomial.C (Polynomial.X ^ 3 : ℤ[X]) * Polynomial.X := by
      simp [B, P, mul_comm]
    rw [hmul, Polynomial.coeff_C_mul_X]
    rcases l with _ | _ | l
    · simp
    · simp [f]
    · omega
  · dsimp only [P, f]
    rw [Polynomial.coeff_C_zero, Polynomial.natDegree_X_pow]
    decide

-- Sharpness of `hP : P.natDegree ≤ e` in backward degree propagation.
example :
    let B : ℤ[X] := Polynomial.X + 1
    let P : (ℤ[X])[X] := Polynomial.C Polynomial.X * (1 - Polynomial.X)
    B ≠ 0 ∧ (∀ k ≤ 0, ((B.map Polynomial.C * P).coeff (k + B.natDegree)).natDegree ≤ 0) ∧
    0 < (P.coeff 0).natDegree := by
  intro B P
  have hBdeg : B.natDegree = 1 := Polynomial.natDegree_X_add_C 1
  refine ⟨Polynomial.X_add_C_ne_zero 1, ?_, ?_⟩
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    rw [zero_add, hBdeg]
    have hmul : B.map Polynomial.C * P =
        Polynomial.C (Polynomial.X : ℤ[X]) * (1 - Polynomial.X ^ 2) := by
      simp only [B, P, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one]
      ring
    rw [hmul, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_X_pow]
    simp
  · dsimp only [P]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_zero]
    simp

end PaperLib.NumberTheory.DiophantineApproximation
