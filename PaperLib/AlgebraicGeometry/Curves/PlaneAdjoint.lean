/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Curves.PlaneRegularDifferentials
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.BihomogeneousDiscriminant
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Conductor
public import Mathlib.RingTheory.DedekindDomain.Different
public import TauCeti.FieldTheory.FunctionField.Different.Basic
public import TauCeti.FieldTheory.FunctionField.Differential.Comparison
public import TauCeti.FieldTheory.FunctionField.Divisor.Principal
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization

import PaperLib.FieldTheory.Minpoly.EulerTrace
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.Algebra.Polynomial.Bivariate
import TauCeti.FieldTheory.FunctionField.Differential.Dimension
import TauCeti.FieldTheory.FunctionField.Different.Complementary
import TauCeti.FieldTheory.FunctionField.Different.PlaneCurve
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.PlaneCurve.Basic
import TauCeti.FieldTheory.FunctionField.PlaneCurve.Genus
import TauCeti.FieldTheory.FunctionField.PlaneCurve.Projective
import TauCeti.FieldTheory.FunctionField.PlaneCurve.RegularDifferential
import TauCeti.FieldTheory.RatFunc.Transcendental
import TauCeti.RingTheory.IntegralClosure.MvPolynomial
import TauCeti.RingTheory.MvPolynomial.CommonZero

/-!
# Gorenstein's Arithmetic Canonical Adjoint Theory for Plane Curves

This module develops Gorenstein's arithmetic adjoint characterization of the space $\Omega_F(0)$
of global regular Weil differentials on an algebraic plane curve over an arbitrary base field $k$,
bridges it to the smooth projective degree bound of `PlaneRegularDifferentials`, and instantiates
both descriptions on a concrete smooth Picard-type quartic over $\mathbb{Z}/5\mathbb{Z}$.

1. **Global trace-dual criterion and Gorenstein's adjoint theorem (Gorenstein 1952, Theorem 12)**:
   for an irreducible plane curve $g(x, y) = 0$ monic in $Y$ over $k[x]$ generating a finite
   separable extension $F / k(x)$ with exact constant field $k$, we prove the global
   complementary-module valuation criterion over $k[X]$, define finite adjoints
   (`IsFiniteAdjoint`, via the conductor of $k[x, y]$ in the integral closure of $k[x]$) and
   canonical adjoints (`IsCanonicalAdjoint`, adding the valuation bound at places over $\infty$),
   prove that $\Omega_F(0)$ consists precisely of $h(x, y) \, \mathrm{d}x / g_Y(x, y)$ with $h$
   a canonical adjoint, and bridge to polynomials of total degree at most $d - 3$ in the smooth
   projective case.
2. **Non-degenerate $\mathbb{F}_5$ Picard-type quartic witness**:
   for `picardQuartic` $G = X_1^3 X_2 - X_0^4 - X_2^4$ over $\mathbb{Z}/5\mathbb{Z}$, $(0 : 1 : 0)$
   lies on the curve and $|\mathbb{F}_5| = d + 1 = 5$; we verify geometric smoothness of degree $4$,
   build its genus-$3$ function field, and instantiate both canonical-adjoint descriptions.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `AlgebraicGeometry.PlaneCurve.IsFiniteAdjoint`: predicate that $h(x, y)$ multiplies the
  integral closure of $k[x]$ in $F$ into $k[x, y]$.
* `AlgebraicGeometry.PlaneCurve.IsCanonicalAdjoint`: predicate that $h$ is a finite adjoint and
  $v_P(h(x, y) / g_Y(x, y)) \le \exp(2\,\mathrm{ord}_P(x) + d(P \mid P \cap k(x)))$ at every
  place $P$ over $\infty$.
* `AlgebraicGeometry.PlaneCurve.picardQuartic`: the homogeneous quartic polynomial
  $X_1^3 X_2 - X_0^4 - X_2^4$ over any commutative ring $R$.

## Main results

* `AlgebraicGeometry.PlaneCurve.mem_traceDual_integralClosure_iff_forall_valuation_le`: global
  complementary-module valuation criterion over $k[X]$.
* `AlgebraicGeometry.PlaneCurve.isFiniteAdjoint_def`,
  `AlgebraicGeometry.PlaneCurve.isFiniteAdjoint_zero`,
  `AlgebraicGeometry.PlaneCurve.isCanonicalAdjoint_def`,
  `AlgebraicGeometry.PlaneCurve.isCanonicalAdjoint_zero`: definitional characterizations and zero
  adjoint lemmas.
* `AlgebraicGeometry.PlaneCurve.isFiniteAdjoint_iff_mem_coeSubmodule_conductor`,
  `AlgebraicGeometry.PlaneCurve.isFiniteAdjoint_iff_forall_valuation_le`,
  `AlgebraicGeometry.PlaneCurve.mem_weilDifferentialFiltration_finite_iff_isFiniteAdjoint`,
  `AlgebraicGeometry.PlaneCurve.mem_weilDifferentialFiltration_zero_iff_exists_isCanonicalAdjoint`:
  conductor criterion, finite-place valuation criterion, regularity outside $\infty$, and
  Gorenstein's Canonical Adjoint Theorem.
* `AlgebraicGeometry.PlaneCurve.isCanonicalAdjoint_iff_totalDegree_le_of_isHomogeneous`: equivalence
  between canonical adjoints and polynomials of total degree at most $d - 3$ on smooth projective
  plane curves.
* `AlgebraicGeometry.PlaneCurve.picardQuartic_def`,
  `AlgebraicGeometry.PlaneCurve.isHomogeneous_picardQuartic`,
  `AlgebraicGeometry.PlaneCurve.isSmoothPlaneCurve_picardQuartic_zmod5`,
  `AlgebraicGeometry.PlaneCurve.picardQuartic_zmod5_regular_witness`: smoothness and genus-$3$
  regular-differential instantiation over $\mathbb{Z}/5\mathbb{Z}$.

## References

* D. Gorenstein, *An arithmetic theory of adjoint plane curves*, Trans. Amer. Math. Soc. 72
  (1952), Theorem 12, doi:10.1090/s0002-9947-1952-0049591-8.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Sections 3.4–3.5 and Section 4.3, doi:10.1007/978-3-540-76878-4.
* E. Brieskorn and H. Knörrer, *Plane Algebraic Curves*, Birkhäuser, Basel, 1986,
  doi:10.1007/978-3-0348-5097-1.
* W. Fulton, *Algebraic Curves: An Introduction to Algebraic Geometry*, W. A. Benjamin, New York,
  1969, Section 8.5.

## Tags

plane curve, adjoint curve, Gorenstein theorem, canonical differential, conductor, trace dual
-/

public section

noncomputable section

namespace AlgebraicGeometry.PlaneCurve

open TauCeti MvPolynomial Module
open scoped IntermediateField Polynomial

section GorensteinAdjoint

private lemma insertNth_two {A : Type*} (u v w : A) :
    (2 : Fin 3).insertNth w ![u, v] = ![u, v, w] := by
  ext i; fin_cases i <;> rfl

private lemma irreducible_map_dehomogenize_two {k F K : Type*} [Field k] [Field F] [Algebra k F]
    [Field K] [IsAlgClosed K] [Algebra k K] {G : MvPolynomial (Fin 3) k} {d : ℕ}
    (hG : G.IsHomogeneous d)
    (hsm : ∀ b : Fin 3 → K, b ≠ 0 → aeval b G = 0 → ∃ l, aeval b (pderiv l G) ≠ 0)
    {x y : F} (h : aeval ![x, y, 1] G = 0) :
    Irreducible ((dehomogenize 2 G).map (algebraMap k K)) := by
  refine irreducible_map_dehomogenize le_rfl hG hsm 2 fun hu ↦ ?_
  obtain ⟨c, hc, hcG⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  have hxy := congrArg (aeval ![x, y]) hcG
  rw [aeval_dehomogenize, insertNth_two, h, aeval_C] at hxy
  exact hc.ne_zero ((map_eq_zero_iff _ (algebraMap k F).injective).mp hxy.symm)

private lemma isFunctionField_of_smooth {k F K : Type*} [Field k] [Field F] [Algebra k F]
    [Field K] [IsAlgClosed K] [Algebra k K] {G : MvPolynomial (Fin 3) k} {d : ℕ}
    (hG : G.IsHomogeneous d)
    (hsm : ∀ b : Fin 3 → K, b ≠ 0 → aeval b G = 0 → ∃ l, aeval b (pderiv l G) ≠ 0)
    {x y : F} (hx : Transcendental k x) (hgen : k⟮x, y⟯ = ⊤) (h : aeval ![x, y, 1] G = 0) :
    IsFunctionField k F :=
  isFunctionField_of_aeval_eq_zero (irreducible_map_dehomogenize_two hG hsm h).of_map.ne_zero
    hx hgen (by rwa [aeval_dehomogenize, insertNth_two])

private lemma algebraMap_polynomial_mem_integers_adic {k : Type*} [Field k] {q : k[X]}
    (hq : Irreducible q) (p : k[X]) :
    algebraMap k[X] (RatFunc k) p ∈ (Place.adicOfIrreducible hq).integers := by
  rw [Place.mem_integers_iff_ord_nonneg, Place.adicOfIrreducible_def]
  exact Place.ord_ofPrime_algebraMap_nonneg k (RatFunc k) _ p

private lemma monic_X_pow_add_sum_C_mul_X_pow {R : Type*} [CommRing R] (n : ℕ) (f : ℕ → R) :
    (Polynomial.X ^ n +
      ∑ i ∈ Finset.range n, Polynomial.C (f i) * Polynomial.X ^ i).Monic :=
  Polynomial.monic_X_pow_add <|
    (Polynomial.degree_lt_iff_coeff_zero _ n).mpr fun _ hm ↦ by
      rw [← Polynomial.lcoeff_apply, map_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]

private lemma isIntegral_mul_denom_of_isIntegral_adic {k F : Type*} [Field k] [Field F]
    [Algebra (RatFunc k) F] [Algebra k[X] F] [IsScalarTower k[X] (RatFunc k) F]
    {P₀ : Place k (RatFunc k)} {q : k[X]} (hq : Irreducible q)
    (hP₀ : P₀ = Place.adicOfIrreducible hq) {w : F} (hw : IsIntegral P₀.integers w) :
    ∃ d : k[X], d ≠ 0 ∧ ¬ q ∣ d ∧ IsIntegral k[X] (algebraMap k[X] F d * w) := by
  classical
  subst hP₀
  obtain ⟨p, hp_mon, hp_aeval⟩ := hw
  let n := p.natDegree
  let d : k[X] := ∏ i ∈ Finset.range n, ((p.coeff i : RatFunc k)).denom
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ RatFunc.denom_ne_zero _
  have hq_not_dvd : ¬ q ∣ d := fun hdvd ↦ by
    obtain ⟨i, -, hi⟩ := (hq.prime.dvd_finsetProd_iff _).mp hdvd
    let y₀ : RatFunc k := (p.coeff i : RatFunc k)
    have hmem : y₀ ∈ (Place.adicOfIrreducible hq).integers := (p.coeff i).2
    rw [Place.adicOfIrreducible_def, Place.mem_integers_iff, Place.valuation_ofPrime,
      Place.valuation_ofIrreducible_le_one_iff hq] at hmem
    exact hmem hi
  have hc_exists : ∀ i ∈ Finset.range n, ∃ c : k[X], algebraMap k[X] (RatFunc k) c =
      algebraMap k[X] (RatFunc k) d * (p.coeff i : RatFunc k) := fun i hi ↦ by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun j ↦ ((p.coeff j : RatFunc k)).denom) hi
    refine ⟨m * (p.coeff i : RatFunc k).num, ?_⟩
    have hden0 : algebraMap k[X] (RatFunc k) ((p.coeff i : RatFunc k)).denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)
    calc algebraMap k[X] (RatFunc k) (m * (p.coeff i : RatFunc k).num)
        = algebraMap k[X] (RatFunc k) m *
            (algebraMap k[X] (RatFunc k) ((p.coeff i : RatFunc k)).denom *
              (p.coeff i : RatFunc k)) := by
          rw [map_mul, (div_eq_iff hden0).mp (RatFunc.num_div_denom _),
            mul_comm (p.coeff i : RatFunc k)]
      _ = algebraMap k[X] (RatFunc k) d * (p.coeff i : RatFunc k) := by
          dsimp only [d]; rw [← mul_assoc, ← map_mul, mul_comm m, ← hm]
  choose c hc using fun i : { i // i ∈ Finset.range n } ↦ hc_exists i.1 i.2
  let c' : ℕ → k[X] := fun i ↦ if hi : i ∈ Finset.range n then c ⟨i, hi⟩ else 0
  let Q : k[X][X] := Polynomial.X ^ n +
    ∑ i ∈ Finset.range n, Polynomial.C (d ^ (n - 1 - i) * c' i) * Polynomial.X ^ i
  refine ⟨d, hd0, hq_not_dvd, Q, monic_X_pow_add_sum_C_mul_X_pow n _, ?_⟩
  have heval_p : w ^ n + ∑ i ∈ Finset.range n,
      algebraMap (RatFunc k) F ((p.coeff i : RatFunc k)) * w ^ i = 0 := by
    have h1 := Polynomial.eval₂_eq_sum_range'
      (algebraMap (Place.adicOfIrreducible hq).integers F) (lt_add_one n) w
    rw [hp_aeval, Finset.sum_range_succ, hp_mon.coeff_natDegree, map_one, one_mul,
      add_comm] at h1
    simpa [IsScalarTower.algebraMap_apply (Place.adicOfIrreducible hq).integers (RatFunc k) F]
      using h1.symm
  have hpow_d : (algebraMap k[X] F d) ^ n * (w ^ n + ∑ i ∈ Finset.range n,
      algebraMap (RatFunc k) F ((p.coeff i : RatFunc k)) * w ^ i) = 0 := by
    rw [heval_p, mul_zero]
  rw [← hpow_d, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
    ← Polynomial.coe_eval₂RingHom, map_sum, mul_add, ← mul_pow, Finset.mul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
  have hi' : i ∈ Finset.range n := hi
  rw [Finset.mem_range] at hi
  have hci : algebraMap k[X] (RatFunc k) (c' i) =
      algebraMap k[X] (RatFunc k) d * (p.coeff i : RatFunc k) := by
    dsimp only [c']; rw [dite_eq_left]; exact hc ⟨i, hi'⟩
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X_pow, map_mul, map_pow, mul_pow,
    IsScalarTower.algebraMap_apply k[X] (RatFunc k) F (c' i), hci, map_mul,
    ← IsScalarTower.algebraMap_apply k[X] (RatFunc k) F d]
  have hexp : n - 1 - i + 1 + i = n := by omega
  calc algebraMap k[X] F d ^ (n - 1 - i) *
        (algebraMap k[X] F d * algebraMap (RatFunc k) F (p.coeff i : RatFunc k)) *
        (algebraMap k[X] F d ^ i * w ^ i)
      = (algebraMap k[X] F d ^ (n - 1 - i) * algebraMap k[X] F d *
          algebraMap k[X] F d ^ i) *
          (algebraMap (RatFunc k) F (p.coeff i : RatFunc k) * w ^ i) := by ring
    _ = algebraMap k[X] F d ^ n *
          (algebraMap (RatFunc k) F (p.coeff i : RatFunc k) * w ^ i) := by
        rw [← pow_succ, ← pow_add, hexp]

/-- **Global trace-dual valuation criterion over `k[X]`**: for a finite separable extension
`F / k(x)` (`IsFunctionField k F`), an element `z : F` lies in the complementary `k[X]`-submodule
`(integralClosure k[X] F)^∨` if and only if `v_P(z) ≤ exp d(P ∣ P ∩ k(x))` at every place `P` of
`F` at which `x` is regular. -/
theorem mem_traceDual_integralClosure_iff_forall_valuation_le {k F : Type*} [Field k] [Field F]
    [Algebra k F] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    [Algebra k[X] F] [IsScalarTower k[X] (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra.IsSeparable (RatFunc k) F]
    (hF : IsFunctionField k F) {z : F} :
    z ∈ Submodule.traceDual k[X] (RatFunc k) (1 : Submodule (integralClosure k[X] F) F) ↔
      ∀ P : Place k F, algebraMap (RatFunc k) F RatFunc.X ∈ P.integers →
        P.valuation z ≤ WithZero.exp (Place.differentExponent k (RatFunc k) P : ℤ) := by
  classical
  have : Algebra.IsIntegral k k := Algebra.IsIntegral.of_finite k k
  constructor
  · -- Step 1: Clear denominators of local integral equations to deduce local trace-dual bounds.
    intro hz P hPx
    set P₀ := P.restrict k (RatFunc k)
    have hP₀X : RatFunc.X ∈ P₀.integers :=
      (Place.mem_integers_restrict_iff k (RatFunc k) P RatFunc.X).mpr hPx
    rcases Place.eq_infty_or_exists_eq_adicOfIrreducible P₀ with hinf | ⟨q, hq, hP₀q⟩
    · exact absurd hP₀X (hinf ▸ Place.X_notMem_integers_iff_eq_infty.mpr rfl)
    refine (Place.mem_traceDual_iff_forall_valuation_le k (RatFunc k) hF P₀).mp ?_ P rfl
    rw [Submodule.mem_traceDual]
    intro a ha
    obtain ⟨w, rfl⟩ := Submodule.mem_one.mp ha
    obtain ⟨d, hd0, hq_not_dvd, hdw_int⟩ :=
      isIntegral_mul_denom_of_isIntegral_adic hq hP₀q w.2
    obtain ⟨r, hr⟩ : Algebra.trace (RatFunc k) F (z * (algebraMap k[X] F d * (w : F))) ∈
        (algebraMap k[X] (RatFunc k)).range := by
      simpa [Algebra.traceForm_apply, Algebra.smul_def] using Submodule.mem_traceDual.mp hz _
        (Submodule.mem_one.mpr ⟨⟨algebraMap k[X] F d * (w : F), hdw_int⟩, rfl⟩)
    have htr_eq : Algebra.trace (RatFunc k) F (z * (w : F)) =
        algebraMap k[X] (RatFunc k) r / algebraMap k[X] (RatFunc k) d := by
      have htrm := congrArg (Algebra.trace (RatFunc k) F)
        (show z * (algebraMap k[X] F d * (w : F)) =
          algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) d) * (z * (w : F)) by
            rw [← IsScalarTower.algebraMap_apply]; ring)
      rw [← Algebra.smul_def (algebraMap k[X] (RatFunc k) d), LinearMap.map_smul, smul_eq_mul,
        ← hr] at htrm
      exact (eq_div_iff (RatFunc.algebraMap_ne_zero hd0)).mpr (by rw [mul_comm, ← htrm])
    have hmem_int : Algebra.trace (RatFunc k) F (z * (w : F)) ∈ P₀.integers := by
      rw [Place.mem_integers_iff_ord_nonneg, htr_eq]
      rcases eq_or_ne r 0 with rfl | hr0
      · simp
      rw [P₀.ord_div (RatFunc.algebraMap_ne_zero hr0) (RatFunc.algebraMap_ne_zero hd0)]
      have hord_r : 0 ≤ P₀.ord (algebraMap k[X] (RatFunc k) r) := by
        rw [← Place.mem_integers_iff_ord_nonneg, hP₀q]
        exact algebraMap_polynomial_mem_integers_adic hq r
      have hord_d : P₀.ord (algebraMap k[X] (RatFunc k) d) = 0 := by
        rw [hP₀q, Place.ord_adicOfIrreducible_algebraMap hq,
          multiplicity_eq_zero_of_not_dvd hq_not_dvd, Nat.cast_zero]
      omega
    rw [Algebra.traceForm_apply]
    exact ⟨⟨_, hmem_int⟩, rfl⟩
  · -- Step 2: Check integrality of traces at all finite `q`-adic places to recover `k[X]`.
    intro h
    rw [Submodule.mem_traceDual]
    intro a ha
    obtain ⟨b, rfl⟩ := Submodule.mem_one.mp ha
    rw [Algebra.traceForm_apply]
    change Algebra.trace (RatFunc k) F (z * (b : F)) ∈ (algebraMap k[X] (RatFunc k)).range
    rw [RingHom.mem_range, ← Place.forall_ord_adicOfIrreducible_nonneg_iff]
    intro q hq
    set P₀ := Place.adicOfIrreducible hq
    have hz_local : z ∈ Submodule.traceDual P₀.integers (RatFunc k)
        (1 : Submodule (integralClosure P₀.integers F) F) := by
      rw [Place.mem_traceDual_iff_forall_valuation_le k (RatFunc k) hF P₀]
      intro P hP
      refine h P ?_
      rw [← Place.mem_integers_restrict_iff k (RatFunc k) P RatFunc.X, hP]
      exact Place.X_mem_integers_adicOfIrreducible hq
    have hb_local : IsIntegral P₀.integers (b : F) := by
      let f : k[X] →+* P₀.integers :=
        (algebraMap k[X] (RatFunc k)).codRestrict P₀.integers
          (algebraMap_polynomial_mem_integers_adic hq)
      have htower : (algebraMap P₀.integers F).comp f = algebraMap k[X] F :=
        RingHom.ext fun q ↦ by
          rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply P₀.integers (RatFunc k) F]
          change algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) q) = _
          rw [← IsScalarTower.algebraMap_apply k[X] (RatFunc k) F]
      obtain ⟨p, hp_mon, hp_aeval⟩ := b.2
      exact ⟨p.map f, hp_mon.map f, by rwa [Polynomial.eval₂_map, htower]⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_traceDual.mp hz_local) (b : F)
      (Submodule.mem_one.mpr ⟨⟨(b : F), hb_local⟩, rfl⟩)
    rw [Algebra.traceForm_apply] at hc
    rw [← hc]
    exact (P₀.mem_integers_iff_ord_nonneg).mp c.2

/-- **Finite adjoint condition**: for coordinates `(x, y)` in a field extension `F / k`, a
bivariate polynomial `h ∈ k[X, Y]` is a finite adjoint if `h(x, y)` multiplies the entire
integral closure of `k[x]` in `F` into the affine coordinate ring `k[x, y]`. -/
def IsFiniteAdjoint {k F : Type*} [Field k] [Field F] [Algebra k F] (x y : F)
    (h : MvPolynomial (Fin 2) k) : Prop :=
  ∀ b ∈ integralClosure (Algebra.adjoin k ({x} : Set F)) F,
    aeval ![x, y] h * b ∈ Algebra.adjoin k ({x, y} : Set F)

/-- Definitional expansion of `IsFiniteAdjoint`. -/
theorem isFiniteAdjoint_def {k F : Type*} [Field k] [Field F] [Algebra k F] (x y : F)
    (h : MvPolynomial (Fin 2) k) :
    IsFiniteAdjoint x y h ↔
      ∀ b ∈ integralClosure (Algebra.adjoin k ({x} : Set F)) F,
        aeval ![x, y] h * b ∈ Algebra.adjoin k ({x, y} : Set F) :=
  Iff.rfl

/-- The zero polynomial is always a finite adjoint. -/
@[simp]
theorem isFiniteAdjoint_zero {k F : Type*} [Field k] [Field F] [Algebra k F] (x y : F) :
    IsFiniteAdjoint x y (0 : MvPolynomial (Fin 2) k) := by
  intro b _; rw [map_zero, zero_mul]; exact Subalgebra.zero_mem _

/-- **Canonical adjoint condition (Gorenstein)**: relative to a monic-in-`Y` curve equation
`g(x, y) = 0` over `k(x)`, `h ∈ k[X, Y]` is a canonical adjoint if it is a finite adjoint and
satisfies `v_P(h(x, y) / g_Y(x, y)) ≤ exp(2 ord_P(x) + d(P ∣ P ∩ k(x)))` at every place `P` of `F`
lying over `∞`. -/
def IsCanonicalAdjoint {k F : Type*} [Field k] [Field F] [Algebra k F]
    [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra.IsSeparable (RatFunc k) F]
    (g h : MvPolynomial (Fin 2) k) (y : F) : Prop :=
  IsFiniteAdjoint (algebraMap (RatFunc k) F RatFunc.X) y h ∧
    ∀ P : Place k F, algebraMap (RatFunc k) F RatFunc.X ∉ P.integers →
      P.valuation (aeval ![algebraMap (RatFunc k) F RatFunc.X, y] h /
          aeval ![algebraMap (RatFunc k) F RatFunc.X, y] (pderiv 1 g)) ≤
        WithZero.exp (2 * P.ord (algebraMap (RatFunc k) F RatFunc.X) +
          (Place.differentExponent k (RatFunc k) P : ℤ))

/-- Definitional expansion of `IsCanonicalAdjoint`. -/
theorem isCanonicalAdjoint_def {k F : Type*} [Field k] [Field F] [Algebra k F]
    [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra.IsSeparable (RatFunc k) F]
    (g h : MvPolynomial (Fin 2) k) (y : F) :
    IsCanonicalAdjoint g h y ↔
      IsFiniteAdjoint (algebraMap (RatFunc k) F RatFunc.X) y h ∧
        ∀ P : Place k F, algebraMap (RatFunc k) F RatFunc.X ∉ P.integers →
          P.valuation (aeval ![algebraMap (RatFunc k) F RatFunc.X, y] h /
              aeval ![algebraMap (RatFunc k) F RatFunc.X, y] (pderiv 1 g)) ≤
            WithZero.exp (2 * P.ord (algebraMap (RatFunc k) F RatFunc.X) +
              (Place.differentExponent k (RatFunc k) P : ℤ)) :=
  Iff.rfl

/-- The zero polynomial is always a canonical adjoint. -/
@[simp]
theorem isCanonicalAdjoint_zero {k F : Type*} [Field k] [Field F] [Algebra k F]
    [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra.IsSeparable (RatFunc k) F]
    (g : MvPolynomial (Fin 2) k) (y : F) :
    IsCanonicalAdjoint g 0 y := by
  refine ⟨isFiniteAdjoint_zero _ _, fun P _ ↦ ?_⟩
  simp [map_zero]

private lemma ratFunc_comp_polynomial_eq_aeval {k F : Type*} [Field k] [Field F]
    [Algebra k F] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] :
    (algebraMap (RatFunc k) F).comp (algebraMap k[X] (RatFunc k)) =
      (Polynomial.aeval (algebraMap (RatFunc k) F RatFunc.X) : k[X] →ₐ[k] F).toRingHom := by
  ext c
  · simp [Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply k k[X] (RatFunc k),
      IsScalarTower.algebraMap_apply k (RatFunc k) F]
  · simp [RatFunc.algebraMap_X]

private lemma polynomial_algebraMap_eq_aeval {k F : Type*} [Field k] [Field F]
    [Algebra k F] [Algebra (RatFunc k) F]
    [Algebra k[X] F] [IsScalarTower k[X] (RatFunc k) F] [IsScalarTower k k[X] F] :
    algebraMap k[X] F =
      (Polynomial.aeval (algebraMap (RatFunc k) F RatFunc.X) : k[X] →ₐ[k] F).toRingHom := by
  ext c <;> simp [IsScalarTower.algebraMap_apply k k[X] F,
    IsScalarTower.algebraMap_apply k[X] (RatFunc k) F, RatFunc.algebraMap_X]

private lemma mem_adjoin_polynomial_iff_mem_adjoin_pair {k F : Type*} [Field k] [Field F]
    [Algebra k F] [Algebra (RatFunc k) F]
    [Algebra k[X] F] [IsScalarTower k[X] (RatFunc k) F] [IsScalarTower k k[X] F]
    {y : F} (u : F) :
    u ∈ Algebra.adjoin k[X] ({y} : Set F) ↔
      u ∈ Algebra.adjoin k ({algebraMap (RatFunc k) F RatFunc.X, y} : Set F) := by
  have hX : algebraMap k[X] F Polynomial.X = algebraMap (RatFunc k) F RatFunc.X := by
    rw [IsScalarTower.algebraMap_apply k[X] (RatFunc k) F, RatFunc.algebraMap_X]
  constructor
  · intro hu
    induction hu using Algebra.adjoin_induction with
    | mem z hz => rw [Set.mem_singleton_iff] at hz; subst hz; exact Algebra.subset_adjoin (by simp)
    | algebraMap r =>
      rw [RingHom.congr_fun polynomial_algebraMap_eq_aeval r]
      exact (Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (by simp)))
        (Polynomial.aeval_mem_adjoin_singleton _ _)
    | add _ _ _ _ ih1 ih2 => exact Subalgebra.add_mem _ ih1 ih2
    | mul _ _ _ _ ih1 ih2 => exact Subalgebra.mul_mem _ ih1 ih2
  · intro hu
    rw [← Subalgebra.mem_restrictScalars k]
    refine (Algebra.adjoin_le_iff.mpr ?_) hu
    rintro z (rfl | rfl)
    · rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars, ← hX]
      exact Subalgebra.algebraMap_mem _ _
    · rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars]
      exact Algebra.self_mem_adjoin_singleton _ _

private lemma mem_integralClosure_polynomial_iff_mem_integralClosure_adjoin {k F : Type*}
    [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
    [Algebra k[X] F] [IsScalarTower k[X] (RatFunc k) F] [IsScalarTower k k[X] F] (b : F) :
    b ∈ integralClosure k[X] F ↔
      b ∈ integralClosure (Algebra.adjoin k ({algebraMap (RatFunc k) F RatFunc.X} : Set F)) F := by
  classical
  set x := algebraMap (RatFunc k) F RatFunc.X
  let xA : Algebra.adjoin k ({x} : Set F) := ⟨x, Algebra.self_mem_adjoin_singleton k x⟩
  let φ : k[X] →+* Algebra.adjoin k ({x} : Set F) := (Polynomial.aeval xA).toRingHom
  have hφ_comp : (algebraMap (Algebra.adjoin k ({x} : Set F)) F).comp φ = algebraMap k[X] F := by
    ext c <;> simp [φ, xA, x, IsScalarTower.algebraMap_apply k k[X] F,
      IsScalarTower.algebraMap_apply k[X] (RatFunc k) F, RatFunc.algebraMap_X]
  have hφ_surj : Function.Surjective φ := by
    intro ⟨z, hz⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
    obtain ⟨p, hp⟩ := hz
    refine ⟨p, Subtype.ext ?_⟩
    have heq : (algebraMap (Algebra.adjoin k ({x} : Set F)) F).comp φ p =
        Polynomial.aeval x p := by
      rw [hφ_comp]
      exact RingHom.congr_fun polynomial_algebraMap_eq_aeval p
    exact heq.trans hp
  constructor
  · rintro ⟨p, hp_mon, hp_eval⟩
    exact ⟨p.map φ, hp_mon.map φ, by rwa [Polynomial.eval₂_map, hφ_comp]⟩
  · rintro ⟨q, hq_mon, hq_eval⟩
    let s : Algebra.adjoin k ({x} : Set F) → k[X] := Function.surjInv hφ_surj
    have hs : ∀ a, φ (s a) = a := Function.surjInv_eq hφ_surj
    let p : k[X][X] := Polynomial.X ^ q.natDegree +
      ∑ i ∈ Finset.range q.natDegree, Polynomial.C (s (q.coeff i)) * Polynomial.X ^ i
    have hp_map : p.map φ = q := by
      ext i
      rw [Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        ← Polynomial.lcoeff_apply, map_sum]
      simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      rcases lt_trichotomy i q.natDegree with hi | rfl | hi
      · rw [ite_eq_right hi.ne, zero_add, Finset.sum_eq_single i
          (fun j _ hj ↦ by rw [ite_eq_right hj.symm])
          (fun hmem ↦ absurd (Finset.mem_range.mpr hi) hmem), ite_eq_left rfl, hs]
      · rw [ite_eq_left rfl, Finset.sum_eq_zero (fun j hj ↦ by
          rw [Finset.mem_range] at hj; rw [ite_eq_right hj.ne']), add_zero, map_one,
          hq_mon.coeff_natDegree]
      · rw [ite_eq_right hi.ne.symm, zero_add, Finset.sum_eq_zero (fun j hj ↦ by
          rw [Finset.mem_range] at hj; rw [ite_eq_right (by omega)]), map_zero,
          Polynomial.coeff_eq_zero_of_natDegree_lt hi]
    exact ⟨p, monic_X_pow_add_sum_C_mul_X_pow q.natDegree _,
      by rw [← hφ_comp, ← Polynomial.eval₂_map, hp_map, hq_eval]⟩

private lemma isIntegral_and_aeval_derivative_minpoly {k F : Type*} [Field k] [Field F]
    [Algebra k F] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    [Algebra k[X] F] [IsScalarTower k[X] (RatFunc k) F] [IsScalarTower k k[X] F]
    {g : MvPolynomial (Fin 2) k} (hirr : Irreducible g)
    (hmon : ((Polynomial.Bivariate.equivMvPolynomial k).symm g).Monic)
    {y : F} (hy : aeval ![algebraMap (RatFunc k) F RatFunc.X, y] g = 0) :
    IsIntegral k[X] y ∧
      Polynomial.aeval y (Polynomial.derivative (minpoly k[X] y)) =
        aeval ![algebraMap (RatFunc k) F RatFunc.X, y] (pderiv 1 g) := by
  have hX : algebraMap k[X] F Polynomial.X = algebraMap (RatFunc k) F RatFunc.X := by
    rw [IsScalarTower.algebraMap_apply k[X] (RatFunc k) F, RatFunc.algebraMap_X]
  set f := (Polynomial.Bivariate.equivMvPolynomial k).symm g
  have hgf : Polynomial.Bivariate.equivMvPolynomial k f = g := AlgEquiv.apply_symm_apply _ _
  have hy_int : IsIntegral k[X] y := ⟨f, hmon, by
    rw [← Polynomial.aeval_def, ← Polynomial.Bivariate.aeval_equivMvPolynomial, hgf, hX, hy]⟩
  refine ⟨hy_int, ?_⟩
  have hmin : minpoly k[X] y = f := by
    apply Polynomial.map_injective (algebraMap k[X] (RatFunc k))
      (IsFractionRing.injective k[X] (RatFunc k))
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc k) hy_int,
      minpoly_ratFunc_eq_map_of_aeval_eq_zero hirr hmon hy]
  rw [hmin, ← Polynomial.Bivariate.aeval_equivMvPolynomial,
    ← Polynomial.Bivariate.pderiv_one_equivMvPolynomial, hgf, hX]

private lemma coeff_poles_of_notMem {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0) {P : Place k F} (hPx : x ∉ P.integers) :
    (Divisor.poles hF (Units.mk0 x hx)).coeff P = -P.ord x := by
  rw [Divisor.coeff_poles]
  have hord : P.ord x < 0 := by rwa [← not_le, ← P.mem_integers_iff_ord_nonneg]
  change -P.ord x ⊔ 0 = -P.ord x; omega

/-- Equivalence between `IsFiniteAdjoint` and membership in Mathlib's `conductor` ideal of
`k[x][y]` inside the integral closure `integralClosure k[X] F`. -/
theorem isFiniteAdjoint_iff_mem_coeSubmodule_conductor {k F : Type*} [Field k] [Field F]
    [Algebra k F] [Algebra (RatFunc k) F]
    [Algebra k[X] F] [IsScalarTower k[X] (RatFunc k) F] [IsScalarTower k k[X] F]
    {g : MvPolynomial (Fin 2) k} (hmon : ((Polynomial.Bivariate.equivMvPolynomial k).symm g).Monic)
    {y : F} (hy : aeval ![algebraMap (RatFunc k) F RatFunc.X, y] g = 0)
    (h : MvPolynomial (Fin 2) k) :
    let hy_int : IsIntegral k[X] y :=
      ⟨(Polynomial.Bivariate.equivMvPolynomial k).symm g, hmon, by
        have hX : algebraMap k[X] F Polynomial.X = algebraMap (RatFunc k) F RatFunc.X := by
          rw [IsScalarTower.algebraMap_apply k[X] (RatFunc k) F, RatFunc.algebraMap_X]
        rw [← Polynomial.aeval_def, ← Polynomial.Bivariate.aeval_equivMvPolynomial, hX,
          AlgEquiv.apply_symm_apply, hy]⟩
    let yB : integralClosure k[X] F := ⟨y, hy_int⟩
    IsFiniteAdjoint (algebraMap (RatFunc k) F RatFunc.X) y h ↔
      aeval ![algebraMap (RatFunc k) F RatFunc.X, y] h ∈
        IsLocalization.coeSubmodule F (conductor k[X] yB) := by
  intro hy_int yB
  rw [_root_.mem_coeSubmodule_conductor, isFiniteAdjoint_def]
  constructor
  · intro hadj b
    rw [mem_adjoin_polynomial_iff_mem_adjoin_pair]
    exact hadj (b : F) ((mem_integralClosure_polynomial_iff_mem_integralClosure_adjoin _).mp b.2)
  · intro hcond b hb
    rw [← mem_adjoin_polynomial_iff_mem_adjoin_pair]
    exact hcond ⟨b, (mem_integralClosure_polynomial_iff_mem_integralClosure_adjoin _).mpr hb⟩

private lemma isFiniteAdjoint_iff_mem_traceDual_div {k F : Type*} [Field k] [Field F]
    [Algebra k F] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    [Algebra k[X] F] [IsScalarTower k[X] (RatFunc k) F] [IsScalarTower k k[X] F]
    [FiniteDimensional (RatFunc k) F] [Algebra.IsSeparable (RatFunc k) F]
    {g : MvPolynomial (Fin 2) k} (hirr : Irreducible g)
    (hmon : ((Polynomial.Bivariate.equivMvPolynomial k).symm g).Monic)
    {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : aeval ![algebraMap (RatFunc k) F RatFunc.X, y] g = 0)
    (h : MvPolynomial (Fin 2) k) :
    IsFiniteAdjoint (algebraMap (RatFunc k) F RatFunc.X) y h ↔
      (aeval ![algebraMap (RatFunc k) F RatFunc.X, y] h /
          aeval ![algebraMap (RatFunc k) F RatFunc.X, y] (pderiv 1 g)) ∈
        Submodule.traceDual k[X] (RatFunc k) (1 : Submodule (integralClosure k[X] F) F) := by
  set x := algebraMap (RatFunc k) F RatFunc.X
  set gY := aeval ![x, y] (pderiv 1 g)
  have hgY_ne : gY ≠ 0 := aeval_pderiv_one_ne_zero_of_aeval_eq_zero hirr hmon hy
  obtain ⟨hy_int, hderiv⟩ := isIntegral_and_aeval_derivative_minpoly hirr hmon hy
  have hle_B : (Algebra.adjoin k[X] ({y} : Set F) : Set F) ⊆ integralClosure k[X] F :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hy_int)
  set z := aeval ![x, y] h / gY
  have hzw : gY * z = aeval ![x, y] h := mul_div_cancel₀ _ hgY_ne
  constructor
  · intro hadj
    rw [Submodule.mem_traceDual]
    intro a ha
    obtain ⟨b, rfl⟩ := Submodule.mem_one.mp ha
    have hmul_mem : gY * (z * (b : F)) ∈ Algebra.adjoin k[X] ({y} : Set F) := by
      rw [← mul_assoc, hzw, mem_adjoin_polynomial_iff_mem_adjoin_pair]
      exact hadj (b : F) ((mem_integralClosure_polynomial_iff_mem_integralClosure_adjoin _).mp b.2)
    have hdual_mem : z * (b : F) ∈ (Algebra.traceForm (RatFunc k) F).dualSubmodule
        (Subalgebra.toSubmodule (Algebra.adjoin k[X] ({y} : Set F))) := by
      rwa [Algebra.mem_dualSubmodule_adjoin_singleton_iff hy_int hgen, hderiv]
    rw [LinearMap.BilinForm.mem_dualSubmodule] at hdual_mem
    simpa [Algebra.traceForm_apply, mul_one] using hdual_mem 1 (Subalgebra.one_mem _)
  · intro hz b hb
    have hbB : b ∈ integralClosure k[X] F :=
      (mem_integralClosure_polynomial_iff_mem_integralClosure_adjoin _).mpr hb
    have hdual_mem : z * b ∈ (Algebra.traceForm (RatFunc k) F).dualSubmodule
        (Subalgebra.toSubmodule (Algebra.adjoin k[X] ({y} : Set F))) := by
      rw [LinearMap.BilinForm.mem_dualSubmodule]
      intro a ha
      have hbaB : b * a ∈ integralClosure k[X] F := Subalgebra.mul_mem _ hbB (hle_B ha)
      simpa [Algebra.traceForm_apply, mul_assoc] using Submodule.mem_traceDual.mp hz (b * a)
        (Submodule.mem_one.mpr ⟨⟨b * a, hbaB⟩, rfl⟩)
    rw [Algebra.mem_dualSubmodule_adjoin_singleton_iff hy_int hgen, hderiv] at hdual_mem
    rw [← mem_adjoin_polynomial_iff_mem_adjoin_pair, ← hzw, mul_assoc]
    exact hdual_mem

/-- **Finite-place valuation characterization of `IsFiniteAdjoint`**: for an irreducible curve
`g(x, y) = 0` monic in `Y` over `k[x]`, `h` is a finite adjoint if and only if
`v_P(h(x, y) / g_Y(x, y)) ≤ exp d(P ∣ P ∩ k(x))` at every finite place `P` (`x ∈ P.integers`). -/
theorem isFiniteAdjoint_iff_forall_valuation_le {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra.IsSeparable (RatFunc k) F]
    {g : MvPolynomial (Fin 2) k} (hirr : Irreducible g)
    (hmon : ((Polynomial.Bivariate.equivMvPolynomial k).symm g).Monic)
    {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : aeval ![algebraMap (RatFunc k) F RatFunc.X, y] g = 0)
    (h : MvPolynomial (Fin 2) k) :
    IsFiniteAdjoint (algebraMap (RatFunc k) F RatFunc.X) y h ↔
      ∀ P : Place k F, algebraMap (RatFunc k) F RatFunc.X ∈ P.integers →
        P.valuation (aeval ![algebraMap (RatFunc k) F RatFunc.X, y] h /
            aeval ![algebraMap (RatFunc k) F RatFunc.X, y] (pderiv 1 g)) ≤
          WithZero.exp (Place.differentExponent k (RatFunc k) P : ℤ) := by
  let _ : Algebra k[X] F :=
    ((algebraMap (RatFunc k) F).comp (algebraMap k[X] (RatFunc k))).toAlgebra
  have : IsScalarTower k[X] (RatFunc k) F := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k k[X] F := .of_algebraMap_eq fun c ↦ by
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
      ← IsScalarTower.algebraMap_apply k k[X] (RatFunc k),
      ← IsScalarTower.algebraMap_apply k (RatFunc k) F]
  rw [isFiniteAdjoint_iff_mem_traceDual_div hirr hmon hgen hy,
    mem_traceDual_integralClosure_iff_forall_valuation_le hF]

private lemma coeff_weilDifferentialDivisor_repartitionDualMul_ratFunc {k F : Type*} [Field k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra.IsSeparable (RatFunc k) F]
    {z : F} (hz : z ≠ 0) {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hω : ω = repartitionDualMul hF z
      (weilDifferentialCotrace k F (IsFunctionField.ratFunc k) hF
        ⟨ratFuncWeilDifferential k, ratFuncWeilDifferential_mem k⟩).1)
    (hω_mem : ω ∈ weilDifferentialSpace k F) (hω_ne : ω ≠ 0) (P : Place k F) :
    (weilDifferentialDivisor hF hex hω_mem hω_ne).coeff P =
      P.ord z + (-2 : ℤ) * (Divisor.poles hF (Units.map
        (algebraMap (RatFunc k) F : RatFunc k →* F)
        (Units.mk0 RatFunc.X RatFunc.X_ne_zero))).coeff P +
        (Place.differentExponent k (RatFunc k) P : ℤ) := by
  set dx := weilDifferentialCotrace k F (IsFunctionField.ratFunc k) hF
    ⟨ratFuncWeilDifferential k, ratFuncWeilDifferential_mem k⟩
  have hdx_ne : (dx : Module.Dual k ↥(repartitionSpace k F)) ≠ 0 :=
    weilDifferentialCotrace_ratFuncWeilDifferential_ne_zero hF
  have hdiv := weilDifferentialDivisor_repartitionDualMul hF hex dx.2 hdx_ne (Units.mk0 z hz)
  have hW_eq : weilDifferentialDivisor hF hex hω_mem hω_ne =
      Divisor.principal hF (Units.mk0 z hz) +
        ((-2 : ℤ) • Divisor.poles hF (Units.map (algebraMap (RatFunc k) F : RatFunc k →* F)
          (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) +
          Divisor.different k F (IsFunctionField.ratFunc k)) := by
    rw [← weilDifferentialDivisor_weilDifferentialCotrace_ratFuncWeilDifferential hF hex]
    exact (weilDifferentialDivisor_congr hF hex hω _ _ _ _).trans hdiv
  rw [hW_eq]
  simp [Divisor.coeff_principal, Divisor.coeff_different, add_assoc]

/-- **Weil-differential characterization of `IsFiniteAdjoint`**: `h` is a finite adjoint if and
only if the differential `h(x, y) dx / g_Y(x, y)` has poles supported solely over `x = ∞`, i.e.,
belongs to `Ω_F(-m (x)_∞)` for some `m : ℕ`. -/
theorem mem_weilDifferentialFiltration_finite_iff_isFiniteAdjoint {k F : Type*} [Field k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra.IsSeparable (RatFunc k) F]
    {g : MvPolynomial (Fin 2) k} (hirr : Irreducible g)
    (hmon : ((Polynomial.Bivariate.equivMvPolynomial k).symm g).Monic)
    {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : aeval ![algebraMap (RatFunc k) F RatFunc.X, y] g = 0)
    (h : MvPolynomial (Fin 2) k) :
    (∃ m : ℕ, repartitionDualMul hF
        (aeval ![algebraMap (RatFunc k) F RatFunc.X, y] h /
          aeval ![algebraMap (RatFunc k) F RatFunc.X, y] (pderiv 1 g))
        (weilDifferentialCotrace k F (IsFunctionField.ratFunc k) hF
          ⟨ratFuncWeilDifferential k, ratFuncWeilDifferential_mem k⟩).1 ∈
        weilDifferentialFiltration
          (-(m : ℤ) • Divisor.poles hF (Units.map (algebraMap (RatFunc k) F : RatFunc k →* F)
            (Units.mk0 RatFunc.X RatFunc.X_ne_zero)))) ↔
      IsFiniteAdjoint (algebraMap (RatFunc k) F RatFunc.X) y h := by
  -- Step 1: Reduce to finite-place valuation bounds and dispose of the zero case `z = 0`.
  set x := algebraMap (RatFunc k) F RatFunc.X
  have hx_ne : x ≠ 0 := (map_ne_zero (algebraMap (RatFunc k) F)).mpr RatFunc.X_ne_zero
  set xU := Units.map (algebraMap (RatFunc k) F : RatFunc k →* F)
    (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
  set dx := weilDifferentialCotrace k F (IsFunctionField.ratFunc k) hF
    ⟨ratFuncWeilDifferential k, ratFuncWeilDifferential_mem k⟩
  have hdx_ne : (dx : Module.Dual k ↥(repartitionSpace k F)) ≠ 0 :=
    weilDifferentialCotrace_ratFuncWeilDifferential_ne_zero hF
  set z := aeval ![x, y] h / aeval ![x, y] (pderiv 1 g)
  rw [isFiniteAdjoint_iff_forall_valuation_le hF hirr hmon hgen hy]
  rcases eq_or_ne z 0 with hz0 | hz0
  · have hgY_ne : aeval ![x, y] (pderiv 1 g) ≠ 0 :=
      aeval_pderiv_one_ne_zero_of_aeval_eq_zero hirr hmon hy
    have hh0 : aeval ![x, y] h = 0 := (div_eq_zero_iff.mp hz0).resolve_right hgY_ne
    dsimp only [x] at hh0
    refine iff_of_true ⟨0, ?_⟩ fun P _ ↦ ?_
    · rw [hz0, map_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _
    · rw [hh0, zero_div, map_zero]
      exact zero_le
  -- Step 2: Compare divisor coefficients of `z dx` against finite-place valuations.
  have hω_mem := repartitionDualMul_mem_weilDifferentialSpace hF z dx.2
  have hω_ne : repartitionDualMul hF z dx.1 ≠ 0 := repartitionDualMul_ne_zero hF hz0 hdx_ne
  set W := weilDifferentialDivisor hF hex hω_mem hω_ne
  have hW_coeff (P : Place k F) :=
    coeff_weilDifferentialDivisor_repartitionDualMul_ratFunc hF hex hz0 rfl hω_mem hω_ne P
  constructor
  · rintro ⟨m, hm⟩ P hPx
    rw [mem_weilDifferentialFiltration_iff_le_weilDifferentialDivisor hF hex hω_mem hω_ne] at hm
    have hP_le := AlgebraicGeometry.WeilDivisor.coeff_le_coeff hm P
    have hxU_zero : (Divisor.poles hF xU).coeff P = 0 :=
      (Divisor.coeff_poles_eq_zero_iff hF xU P).mpr hPx
    rw [AlgebraicGeometry.WeilDivisor.coeff_zsmul, hxU_zero, mul_zero, hW_coeff, hxU_zero,
      mul_zero, add_zero] at hP_le
    rw [P.valuation_eq_exp_neg_ord hz0, WithZero.exp_le_exp]; omega
  · intro hval
    let m : ℕ := ∑ P ∈ W.support, (W.coeff P).natAbs
    refine ⟨m, (mem_weilDifferentialFiltration_iff_le_weilDifferentialDivisor hF hex hω_mem
      hω_ne _).mpr (AlgebraicGeometry.WeilDivisor.le_iff.mpr fun P ↦ ?_)⟩
    rw [AlgebraicGeometry.WeilDivisor.coeff_zsmul]
    by_cases hPx : x ∈ P.integers
    · have hxU_zero : (Divisor.poles hF xU).coeff P = 0 :=
        (Divisor.coeff_poles_eq_zero_iff hF xU P).mpr hPx
      rw [hxU_zero, mul_zero, hW_coeff, hxU_zero, mul_zero, add_zero]
      have hle := hval P hPx
      rw [P.valuation_eq_exp_neg_ord hz0, WithZero.exp_le_exp] at hle; omega
    · have hpol_pos : 1 ≤ (Divisor.poles hF xU).coeff P := by
        have hxU_eq : xU = Units.mk0 x hx_ne := Units.ext rfl
        rw [hxU_eq, coeff_poles_of_notMem hF hx_ne hPx]
        have hord : P.ord x < 0 := by rwa [← not_le, ← P.mem_integers_iff_ord_nonneg]
        omega
      by_cases hWP : P ∈ W.support
      · have hle_m : (W.coeff P).natAbs ≤ m :=
          Finset.single_le_sum (fun Q _ ↦ Nat.zero_le (W.coeff Q).natAbs) hWP
        have hneg : -(m : ℤ) ≤ W.coeff P := by omega
        exact (by nlinarith : -(m : ℤ) * (Divisor.poles hF xU).coeff P ≤ -(m : ℤ)).trans hneg
      · have hW0 : W.coeff P = 0 :=
          not_not.mp (mt AlgebraicGeometry.WeilDivisor.mem_support_iff.mpr hWP)
        rw [hW0]; exact mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)

/-- **Gorenstein's Canonical Adjoint Theorem (Gorenstein 1952, Theorem 12)**:
for any irreducible plane curve `g(x, y) = 0` monic in `Y` over `k[x]` generating a finite
separable extension `F / k(x)` with exact constant field `k`, a linear form on repartitions is
a global regular Weil differential (`ω ∈ Ω_F(0)`) if and only if
`ω = h(x, y) dx / g_Y(x, y)` for some canonical adjoint polynomial `h ∈ k[X, Y]`. -/
theorem mem_weilDifferentialFiltration_zero_iff_exists_isCanonicalAdjoint {k F : Type*} [Field k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra.IsSeparable (RatFunc k) F]
    {g : MvPolynomial (Fin 2) k} (hirr : Irreducible g)
    (hmon : ((Polynomial.Bivariate.equivMvPolynomial k).symm g).Monic)
    {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : aeval ![algebraMap (RatFunc k) F RatFunc.X, y] g = 0)
    (ω : Module.Dual k ↥(repartitionSpace k F)) :
    ω ∈ weilDifferentialFiltration (0 : Divisor k F) ↔
      ∃ h : MvPolynomial (Fin 2) k, IsCanonicalAdjoint g h y ∧
        ω = repartitionDualMul hF
          (aeval ![algebraMap (RatFunc k) F RatFunc.X, y] h /
            aeval ![algebraMap (RatFunc k) F RatFunc.X, y] (pderiv 1 g))
          (weilDifferentialCotrace k F (IsFunctionField.ratFunc k) hF
            ⟨ratFuncWeilDifferential k, ratFuncWeilDifferential_mem k⟩).1 := by
  set x := algebraMap (RatFunc k) F RatFunc.X
  have hx_ne : x ≠ 0 := (map_ne_zero (algebraMap (RatFunc k) F)).mpr RatFunc.X_ne_zero
  set xU := Units.map (algebraMap (RatFunc k) F : RatFunc k →* F)
    (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
  have hxU_eq : xU = Units.mk0 x hx_ne := Units.ext rfl
  set gY := aeval ![x, y] (pderiv 1 g)
  have hgY_ne : gY ≠ 0 := aeval_pderiv_one_ne_zero_of_aeval_eq_zero hirr hmon hy
  set dx := weilDifferentialCotrace k F (IsFunctionField.ratFunc k) hF
    ⟨ratFuncWeilDifferential k, ratFuncWeilDifferential_mem k⟩
  have hdx_ne : (dx : Module.Dual k ↥(repartitionSpace k F)) ≠ 0 :=
    weilDifferentialCotrace_ratFuncWeilDifferential_ne_zero hF
  constructor
  · intro hω
    -- Step 1: Handle `ω = 0` and express nonzero `ω ∈ Ω_F(0)` as `z dx` with `div(ω) ≥ 0`.
    rcases eq_or_ne ω 0 with rfl | hω_ne
    · exact ⟨0, isCanonicalAdjoint_zero g y, by simp⟩
    obtain ⟨z, hz_eq⟩ := exists_repartitionDualMul_eq hF hex dx.2 hdx_ne
      (weilDifferentialFiltration_le_weilDifferentialSpace 0 hω)
    have hz_ne : z ≠ 0 := fun h0 ↦ hω_ne (by simpa [h0] using hz_eq.symm)
    have hω_mem : ω ∈ weilDifferentialSpace k F :=
      weilDifferentialFiltration_le_weilDifferentialSpace 0 hω
    have hW_coeff (P : Place k F) := coeff_weilDifferentialDivisor_repartitionDualMul_ratFunc hF hex
      hz_ne hz_eq.symm hω_mem hω_ne P
    have hord_nonneg : ∀ P : Place k F,
        0 ≤ (weilDifferentialDivisor hF hex hω_mem hω_ne).coeff P := fun P ↦ by
      rw [coeff_weilDifferentialDivisor]
      exact (mem_weilDifferentialFiltration_zero_iff_forall_order_nonneg hF hex hω_mem
        hω_ne).mp hω P
    -- Step 2: Place `z` in the trace dual over `k[X]` and lift `z * g_Y` to `k[x, y]`.
    let _ : Algebra k[X] F :=
      ((algebraMap (RatFunc k) F).comp (algebraMap k[X] (RatFunc k))).toAlgebra
    have : IsScalarTower k[X] (RatFunc k) F := .of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower k k[X] F := .of_algebraMap_eq fun c ↦ by
      rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
        ← IsScalarTower.algebraMap_apply k k[X] (RatFunc k),
        ← IsScalarTower.algebraMap_apply k (RatFunc k) F]
    have hz_dual : z ∈ Submodule.traceDual k[X] (RatFunc k)
        (1 : Submodule (integralClosure k[X] F) F) := by
      rw [mem_traceDual_integralClosure_iff_forall_valuation_le hF]
      intro P hPx
      have hP0 := hord_nonneg P
      rw [hW_coeff, (Divisor.coeff_poles_eq_zero_iff hF xU P).mpr hPx, mul_zero, add_zero] at hP0
      rw [P.valuation_eq_exp_neg_ord hz_ne, WithZero.exp_le_exp]; omega
    obtain ⟨hy_int, hderiv⟩ := isIntegral_and_aeval_derivative_minpoly hirr hmon hy
    have hzw_mem : z * gY ∈ Algebra.adjoin k ({x, y} : Set F) := by
      dsimp only [gY, x]
      rw [← mem_adjoin_polynomial_iff_mem_adjoin_pair, mul_comm, ← hderiv,
        ← Algebra.mem_dualSubmodule_adjoin_singleton_iff hy_int hgen,
        LinearMap.BilinForm.mem_dualSubmodule]
      intro a ha
      have haB : a ∈ integralClosure k[X] F :=
        Algebra.adjoin_le (Set.singleton_subset_iff.mpr hy_int) ha
      simpa [Algebra.traceForm_apply] using Submodule.mem_traceDual.mp hz_dual a
        (Submodule.mem_one.mpr ⟨⟨a, haB⟩, rfl⟩)
    have hrange : (aeval ![x, y] : MvPolynomial (Fin 2) k →ₐ[k] F).range =
        Algebra.adjoin k ({x, y} : Set F) := by
      rw [MvPolynomial.aeval_range]; congr 1; ext z'
      simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    obtain ⟨h, hh⟩ : ∃ h : MvPolynomial (Fin 2) k, aeval ![x, y] h = z * gY := by
      rwa [← hrange] at hzw_mem
    have hz_repr : z = aeval ![x, y] h / gY := by rw [hh, mul_div_cancel_right₀ _ hgY_ne]
    -- Step 3: Verify the valuation bound at places over `∞`.
    refine ⟨h, ⟨(isFiniteAdjoint_iff_mem_traceDual_div hirr hmon hgen hy h).mpr
      (hz_repr ▸ hz_dual), fun P hPx ↦ ?_⟩, hz_repr ▸ hz_eq.symm⟩
    have hP0 := hord_nonneg P
    have hpol : (Divisor.poles hF xU).coeff P = -P.ord x := by
      rw [hxU_eq, coeff_poles_of_notMem hF hx_ne hPx]
    rw [hW_coeff, hpol] at hP0
    rw [← hz_repr, P.valuation_eq_exp_neg_ord hz_ne, WithZero.exp_le_exp]
    dsimp only [x] at hP0 ⊢; omega
  · -- Step 4: Conversely, check `div(h(x, y) dx / g_Y(x, y)) ≥ 0` at finite and infinite places.
    rintro ⟨h, ⟨hfin, hinf⟩, rfl⟩
    set z := aeval ![x, y] h / gY
    rcases eq_or_ne z 0 with hz0 | hz0
    · simp [hz0]
    have hω_mem := repartitionDualMul_mem_weilDifferentialSpace hF z dx.2
    have hω_ne : repartitionDualMul hF z dx.1 ≠ 0 := repartitionDualMul_ne_zero hF hz0 hdx_ne
    rw [mem_weilDifferentialFiltration_zero_iff_forall_order_nonneg hF hex hω_mem hω_ne]
    intro P
    have hord_eq : weilDifferentialOrder hF hex hω_mem hω_ne P =
        P.ord z + (-2 : ℤ) * (Divisor.poles hF xU).coeff P +
          (Place.differentExponent k (RatFunc k) P : ℤ) := by
      rw [← coeff_weilDifferentialDivisor]
      exact coeff_weilDifferentialDivisor_repartitionDualMul_ratFunc hF hex hz0 rfl hω_mem hω_ne P
    rw [hord_eq]
    by_cases hPx : x ∈ P.integers
    · have hval := (isFiniteAdjoint_iff_forall_valuation_le hF hirr hmon hgen hy h).mp hfin P hPx
      rw [P.valuation_eq_exp_neg_ord hz0, WithZero.exp_le_exp] at hval
      rw [(Divisor.coeff_poles_eq_zero_iff hF xU P).mpr hPx, mul_zero, add_zero]; omega
    · have hval := hinf P hPx
      rw [P.valuation_eq_exp_neg_ord hz0, WithZero.exp_le_exp] at hval
      rw [hxU_eq, coeff_poles_of_notMem hF hx_ne hPx]
      dsimp only [x] at hval ⊢; omega

private lemma adjoin_pair_eq_top_of_ratFunc_adjoin_eq_top {k F : Type*} [Field k] [Field F]
    [Algebra k F] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] {y : F}
    (hgen : (RatFunc k)⟮y⟯ = ⊤) :
    k⟮algebraMap (RatFunc k) F RatFunc.X, y⟯ = ⊤ := by
  set x := algebraMap (RatFunc k) F RatFunc.X
  have hpoly : ∀ p : k[X], algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p) ∈
      k⟮x, y⟯ := fun p ↦ by
    rw [← RingHom.comp_apply, ratFunc_comp_polynomial_eq_aeval]
    have hle : Algebra.adjoin k ({x} : Set F) ≤ (k⟮x, y⟯).toSubalgebra :=
      Algebra.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
        (IntermediateField.subset_adjoin k _ (by simp)))
    exact hle (Polynomial.aeval_mem_adjoin_singleton k x)
  have hrat : ∀ r : RatFunc k, algebraMap (RatFunc k) F r ∈ k⟮x, y⟯ := fun r ↦ by
    rw [← RatFunc.num_div_denom r, map_div₀]
    exact div_mem (hpoly r.num) (hpoly r.denom)
  rw [eq_top_iff]
  intro z _
  have hle : ((RatFunc k)⟮y⟯).toSubfield ≤ (k⟮x, y⟯).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le, Set.union_subset_iff,
      Set.range_subset_iff, Set.singleton_subset_iff]
    exact ⟨hrat, IntermediateField.subset_adjoin _ _ (by simp)⟩
  exact hle (by rw [hgen]; exact trivial)

private lemma weilDifferentialCotrace_ratFunc_eq_of_algebra_eq {k F : Type*} [Field k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) {A₁ A₂ : Algebra (RatFunc k) F} (hA : A₁ = A₂)
    [T₁ : @IsScalarTower k (RatFunc k) F _ A₁.toSMul _]
    [T₂ : @IsScalarTower k (RatFunc k) F _ A₂.toSMul _]
    [F₁ : @Module.Finite (RatFunc k) F _ _ A₁.toModule]
    [F₂ : @Module.Finite (RatFunc k) F _ _ A₂.toModule]
    [S₁ : @Algebra.IsSeparable (RatFunc k) F _ _ A₁]
    [S₂ : @Algebra.IsSeparable (RatFunc k) F _ _ A₂] :
    (@weilDifferentialCotrace k k (RatFunc k) F _ _ _ _ _ _ _ A₁ _ _ T₁ F₁ S₁ _ _)
        (IsFunctionField.ratFunc k) hF
        ⟨ratFuncWeilDifferential k, ratFuncWeilDifferential_mem k⟩ =
      (@weilDifferentialCotrace k k (RatFunc k) F _ _ _ _ _ _ _ A₂ _ _ T₂ F₂ S₂ _ _)
        (IsFunctionField.ratFunc k) hF
        ⟨ratFuncWeilDifferential k, ratFuncWeilDifferential_mem k⟩ := by
  subst hA
  obtain rfl : T₁ = T₂ := Subsingleton.elim _ _
  obtain rfl : F₁ = F₂ := Subsingleton.elim _ _
  obtain rfl : S₁ = S₂ := Subsingleton.elim _ _
  rfl

private lemma weilDifferentialOfSeparating_algebraMap_X_eq {k F : Type*} [Field k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) [Algebra (RatFunc k) F]
    [IsScalarTower k (RatFunc k) F] [FiniteDimensional (RatFunc k) F]
    [Algebra.IsSeparable (RatFunc k) F] :
    let _ : Algebra.IsSeparable k⟮algebraMap (RatFunc k) F RatFunc.X⟯ F :=
      isSeparable_adjoin_algebraMap_X_iff.mpr inferInstance
    have hx : Transcendental k (algebraMap (RatFunc k) F RatFunc.X) :=
      (transcendental_algebraMap_iff (FaithfulSMul.algebraMap_injective (RatFunc k) F)).mpr
        RatFunc.transcendental_X
    weilDifferentialOfSeparating hF hx =
      weilDifferentialCotrace k F (IsFunctionField.ratFunc k) hF
        ⟨ratFuncWeilDifferential k, ratFuncWeilDifferential_mem k⟩ := by
  intro _ hx
  have hrat : ratFuncAlgebraOfTranscendental hx = ‹Algebra (RatFunc k) F› := by
    refine Algebra.algebra_ext _ _ fun r ↦ ?_
    rw [algebraMap_ratFuncAlgebraOfTranscendental_apply,
      coe_algEquivOfTranscendental_algebraMap_X_apply]
  have : FiniteDimensional k⟮algebraMap (RatFunc k) F RatFunc.X⟯ F :=
    Module.Finite.of_equiv_equiv (RatFunc.algEquivOfTranscendental _ hx).toRingEquiv
      (RingEquiv.refl F) (RingHom.ext coe_algEquivOfTranscendental_algebraMap_X_apply)
  have := isScalarTower_ratFuncAlgebraOfTranscendental hx
  have := isFunctionField_iff_functionField.mp hF
  have := isSeparable_ratFuncAlgebraOfTranscendental hx
  have := finiteDimensional_ratFuncAlgebraOfTranscendental hx
  exact (weilDifferentialOfSeparating_def hF hx).trans
    (weilDifferentialCotrace_ratFunc_eq_of_algebra_eq hF hrat)

/-- **Smooth projective bridge**: for any smooth projective plane curve `G(X₀, X₁, X₂) = 0` of
degree `d ≥ 3` whose affine equation `g = dehomogenize 2 G` is monic in `Y` over `k[X]`
(even when `(0 : 1 : 0)` lies on `G = 0`), a polynomial `h ∈ k[X, Y]` is a Gorenstein canonical
adjoint if and only if `h(x, y) = h₀(x, y)` for some `h₀ ∈ k[X, Y]` of total degree at most
`d - 3`. -/
theorem isCanonicalAdjoint_iff_totalDegree_le_of_isHomogeneous {k F K : Type*} [Field k] [Field F]
    [Algebra k F] [Field K] [IsAlgClosed K] [Algebra k K] {G : MvPolynomial (Fin 3) k} {d : ℕ}
    (hG : G.IsHomogeneous d) (hd : 3 ≤ d)
    (hsm : ∀ b : Fin 3 → K, b ≠ 0 → aeval b G = 0 → ∃ l, aeval b (pderiv l G) ≠ 0)
    [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra.IsSeparable (RatFunc k) F]
    (hmon : ((Polynomial.Bivariate.equivMvPolynomial k).symm (dehomogenize 2 G)).Monic)
    {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (h : aeval ![algebraMap (RatFunc k) F RatFunc.X, y, 1] G = 0)
    (h_adj : MvPolynomial (Fin 2) k) :
    IsCanonicalAdjoint (dehomogenize 2 G) h_adj y ↔
      ∃ h₀ : MvPolynomial (Fin 2) k, h₀.totalDegree + 3 ≤ d ∧
        aeval ![algebraMap (RatFunc k) F RatFunc.X, y] h₀ =
          aeval ![algebraMap (RatFunc k) F RatFunc.X, y] h_adj := by
  set x := algebraMap (RatFunc k) F RatFunc.X
  have hx : Transcendental k x :=
    (transcendental_algebraMap_iff (FaithfulSMul.algebraMap_injective (RatFunc k) F)).mpr
      RatFunc.transcendental_X
  have : Algebra.IsSeparable k⟮x⟯ F := isSeparable_adjoin_algebraMap_X_iff.mpr inferInstance
  have hgen_pair : k⟮x, y⟯ = ⊤ := adjoin_pair_eq_top_of_ratFunc_adjoin_eq_top hgen
  have hF : IsFunctionField k F := isFunctionField_of_smooth hG hsm hx hgen_pair h
  have hex : IsIntegrallyClosedIn k F :=
    isIntegrallyClosedIn_of_isHomogeneous hG hsm hx hgen_pair h
  have hirr : Irreducible (dehomogenize 2 G) := (irreducible_map_dehomogenize_two hG hsm h).of_map
  have hy : aeval ![x, y] (dehomogenize 2 G) = 0 := by rwa [aeval_dehomogenize, insertNth_two]
  have hgY_ne : aeval ![x, y] (pderiv 1 (dehomogenize 2 G)) ≠ 0 :=
    aeval_pderiv_one_ne_zero_of_aeval_eq_zero hirr hmon hy
  set dx := weilDifferentialCotrace k F (IsFunctionField.ratFunc k) hF
    ⟨ratFuncWeilDifferential k, ratFuncWeilDifferential_mem k⟩
  have hdx_ne : (dx : Module.Dual k ↥(repartitionSpace k F)) ≠ 0 :=
    weilDifferentialCotrace_ratFuncWeilDifferential_ne_zero hF
  have hω_eq := congrArg Subtype.val (weilDifferentialOfSeparating_algebraMap_X_eq hF)
  constructor
  · -- Step 1: Map canonical adjoints `h_adj` through `Ω_F(0)` to `totalDegree ≤ d - 3`.
    intro hcan
    have hω_mem := (mem_weilDifferentialFiltration_zero_iff_exists_isCanonicalAdjoint hF hex hirr
      hmon hgen hy _).mpr ⟨h_adj, hcan, rfl⟩
    obtain ⟨h₀, hd₀, heq⟩ :=
      (mem_weilDifferentialFiltration_zero_iff_exists_totalDegree_le_of_isHomogeneous hF hG hd hsm
        hx hgen_pair h _).mp hω_mem
    rw [hω_eq, ← repartitionDualMulRight_apply, ← repartitionDualMulRight_apply] at heq
    have hdiv_eq := repartitionDualMulRight_injective hF hdx_ne heq
    exact ⟨h₀, hd₀, mul_right_cancel₀ hgY_ne ((div_eq_div_iff hgY_ne hgY_ne).mp hdiv_eq).symm⟩
  · -- Step 2: Pull degree-`(≤ d - 3)` differentials back to `IsCanonicalAdjoint`.
    rintro ⟨h₀, hd₀, heq⟩
    have hω_mem : repartitionDualMul hF
        (aeval ![x, y] h₀ / aeval ![x, y] (pderiv 1 (dehomogenize 2 G))) dx.1 ∈
        weilDifferentialFiltration (0 : Divisor k F) := by
      rw [← hω_eq]
      exact (mem_weilDifferentialFiltration_zero_iff_exists_totalDegree_le_of_isHomogeneous hF hG hd
        hsm hx hgen_pair h _).mpr ⟨h₀, hd₀, rfl⟩
    obtain ⟨h₁, hcan₁, heq₁⟩ :=
      (mem_weilDifferentialFiltration_zero_iff_exists_isCanonicalAdjoint hF hex hirr hmon hgen hy
        _).mp hω_mem
    rw [← repartitionDualMulRight_apply, ← repartitionDualMulRight_apply] at heq₁
    have hdiv_eq := repartitionDualMulRight_injective hF hdx_ne heq₁
    have heq_val : aeval ![x, y] h_adj = aeval ![x, y] h₁ :=
      heq.symm.trans (mul_right_cancel₀ hgY_ne ((div_eq_div_iff hgY_ne hgY_ne).mp hdiv_eq))
    rcases hcan₁ with ⟨hfin₁, hinf₁⟩
    refine ⟨fun b hb ↦ ?_, fun P hPx ↦ ?_⟩
    · rw [heq_val]; exact hfin₁ b hb
    · rw [heq_val]; exact hinf₁ P hPx

end GorensteinAdjoint

/-! ### Concrete non-degenerate $\mathbb{F}_5$ Picard-type quartic witness -/

section Witness

/-- The homogeneous quartic polynomial `X₁³ X₂ - X₀⁴ - X₂⁴` over a commutative ring `R`.
Over `ZMod 5`, `(0 : 1 : 0)` lies on the curve, `|ZMod 5| = d + 1 = 5`, and the curve is smooth
of genus `3`. -/
@[expose] def picardQuartic (R : Type*) [CommRing R] : MvPolynomial (Fin 3) R :=
  X 1 ^ 3 * X 2 - X 0 ^ 4 - X 2 ^ 4

/-- Definitional expansion of `picardQuartic`. -/
theorem picardQuartic_def (R : Type*) [CommRing R] :
    picardQuartic R = X 1 ^ 3 * X 2 - X 0 ^ 4 - X 2 ^ 4 := rfl

/-- `picardQuartic R` is homogeneous of degree `4`. -/
theorem isHomogeneous_picardQuartic (R : Type*) [CommRing R] :
    (picardQuartic R).IsHomogeneous 4 := by
  rw [picardQuartic_def]
  exact ((((isHomogeneous_X R 1).pow 3).mul (isHomogeneous_X R 2)).sub
    ((isHomogeneous_X R 0).pow 4)).sub ((isHomogeneous_X R 2).pow 4)

/-- Over `ZMod 5`, `picardQuartic (ZMod 5)` is a smooth projective plane curve of degree `4`
passing through `(0 : 1 : 0)`. -/
theorem isSmoothPlaneCurve_picardQuartic_zmod5 :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    IsSmoothPlaneCurve 4 (picardQuartic (ZMod 5)) := by
  intro _
  rw [isSmoothPlaneCurve_iff]
  refine ⟨isHomogeneous_picardQuartic (ZMod 5), fun b hb0 _ ↦ ?_⟩
  let K := AlgebraicClosure (ZMod 5)
  have h3 : (3 : K) ≠ 0 := by
    rw [← map_ofNat (algebraMap (ZMod 5) K) 3, ne_eq, map_eq_zero]; decide
  have h4 : (4 : K) ≠ 0 := by
    rw [← map_ofNat (algebraMap (ZMod 5) K) 4, ne_eq, map_eq_zero]; decide
  by_contra! hgrad
  have h0 := hgrad 0; have h1 := hgrad 1; have h2 := hgrad 2
  rw [picardQuartic_def] at h0 h1 h2
  simp only [map_sub, map_mul, map_pow, map_X, map_ofNat, pderiv_mul, pderiv_pow, pderiv_X,
    Pi.single_apply, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, zero_mul, zero_add, add_zero,
    sub_zero, zero_sub, eval_neg, eval_X, Nat.cast_ofNat, Nat.reduceSub] at h0 h1 h2
  have hb00 : b 0 = 0 :=
    eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (neg_eq_zero.mp h0)).resolve_left h4)
  rcases mul_eq_zero.mp h1 with h1' | hb2
  · have hb1 : b 1 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h1').resolve_left h3)
    have h2' := h2
    rw [hb1, zero_pow (by decide), zero_sub] at h2'
    have hb2 : b 2 = 0 := eq_zero_of_pow_eq_zero
      ((mul_eq_zero.mp (neg_eq_zero.mp h2')).resolve_left h4)
    exact hb0 (funext fun i ↦ by fin_cases i <;> assumption)
  · have h2' := h2
    rw [hb2, zero_pow (by decide), mul_zero, sub_zero] at h2'
    have hb1 : b 1 = 0 := eq_zero_of_pow_eq_zero h2'
    exact hb0 (funext fun i ↦ by fin_cases i <;> assumption)

/-- **Non-degenerate $\mathbb{F}_5$ witness**: the function field
`F = AdjoinRoot (Y³ - (X⁴ + 1))` over `RatFunc (ZMod 5)` realizes `picardQuartic (ZMod 5)`,
passes through `(0 : 1 : 0)`, satisfies `¬ ((4 + 1 : ℕ∞) < ENat.card (ZMod 5))`, has genus `3`,
`finrank (ZMod 5) Ω_F(0) = 3`, a 3-element regular differential basis via
`regularDifferentialBasisOfIsHomogeneous`, and `IsCanonicalAdjoint (dehomogenize 2 G) 1 y`. -/
theorem picardQuartic_zmod5_regular_witness :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let k := ZMod 5
    let G := picardQuartic k
    let f : (RatFunc k)[X] := Polynomial.X ^ 3 - Polynomial.C (RatFunc.X ^ 4 + 1)
    ∃ (hf : Irreducible f),
      let _ : Fact (Irreducible f) := ⟨hf⟩
      let F := AdjoinRoot f
      let y : F := AdjoinRoot.root f
      eval ![0, 1, 0] G = 0 ∧ ¬ (((4 + 1 : ℕ) : ℕ∞) < ENat.card k) ∧
        IsFunctionField k F ∧ genus k F = 3 ∧
        Module.finrank k ↥(weilDifferentialFiltration (0 : Divisor k F)) = 3 ∧
        ∃ (_ : Algebra.IsSeparable (RatFunc k) F) (_ : FiniteDimensional (RatFunc k) F),
          IsCanonicalAdjoint (dehomogenize 2 G) 1 y := by
  intro _ k G f
  -- Step 1: Show `f = Y³ - (X⁴ + 1)` is irreducible over `k(X)` via its order at `∞`.
  have hdeg : f.natDegree = 3 := by dsimp [f]; compute_degree!
  have hirr : Irreducible f := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide)
      fun r hr ↦ ?_
    have hpow : r ^ 3 = RatFunc.X ^ 4 + 1 := by simpa [f, sub_eq_zero] using hr
    have hord := congrArg (Place.infty k).ord hpow
    have hrhs : RatFunc.X ^ 4 + (1 : RatFunc k) =
        algebraMap k[X] (RatFunc k) (Polynomial.X ^ 4 + 1) := by
      simp [RatFunc.algebraMap_X]
    rw [hrhs] at hord
    simp only [Place.ord_pow, Place.ord_infty, RatFunc.intDegree_polynomial] at hord
    have hdeg4 : (Polynomial.X ^ 4 + (1 : k[X])).natDegree = 4 := by compute_degree!
    rw [hdeg4] at hord; omega
  refine ⟨hirr, ?_⟩
  -- Step 2: Establish smoothness, `(0 : 1 : 0)`, `|ZMod 5| = 5`, and generators of `F / k`.
  let _ : Fact (Irreducible f) := ⟨hirr⟩
  let F := AdjoinRoot f
  let x : F := algebraMap (RatFunc k) F RatFunc.X
  let y : F := AdjoinRoot.root f
  have hsm : ∀ b : Fin 3 → AlgebraicClosure k, b ≠ 0 →
      aeval b G = 0 → ∃ l, aeval b (pderiv l G) ≠ 0 := by
    have hsm' := ((isSmoothPlaneCurve_iff 4 G).mp isSmoothPlaneCurve_picardQuartic_zmod5).2
    intro b hb0 hbe
    rw [MvPolynomial.aeval_def, ← MvPolynomial.eval_map] at hbe
    obtain ⟨l, hl⟩ := hsm' b hb0 hbe
    exact ⟨l, by rwa [MvPolynomial.aeval_def, ← MvPolynomial.eval_map, ← MvPolynomial.pderiv_map]⟩
  have h010 : eval ![0, 1, 0] G = 0 := by simp [G, picardQuartic_def]
  have hsmall : ¬ (((4 + 1 : ℕ) : ℕ∞) < ENat.card k) := by
    have hcard : ENat.card k = 5 := by simp [k, ENat.card_eq_coe_fintype_card, ZMod.card]
    rw [hcard]; norm_num
  have hroot : y ^ 3 = x ^ 4 + 1 := by
    have hr := AdjoinRoot.eval₂_root f
    simp only [f, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hr
    rw [← AdjoinRoot.algebraMap_eq] at hr
    simp only [map_add, map_pow, map_one] at hr
    exact sub_eq_zero.mp hr
  have haevalG : aeval ![x, y, 1] G = 0 := by
    simp only [G, picardQuartic_def, map_sub, map_mul, map_pow, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_pow]
    linear_combination hroot
  have hx : Transcendental k x :=
    (transcendental_algebraMap_iff (FaithfulSMul.algebraMap_injective (RatFunc k) F)).mpr
      RatFunc.transcendental_X
  have hgen_rat : (RatFunc k)⟮y⟯ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ Algebra.adjoin (RatFunc k) {y} :=
      (AdjoinRoot.powerBasis (Irreducible.ne_zero hirr)).adjoin_gen_eq_top ▸ trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
    · rintro w hw; rw [Set.mem_singleton_iff] at hw; subst hw
      exact IntermediateField.mem_adjoin_simple_self _ _
    · intro r; exact IntermediateField.algebraMap_mem _ _
    · intro _ _ _ _ ih1 ih2; exact add_mem ih1 ih2
    · intro _ _ _ _ ih1 ih2; exact mul_mem ih1 ih2
  have hgen : k⟮x, y⟯ = ⊤ := adjoin_pair_eq_top_of_ratFunc_adjoin_eq_top hgen_rat
  have hF : IsFunctionField k F :=
    isFunctionField_of_smooth (isHomogeneous_picardQuartic k) hsm hx hgen haevalG
  -- Step 3: Verify separability, genus `3`, `finrank Ω_F(0) = 3`, and `IsCanonicalAdjoint ... 1 y`.
  have hy_g : aeval ![x, y] (dehomogenize 2 G) = 0 := by rwa [aeval_dehomogenize, insertNth_two]
  have hdehom : dehomogenize 2 G = X 1 ^ 3 - X 0 ^ 4 - 1 := by
    have h0 : dehomogenize (R := k) (2 : Fin 3) (X 0) = X 0 := by simp only [dehomogenize_X]; rfl
    have h1 : dehomogenize (R := k) (2 : Fin 3) (X 1) = X 1 := by simp only [dehomogenize_X]; rfl
    have h2 : dehomogenize (R := k) (2 : Fin 3) (X 2) = 1 := by simp
    simp [G, picardQuartic_def, h0, h1, h2]
  have hpd_ne : aeval ![x, y] (pderiv 1 (dehomogenize 2 G)) ≠ 0 := by
    have hp1 : pderiv 1 (dehomogenize 2 G) = 3 * X 1 ^ 2 := by
      rw [hdehom]; simp [pderiv_X]
    rw [hp1, map_mul, map_pow, aeval_ofNat, aeval_X]
    have h3 : (3 : F) ≠ 0 := by
      rw [← map_ofNat (algebraMap k F) 3, ne_eq, FaithfulSMul.algebraMap_eq_zero_iff]; decide
    have hy0 : y ≠ 0 := fun hy0 ↦ hx ⟨Polynomial.X ^ 4 + 1,
      fun h0 ↦ by have := congrArg (Polynomial.eval (0 : k)) h0; norm_num at this,
      by simpa [hy0] using hroot.symm⟩
    exact mul_ne_zero h3 (pow_ne_zero 2 hy0)
  obtain ⟨hfin, hsep⟩ := finiteDimensional_and_isSeparable_of_aeval_pderiv_one_ne_zero hgen_rat
    hy_g hpd_ne
  have hgenus : genus k F = 3 := by
    rw [genus_eq_of_isHomogeneous (isHomogeneous_picardQuartic k) hsm hx hgen haevalG]
  have hex : IsIntegrallyClosedIn k F :=
    isIntegrallyClosedIn_of_isHomogeneous (isHomogeneous_picardQuartic k) hsm hx hgen haevalG
  have hfinrank : Module.finrank k ↥(weilDifferentialFiltration (0 : Divisor k F)) = 3 := by
    rw [finrank_weilDifferentialFiltration_zero hF hex, hgenus]
  have : Algebra.IsSeparable k⟮x⟯ F := isSeparable_adjoin_algebraMap_X_iff.mpr hsep
  let _ := regularDifferentialBasisOfIsHomogeneous hF (isHomogeneous_picardQuartic k) hsm hx
    hgen haevalG
  refine ⟨h010, hsmall, hF, hgenus, hfinrank, hsep, hfin, ?_⟩
  have hmon : ((Polynomial.Bivariate.equivMvPolynomial k).symm (dehomogenize 2 G)).Monic := by
    have heq : (Polynomial.Bivariate.equivMvPolynomial k).symm (dehomogenize 2 G) =
        Polynomial.X ^ 3 - Polynomial.C (Polynomial.X ^ 4 + 1) := by
      rw [hdehom, map_sub, map_sub, map_pow, map_pow, map_one,
        Polynomial.Bivariate.equivMvPolynomial_symm_X_0,
        Polynomial.Bivariate.equivMvPolynomial_symm_X_1, map_add, map_pow, Polynomial.C_1,
        sub_sub]
    rw [heq]
    exact Polynomial.monic_X_pow_sub_C _ (by decide)
  exact (isCanonicalAdjoint_iff_totalDegree_le_of_isHomogeneous
    (isHomogeneous_picardQuartic k) (by norm_num) hsm hmon hgen_rat haevalG 1).mpr
    ⟨1, by simp, rfl⟩

end Witness

end AlgebraicGeometry.PlaneCurve
