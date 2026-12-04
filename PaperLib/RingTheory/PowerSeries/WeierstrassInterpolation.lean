/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RingTheory.Polynomial.MultiplicityInterpolation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RingTheory.PowerSeries.TateAlgebra
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Division

import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weierstrass Taylor Shifts, Multiplicity Interpolation, and Corank Determinant Divisibility

Over complete ultrametric normed rings and fields, this module combines positive-radius Weierstrass
division (`TauCeti.PowerSeries.IsMulDistinguished.existsUnique_mul_add_eq_subring`) with
Hermite–Lagrange partial fractions (`Polynomial.existsUnique_multiplicityInterpolation`) and matrix
rank normal forms (`Matrix.exists_rank_normal_form`):

1. **Weierstrass point evaluation and iterated Taylor expansion**
   (`PowerSeries.IsRestricted.evalHom`, `PowerSeries.IsRestricted.weierstrassQuotLinear`,
   `PowerSeries.IsRestricted.taylorAt`, `PowerSeries.IsRestricted.norm_coeff_taylorAt_mul_pow_le`):
   for every complete ultrametric normed commutative ring `R` with `‖1‖ = 1`, radius `c > 0`, and
   center `x₀ ∈ R` with `‖x₀‖ ≤ c`, unique Weierstrass division by `X - C x₀` constructs the
   point-evaluation ring homomorphism `evalHom : R⟨X; c⟩ →+* R` and the formal Taylor-shift ring
   homomorphism `taylorAt : R⟨X; c⟩ →+* R⟦T⟧` (`T = X - C x₀`) satisfying the Cauchy–Weierstrass
   coefficient estimate `‖coeff i (taylorAt f)‖ * c ^ i ≤ ‖f‖`.
2. **Weierstrass Hermite–Lagrange multiplicity interpolation**
   (`PowerSeries.IsRestricted.isMulDistinguished_prodRootPow`,
   `PowerSeries.IsRestricted.existsUnique_weierstrassMultiplicityInterpolation`): over a complete
   ultrametric normed field `K`, if `g(X) = ∏_{j ∈ S} (X - r_j)^{m_j}` has pairwise distinct roots
   `r_j` in `{‖x‖ ≤ c}` (`0 < c`) with `m_j ≥ 1`, every `f ∈ K⟨X; c⟩` decomposes uniquely as
   `f = ∑_{j ∈ S} A_j * g_{\hat j} + h * g` with `deg A_j < m_j`, `A_j` matching the degree-`< m_j`
   truncation of `(taylorAt r_j f) * Ring.inverse (taylorAt r_j g_{\hat j}) ∈ K⟦X - r_j⟧`,
   `c^(deg g) * ‖h‖ ≤ ‖f‖`, and `∀ n, ‖coeff n h‖ ≤ 1` whenever `c < 1` and `∀ n, ‖coeff n f‖ ≤ 1`.
3. **Corank determinant divisibility over restricted power series**
   (`Matrix.pow_X_sub_C_dvd_det_of_rows_evalHom_zero`,
   `Matrix.pow_X_sub_C_dvd_det_of_rank_eval_le`): if the specialization `W(u₀)` of a square matrix
   `W` over `K⟨X; c⟩` at `u₀` (`‖u₀‖ ≤ c`) has rank at most `|ι| - m`, then `(X - C u₀)^m` divides
   `W.det` in `K⟨X; c⟩`, and scaling by an anchor `p₀` with `‖p₀‖ = c` preserves the Gauss norm of
   the quotient (`‖q‖ ≤ 1` when `‖W_{i,j}‖ ≤ 1`).

## Main declarations

* `PowerSeries.IsRestricted.constToSubring`, `PowerSeries.IsRestricted.polyToSubring`,
  `PowerSeries.IsRestricted.evalHom`, `PowerSeries.IsRestricted.weierstrassQuotLinear`,
  `PowerSeries.IsRestricted.taylorAt`, `PowerSeries.IsRestricted.norm_coeff_taylorAt_mul_pow_le`.
* `PowerSeries.IsRestricted.isMulDistinguished_prodRootPow`,
  `PowerSeries.IsRestricted.existsUnique_weierstrassMultiplicityInterpolation`.
* `Matrix.pow_X_sub_C_dvd_det_of_rows_evalHom_zero`,
  `Matrix.pow_X_sub_C_dvd_det_of_rank_eval_le`.
-/

public section

open Filter Polynomial Topology
open scoped BigOperators

namespace PowerSeries.IsRestricted

section SubringEmbeddings
variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] (c : ℝ)

/-- Canonical ring embedding `R →+* PowerSeries.IsRestricted.subring c` sending `a ↦ C a`. -/
noncomputable def constToSubring : R →+* PowerSeries.IsRestricted.subring (R := R) c where
  toFun a := ⟨PowerSeries.C a, PowerSeries.isRestricted_C c a⟩
  map_one' := Subtype.ext (map_one PowerSeries.C)
  map_mul' a b := Subtype.ext (map_mul PowerSeries.C a b)
  map_zero' := Subtype.ext (map_zero PowerSeries.C)
  map_add' a b := Subtype.ext (map_add PowerSeries.C a b)

@[simp]
theorem coe_constToSubring (a : R) :
    (constToSubring c a : PowerSeries R) = PowerSeries.C a := by
  rfl

/-- Canonical ring embedding `R[X] →+* PowerSeries.IsRestricted.subring c` sending `P` to
`(P : R⟦X⟧)`. -/
noncomputable def polyToSubring :
    Polynomial R →+* PowerSeries.IsRestricted.subring (R := R) c where
  toFun P := ⟨(P : PowerSeries R), TauCeti.PowerSeries.isRestricted_polynomial P⟩
  map_one' := Subtype.ext Polynomial.coe_one
  map_mul' P Q := Subtype.ext (Polynomial.coe_mul P Q)
  map_zero' := Subtype.ext Polynomial.coe_zero
  map_add' P Q := Subtype.ext (Polynomial.coe_add P Q)

@[simp]
theorem coe_polyToSubring (P : Polynomial R) :
    (polyToSubring c P : PowerSeries R) = (P : PowerSeries R) := by
  rfl

theorem polyToSubring_C (a : R) :
    polyToSubring c (Polynomial.C a) = constToSubring c a :=
  Subtype.ext (Polynomial.coe_C a)

end SubringEmbeddings

section EvalAndTaylor
variable {R : Type*} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]

omit [CompleteSpace R] in
private lemma isMulDistinguished_poly_X_sub_C {c : ℝ} (hc : 0 < c) {x₀ : R} (hx₀ : ‖x₀‖ ≤ c) :
    TauCeti.PowerSeries.IsMulDistinguished c 1
      ((polyToSubring c (Polynomial.X - Polynomial.C x₀) :
        PowerSeries.IsRestricted.subring (R := R) c) : PowerSeries R) := by
  have hcoe : ((polyToSubring c (Polynomial.X - Polynomial.C x₀) :
      PowerSeries.IsRestricted.subring (R := R) c) : PowerSeries R) =
      PowerSeries.X - PowerSeries.C x₀ := by
    rw [coe_polyToSubring, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C]
  rw [hcoe]
  exact TauCeti.PowerSeries.isMulDistinguished_X_sub_C hc hx₀

omit [NormOneClass R] [CompleteSpace R] in
private lemma eq_constToSubring_of_coeff_ge_one_zero {c : ℝ}
    {r : PowerSeries.IsRestricted.subring (R := R) c}
    (hr : ∀ m, 1 ≤ m → (r : PowerSeries R).coeff m = 0) :
    r = constToSubring c ((r : PowerSeries R).coeff 0) := by
  refine Subtype.ext (PowerSeries.ext fun m ↦ ?_)
  rcases eq_or_ne m 0 with rfl | hm
  · rw [coe_constToSubring, PowerSeries.coeff_C, ite_eq_left rfl]
  · rw [hr m (Nat.pos_of_ne_zero hm), coe_constToSubring, PowerSeries.coeff_C, ite_eq_right hm]

variable {c : ℝ} (hc : 0 < c) {x₀ : R} (hx₀ : ‖x₀‖ ≤ c)
include hc hx₀

/-- Weierstrass linear quotient `(f - f(x₀)) / (X - C x₀)` in
`PowerSeries.IsRestricted.subring c`. -/
noncomputable def weierstrassQuotLinear
    (f : PowerSeries.IsRestricted.subring (R := R) c) :
    PowerSeries.IsRestricted.subring (R := R) c :=
  (Classical.choose
    ((isMulDistinguished_poly_X_sub_C hc hx₀).existsUnique_mul_add_eq_subring hc f)).1

/-- Point evaluation value `f(x₀) ∈ R` obtained as the constant remainder of Weierstrass division by
`X - C x₀` in `PowerSeries.IsRestricted.subring c`. -/
noncomputable def weierstrassEvalFun
    (f : PowerSeries.IsRestricted.subring (R := R) c) : R :=
  (((Classical.choose
    ((isMulDistinguished_poly_X_sub_C hc hx₀).existsUnique_mul_add_eq_subring hc f)).2 :
      PowerSeries.IsRestricted.subring (R := R) c) : PowerSeries R).coeff 0

/-- Fundamental Weierstrass linear decomposition
`weierstrassQuotLinear f * (X - C x₀) + C (weierstrassEvalFun f) = f`. -/
theorem weierstrassQuotLinear_mul_add_const
    (f : PowerSeries.IsRestricted.subring (R := R) c) :
    weierstrassQuotLinear hc hx₀ f * polyToSubring c (Polynomial.X - Polynomial.C x₀) +
      constToSubring c (weierstrassEvalFun hc hx₀ f) = f := by
  have hspec := (Classical.choose_spec
    ((isMulDistinguished_poly_X_sub_C hc hx₀).existsUnique_mul_add_eq_subring hc f)).1
  have hr_eq := eq_constToSubring_of_coeff_ge_one_zero hspec.1
  unfold weierstrassQuotLinear weierstrassEvalFun
  rw [← hr_eq]
  exact hspec.2

/-- Uniqueness of the Weierstrass linear decomposition `q * (X - C x₀) + C a = f`. -/
theorem eq_weierstrassQuotLinear_and_eval_of_eq
    {f q : PowerSeries.IsRestricted.subring (R := R) c} {a : R}
    (heq : q * polyToSubring c (Polynomial.X - Polynomial.C x₀) + constToSubring c a = f) :
    q = weierstrassQuotLinear hc hx₀ f ∧ a = weierstrassEvalFun hc hx₀ f := by
  have huniq := (Classical.choose_spec
    ((isMulDistinguished_poly_X_sub_C hc hx₀).existsUnique_mul_add_eq_subring hc f)).2
  have hpair : (q, constToSubring c a) =
      Classical.choose
        ((isMulDistinguished_poly_X_sub_C hc hx₀).existsUnique_mul_add_eq_subring hc f) := by
    refine huniq (q, constToSubring c a) ⟨fun m hm ↦ ?_, heq⟩
    rw [coe_constToSubring, PowerSeries.coeff_C, ite_eq_right (by omega)]
  have hq : q = weierstrassQuotLinear hc hx₀ f := congrArg Prod.fst hpair
  have hr : constToSubring c a =
      (Classical.choose
        ((isMulDistinguished_poly_X_sub_C hc hx₀).existsUnique_mul_add_eq_subring hc f)).2 :=
    congrArg Prod.snd hpair
  refine ⟨hq, ?_⟩
  have hc0 := congrArg (fun u : PowerSeries.IsRestricted.subring (R := R) c ↦
    (u : PowerSeries R).coeff 0) hr
  simpa [weierstrassEvalFun] using hc0

/-- Canonical point-evaluation ring homomorphism `evalHom hc hx₀ : R⟨X; c⟩ →+* R` at `x₀ ∈ R` with
`‖x₀‖ ≤ c`. -/
noncomputable def evalHom : PowerSeries.IsRestricted.subring (R := R) c →+* R where
  toFun := weierstrassEvalFun hc hx₀
  map_one' := by
    refine ((eq_weierstrassQuotLinear_and_eval_of_eq hc hx₀ (q := 0) (a := 1) ?_).2).symm
    simp
  map_mul' f g := by
    have hf := weierstrassQuotLinear_mul_add_const hc hx₀ f
    have hg := weierstrassQuotLinear_mul_add_const hc hx₀ g
    set qf := weierstrassQuotLinear hc hx₀ f
    set qg := weierstrassQuotLinear hc hx₀ g
    set af := weierstrassEvalFun hc hx₀ f
    set ag := weierstrassEvalFun hc hx₀ g
    set L := polyToSubring c (Polynomial.X - Polynomial.C x₀)
    have hprod : (qf * g + constToSubring c af * qg) * L + constToSubring c (af * ag) = f * g := by
      rw [map_mul]
      calc
        (qf * g + constToSubring c af * qg) * L + constToSubring c af * constToSubring c ag
          = qf * L * g + constToSubring c af * (qg * L + constToSubring c ag) := by ring
        _ = qf * L * g + constToSubring c af * g := by rw [hg]
        _ = (qf * L + constToSubring c af) * g := by ring
        _ = f * g := by rw [hf]
    exact ((eq_weierstrassQuotLinear_and_eval_of_eq hc hx₀ hprod).2).symm
  map_zero' := by
    refine ((eq_weierstrassQuotLinear_and_eval_of_eq hc hx₀ (q := 0) (a := 0) ?_).2).symm
    simp
  map_add' f g := by
    have hf := weierstrassQuotLinear_mul_add_const hc hx₀ f
    have hg := weierstrassQuotLinear_mul_add_const hc hx₀ g
    have hsum : (weierstrassQuotLinear hc hx₀ f + weierstrassQuotLinear hc hx₀ g) *
        polyToSubring c (Polynomial.X - Polynomial.C x₀) +
        constToSubring c (weierstrassEvalFun hc hx₀ f + weierstrassEvalFun hc hx₀ g) = f + g := by
      rw [map_add]
      linear_combination hf + hg
    exact ((eq_weierstrassQuotLinear_and_eval_of_eq hc hx₀ hsum).2).symm

theorem evalHom_def (f : PowerSeries.IsRestricted.subring (R := R) c) :
    evalHom hc hx₀ f = weierstrassEvalFun hc hx₀ f := by
  rfl

/-- Weierstrass division equation rewritten with `evalHom`. -/
theorem weierstrassQuotLinear_spec (f : PowerSeries.IsRestricted.subring (R := R) c) :
    weierstrassQuotLinear hc hx₀ f * polyToSubring c (Polynomial.X - Polynomial.C x₀) +
      constToSubring c (evalHom hc hx₀ f) = f :=
  weierstrassQuotLinear_mul_add_const hc hx₀ f

@[simp]
theorem evalHom_constToSubring (a : R) :
    evalHom hc hx₀ (constToSubring c a) = a := by
  refine ((eq_weierstrassQuotLinear_and_eval_of_eq hc hx₀ (q := 0) (a := a) ?_).2).symm
  simp

@[simp]
theorem weierstrassQuotLinear_constToSubring (a : R) :
    weierstrassQuotLinear hc hx₀ (constToSubring c a) = 0 := by
  refine ((eq_weierstrassQuotLinear_and_eval_of_eq hc hx₀ (q := 0) (a := a) ?_).1).symm
  simp

/-- `evalHom hc hx₀` agrees with `Polynomial.eval x₀` on embedded polynomials. -/
@[simp]
theorem evalHom_polyToSubring (P : Polynomial R) :
    evalHom hc hx₀ (polyToSubring c P) = P.eval x₀ := by
  have hdiv := Polynomial.modByMonic_add_div P (Polynomial.X - Polynomial.C x₀)
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hdiv
  have hsub : polyToSubring c (P /ₘ (Polynomial.X - Polynomial.C x₀)) *
      polyToSubring c (Polynomial.X - Polynomial.C x₀) +
      constToSubring c (P.eval x₀) = polyToSubring c P := by
    rw [← polyToSubring_C, ← map_mul, ← map_add]
    congr 1
    linear_combination hdiv
  exact ((eq_weierstrassQuotLinear_and_eval_of_eq hc hx₀ hsub).2).symm

theorem weierstrassQuotLinear_add (f g : PowerSeries.IsRestricted.subring (R := R) c) :
    weierstrassQuotLinear hc hx₀ (f + g) =
      weierstrassQuotLinear hc hx₀ f + weierstrassQuotLinear hc hx₀ g := by
  have hf := weierstrassQuotLinear_spec hc hx₀ f
  have hg := weierstrassQuotLinear_spec hc hx₀ g
  have hsum : (weierstrassQuotLinear hc hx₀ f + weierstrassQuotLinear hc hx₀ g) *
      polyToSubring c (Polynomial.X - Polynomial.C x₀) +
      constToSubring c (evalHom hc hx₀ f + evalHom hc hx₀ g) = f + g := by
    rw [map_add]
    linear_combination hf + hg
  exact ((eq_weierstrassQuotLinear_and_eval_of_eq hc hx₀ hsum).1).symm

theorem weierstrassQuotLinear_mul (f g : PowerSeries.IsRestricted.subring (R := R) c) :
    weierstrassQuotLinear hc hx₀ (f * g) =
      weierstrassQuotLinear hc hx₀ f * g +
        constToSubring c (evalHom hc hx₀ f) * weierstrassQuotLinear hc hx₀ g := by
  have hf := weierstrassQuotLinear_spec hc hx₀ f
  have hg := weierstrassQuotLinear_spec hc hx₀ g
  set L := polyToSubring c (Polynomial.X - Polynomial.C x₀)
  have hprod : (weierstrassQuotLinear hc hx₀ f * g +
      constToSubring c (evalHom hc hx₀ f) * weierstrassQuotLinear hc hx₀ g) * L +
      constToSubring c (evalHom hc hx₀ f * evalHom hc hx₀ g) = f * g := by
    rw [map_mul]
    calc
      (weierstrassQuotLinear hc hx₀ f * g +
          constToSubring c (evalHom hc hx₀ f) * weierstrassQuotLinear hc hx₀ g) * L +
          constToSubring c (evalHom hc hx₀ f) * constToSubring c (evalHom hc hx₀ g)
        = weierstrassQuotLinear hc hx₀ f * L * g +
            constToSubring c (evalHom hc hx₀ f) *
              (weierstrassQuotLinear hc hx₀ g * L + constToSubring c (evalHom hc hx₀ g)) := by ring
      _ = weierstrassQuotLinear hc hx₀ f * L * g +
            constToSubring c (evalHom hc hx₀ f) * g := by rw [hg]
      _ = (weierstrassQuotLinear hc hx₀ f * L + constToSubring c (evalHom hc hx₀ f)) * g := by ring
      _ = f * g := by rw [hf]
  exact ((eq_weierstrassQuotLinear_and_eval_of_eq hc hx₀ hprod).1).symm

/-- `f ∈ R⟨X; c⟩` is divisible by `X - C x₀` if and only if `evalHom hc hx₀ f = 0`. -/
theorem dvd_X_sub_C_iff_evalHom_eq_zero (f : PowerSeries.IsRestricted.subring (R := R) c) :
    polyToSubring c (Polynomial.X - Polynomial.C x₀) ∣ f ↔ evalHom hc hx₀ f = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [map_mul, evalHom_polyToSubring]
    simp
  · intro h0
    refine ⟨weierstrassQuotLinear hc hx₀ f, ?_⟩
    have h := weierstrassQuotLinear_spec hc hx₀ f
    rw [h0, map_zero, add_zero, mul_comm] at h
    exact h.symm

private lemma iter_weierstrassQuotLinear_zero (i : ℕ) :
    (weierstrassQuotLinear hc hx₀)^[i] 0 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    simpa using weierstrassQuotLinear_constToSubring hc hx₀ (0 : R)

private lemma iter_weierstrassQuotLinear_add (i : ℕ)
    (f g : PowerSeries.IsRestricted.subring (R := R) c) :
    (weierstrassQuotLinear hc hx₀)^[i] (f + g) =
      (weierstrassQuotLinear hc hx₀)^[i] f + (weierstrassQuotLinear hc hx₀)^[i] g := by
  induction i generalizing f g with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, weierstrassQuotLinear_add]

private lemma iter_weierstrassQuotLinear_const_mul (i : ℕ) (a : R)
    (g : PowerSeries.IsRestricted.subring (R := R) c) :
    (weierstrassQuotLinear hc hx₀)^[i] (constToSubring c a * g) =
      constToSubring c a * (weierstrassQuotLinear hc hx₀)^[i] g := by
  induction i generalizing g with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      weierstrassQuotLinear_mul, weierstrassQuotLinear_constToSubring, zero_mul, zero_add,
      evalHom_constToSubring]

private lemma evalHom_iter_mul (i : ℕ)
    (f g : PowerSeries.IsRestricted.subring (R := R) c) :
    evalHom hc hx₀ ((weierstrassQuotLinear hc hx₀)^[i] (f * g)) =
      ∑ uv ∈ Finset.antidiagonal i,
        evalHom hc hx₀ ((weierstrassQuotLinear hc hx₀)^[uv.1] f) *
          evalHom hc hx₀ ((weierstrassQuotLinear hc hx₀)^[uv.2] g) := by
  induction i generalizing f g with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, weierstrassQuotLinear_mul,
      iter_weierstrassQuotLinear_add, map_add, iter_weierstrassQuotLinear_const_mul, map_mul,
      evalHom_constToSubring, ih (weierstrassQuotLinear hc hx₀ f) g,
      Finset.Nat.sum_antidiagonal_succ]
    simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply]
    ring

/-- Formal Taylor expansion ring homomorphism `taylorAt hc hx₀ : R⟨X; c⟩ →+* R⟦T⟧` centered at
`x₀` (`‖x₀‖ ≤ c`), mapping `X - C x₀` to `T = PowerSeries.X`. -/
noncomputable def taylorAt :
    PowerSeries.IsRestricted.subring (R := R) c →+* PowerSeries R where
  toFun f := PowerSeries.mk fun i ↦ evalHom hc hx₀ ((weierstrassQuotLinear hc hx₀)^[i] f)
  map_one' := by
    refine PowerSeries.ext fun i ↦ ?_
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rcases i with _ | i
    · simp
    · rw [Function.iterate_succ_apply]
      have h1 : (1 : PowerSeries.IsRestricted.subring (R := R) c) = constToSubring c 1 :=
        (map_one _).symm
      rw [h1, weierstrassQuotLinear_constToSubring, iter_weierstrassQuotLinear_zero, map_zero,
        ite_eq_right (Nat.succ_ne_zero i)]
  map_mul' f g := by
    refine PowerSeries.ext fun i ↦ ?_
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, evalHom_iter_mul]
    refine Finset.sum_congr rfl fun uv _ ↦ ?_
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  map_zero' := by
    refine PowerSeries.ext fun i ↦ ?_
    rw [PowerSeries.coeff_mk, iter_weierstrassQuotLinear_zero, map_zero, map_zero]
  map_add' f g := by
    refine PowerSeries.ext fun i ↦ ?_
    rw [PowerSeries.coeff_mk, iter_weierstrassQuotLinear_add, map_add, map_add,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk]

theorem coeff_taylorAt (f : PowerSeries.IsRestricted.subring (R := R) c) (i : ℕ) :
    PowerSeries.coeff i (taylorAt hc hx₀ f) =
      evalHom hc hx₀ ((weierstrassQuotLinear hc hx₀)^[i] f) := by
  dsimp [taylorAt]
  rw [PowerSeries.coeff_mk]

@[simp]
theorem coeff_zero_taylorAt (f : PowerSeries.IsRestricted.subring (R := R) c) :
    PowerSeries.coeff 0 (taylorAt hc hx₀ f) = evalHom hc hx₀ f := by
  rw [coeff_taylorAt, Function.iterate_zero_apply]

@[simp]
theorem constantCoeff_taylorAt (f : PowerSeries.IsRestricted.subring (R := R) c) :
    PowerSeries.constantCoeff (taylorAt hc hx₀ f) = evalHom hc hx₀ f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_taylorAt]

@[simp]
theorem taylorAt_constToSubring (a : R) :
    taylorAt hc hx₀ (constToSubring c a) = PowerSeries.C a := by
  refine PowerSeries.ext fun i ↦ ?_
  rw [coeff_taylorAt, PowerSeries.coeff_C]
  rcases i with _ | i
  · simp
  · rw [Function.iterate_succ_apply, weierstrassQuotLinear_constToSubring,
      iter_weierstrassQuotLinear_zero, map_zero, ite_eq_right (Nat.succ_ne_zero i)]

/-- `taylorAt hc hx₀` sends `X - C x₀` to the formal variable `PowerSeries.X`. -/
theorem taylorAt_polyToSubring_X_sub_C :
    taylorAt hc hx₀ (polyToSubring c (Polynomial.X - Polynomial.C x₀)) = PowerSeries.X := by
  set L := polyToSubring c (Polynomial.X - Polynomial.C x₀)
  have h1 : 1 * L + constToSubring c 0 = L := by simp
  obtain ⟨hqL, heL⟩ := eq_weierstrassQuotLinear_and_eval_of_eq hc hx₀ h1
  refine PowerSeries.ext fun i ↦ ?_
  rw [coeff_taylorAt, PowerSeries.coeff_X]
  rcases i with _ | i
  · simp [← heL, evalHom_def]
  · rcases i with _ | i
    · simp [← hqL]
    · rw [Function.iterate_succ_apply, ← hqL]
      have hconst : (1 : PowerSeries.IsRestricted.subring (R := R) c) = constToSubring c 1 :=
        (map_one _).symm
      rw [hconst, Function.iterate_succ_apply, weierstrassQuotLinear_constToSubring,
        iter_weierstrassQuotLinear_zero, map_zero, ite_eq_right (by omega)]

/-- Iterated Weierstrass Taylor expansion of `f` up to order `N` inside `R⟨X; c⟩`:
`f = ∑_{i < N} C a_i * (X - C x₀)^i + (weierstrassQuotLinear^[N] f) * (X - C x₀)^N`. -/
theorem eq_sum_taylorAt_add_pow_mul (f : PowerSeries.IsRestricted.subring (R := R) c) (N : ℕ) :
    f = (∑ i ∈ Finset.range N,
          constToSubring c (PowerSeries.coeff i (taylorAt hc hx₀ f)) *
            polyToSubring c (Polynomial.X - Polynomial.C x₀) ^ i) +
        ((weierstrassQuotLinear hc hx₀)^[N] f) *
          polyToSubring c (Polynomial.X - Polynomial.C x₀) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, coeff_taylorAt, Function.iterate_succ_apply']
    have hstep := weierstrassQuotLinear_spec hc hx₀ ((weierstrassQuotLinear hc hx₀)^[N] f)
    set L := polyToSubring c (Polynomial.X - Polynomial.C x₀)
    set qN := (weierstrassQuotLinear hc hx₀)^[N] f
    calc
      f = (∑ i ∈ Finset.range N,
            constToSubring c (PowerSeries.coeff i (taylorAt hc hx₀ f)) * L ^ i) + qN * L ^ N := ih
      _ = (∑ i ∈ Finset.range N,
            constToSubring c (PowerSeries.coeff i (taylorAt hc hx₀ f)) * L ^ i) +
            (weierstrassQuotLinear hc hx₀ qN * L + constToSubring c (evalHom hc hx₀ qN)) *
              L ^ N := by rw [hstep]
      _ = (∑ i ∈ Finset.range N,
            constToSubring c (PowerSeries.coeff i (taylorAt hc hx₀ f)) * L ^ i +
            constToSubring c (evalHom hc hx₀ qN) * L ^ N) +
            weierstrassQuotLinear hc hx₀ qN * L ^ (N + 1) := by
          rw [pow_succ']
          ring

/-- Cauchy–Weierstrass norm estimate for `taylorAt`: when `[Fact (0 < c)]`, every Taylor coefficient
satisfies `‖coeff i (taylorAt hc hx₀ f)‖ * c ^ i ≤ ‖f‖`. -/
theorem norm_coeff_taylorAt_mul_pow_le [Fact (0 < c)]
    (f : PowerSeries.IsRestricted.subring (R := R) c) (i : ℕ) :
    ‖PowerSeries.coeff i (taylorAt hc hx₀ f)‖ * c ^ i ≤ ‖f‖ := by
  have hstep_norm : ∀ g : PowerSeries.IsRestricted.subring (R := R) c,
      max (c * ‖weierstrassQuotLinear hc hx₀ g‖) ‖evalHom hc hx₀ g‖ = ‖g‖ := by
    intro g
    have hspec := congrArg (fun u : PowerSeries.IsRestricted.subring (R := R) c ↦
      (u : PowerSeries R)) (weierstrassQuotLinear_spec hc hx₀ g)
    have hmd := isMulDistinguished_poly_X_sub_C (R := R) hc hx₀
    have hL_gn : ((polyToSubring c (Polynomial.X - Polynomial.C x₀) :
        PowerSeries.IsRestricted.subring (R := R) c) : PowerSeries R).gaussNorm norm c = c := by
      rw [← hmd.norm_coeff_mul_pow_eq, coe_polyToSubring]
      simp
    have hr_deg : ∀ m, 1 ≤ m →
        ((constToSubring c (evalHom hc hx₀ g) :
          PowerSeries.IsRestricted.subring (R := R) c) : PowerSeries R).coeff m = 0 := by
      intro m hm
      rw [coe_constToSubring, PowerSeries.coeff_C, ite_eq_right (by omega)]
    have hmax := hmd.gaussNorm_mul_add_eq_max hc (weierstrassQuotLinear hc hx₀ g).2 hr_deg
    have hmul_comm : ((polyToSubring c (Polynomial.X - Polynomial.C x₀) :
        PowerSeries.IsRestricted.subring (R := R) c) : PowerSeries R) *
        (weierstrassQuotLinear hc hx₀ g : PowerSeries R) =
        (weierstrassQuotLinear hc hx₀ g : PowerSeries R) *
        ((polyToSubring c (Polynomial.X - Polynomial.C x₀) :
          PowerSeries.IsRestricted.subring (R := R) c) : PowerSeries R) := mul_comm _ _
    rw [hmul_comm, hL_gn] at hmax
    have hconst_norm : ((constToSubring c (evalHom hc hx₀ g) :
        PowerSeries.IsRestricted.subring (R := R) c) : PowerSeries R).gaussNorm norm c =
        ‖evalHom hc hx₀ g‖ := by
      rw [← TauCeti.PowerSeries.norm_eq_gaussNorm]
      exact TauCeti.PowerSeries.norm_C (c := c) (evalHom hc hx₀ g)
    rw [hconst_norm, ← TauCeti.PowerSeries.norm_eq_gaussNorm (weierstrassQuotLinear hc hx₀ g)]
      at hmax
    have hcoe_add : (((weierstrassQuotLinear hc hx₀ g *
        polyToSubring c (Polynomial.X - Polynomial.C x₀) +
        constToSubring c (evalHom hc hx₀ g) :
        PowerSeries.IsRestricted.subring (R := R) c) : PowerSeries R)) =
        (weierstrassQuotLinear hc hx₀ g : PowerSeries R) *
          ((polyToSubring c (Polynomial.X - Polynomial.C x₀) :
            PowerSeries.IsRestricted.subring (R := R) c) : PowerSeries R) +
          ((constToSubring c (evalHom hc hx₀ g) :
            PowerSeries.IsRestricted.subring (R := R) c) : PowerSeries R) := rfl
    rw [← hcoe_add, hspec, ← TauCeti.PowerSeries.norm_eq_gaussNorm g] at hmax
    exact hmax.symm
  have hiter : ∀ k : ℕ, ‖(weierstrassQuotLinear hc hx₀)^[k] f‖ * c ^ k ≤ ‖f‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ', ← mul_assoc]
      have hle : c * ‖weierstrassQuotLinear hc hx₀ ((weierstrassQuotLinear hc hx₀)^[k] f)‖ ≤
          ‖(weierstrassQuotLinear hc hx₀)^[k] f‖ := by
        rw [← hstep_norm ((weierstrassQuotLinear hc hx₀)^[k] f)]
        exact le_max_left _ _
      calc
        ‖weierstrassQuotLinear hc hx₀ ((weierstrassQuotLinear hc hx₀)^[k] f)‖ * c * c ^ k
          = (c * ‖weierstrassQuotLinear hc hx₀ ((weierstrassQuotLinear hc hx₀)^[k] f)‖) * c ^ k :=
            by ring
        _ ≤ ‖(weierstrassQuotLinear hc hx₀)^[k] f‖ * c ^ k :=
            mul_le_mul_of_nonneg_right hle (pow_nonneg hc.le k)
        _ ≤ ‖f‖ := ih
  rw [coeff_taylorAt]
  have heval : ‖evalHom hc hx₀ ((weierstrassQuotLinear hc hx₀)^[i] f)‖ ≤
      ‖(weierstrassQuotLinear hc hx₀)^[i] f‖ := by
    rw [← hstep_norm ((weierstrassQuotLinear hc hx₀)^[i] f)]
    exact le_max_right _ _
  exact (mul_le_mul_of_nonneg_right heval (pow_nonneg hc.le i)).trans (hiter i)

end EvalAndTaylor

section WeierstrassMultiplicityInterpolation

/-- Multiplicative distinguishedness of `Polynomial.prodRootPow s r m` of degree `∑ i ∈ s, m i` at
radius `c > 0` whenever every root `r i` (`i ∈ s`) satisfies `‖r i‖ ≤ c`. -/
theorem isMulDistinguished_prodRootPow {K ι : Type*} [NormedField K] [IsUltrametricDist K]
    {c : ℝ} (hc : 0 < c) (s : Finset ι) (r : ι → K) (m : ι → ℕ)
    (hr_norm : ∀ i ∈ s, ‖r i‖ ≤ c) :
    TauCeti.PowerSeries.IsMulDistinguished c (∑ i ∈ s, m i)
      ((Polynomial.prodRootPow s r m : Polynomial K) : PowerSeries K) ∧
      ((Polynomial.prodRootPow s r m : Polynomial K) : PowerSeries K).gaussNorm norm c =
        c ^ (∑ i ∈ s, m i) := by
  classical
  have hpow : ∀ (b : K) (hb : ‖b‖ ≤ c) (k : ℕ),
      TauCeti.PowerSeries.IsMulDistinguished c k
        (((Polynomial.X - Polynomial.C b) ^ k : Polynomial K) : PowerSeries K) ∧
        (((Polynomial.X - Polynomial.C b) ^ k : Polynomial K) : PowerSeries K).gaussNorm norm c =
          c ^ k := by
    intro b hb k
    induction k with
    | zero =>
      simp only [pow_zero, Polynomial.coe_one]
      have h1 : (1 : PowerSeries K) = PowerSeries.monomial 0 (1 : K) :=
        (map_one PowerSeries.C).symm.trans (PowerSeries.monomial_zero_eq_C_apply (1 : K)).symm
      rw [h1]
      have hmd := TauCeti.PowerSeries.isMulDistinguished_monomial (R := K) hc
        TauCeti.isNormMulUnit_one 0
      refine ⟨hmd, ?_⟩
      rw [← hmd.norm_coeff_mul_pow_eq]
      simp
    | succ k ih =>
      rcases ih with ⟨ih_md, ih_gn⟩
      have hlin : TauCeti.PowerSeries.IsMulDistinguished c 1
          ((Polynomial.X - Polynomial.C b : Polynomial K) : PowerSeries K) := by
        rw [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C]
        exact TauCeti.PowerSeries.isMulDistinguished_X_sub_C hc hb
      have hlin_gn : ((Polynomial.X - Polynomial.C b : Polynomial K) : PowerSeries K).gaussNorm
          norm c = c := by
        rw [← hlin.norm_coeff_mul_pow_eq]
        simp
      have hmul_pow : (Polynomial.X - Polynomial.C b : Polynomial K) *
          (Polynomial.X - Polynomial.C b) ^ k = (Polynomial.X - Polynomial.C b) ^ (k + 1) :=
        (pow_succ' _ _).symm
      rw [← hmul_pow, Polynomial.coe_mul]
      have hdist := hlin.isDistinguished_mul ih_md.toIsDistinguished hc
      rw [Nat.one_add] at hdist
      have hmon : (((Polynomial.X - Polynomial.C b) ^ (k + 1) : Polynomial K)).Monic :=
        (Polynomial.monic_X_sub_C b).pow (k + 1)
      have hdeg : (((Polynomial.X - Polynomial.C b) ^ (k + 1) : Polynomial K)).natDegree = k + 1 :=
        by rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have hcoeff1 : (((Polynomial.X - Polynomial.C b : Polynomial K) : PowerSeries K) *
          (((Polynomial.X - Polynomial.C b) ^ k : Polynomial K) : PowerSeries K)).coeff (k + 1) =
          1 := by
        rw [← Polynomial.coe_mul, hmul_pow, Polynomial.coeff_coe]
        have hlead : (((Polynomial.X - Polynomial.C b) ^ (k + 1) : Polynomial K)).leadingCoeff =
            1 := hmon.leadingCoeff
        rwa [Polynomial.leadingCoeff, hdeg] at hlead
      refine ⟨⟨hdist, by rw [hcoeff1]; exact TauCeti.isNormMulUnit_one⟩, ?_⟩
      rw [hlin.gaussNorm_mul hc (TauCeti.PowerSeries.isRestricted_polynomial _), hlin_gn, ih_gn,
        pow_succ']
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Polynomial.prodRootPow_empty, Polynomial.coe_one, pow_zero]
    have h1 : (1 : PowerSeries K) = PowerSeries.monomial 0 (1 : K) :=
      (map_one PowerSeries.C).symm.trans (PowerSeries.monomial_zero_eq_C_apply (1 : K)).symm
    rw [h1]
    have hmd := TauCeti.PowerSeries.isMulDistinguished_monomial (R := K) hc
      TauCeti.isNormMulUnit_one 0
    refine ⟨hmd, ?_⟩
    rw [← hmd.norm_coeff_mul_pow_eq]
    simp
  | @insert a s has ih =>
    have hrs : ∀ i ∈ s, ‖r i‖ ≤ c := fun i hi ↦ hr_norm i (Finset.mem_insert_of_mem hi)
    obtain ⟨ih_md, ih_gn⟩ := ih hrs
    obtain ⟨ha_md, ha_gn⟩ := hpow (r a) (hr_norm a (Finset.mem_insert_self a s)) (m a)
    have hprod_ins : Polynomial.prodRootPow (insert a s) r m =
        (Polynomial.X - Polynomial.C (r a)) ^ m a * Polynomial.prodRootPow s r m := by
      rw [Polynomial.prodRootPow_eq, Polynomial.prodRootPow_eq, Finset.prod_insert has]
    rw [Finset.sum_insert has, hprod_ins, Polynomial.coe_mul]
    have hdist := ha_md.isDistinguished_mul ih_md.toIsDistinguished hc
    have hmon := Polynomial.monic_prodRootPow (insert a s) r m
    have hdeg := Polynomial.natDegree_prodRootPow (insert a s) r m
    rw [Finset.sum_insert has] at hdeg
    have hcoeff1 : ((((Polynomial.X - Polynomial.C (r a)) ^ m a : Polynomial K) : PowerSeries K) *
        ((Polynomial.prodRootPow s r m : Polynomial K) : PowerSeries K)).coeff
          (m a + ∑ i ∈ s, m i) = 1 := by
      rw [← Polynomial.coe_mul, ← hprod_ins, Polynomial.coeff_coe]
      conv_lhs => rw [← hdeg]
      exact hmon.leadingCoeff
    refine ⟨⟨hdist, by rw [hcoeff1]; exact TauCeti.isNormMulUnit_one⟩, ?_⟩
    rw [ha_md.gaussNorm_mul hc (TauCeti.PowerSeries.isRestricted_polynomial _), ha_gn, ih_gn,
      pow_add]

/-- **Weierstrass Hermite–Lagrange multiplicity interpolation**: over a complete ultrametric normed
field `K` at radius `c > 0`, let `g = prodRootPow S r m` have pairwise distinct roots `r j`
(`j ∈ S`) satisfying `‖r j‖ ≤ c` and positive multiplicities `m j > 0`. Then for every
`f ∈ PowerSeries.IsRestricted.subring c`:
1. `taylorAt hc (hr_norm j hj) (polyToSubring c (lagrangeHatFactor S r m j))` is a unit in `K⟦T⟧`;
2. setting `A_j(X) = ∑_{i < m_j} C a_{j,i} (X - C (r_j))^i` where `∑_{i ≥ 0} a_{j,i} T^i` is the
   quotient `(taylorAt (r_j) f) * Ring.inverse (taylorAt (r_j) g_{\hat j})` in `K⟦T⟧`, there exists
   a unique `h ∈ PowerSeries.IsRestricted.subring c` such that
   `f = ∑_{j ∈ S} polyToSubring c (A_j * g_{\hat j}) + h * polyToSubring c g`;
3. `c ^ (∑_{j ∈ S} m_j) * ‖h‖ ≤ ‖f‖` (so `‖f‖ ≤ M` implies `‖h‖ ≤ c^(-deg g) * M`);
4. if `c < 1` and `∀ n, ‖(f : K⟦X⟧).coeff n‖ ≤ 1` (`f ∈ 𝒪_K⟦X⟧`), then
   `∀ n, ‖(h : K⟦X⟧).coeff n‖ ≤ 1` (`h ∈ 𝒪_K⟦X⟧`). -/
theorem existsUnique_weierstrassMultiplicityInterpolation
    {K ι : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [DecidableEq ι]
    {c : ℝ} [Fact (0 < c)] (S : Finset ι) (r : ι → K) (m : ι → ℕ)
    (hr_inj : Set.InjOn r (S : Set ι)) (hr_norm : ∀ j ∈ S, ‖r j‖ ≤ c)
    (hm_pos : ∀ j ∈ S, 0 < m j)
    (f : PowerSeries.IsRestricted.subring (R := K) c) :
    let hc : 0 < c := Fact.out
    (∀ j (hj : j ∈ S),
      IsUnit (taylorAt hc (hr_norm j hj)
        (polyToSubring c (Polynomial.lagrangeHatFactor S r m j)))) ∧
    ∃! h : PowerSeries.IsRestricted.subring (R := K) c,
      f = (∑ j ∈ S.attach,
            polyToSubring c
              ((∑ i ∈ Finset.range (m j.1),
                Polynomial.C
                  (PowerSeries.coeff i
                    (taylorAt hc (hr_norm j.1 j.2) f *
                      Ring.inverse (taylorAt hc (hr_norm j.1 j.2)
                        (polyToSubring c (Polynomial.lagrangeHatFactor S r m j.1))))) *
                  (Polynomial.X - Polynomial.C (r j.1)) ^ i) *
                Polynomial.lagrangeHatFactor S r m j.1)) +
          h * polyToSubring c (Polynomial.prodRootPow S r m) ∧
      c ^ (∑ j ∈ S, m j) * ‖h‖ ≤ ‖f‖ ∧
      (c < 1 → (∀ n : ℕ, ‖(f : PowerSeries K).coeff n‖ ≤ 1) →
        ∀ n : ℕ, ‖(h : PowerSeries K).coeff n‖ ≤ 1) := by
  intro hc
  have hhat_unit : ∀ j (hj : j ∈ S),
      IsUnit (taylorAt hc (hr_norm j hj)
        (polyToSubring c (Polynomial.lagrangeHatFactor S r m j))) := by
    intro j hj
    rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_taylorAt, evalHom_polyToSubring,
      Polynomial.lagrangeHatFactor_eq, Polynomial.eval_prod]
    refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_)
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr fun heq ↦
      (Finset.mem_erase.mp hi).1 (hr_inj (Finset.mem_of_mem_erase hi) hj heq.symm))
  refine ⟨hhat_unit, ?_⟩
  set d := ∑ j ∈ S, m j
  set g := Polynomial.prodRootPow S r m
  obtain ⟨hg_md, hg_gn⟩ := isMulDistinguished_prodRootPow hc S r m hr_norm
  obtain ⟨q, remSub, hrem_vanish, hqrem_eq⟩ :=
    hg_md.exists_mul_add_eq_subring hc (f := polyToSubring c g) f
  let remPoly : Polynomial K := (remSub : PowerSeries K).trunc d
  have hrem_coe : (remSub : PowerSeries K) = (remPoly : PowerSeries K) := by
    refine PowerSeries.ext fun n ↦ ?_
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hnd
    · rfl
    · exact hrem_vanish n (Nat.le_of_not_gt hnd)
  have hrem_sub_eq : remSub = polyToSubring c remPoly := Subtype.ext hrem_coe
  obtain ⟨B, qPoly, _, hB_deg, hremPoly_eq⟩ :=
    Polynomial.exists_multiplicityInterpolation S r m hr_inj hm_pos remPoly
  have hremPoly_deg : remPoly.degree < (d : WithBot ℕ) := by
    rcases eq_or_ne remPoly 0 with h0 | hne
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe d
    · rw [Polynomial.degree_eq_natDegree hne]
      norm_cast
      by_contra hge
      have hlt : ¬ (remPoly.natDegree < d) := hge
      have hc0 : remPoly.leadingCoeff = 0 := by
        rw [Polynomial.leadingCoeff, PowerSeries.coeff_trunc, ite_eq_right hlt]
      exact hne (Polynomial.leadingCoeff_eq_zero.mp hc0)
  have hsum_deg : (∑ j ∈ S, B j * Polynomial.lagrangeHatFactor S r m j).degree <
      (d : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le S _).trans_lt ?_
    have hbot_lt_d : (⊥ : WithBot ℕ) < (d : WithBot ℕ) := WithBot.bot_lt_coe d
    rw [Finset.sup_lt_iff hbot_lt_d]
    intro j hj
    rcases eq_or_ne (B j) 0 with hBj0 | hBj_ne
    · rw [hBj0, zero_mul, Polynomial.degree_zero]; exact WithBot.bot_lt_coe d
    · have hhat_monic : (Polynomial.lagrangeHatFactor S r m j).Monic := by
        rw [Polynomial.lagrangeHatFactor_eq]
        exact Polynomial.monic_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_sub_C _).pow _
      have hhat_deg : (Polynomial.lagrangeHatFactor S r m j).natDegree + m j = d := by
        have hmul := Polynomial.lagrangeHatFactor_mul_pow_eq (r := r) (m := m) hj
        have h1 := congrArg Polynomial.natDegree hmul
        rw [Polynomial.natDegree_mul hhat_monic.ne_zero
          ((Polynomial.monic_X_sub_C (r j)).pow (m j)).ne_zero,
          Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one,
          Polynomial.natDegree_prodRootPow] at h1
        exact h1
      rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hhat_monic.ne_zero,
        Polynomial.degree_eq_natDegree hBj_ne]
      have hBj_lt : (B j).natDegree < m j := by
        have hd := hB_deg j hj
        rw [Polynomial.degree_eq_natDegree hBj_ne] at hd
        exact_mod_cast hd
      norm_cast
      omega
  have hqPoly_zero : qPoly = 0 := by
    by_contra hq_ne
    have hdiff_eq : qPoly * g = remPoly - ∑ j ∈ S, B j * Polynomial.lagrangeHatFactor S r m j := by
      linear_combination -hremPoly_eq
    have hdeg_ge : (d : WithBot ℕ) ≤ (qPoly * g).degree := by
      rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hq_ne,
        Polynomial.degree_eq_natDegree (Polynomial.monic_prodRootPow S r m).ne_zero,
        Polynomial.natDegree_prodRootPow]
      norm_cast
      change d ≤ qPoly.natDegree + d
      omega
    have hdeg_lt : (remPoly - ∑ j ∈ S, B j * Polynomial.lagrangeHatFactor S r m j).degree <
        (d : WithBot ℕ) :=
      (Polynomial.degree_sub_le _ _).trans_lt (max_lt hremPoly_deg hsum_deg)
    rw [← hdiff_eq] at hdeg_lt
    exact not_lt_of_ge hdeg_ge hdeg_lt
  rw [hqPoly_zero, zero_mul, add_zero] at hremPoly_eq
  have hf_B : f = (∑ j ∈ S, polyToSubring c (B j * Polynomial.lagrangeHatFactor S r m j)) +
      q * polyToSubring c g := by
    rw [← map_sum, ← hremPoly_eq, ← hrem_sub_eq, add_comm]
    exact hqrem_eq.symm
  let A_poly : ∀ j ∈ S, Polynomial K := fun j hj ↦
    ∑ i ∈ Finset.range (m j),
      Polynomial.C
        (PowerSeries.coeff i
          (taylorAt hc (hr_norm j hj) f *
            Ring.inverse (taylorAt hc (hr_norm j hj)
              (polyToSubring c (Polynomial.lagrangeHatFactor S r m j))))) *
        (Polynomial.X - Polynomial.C (r j)) ^ i
  have hB_eq_A : ∀ j (hj : j ∈ S), B j = A_poly j hj := by
    intro j hj
    set φ := taylorAt hc (hr_norm j hj)
    have hφX : φ (polyToSubring c (Polynomial.X - Polynomial.C (r j))) = PowerSeries.X :=
      taylorAt_polyToSubring_X_sub_C hc (hr_norm j hj)
    set ghat_ps := φ (polyToSubring c (Polynomial.lagrangeHatFactor S r m j))
    have hdvd_other : PowerSeries.X ^ m j ∣
        φ (f - polyToSubring c (B j * Polynomial.lagrangeHatFactor S r m j)) := by
      have hdiff_sub : f - polyToSubring c (B j * Polynomial.lagrangeHatFactor S r m j) =
          (∑ k ∈ S.erase j, polyToSubring c (B k * Polynomial.lagrangeHatFactor S r m k)) +
            q * polyToSubring c g := by
        have hsplit := Finset.add_sum_erase S
          (fun k ↦ polyToSubring c (B k * Polynomial.lagrangeHatFactor S r m k)) hj
        linear_combination hf_B - hsplit
      rw [hdiff_sub, map_add, map_sum]
      refine dvd_add (Finset.dvd_sum fun k hk ↦ ?_) ?_
      · have hkj : j ∈ S.erase k :=
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1.symm, hj⟩
        have hdvd_poly : (Polynomial.X - Polynomial.C (r j)) ^ m j ∣
            Polynomial.lagrangeHatFactor S r m k := by
          rw [Polynomial.lagrangeHatFactor_eq]
          exact Finset.dvd_prod_of_mem _ hkj
        rcases hdvd_poly with ⟨Qp, hQp⟩
        rw [hQp, ← mul_assoc, mul_comm (B k), mul_assoc, map_mul, map_mul, map_pow, map_pow, hφX]
        exact dvd_mul_right _ _
      · have hg_fac : g =
            Polynomial.lagrangeHatFactor S r m j * (Polynomial.X - Polynomial.C (r j)) ^ m j :=
          (Polynomial.lagrangeHatFactor_mul_pow_eq (r := r) (m := m) hj).symm
        rw [map_mul, hg_fac, map_mul, map_mul, map_pow, map_pow, hφX]
        exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    have hBj_exp := eq_sum_taylorAt_add_pow_mul hc (hr_norm j hj) (polyToSubring c (B j)) (m j)
    have hBj_quot_zero : ∀ (P : Polynomial K) (k : ℕ), P.degree < (k : WithBot ℕ) →
        (weierstrassQuotLinear hc (hr_norm j hj))^[k] (polyToSubring c P) = 0 := by
      intro P k
      induction k generalizing P with
      | zero =>
        intro hdeg0
        have hP0 : P = 0 := by
          rcases eq_or_ne P 0 with h0 | hne
          · exact h0
          · rw [Polynomial.degree_eq_natDegree hne] at hdeg0
            norm_cast at hdeg0
        simp [hP0]
      | succ k ih =>
        intro hdeg_succ
        have hdiv := Polynomial.modByMonic_add_div P (Polynomial.X - Polynomial.C (r j))
        rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hdiv
        set Qp := P /ₘ (Polynomial.X - Polynomial.C (r j))
        have hsub_eq : polyToSubring c Qp * polyToSubring c (Polynomial.X - Polynomial.C (r j)) +
            constToSubring c (P.eval (r j)) = polyToSubring c P := by
          rw [← polyToSubring_C, ← map_mul, ← map_add]
          congr 1
          linear_combination hdiv
        have hq_eq := ((eq_weierstrassQuotLinear_and_eval_of_eq hc (hr_norm j hj) hsub_eq).1).symm
        rw [Function.iterate_succ_apply, hq_eq]
        refine ih Qp ?_
        rcases eq_or_ne Qp 0 with hQ0 | hQne
        · rw [hQ0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe k
        · have hPne : P ≠ 0 := by
            intro hP0
            dsimp [Qp] at hQne
            rw [hP0, Polynomial.zero_divByMonic] at hQne
            exact hQne rfl
          have hdeg_add : P.natDegree = Qp.natDegree + 1 := by
            have h1 : P = Polynomial.C (P.eval (r j)) +
                (Polynomial.X - Polynomial.C (r j)) * Qp := hdiv.symm
            rcases eq_or_ne (P.eval (r j)) 0 with he0 | hene
            · rw [he0, map_zero, zero_add] at h1
              rw [h1, Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero hQne,
                Polynomial.natDegree_X_sub_C, add_comm]
            · rw [h1, Polynomial.natDegree_add_eq_right_of_natDegree_lt]
              · rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero hQne,
                  Polynomial.natDegree_X_sub_C, add_comm]
              · rw [Polynomial.natDegree_C,
                  Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero hQne,
                  Polynomial.natDegree_X_sub_C]
                omega
          rw [Polynomial.degree_eq_natDegree hPne] at hdeg_succ
          norm_cast at hdeg_succ
          rw [Polynomial.degree_eq_natDegree hQne]
          norm_cast
          omega
    have hBj_tail := hBj_quot_zero (B j) (m j) (hB_deg j hj)
    rw [hBj_tail, zero_mul, add_zero] at hBj_exp
    have hBj_poly_eq : B j = ∑ i ∈ Finset.range (m j),
        Polynomial.C (PowerSeries.coeff i (φ (polyToSubring c (B j)))) *
          (Polynomial.X - Polynomial.C (r j)) ^ i := by
      have h1 : polyToSubring c (B j) = polyToSubring c
          (∑ i ∈ Finset.range (m j),
            Polynomial.C (PowerSeries.coeff i (φ (polyToSubring c (B j)))) *
              (Polynomial.X - Polynomial.C (r j)) ^ i) := by
        conv_lhs => rw [hBj_exp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, polyToSubring_C, map_pow]
      have hinj : Function.Injective (polyToSubring (R := K) c) := by
        intro P₁ P₂ heq
        exact Polynomial.coe_injective K (congrArg Subtype.val heq)
      exact hinj h1
    rw [hBj_poly_eq]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < m j := Finset.mem_range.mp hi
    rcases hdvd_other with ⟨w_ps, hw_ps⟩
    have hinv_cancel : ghat_ps * Ring.inverse ghat_ps = 1 :=
      Ring.mul_inverse_cancel ghat_ps (hhat_unit j hj)
    have hmul_inv : φ f * Ring.inverse ghat_ps - φ (polyToSubring c (B j)) =
        PowerSeries.X ^ m j * (w_ps * Ring.inverse ghat_ps) := by
      calc
        φ f * Ring.inverse ghat_ps - φ (polyToSubring c (B j))
          = (φ f - φ (polyToSubring c (B j)) * ghat_ps) * Ring.inverse ghat_ps := by
              rw [sub_mul, mul_assoc, hinv_cancel, mul_one]
        _ = φ (f - polyToSubring c (B j * Polynomial.lagrangeHatFactor S r m j)) *
              Ring.inverse ghat_ps := by
              rw [map_sub, map_mul, map_mul]
        _ = (PowerSeries.X ^ m j * w_ps) * Ring.inverse ghat_ps := by rw [hw_ps]
        _ = PowerSeries.X ^ m j * (w_ps * Ring.inverse ghat_ps) := by ring
    have hcoeff_diff := congrArg (PowerSeries.coeff i) hmul_inv
    rw [map_sub, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), sub_eq_zero] at hcoeff_diff
    rw [hcoeff_diff]
  have hsum_attach : (∑ j ∈ S.attach, polyToSubring c
      (A_poly j.1 j.2 * Polynomial.lagrangeHatFactor S r m j.1)) =
      ∑ j ∈ S, polyToSubring c (B j * Polynomial.lagrangeHatFactor S r m j) := by
    rw [← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hB_eq_A j.1 j.2]
  have hnorm_q : c ^ d * ‖q‖ ≤ ‖f‖ := by
    have hmax := hg_md.gaussNorm_mul_add_eq_max hc q.2 hrem_vanish
    have hmul_comm : ((g : Polynomial K) : PowerSeries K) * (q : PowerSeries K) =
        (q : PowerSeries K) * ((g : Polynomial K) : PowerSeries K) := mul_comm _ _
    rw [hmul_comm, hg_gn, ← TauCeti.PowerSeries.norm_eq_gaussNorm q] at hmax
    have hcoe_eq : (q : PowerSeries K) * ((g : Polynomial K) : PowerSeries K) +
        (remSub : PowerSeries K) = (f : PowerSeries K) :=
      congrArg Subtype.val hqrem_eq
    rw [hcoe_eq, ← TauCeti.PowerSeries.norm_eq_gaussNorm f] at hmax
    calc
      c ^ d * ‖q‖ ≤ max (c ^ d * ‖q‖) ((remSub : PowerSeries K).gaussNorm norm c) :=
        le_max_left _ _
      _ = ‖f‖ := hmax.symm
  have hint_q : c < 1 → (∀ n : ℕ, ‖(f : PowerSeries K).coeff n‖ ≤ 1) →
      ∀ n : ℕ, ‖(q : PowerSeries K).coeff n‖ ≤ 1 := by
    intro hc1 hf_int n
    let rad : ℕ → ℝ := fun k ↦ 1 - (1 - c) / ((k : ℝ) + 1)
    have hrad_ge_c : ∀ k : ℕ, c ≤ rad k := by
      intro k
      dsimp [rad]
      have hle : (1 - c) / ((k : ℝ) + 1) ≤ 1 - c :=
        div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith
    have hrad_lt_one : ∀ k : ℕ, rad k < 1 := by
      intro k
      dsimp [rad]
      have hpos : 0 < (1 - c) / ((k : ℝ) + 1) := div_pos (by linarith) (by positivity)
      linarith
    have hbound_rad : ∀ k : ℕ, ‖(q : PowerSeries K).coeff n‖ * (rad k) ^ (n + d) ≤ 1 := by
      intro k
      have hk_pos : 0 < rad k := lt_of_lt_of_le hc (hrad_ge_c k)
      have hr_norm_k : ∀ j ∈ S, ‖r j‖ ≤ rad k :=
        fun j hj ↦ (hr_norm j hj).trans (hrad_ge_c k)
      obtain ⟨hg_md_k, hg_gn_k⟩ := isMulDistinguished_prodRootPow hk_pos S r m hr_norm_k
      have hf_has_one : (f : PowerSeries K).HasGaussNorm norm 1 :=
        ⟨1, Set.forall_mem_range.mpr fun m ↦ by simpa using hf_int m⟩
      have hf_res_k : (f : PowerSeries K).IsRestricted (rad k) :=
        hf_has_one.isRestricted_of_abs_lt (by rw [abs_of_pos hk_pos]; exact hrad_lt_one k)
      obtain ⟨qk, remk, hqk_res, hremk_van, hqk_eq⟩ :=
        hg_md_k.exists_mul_add_eq hk_pos (TauCeti.PowerSeries.isRestricted_polynomial g) hf_res_k
      have hqk_res_c : qk.IsRestricted c :=
        TauCeti.PowerSeries.isRestricted_of_abs_le hqk_res
          (by rw [abs_of_pos hc, abs_of_pos hk_pos]; exact hrad_ge_c k)
      have hcoe_c : ((g : Polynomial K) : PowerSeries K) * (q : PowerSeries K) +
          (remSub : PowerSeries K) = (f : PowerSeries K) := by
        rw [mul_comm]
        exact congrArg Subtype.val hqrem_eq
      obtain ⟨hq_eq_qk, _⟩ := hg_md.eq_and_eq_of_mul_add_eq_mul_add hc q.2 hqk_res_c hrem_vanish
        hremk_van (hcoe_c.trans hqk_eq.symm)
      have hf_gn_le_one : (f : PowerSeries K).gaussNorm norm (rad k) ≤ 1 := by
        rw [PowerSeries.gaussNorm_eq]
        refine Real.iSup_le (fun m ↦ ?_) zero_le_one
        calc
          ‖(f : PowerSeries K).coeff m‖ * (rad k) ^ m
            ≤ 1 * 1 ^ m := mul_le_mul (hf_int m)
              (pow_le_pow_left₀ hk_pos.le (hrad_lt_one k).le m)
              (pow_nonneg hk_pos.le m) zero_le_one
          _ = 1 := by simp
      have hmax_k := hg_md_k.gaussNorm_mul_add_eq_max hk_pos hqk_res hremk_van
      rw [hqk_eq, hg_gn_k] at hmax_k
      have hqk_gn_le : (rad k) ^ d * qk.gaussNorm norm (rad k) ≤ 1 :=
        (le_max_left _ _).trans (hmax_k.symm.trans_le hf_gn_le_one)
      have hcoeff_le := PowerSeries.le_gaussNorm norm (rad k) qk
        (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted hqk_res) n
      rw [hq_eq_qk, pow_add]
      calc
        ‖qk.coeff n‖ * ((rad k) ^ n * (rad k) ^ d)
          = (rad k) ^ d * (‖qk.coeff n‖ * (rad k) ^ n) := by ring
        _ ≤ (rad k) ^ d * qk.gaussNorm norm (rad k) :=
            mul_le_mul_of_nonneg_left hcoeff_le (pow_nonneg hk_pos.le d)
        _ ≤ 1 := hqk_gn_le
    have hrad_tendsto : Tendsto rad atTop (𝓝 1) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 - c) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [rad] using tendsto_const_nhds.sub h0
    have hlhs_tendsto : Tendsto (fun k : ℕ ↦ ‖(q : PowerSeries K).coeff n‖ * (rad k) ^ (n + d))
        atTop (𝓝 (‖(q : PowerSeries K).coeff n‖ * 1 ^ (n + d))) :=
      tendsto_const_nhds.mul (hrad_tendsto.pow (n + d))
    simpa using le_of_tendsto hlhs_tendsto (Eventually.of_forall hbound_rad)
  refine ⟨q, ⟨?_, hnorm_q, hint_q⟩, ?_⟩
  · rw [hsum_attach]
    exact hf_B
  · intro q' ⟨hq'_eq, _, _⟩
    rw [hsum_attach] at hq'_eq
    have hmul_eq : (q' - q) * polyToSubring c g = 0 := by
      linear_combination hf_B - hq'_eq
    have hcoe_mul : ((q' - q : PowerSeries.IsRestricted.subring (R := K) c) : PowerSeries K) *
        ((g : Polynomial K) : PowerSeries K) + 0 =
        0 * ((g : Polynomial K) : PowerSeries K) + 0 := by
      have h := congrArg Subtype.val hmul_eq
      simpa using h
    obtain ⟨hq_sub, _⟩ := hg_md.toIsDistinguished.eq_and_eq_of_mul_add_eq_mul_add hc
      hg_md.norm_mul_coeff (q' - q).2 (PowerSeries.isRestricted_zero c)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hcoe_mul
    exact sub_eq_zero.mp (Subtype.ext hq_sub)

end WeierstrassMultiplicityInterpolation

end PowerSeries.IsRestricted

namespace Matrix

section RestrictedCorankDivisibility
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma norm_det_le_one_of_forall_norm_le_one
    {E : Type*} [NormedCommRing E] [NormOneClass E] [IsUltrametricDist E]
    (M : Matrix ι ι E) (hM : ∀ i j : ι, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  have hsum : ∀ (s : Finset (Equiv.Perm ι)) (f : Equiv.Perm ι → E),
      (∀ x ∈ s, ‖f x‖ ≤ 1) → ‖∑ x ∈ s, f x‖ ≤ 1 := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (hf a (Finset.mem_insert_self a s))
          (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)))
  rw [Matrix.det_apply]
  refine hsum Finset.univ (fun σ : Equiv.Perm ι ↦ Equiv.Perm.sign σ • ∏ i : ι, M (σ i) i)
    fun σ _ ↦ ?_
  have hprod : ‖∏ i : ι, M (σ i) i‖ ≤ 1 := by
    have haux : ∀ s : Finset ι, ‖∏ i ∈ s, M (σ i) i‖ ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.prod_insert has]
        exact (norm_mul_le _ _).trans
          ((mul_le_mul (hM (σ a) a) ih (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    exact haux Finset.univ
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hprod
  · rw [hs, Units.neg_smul, one_smul, norm_neg]; exact hprod

/-- Row-wise vanishing divisibility over `PowerSeries.IsRestricted.subring c`: if every entry in
rows `Z` of `W` vanishes under `evalHom hc hu₀`, then `(X - C u₀) ^ Z.card` divides `W.det` in
`PowerSeries.IsRestricted.subring c`. -/
theorem pow_X_sub_C_dvd_det_of_rows_evalHom_zero
    {R : Type*} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
    {c : ℝ} (hc : 0 < c) {u₀ : R} (hu₀ : ‖u₀‖ ≤ c)
    (W : Matrix ι ι (PowerSeries.IsRestricted.subring (R := R) c))
    (Z : Finset ι)
    (hZ : ∀ i ∈ Z, ∀ j : ι, PowerSeries.IsRestricted.evalHom hc hu₀ (W i j) = 0) :
    PowerSeries.IsRestricted.polyToSubring c (Polynomial.X - Polynomial.C u₀) ^ Z.card ∣ W.det := by
  induction Z using Finset.induction_on generalizing W with
  | empty => simp
  | @insert a Z ha ih =>
    set L := PowerSeries.IsRestricted.polyToSubring c (Polynomial.X - Polynomial.C u₀)
    have ha_dvd : ∀ j : ι, L ∣ W a j := fun j ↦
      (PowerSeries.IsRestricted.dvd_X_sub_C_iff_evalHom_eq_zero hc hu₀ (W a j)).mpr
        (hZ a (Finset.mem_insert_self a Z) j)
    choose q hq using ha_dvd
    let N : Matrix ι ι (PowerSeries.IsRestricted.subring (R := R) c) :=
      fun i j ↦ if i = a then q j else W i j
    have hW_eq : W = N.updateRow a (fun j ↦ L * N a j) := by
      refine Matrix.ext fun i j ↦ ?_
      by_cases hia : i = a
      · subst hia
        rw [Matrix.updateRow_self]
        dsimp [N]
        simp [hq]
      · rw [Matrix.updateRow_ne hia]
        dsimp [N]
        simp [hia]
    have hN_det : (N.updateRow a (fun j ↦ L * N a j)).det = L * N.det := by
      simpa [Pi.smul_def] using Matrix.det_updateRow_smul N a L (N a)
    have hNZ : ∀ i ∈ Z, ∀ j : ι, PowerSeries.IsRestricted.evalHom hc hu₀ (N i j) = 0 := by
      intro i hi j
      have hia : i ≠ a := fun h_eq ↦ ha (h_eq ▸ hi)
      dsimp [N]
      simp [hia, hZ i (Finset.mem_insert_of_mem hi) j]
    rw [Finset.card_insert_of_notMem ha, pow_succ', hW_eq, hN_det]
    exact mul_dvd_mul_left L (ih N hNZ)

/-- **Corank determinant divisibility over restricted power series**: over a complete ultrametric
normed field `K` at radius `c > 0` (`[Fact (0 < c)]`), if `W : Matrix ι ι (K⟨X; c⟩)` has
specialization `W(u₀)` (`‖u₀‖ ≤ c`) of rank `r` with `r + m ≤ Fintype.card ι` (i.e. corank `≥ m`),
then `(X - C u₀)^m` divides `W.det` in `K⟨X; c⟩`. Moreover, if `p₀ : K` satisfies `‖p₀‖ = c` and
`∀ i j, ‖W i j‖ ≤ 1`, then `W.det = ((X - C u₀) / p₀)^m * q` for a restricted series `q` with
`‖q‖ ≤ 1`. -/
theorem pow_X_sub_C_dvd_det_of_rank_eval_le
    {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {c : ℝ} [Fact (0 < c)] {u₀ : K} (hu₀ : ‖u₀‖ ≤ c)
    (W : Matrix ι ι (PowerSeries.IsRestricted.subring (R := K) c))
    {m : ℕ}
    (hrank : (W.map (PowerSeries.IsRestricted.evalHom Fact.out hu₀)).rank + m ≤ Fintype.card ι) :
    (PowerSeries.IsRestricted.polyToSubring c (Polynomial.X - Polynomial.C u₀) ^ m ∣ W.det) ∧
    (∀ p₀ : K, ‖p₀‖ = c → (∀ i j : ι, ‖W i j‖ ≤ 1) →
      ∃ q : PowerSeries.IsRestricted.subring (R := K) c, ‖q‖ ≤ 1 ∧
        W.det = (PowerSeries.IsRestricted.polyToSubring c (Polynomial.X - Polynomial.C u₀) *
          PowerSeries.IsRestricted.constToSubring c p₀⁻¹) ^ m * q) := by
  have hc : 0 < c := Fact.out
  set M₀ : Matrix ι ι K := W.map (PowerSeries.IsRestricted.evalHom hc hu₀)
  obtain ⟨V, U, e, hV_unit, hU_unit, hVMU⟩ := Matrix.exists_rank_normal_form M₀
  let embC := PowerSeries.IsRestricted.constToSubring (R := K) c
  let Vc : Matrix ι ι (PowerSeries.IsRestricted.subring (R := K) c) := embC.mapMatrix V
  let Uc : Matrix ι ι (PowerSeries.IsRestricted.subring (R := K) c) := embC.mapMatrix U
  let W' := Vc * W * Uc
  let inrEmb : Fin (Fintype.card ι - M₀.rank) ↪ ι :=
    Function.Embedding.inr.trans e.symm.toEmbedding
  let Z : Finset ι := Finset.univ.map inrEmb
  have hZ_card : Z.card = Fintype.card ι - M₀.rank := by
    simp [Z]
  have hm_le_Z : m ≤ Z.card := by omega
  have heval_embC : ∀ A : Matrix ι ι K,
      (embC.mapMatrix A).map (PowerSeries.IsRestricted.evalHom hc hu₀) = A := by
    intro A
    ext i j
    simp [embC]
  have hW'_eval : W'.map (PowerSeries.IsRestricted.evalHom hc hu₀) = V * M₀ * U := by
    change (PowerSeries.IsRestricted.evalHom hc hu₀).mapMatrix (Vc * W * Uc) = V * M₀ * U
    rw [map_mul, map_mul]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (heval_embC V) rfl) (heval_embC U)
  have hZ_zero : ∀ i ∈ Z, ∀ j : ι, PowerSeries.IsRestricted.evalHom hc hu₀ (W' i j) = 0 := by
    intro i hi j
    rcases Finset.mem_map.mp hi with ⟨k, _, rfl⟩
    have hentry := congrFun (congrFun hW'_eval (inrEmb k)) j
    change PowerSeries.IsRestricted.evalHom hc hu₀ (W' (inrEmb k) j) = _ at hentry
    rw [hentry, hVMU]
    simp only [inrEmb, Function.Embedding.trans_apply, Function.Embedding.inr_apply,
      Equiv.coe_toEmbedding, submatrix_apply, Equiv.apply_symm_apply]
    rcases e j with j1 | j2 <;> simp
  have hdvd_W' : PowerSeries.IsRestricted.polyToSubring c (Polynomial.X - Polynomial.C u₀) ^ Z.card
      ∣ W'.det :=
    pow_X_sub_C_dvd_det_of_rows_evalHom_zero hc hu₀ W' Z hZ_zero
  have hdvd_m_W' : PowerSeries.IsRestricted.polyToSubring c (Polynomial.X - Polynomial.C u₀) ^ m
      ∣ W'.det :=
    (pow_dvd_pow _ hm_le_Z).trans hdvd_W'
  have hVdet_unit : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV_unit
  have hUdet_unit : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU_unit
  have hVU_unit : IsUnit (embC V.det * embC U.det) :=
    (hVdet_unit.map embC).mul (hUdet_unit.map embC)
  have hW'_det : W'.det = W.det * (embC V.det * embC U.det) := by
    dsimp [W', Vc, Uc]
    rw [Matrix.det_mul, Matrix.det_mul, ← RingHom.map_det, ← RingHom.map_det]
    ring
  rw [hW'_det] at hdvd_m_W'
  have hdvd_W : PowerSeries.IsRestricted.polyToSubring c (Polynomial.X - Polynomial.C u₀) ^ m
      ∣ W.det := by
    rcases hdvd_m_W' with ⟨q₀, hq₀⟩
    rcases hVU_unit with ⟨u, hu⟩
    refine ⟨q₀ * ↑u⁻¹, ?_⟩
    calc
      W.det = W.det * ((u : PowerSeries.IsRestricted.subring (R := K) c) * ↑u⁻¹) := by
        rw [Units.mul_inv, mul_one]
      _ = (W.det * (embC V.det * embC U.det)) * ↑u⁻¹ := by
        rw [hu]
        ring
      _ = PowerSeries.IsRestricted.polyToSubring c (Polynomial.X - Polynomial.C u₀) ^ m *
            (q₀ * ↑u⁻¹) := by rw [hq₀, mul_assoc]
  refine ⟨hdvd_W, fun p₀ hp₀ hW_norm ↦ ?_⟩
  have hp₀_ne : p₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hp₀
    linarith
  rcases hdvd_W with ⟨q₁, hq₁⟩
  let q : PowerSeries.IsRestricted.subring (R := K) c := embC (p₀ ^ m) * q₁
  have hcan : embC p₀⁻¹ ^ m * embC (p₀ ^ m) = 1 := by
    rw [← map_pow, ← map_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero m hp₀_ne), map_one]
  have hfac : W.det =
      (PowerSeries.IsRestricted.polyToSubring c (Polynomial.X - Polynomial.C u₀) * embC p₀⁻¹) ^ m *
        q := by
    dsimp [q]
    calc
      W.det = PowerSeries.IsRestricted.polyToSubring c (Polynomial.X - Polynomial.C u₀) ^ m * q₁ :=
        hq₁
      _ = PowerSeries.IsRestricted.polyToSubring c (Polynomial.X - Polynomial.C u₀) ^ m *
            ((embC p₀⁻¹ ^ m * embC (p₀ ^ m)) * q₁) := by rw [hcan, one_mul]
      _ = (PowerSeries.IsRestricted.polyToSubring c (Polynomial.X - Polynomial.C u₀) *
            embC p₀⁻¹) ^ m * (embC (p₀ ^ m) * q₁) := by
            rw [mul_pow]
            ring
  have hdet_norm_le : ‖W.det‖ ≤ 1 := norm_det_le_one_of_forall_norm_le_one W hW_norm
  have hlin_norm :
      ‖PowerSeries.IsRestricted.polyToSubring c (Polynomial.X - Polynomial.C u₀) * embC p₀⁻¹‖ = 1 :=
    by
    rw [norm_mul]
    have hmd := TauCeti.PowerSeries.isMulDistinguished_X_sub_C hc hu₀
    have h1 : ‖PowerSeries.IsRestricted.polyToSubring c (Polynomial.X - Polynomial.C u₀)‖ = c := by
      rw [TauCeti.PowerSeries.norm_eq_gaussNorm, PowerSeries.IsRestricted.coe_polyToSubring,
        Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C, ← hmd.norm_coeff_mul_pow_eq]
      simp
    have h2 : ‖embC p₀⁻¹‖ = c⁻¹ := by
      change ‖(⟨PowerSeries.C p₀⁻¹, PowerSeries.isRestricted_C c p₀⁻¹⟩ :
        PowerSeries.IsRestricted.subring (R := K) c)‖ = c⁻¹
      rw [TauCeti.PowerSeries.norm_C, norm_inv, hp₀]
    rw [h1, h2, mul_inv_cancel₀ hc.ne']
  have hq_norm : ‖q‖ ≤ 1 := by
    have hn := congrArg norm hfac
    rw [norm_mul, norm_pow, hlin_norm, one_pow, one_mul] at hn
    exact hn ▸ hdet_norm_le
  exact ⟨q, hq_norm, hfac⟩

end RestrictedCorankDivisibility

end Matrix
