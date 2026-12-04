module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Tactic

/-!
# Coates–Lichtenbaum Twist Automorphisms, Characteristic Series, and Coinvariant Descent

Algebraic core of the Coates–Lichtenbaum twist and coinvariant descent calculus for finitely
generated torsion Iwasawa modules, following J. Coates and S. Lichtenbaum (1973), *On l-adic zeta
functions*, Ann. of Math. (2) 98, 498–534, Section 1 (Lemma 1.3, Theorem 1.2) and Section 2
(Theorem 2.4). Covers integer power-shift units via `zpow`, polynomial and power-series twist
automorphisms `Tw_{1 - i}`, elementary presentations and Tate-twist characteristic ideals,
polynomial division and exact `l`-adic coinvariant orders, valuation invariance under Iwasawa
units, pseudo-isomorphism descent over totally real number fields, ground instances at
`l = 3, 5, 7`, and sharpness counterexamples at `i = 1`, non-nilpotent shifts, and `l = 2`.
-/

@[expose] public section

namespace NumberTheory.IwasawaTheory.CoatesTwistSeries

open Polynomial

/-- Scoped primality fact for the odd prime `5`. -/
scoped instance instPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Scoped primality fact for the odd prime `7`. -/
scoped instance instPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### Section 1: Integer Power-Shift Units and Polynomial Twist Automorphisms -/

/-- The integer power `u ^ a ∈ Rˣ` of a chosen topological generator unit `u ∈ Rˣ`. -/
def shiftUnit {R : Type*} [CommRing R] (u : Rˣ) (a : ℤ) : Rˣ := u ^ a

/-- At exponent `0`, the shifted unit is `1`. -/
@[scoped simp] theorem shiftUnit_zero {R : Type*} [CommRing R] (u : Rˣ) : shiftUnit u 0 = 1 := by
  simp [shiftUnit]

/-- At exponent `1`, the shifted unit recovers `u`. -/
@[scoped simp] theorem shiftUnit_one {R : Type*} [CommRing R] (u : Rˣ) : shiftUnit u 1 = u := by
  simp [shiftUnit]

/-- Addition of integer exponents corresponds to multiplication of shifted units. -/
theorem shiftUnit_add {R : Type*} [CommRing R] (u : Rˣ) (a b : ℤ) :
    shiftUnit u (a + b) = shiftUnit u a * shiftUnit u b := by simp [shiftUnit, zpow_add]

/-- Negation of an integer exponent inverts the shifted unit. -/
@[scoped simp] theorem shiftUnit_neg {R : Type*} [CommRing R] (u : Rˣ) (a : ℤ) :
    shiftUnit u (-a) = (shiftUnit u a)⁻¹ := by simp [shiftUnit]

/-- The Coates–Lichtenbaum power-shift unit `u ^ ((1 : ℤ) - (i : ℤ)) ∈ Rˣ` via integer `zpow`. -/
def coatesUnit {R : Type*} [CommRing R] (u : Rˣ) (i : ℕ) : Rˣ := shiftUnit u ((1 : ℤ) - (i : ℤ))

/-- At weight `i = 1`, the Coates–Lichtenbaum shift unit collapses to `1`. -/
@[scoped simp] theorem coatesUnit_one {R : Type*} [CommRing R] (u : Rˣ) : coatesUnit u 1 = 1 := by
  simp [coatesUnit]

/-- At weight `i = 2`, the Coates–Lichtenbaum shift unit equals `u⁻¹`. -/
theorem coatesUnit_two {R : Type*} [CommRing R] (u : Rˣ) : coatesUnit u 2 = u⁻¹ := by
  rw [coatesUnit, show (1 : ℤ) - ((2 : ℕ) : ℤ) = -1 by norm_num, shiftUnit, zpow_neg_one]

/-- The Coates–Lichtenbaum unit `u^{1-i}` is inverse to `u^{i-1}` in `Rˣ`. -/
theorem coatesUnit_mul_opp {R : Type*} [CommRing R] (u : Rˣ) (i : ℕ) :
    coatesUnit u i * shiftUnit u ((i : ℤ) - 1) = 1 := by
  rw [coatesUnit, ← shiftUnit_add, show ((1 : ℤ) - (i : ℤ)) + ((i : ℤ) - 1) = 0 by ring,
    shiftUnit_zero]

/-- The shifted evaluation scalar `u ^ a - 1 ∈ R` associated to `u ∈ Rˣ` and `a ∈ ℤ`. -/
def twistScalar {R : Type*} [CommRing R] (u : Rˣ) (a : ℤ) : R := ((shiftUnit u a : Rˣ) : R) - 1

/-- At exponent `0`, the twist scalar vanishes. -/
@[scoped simp] theorem twistScalar_zero {R : Type*} [CommRing R] (u : Rˣ) :
    twistScalar u 0 = 0 := by simp [twistScalar]

/-- Cocycle addition formula `(u^{a+b} - 1) = u^a (u^b - 1) + (u^a - 1)`. -/
theorem twistScalar_add {R : Type*} [CommRing R] (u : Rˣ) (a b : ℤ) :
    twistScalar u (a + b) = ((shiftUnit u a : Rˣ) : R) * twistScalar u b + twistScalar u a := by
  simp only [twistScalar, shiftUnit_add, Units.val_mul]
  ring

/-- Inversion formula `u^{-a} - 1 = - u^{-a} (u^a - 1)` in `R`. -/
theorem twistScalar_neg {R : Type*} [CommRing R] (u : Rˣ) (a : ℤ) :
    twistScalar u (-a) = -(((shiftUnit u (-a) : Rˣ) : R) * twistScalar u a) := by
  have hmul : ((shiftUnit u (-a) : Rˣ) : R) * ((shiftUnit u a : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, ← shiftUnit_add, neg_add_cancel, shiftUnit_zero, Units.val_one]
  calc
    twistScalar u (-a) = ((shiftUnit u (-a) : Rˣ) : R) -
        ((shiftUnit u (-a) : Rˣ) : R) * ((shiftUnit u a : Rˣ) : R) := by rw [hmul, twistScalar]
    _ = -(((shiftUnit u (-a) : Rˣ) : R) * twistScalar u a) := by
        simp only [twistScalar]
        ring

/-- The Coates–Lichtenbaum evaluation point `u ^ ((1 : ℤ) - (i : ℤ)) - 1 ∈ R`. -/
def coatesScalar {R : Type*} [CommRing R] (u : Rˣ) (i : ℕ) : R := twistScalar u ((1 : ℤ) - (i : ℤ))

/-- At weight `i = 1`, the Coates–Lichtenbaum evaluation scalar vanishes. -/
@[scoped simp] theorem coatesScalar_one {R : Type*} [CommRing R] (u : Rˣ) :
    coatesScalar u 1 = 0 := by simp [coatesScalar]

/-- At weight `i = 2`, the Coates–Lichtenbaum evaluation scalar equals `u⁻¹ - 1`. -/
theorem coatesScalar_two {R : Type*} [CommRing R] (u : Rˣ) :
    coatesScalar u 2 = ((u⁻¹ : Rˣ) : R) - 1 := by
  rw [coatesScalar, twistScalar, ← coatesUnit, coatesUnit_two]

/-- The twisted polynomial indeterminate `(u ^ a - 1) + u ^ a * X = u ^ a * (1 + X) - 1`. -/
noncomputable def twistGenPoly {R : Type*} [CommRing R] (u : Rˣ) (a : ℤ) : Polynomial R :=
  Polynomial.C (twistScalar u a) + Polynomial.C ((shiftUnit u a : Rˣ) : R) * Polynomial.X

/-- At exponent `0`, the twisted indeterminate equals `X`. -/
@[scoped simp] theorem twistGenPoly_zero {R : Type*} [CommRing R] (u : Rˣ) :
    twistGenPoly u 0 = Polynomial.X := by simp [twistGenPoly]

/-- Group-like identity `1 + Tw_a(X) = u ^ a * (1 + X)` in `Polynomial R`. -/
theorem one_add_twistGenPoly {R : Type*} [CommRing R] (u : Rˣ) (a : ℤ) :
    1 + twistGenPoly u a = Polynomial.C ((shiftUnit u a : Rˣ) : R) * (1 + Polynomial.X) := by
  simp only [twistGenPoly, twistScalar, map_sub, map_one]
  ring

/-- Pointwise evaluation of `twistGenPoly u a` at `x ∈ R`. -/
theorem eval_twistGenPoly {R : Type*} [CommRing R] (u : Rˣ) (a : ℤ) (x : R) :
    (twistGenPoly u a).eval x = twistScalar u a + ((shiftUnit u a : Rˣ) : R) * x := by
  simp [twistGenPoly]

/-- Constant-term evaluation `(twistGenPoly u a).eval 0 = u ^ a - 1`. -/
@[scoped simp] theorem eval_zero_twistGenPoly {R : Type*} [CommRing R] (u : Rˣ) (a : ℤ) :
    (twistGenPoly u a).eval 0 = twistScalar u a := by simp [eval_twistGenPoly]

/-- The `R`-algebra endomorphism `Tw_a : Polynomial R →ₐ[R] Polynomial R`. -/
noncomputable def twistPolyHom {R : Type*} [CommRing R] (u : Rˣ) (a : ℤ) :
    Polynomial R →ₐ[R] Polynomial R := Polynomial.aeval (twistGenPoly u a)

/-- Action of `twistPolyHom` on `X`. -/
@[scoped simp] theorem twistPolyHom_X {R : Type*} [CommRing R] (u : Rˣ) (a : ℤ) :
    twistPolyHom u a Polynomial.X = twistGenPoly u a := by simp [twistPolyHom]

/-- Action of `twistPolyHom` on scalar constants `C r`. -/
@[scoped simp] theorem twistPolyHom_C {R : Type*} [CommRing R] (u : Rˣ) (a : ℤ) (r : R) :
    twistPolyHom u a (Polynomial.C r) = Polynomial.C r := by simp [twistPolyHom]

/-- Composition law `Tw_a ∘ Tw_b = Tw_{a + b}` on `Polynomial R`. -/
theorem twistPolyHom_comp {R : Type*} [CommRing R] (u : Rˣ) (a b : ℤ) :
    (twistPolyHom u a).comp (twistPolyHom u b) = twistPolyHom u (a + b) := by
  apply Polynomial.algHom_ext
  simp only [AlgHom.comp_apply, twistPolyHom_X, twistGenPoly, map_add, map_mul, twistPolyHom_C]
  simp only [twistScalar, shiftUnit_add, Units.val_mul, map_sub, map_one, map_mul]
  ring

/-- Identity law `Tw_0 = id` on `Polynomial R`. -/
@[scoped simp] theorem twistPolyHom_zero {R : Type*} [CommRing R] (u : Rˣ) :
    twistPolyHom u 0 = AlgHom.id R (Polynomial R) := Polynomial.algHom_ext (by simp)

/-- Bundled `R`-algebra twist automorphism `Tw_a : Polynomial R ≃ₐ[R] Polynomial R`. -/
noncomputable def twistPolyEquiv {R : Type*} [CommRing R] (u : Rˣ) (a : ℤ) :
    Polynomial R ≃ₐ[R] Polynomial R :=
  AlgEquiv.ofAlgHom (twistPolyHom u a) (twistPolyHom u (-a))
    (by rw [twistPolyHom_comp, add_neg_cancel, twistPolyHom_zero])
    (by rw [twistPolyHom_comp, neg_add_cancel, twistPolyHom_zero])

/-- Underlying evaluation of `twistPolyEquiv` agrees with `twistPolyHom`. -/
theorem twistPolyEquiv_apply {R : Type*} [CommRing R] (u : Rˣ) (a : ℤ) (G : Polynomial R) :
    twistPolyEquiv u a G = twistPolyHom u a G := rfl

/-- Inverse law `(Tw_a)⁻¹ = Tw_{-a}` as `R`-algebra automorphisms of `Polynomial R`. -/
@[scoped simp] theorem twistPolyEquiv_symm {R : Type*} [CommRing R] (u : Rˣ) (a : ℤ) :
    (twistPolyEquiv u a).symm = twistPolyEquiv u (-a) := AlgEquiv.ext fun _ ↦ rfl

/-- Group action law `(Tw_b).trans (Tw_a) = Tw_{a + b}` on `Polynomial R`. -/
theorem twistPolyEquiv_trans {R : Type*} [CommRing R] (u : Rˣ) (a b : ℤ) :
    (twistPolyEquiv u b).trans (twistPolyEquiv u a) = twistPolyEquiv u (a + b) :=
  AlgEquiv.ext fun G ↦ AlgHom.congr_fun (twistPolyHom_comp u a b) G

/-- Evaluation of a twisted polynomial `(Tw_a G)(x) = G((u ^ a - 1) + u ^ a * x)`. -/
theorem eval_twistPolyEquiv {R : Type*} [CommRing R] (u : Rˣ) (a : ℤ) (G : Polynomial R) (x : R) :
    (twistPolyEquiv u a G).eval x = G.eval (twistScalar u a + ((shiftUnit u a : Rˣ) : R) * x) := by
  rw [twistPolyEquiv_apply, twistPolyHom]
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, eval_add, hp, hq]
  | monomial n r => simp [aeval_monomial, eval_mul, eval_pow, eval_C, eval_twistGenPoly]

/-- Constant-term identity `(Tw_a G)(0) = G(u ^ a - 1)` on `Polynomial R`. -/
@[scoped simp] theorem eval_zero_twistPolyEquiv {R : Type*} [CommRing R] (u : Rˣ) (a : ℤ)
    (G : Polynomial R) : (twistPolyEquiv u a G).eval 0 = G.eval (twistScalar u a) := by
  simp [eval_twistPolyEquiv]

private theorem degree_twistPolyHom_le {R : Type*} [CommRing R] (u : Rˣ) (a : ℤ)
    (G : Polynomial R) : (twistPolyHom u a G).degree ≤ G.degree := by
  rw [twistPolyHom, aeval_def, eval₂_eq_sum_range]
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le_iff.mpr fun k _ ↦ ?_)
  have hgen : (twistGenPoly u a).degree ≤ 1 := by
    rw [twistGenPoly]
    refine (degree_add_le _ _).trans (max_le (degree_C_le.trans zero_le_one) ?_)
    exact (degree_mul_le _ _).trans (by simpa using add_le_add degree_C_le degree_X_le)
  by_cases hcoeff : G.coeff k = 0
  · simp [hcoeff]
  · refine (degree_mul_le _ _).trans ?_
    have hpow : ((twistGenPoly u a) ^ k).degree ≤ (k : WithBot ℕ) :=
      (degree_pow_le _ k).trans (by simpa using nsmul_le_nsmul_right hgen k)
    exact (add_le_add degree_C_le hpow).trans
      ((zero_add (k : WithBot ℕ)).le.trans (le_degree_of_ne_zero hcoeff))

/-- Twisting by a unit preserves polynomial `degree`. -/
theorem degree_twistPolyEquiv {R : Type*} [CommRing R] (u : Rˣ) (a : ℤ) (G : Polynomial R) :
    (twistPolyEquiv u a G).degree = G.degree := by
  apply le_antisymm (degree_twistPolyHom_le u a G)
  conv_lhs => rw [← (twistPolyEquiv u a).symm_apply_apply G, twistPolyEquiv_symm]
  exact degree_twistPolyHom_le u (-a) (twistPolyEquiv u a G)

/-- The Coates–Lichtenbaum polynomial twist automorphism `Tw_{1 - i}` for weight `i ∈ ℕ`. -/
noncomputable def coatesPolyEquiv {R : Type*} [CommRing R] (u : Rˣ) (i : ℕ) :
    Polynomial R ≃ₐ[R] Polynomial R := twistPolyEquiv u ((1 : ℤ) - (i : ℤ))

/-- Constant-term formula `(Tw_{1 - i} G)(0) = G(u^{1 - i} - 1)` for Coates–Lichtenbaum twists. -/
@[scoped simp] theorem eval_zero_coatesPolyEquiv {R : Type*} [CommRing R] (u : Rˣ) (i : ℕ)
    (G : Polynomial R) : (coatesPolyEquiv u i G).eval 0 = G.eval (coatesScalar u i) := by
  simp [coatesPolyEquiv, coatesScalar]

/-- At weight `i = 1`, `coatesPolyEquiv` is the identity automorphism. -/
@[scoped simp] theorem coatesPolyEquiv_one_apply {R : Type*} [CommRing R] (u : Rˣ)
    (G : Polynomial R) : coatesPolyEquiv u 1 G = G := by
  simp [coatesPolyEquiv, twistPolyEquiv_apply]

/-- `coatesPolyEquiv` preserves polynomial `degree`. -/
theorem degree_coatesPolyEquiv {R : Type*} [CommRing R] (u : Rˣ) (i : ℕ) (G : Polynomial R) :
    (coatesPolyEquiv u i G).degree = G.degree := degree_twistPolyEquiv u ((1 : ℤ) - (i : ℤ)) G

/-! ### Section 2: Nilpotent-Shift Power-Series Twist and Cyclic Quotient Equivalences -/

/-- Predicate asserting that `u - 1` is nilpotent in `R`, enabling formal power-series twists. -/
def isNilpotentUnit {R : Type*} [CommRing R] (u : Rˣ) : Prop := IsNilpotent ((u : R) - 1)

private theorem dvd_pow_sub_one {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    x - 1 ∣ x ^ n - 1 := by simpa using sub_dvd_pow_sub_pow x 1 n

/-- If `u - 1` is nilpotent in `R`, then `u ^ a - 1` is nilpotent for every integer `a ∈ ℤ`. -/
theorem isNilpotent_twistScalar {R : Type*} [CommRing R] {u : Rˣ}
    (hu : isNilpotentUnit u) (a : ℤ) : IsNilpotent (twistScalar u a) := by
  rw [isNilpotentUnit] at hu
  rcases Int.eq_nat_or_neg a with ⟨n, rfl | rfl⟩
  · rcases (by simpa [twistScalar, shiftUnit] using dvd_pow_sub_one (u : R) n :
        (u : R) - 1 ∣ twistScalar u (n : ℤ)) with ⟨q, hq⟩
    rw [hq]
    exact (Commute.all ((u : R) - 1) q).isNilpotent_mul_right hu
  · rw [twistScalar_neg]
    rcases (by simpa [twistScalar, shiftUnit] using dvd_pow_sub_one (u : R) n :
        (u : R) - 1 ∣ twistScalar u (n : ℤ)) with ⟨q, hq⟩
    have hpos : IsNilpotent (twistScalar u (n : ℤ)) := by
      rw [hq]
      exact (Commute.all ((u : R) - 1) q).isNilpotent_mul_right hu
    exact ((Commute.all ((shiftUnit u (-(n : ℤ)) : Rˣ) : R)
      (twistScalar u (n : ℤ))).isNilpotent_mul_left hpos).neg

/-- The twisted formal power-series indeterminate `(u ^ a - 1) + u ^ a * X ∈ PowerSeries R`. -/
noncomputable def twistSeriesGen {R : Type*} [CommRing R] (u : Rˣ) (a : ℤ) : PowerSeries R :=
  PowerSeries.C (twistScalar u a) + PowerSeries.C ((shiftUnit u a : Rˣ) : R) * PowerSeries.X

/-- Constant coefficient of `twistSeriesGen u a` equals `twistScalar u a`. -/
@[scoped simp] theorem constantCoeff_twistSeriesGen {R : Type*} [CommRing R] (u : Rˣ) (a : ℤ) :
    PowerSeries.constantCoeff (twistSeriesGen u a) = twistScalar u a := by simp [twistSeriesGen]

/-- Under `isNilpotentUnit u`, `twistSeriesGen u a` satisfies `PowerSeries.HasSubst`. -/
theorem hasSubst_twistSeriesGen {R : Type*} [CommRing R] {u : Rˣ}
    (hu : isNilpotentUnit u) (a : ℤ) : PowerSeries.HasSubst (twistSeriesGen u a) := by
  rw [PowerSeries.HasSubst, ← PowerSeries.constantCoeff_eq, constantCoeff_twistSeriesGen]
  exact isNilpotent_twistScalar hu a

/-- Formal power-series twist endomorphism `Tw_a : PowerSeries R →ₐ[R] PowerSeries R`. -/
noncomputable def twistSeriesHom {R : Type*} [CommRing R] (u : Rˣ) (hu : isNilpotentUnit u)
    (a : ℤ) : PowerSeries R →ₐ[R] PowerSeries R :=
  PowerSeries.substAlgHom (hasSubst_twistSeriesGen hu a)

/-- `twistSeriesHom` restricts on coerced polynomials `G : PowerSeries R` to `twistPolyEquiv`. -/
theorem twistSeriesHom_coe_poly {R : Type*} [CommRing R] (u : Rˣ) (hu : isNilpotentUnit u)
    (a : ℤ) (G : Polynomial R) :
    twistSeriesHom u hu a (G : PowerSeries R) =
      ((twistPolyEquiv u a G : Polynomial R) : PowerSeries R) := by
  rw [twistSeriesHom, PowerSeries.substAlgHom_coe, twistPolyEquiv_apply, twistPolyHom]
  have hgen : twistSeriesGen u a = ((twistGenPoly u a : Polynomial R) : PowerSeries R) := by
    simp [twistSeriesGen, twistGenPoly, Polynomial.coe_add, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X]
  rw [hgen]
  exact AlgHom.congr_fun
    (Polynomial.algHom_ext (by simp) :
      Polynomial.aeval ((twistGenPoly u a : Polynomial R) : PowerSeries R) =
        (Polynomial.coeToPowerSeries.algHom R).comp (Polynomial.aeval (twistGenPoly u a))) G

/-- Composition law `Tw_a ∘ Tw_b = Tw_{a + b}` on `PowerSeries R`. -/
theorem twistSeriesHom_comp {R : Type*} [CommRing R] (u : Rˣ) (hu : isNilpotentUnit u)
    (a b : ℤ) :
    (twistSeriesHom u hu a).comp (twistSeriesHom u hu b) = twistSeriesHom u hu (a + b) := by
  apply AlgHom.ext
  intro φ
  simp only [AlgHom.comp_apply, twistSeriesHom, PowerSeries.coe_substAlgHom]
  rw [PowerSeries.subst_comp_subst_apply (hasSubst_twistSeriesGen hu b)
    (hasSubst_twistSeriesGen hu a)]
  have hgen : (twistSeriesGen u b).subst (twistSeriesGen u a) = twistSeriesGen u (a + b) := by
    have hpoly : twistSeriesGen u b = ((twistGenPoly u b : Polynomial R) : PowerSeries R) := by
      simp [twistSeriesGen, twistGenPoly, Polynomial.coe_add, Polynomial.coe_mul,
        Polynomial.coe_C, Polynomial.coe_X]
    rw [hpoly, ← PowerSeries.coe_substAlgHom (hasSubst_twistSeriesGen hu a)]
    change twistSeriesHom u hu a ((twistGenPoly u b : Polynomial R) : PowerSeries R) = _
    rw [twistSeriesHom_coe_poly]
    have hcomp : twistPolyEquiv u a (twistGenPoly u b) = twistGenPoly u (a + b) := by
      simpa [twistPolyEquiv_apply] using AlgHom.congr_fun (twistPolyHom_comp u a b) Polynomial.X
    rw [hcomp]
    simp [twistSeriesGen, twistGenPoly, Polynomial.coe_add, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X]
  rw [hgen]

/-- Identity law `Tw_0 = id` on `PowerSeries R`. -/
@[scoped simp] theorem twistSeriesHom_zero {R : Type*} [CommRing R] (u : Rˣ)
    (hu : isNilpotentUnit u) : twistSeriesHom u hu 0 = AlgHom.id R (PowerSeries R) := by
  apply AlgHom.ext
  intro φ
  simp only [twistSeriesHom, PowerSeries.coe_substAlgHom, AlgHom.id_apply]
  rw [show twistSeriesGen u 0 = PowerSeries.X by simp [twistSeriesGen], PowerSeries.X_subst]

/-- Bundled `R`-algebra twist automorphism `Tw_a : PowerSeries R ≃ₐ[R] PowerSeries R`. -/
noncomputable def twistSeriesEquiv {R : Type*} [CommRing R] (u : Rˣ) (hu : isNilpotentUnit u)
    (a : ℤ) : PowerSeries R ≃ₐ[R] PowerSeries R :=
  AlgEquiv.ofAlgHom (twistSeriesHom u hu a) (twistSeriesHom u hu (-a))
    (by rw [twistSeriesHom_comp, add_neg_cancel, twistSeriesHom_zero])
    (by rw [twistSeriesHom_comp, neg_add_cancel, twistSeriesHom_zero])

/-- Inverse law `(Tw_a)⁻¹ = Tw_{-a}` on `PowerSeries R`. -/
@[scoped simp] theorem twistSeriesEquiv_symm {R : Type*} [CommRing R] (u : Rˣ)
    (hu : isNilpotentUnit u) (a : ℤ) :
    (twistSeriesEquiv u hu a).symm = twistSeriesEquiv u hu (-a) := AlgEquiv.ext fun _ ↦ rfl

/-- Constant-term evaluation on coerced polynomials inside `PowerSeries R`. -/
theorem constantCoeff_twistSeriesEquiv_poly {R : Type*} [CommRing R] (u : Rˣ)
    (hu : isNilpotentUnit u) (a : ℤ) (G : Polynomial R) :
    PowerSeries.constantCoeff (twistSeriesEquiv u hu a (G : PowerSeries R)) =
      G.eval (twistScalar u a) := by
  change PowerSeries.constantCoeff (twistSeriesHom u hu a (G : PowerSeries R)) = _
  rw [twistSeriesHom_coe_poly, Polynomial.constantCoeff_coe,
    Polynomial.coeff_zero_eq_eval_zero, eval_zero_twistPolyEquiv]

/-- Induced `R`-algebra equivalence between cyclic quotients `R[X]/(f)` and `R[X]/(Tw_a f)`. -/
noncomputable def twistQuotEquiv {R : Type*} [CommRing R] (u : Rˣ) (a : ℤ) (f : Polynomial R) :
    (Polynomial R ⧸ Ideal.span {f}) ≃ₐ[R] (Polynomial R ⧸ Ideal.span {twistPolyEquiv u a f}) :=
  Ideal.quotientEquivAlg (Ideal.span {f}) (Ideal.span {twistPolyEquiv u a f})
    (twistPolyEquiv u a) (by simp [Ideal.map_span])

/-- Action of `twistQuotEquiv` on residue classes `Ideal.Quotient.mk`. -/
@[scoped simp] theorem twistQuotEquiv_mk {R : Type*} [CommRing R] (u : Rˣ) (a : ℤ)
    (f p : Polynomial R) :
    twistQuotEquiv u a f (Ideal.Quotient.mk (Ideal.span {f}) p) =
      Ideal.Quotient.mk (Ideal.span {twistPolyEquiv u a f}) (twistPolyEquiv u a p) := rfl

/-! ### Section 3: Elementary Presentations, Weierstrass Divisors, and Tate-Twist Series -/

/-- Presentation of a torsion Iwasawa module via generator unit, divisors, and defect orders. -/
structure ElementaryPresentation (R : Type*) [CommRing R] where
  /-- Chosen cyclotomic twist generator unit `u ∈ Rˣ`. -/
  genUnit : Rˣ
  /-- Elementary polynomial divisors `[f_1, ..., f_r]` in `Polynomial R`. -/
  factors : List (Polynomial R)
  /-- Cardinality factor of the finite pseudo-null kernel. -/
  kerOrder : ℕ
  /-- Cardinality factor of the finite pseudo-null cokernel. -/
  cokerOrder : ℕ

/-- Scoped `Inhabited` instance for `ElementaryPresentation R`. -/
noncomputable scoped instance instInhabitedPres {R : Type*} [CommRing R] :
    Inhabited (ElementaryPresentation R) :=
  ⟨{ genUnit := 1, factors := [1], kerOrder := 1, cokerOrder := 1 }⟩

/-- Characteristic polynomial `∏ f ∈ P.factors, f` of an `ElementaryPresentation`. -/
noncomputable def charPoly {R : Type*} [CommRing R] (P : ElementaryPresentation R) : Polynomial R :=
  P.factors.prod

/-- Characteristic principal ideal `(charPoly P)` in `Polynomial R`. -/
noncomputable def charIdeal {R : Type*} [CommRing R] (P : ElementaryPresentation R) :
    Ideal (Polynomial R) := Ideal.span {charPoly P}

/-- Direct-sum / extension composition of two elementary presentations sharing `P.genUnit`. -/
def appendPres {R : Type*} [CommRing R] (P Q : ElementaryPresentation R) :
    ElementaryPresentation R where
  genUnit := P.genUnit
  factors := P.factors ++ Q.factors
  kerOrder := P.kerOrder * Q.kerOrder
  cokerOrder := P.cokerOrder * Q.cokerOrder

/-- Multiplicativity of characteristic polynomials across `appendPres`. -/
@[scoped simp] theorem charPoly_appendPres {R : Type*} [CommRing R]
    (P Q : ElementaryPresentation R) : charPoly (appendPres P Q) = charPoly P * charPoly Q := by
  simp [charPoly, appendPres, List.prod_append]

/-- Multiplicativity of characteristic ideals across `appendPres`. -/
theorem charIdeal_appendPres {R : Type*} [CommRing R] (P Q : ElementaryPresentation R) :
    charIdeal (appendPres P Q) = charIdeal P * charIdeal Q := by
  simp [charIdeal, charPoly_appendPres, Ideal.span_singleton_mul_span_singleton]

/-- Multiplicativity of kernel and cokernel defect factors across `appendPres`. -/
theorem defect_orders_appendPres {R : Type*} [CommRing R] (P Q : ElementaryPresentation R) :
    (appendPres P Q).kerOrder = P.kerOrder * Q.kerOrder ∧
      (appendPres P Q).cokerOrder = P.cokerOrder * Q.cokerOrder := ⟨rfl, rfl⟩

/-- Tate twist `M(i - 1)` of an `ElementaryPresentation`. -/
noncomputable def tateTwistPres {R : Type*} [CommRing R] (P : ElementaryPresentation R) (i : ℕ) :
    ElementaryPresentation R where
  genUnit := P.genUnit
  factors := P.factors.map (coatesPolyEquiv P.genUnit i)
  kerOrder := P.kerOrder
  cokerOrder := P.cokerOrder

/-- **Coates–Lichtenbaum Tate-Twist Characteristic Polynomial Formula**. -/
theorem charPoly_tateTwistPres {R : Type*} [CommRing R] (P : ElementaryPresentation R) (i : ℕ) :
    charPoly (tateTwistPres P i) = coatesPolyEquiv P.genUnit i (charPoly P) := by
  simp [charPoly, tateTwistPres, map_list_prod]

/-- **Coates–Lichtenbaum Tate-Twist Characteristic Ideal Identity**. -/
theorem charIdeal_tateTwistPres {R : Type*} [CommRing R] (P : ElementaryPresentation R) (i : ℕ) :
    charIdeal (tateTwistPres P i) =
      Ideal.map (coatesPolyEquiv P.genUnit i).toRingHom (charIdeal P) := by
  simp [charIdeal, charPoly_tateTwistPres, Ideal.map_span]

/-- Constant-term evaluation of `charPoly (tateTwistPres P i)` at `0`. -/
theorem eval_zero_charPoly_tateTwistPres {R : Type*} [CommRing R]
    (P : ElementaryPresentation R) (i : ℕ) :
    (charPoly (tateTwistPres P i)).eval 0 = (charPoly P).eval (coatesScalar P.genUnit i) := by
  rw [charPoly_tateTwistPres, eval_zero_coatesPolyEquiv]

/-- Distinguished (Weierstrass) polynomial predicate over `ℤ_[l]`. -/
def isWeierstrass (l : ℕ) [Fact l.Prime] (f : Polynomial ℤ_[l]) : Prop :=
  f.Monic ∧ ∀ k : ℕ, (k : WithBot ℕ) < f.degree → (l : ℤ_[l]) ∣ f.coeff k

/-- A linear polynomial `X + C c` over `ℤ_[l]` is Weierstrass iff `l ∣ c`. -/
theorem isWeierstrass_X_add_C_iff (l : ℕ) [Fact l.Prime] (c : ℤ_[l]) :
    isWeierstrass l (Polynomial.X + Polynomial.C c) ↔ (l : ℤ_[l]) ∣ c := by
  have hdeg : (Polynomial.X + Polynomial.C c).degree = 1 := degree_X_add_C c
  refine ⟨fun ⟨_, hdiv⟩ ↦ ?_, fun hc ↦ ⟨monic_X_add_C c, fun k hk ↦ ?_⟩⟩
  · have h0 : ((0 : ℕ) : WithBot ℕ) < (Polynomial.X + Polynomial.C c).degree := by
      rw [hdeg]
      decide
    simpa using hdiv 0 h0
  · rw [hdeg] at hk
    cases k with
    | zero => simpa using hc
    | succ m => exact absurd hk (not_lt_of_ge (WithBot.coe_le_coe.mpr (Nat.succ_pos m)))

/-- Admissibility predicate for an `ElementaryPresentation` at twist weight `i`. -/
def isAdmissiblePres {R : Type*} [CommRing R] (P : ElementaryPresentation R) (i : ℕ) : Prop :=
  0 < P.kerOrder ∧ 0 < P.cokerOrder ∧ P.factors ≠ [] ∧
    (charPoly P).eval (coatesScalar P.genUnit i) ≠ 0

/-- Four-term exact sequence finite cardinality law `|M| * |C| = |K| * |D|` for `R`-linear maps. -/
theorem exact_four_term_card_mul {R K M D C : Type*} [CommRing R]
    [AddCommGroup K] [AddCommGroup M] [AddCommGroup D] [AddCommGroup C]
    [Module R K] [Module R M] [Module R D] [Module R C] [Finite M] [Finite C]
    (α : K →ₗ[R] M) (φ : M →ₗ[R] D) (β : D →ₗ[R] C)
    (hα : Function.Injective α) (hExact1 : LinearMap.range α = LinearMap.ker φ)
    (hExact2 : LinearMap.range φ = LinearMap.ker β) (hβ : Function.Surjective β) :
    0 < Nat.card M * Nat.card C ∧ Nat.card M * Nat.card C = Nat.card K * Nat.card D := by
  refine ⟨Nat.mul_pos Nat.card_pos Nat.card_pos, ?_⟩
  have hK : Nat.card K = Nat.card φ.toAddMonoidHom.ker :=
    (Nat.card_congr (LinearEquiv.ofInjective α hα).toEquiv).trans
      (congr_arg (fun S : AddSubgroup M ↦ Nat.card S) (congr_arg Submodule.toAddSubgroup hExact1))
  have hIm : Nat.card (M ⧸ φ.toAddMonoidHom.ker) = Nat.card β.toAddMonoidHom.ker :=
    (Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ.toAddMonoidHom).toEquiv).trans
      (congr_arg (fun S : AddSubgroup D ↦ Nat.card S) (congr_arg Submodule.toAddSubgroup hExact2))
  have hC : Nat.card (D ⧸ β.toAddMonoidHom.ker) = Nat.card C :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective β.toAddMonoidHom hβ).toEquiv
  have hLagM := AddSubgroup.card_mul_index φ.toAddMonoidHom.ker
  have hLagD := AddSubgroup.card_mul_index β.toAddMonoidHom.ker
  rw [AddSubgroup.index_eq_card] at hLagM hLagD
  calc
    Nat.card M * Nat.card C =
        (Nat.card φ.toAddMonoidHom.ker * Nat.card (M ⧸ φ.toAddMonoidHom.ker)) *
          Nat.card (D ⧸ β.toAddMonoidHom.ker) := by rw [hLagM, hC]
    _ = Nat.card K * (Nat.card β.toAddMonoidHom.ker * Nat.card (D ⧸ β.toAddMonoidHom.ker)) := by
        rw [hK, hIm, mul_assoc]
    _ = Nat.card K * Nat.card D := by rw [hLagD]

/-! ### Section 4: Polynomial Division, Coinvariant Exactness, and `l`-Adic Order Formula -/

/-- Explicit polynomial division quotient `(G(X) - G(c)) / (X - c)` via monic division. -/
noncomputable def evalDivQuot {R : Type*} [CommRing R] (G : Polynomial R) (c : R) : Polynomial R :=
  G /ₘ (Polynomial.X - Polynomial.C c)

/-- Remainder theorem division identity `G - C (G.eval c) = (X - C c) * evalDivQuot G c`. -/
theorem poly_sub_eval_eq_mul_div {R : Type*} [CommRing R] (G : Polynomial R) (c : R) :
    G - Polynomial.C (G.eval c) = (Polynomial.X - Polynomial.C c) * evalDivQuot G c := by
  have hdiv := Polynomial.modByMonic_add_div G (Polynomial.X - Polynomial.C c)
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hdiv
  exact sub_eq_iff_eq_add'.mpr hdiv.symm

/-- Ideal identity `(G, X - C c) = (C (G.eval c), X - C c)` in `Polynomial R`. -/
theorem span_poly_sup_X_sub_C {R : Type*} [CommRing R] (G : Polynomial R) (c : R) :
    Ideal.span ({G} : Set (Polynomial R)) ⊔
        Ideal.span ({Polynomial.X - Polynomial.C c} : Set (Polynomial R)) =
      Ideal.span ({Polynomial.C (G.eval c), Polynomial.X - Polynomial.C c} :
        Set (Polynomial R)) := by
  have hX : (Polynomial.X - Polynomial.C c) * evalDivQuot G c ∈
      Ideal.span ({Polynomial.X - Polynomial.C c} : Set (Polynomial R)) :=
    Ideal.mem_span_singleton.mpr ⟨evalDivQuot G c, rfl⟩
  rw [Ideal.span_insert]
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
  · rw [Ideal.span_singleton_le_iff_mem]
    have hsum := Submodule.add_mem _ (Ideal.mem_sup_right hX)
      (Ideal.mem_sup_left (Ideal.mem_span_singleton_self (Polynomial.C (G.eval c))))
    rwa [← poly_sub_eval_eq_mul_div, sub_add_cancel] at hsum
  · rw [Ideal.span_singleton_le_iff_mem]
    have hsub := Submodule.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self G))
      (Ideal.mem_sup_right hX)
    rwa [← poly_sub_eval_eq_mul_div, sub_sub_cancel] at hsub

/-- Multiplication by the shifted indeterminate `X - C c` on `Polynomial R ⧸ Ideal.span {G}`. -/
noncomputable def coinvEndo {R : Type*} [CommRing R] (G : Polynomial R) (c : R) :
    (Polynomial R ⧸ Ideal.span {G}) →ₗ[R] (Polynomial R ⧸ Ideal.span {G}) :=
  LinearMap.mulLeft R (Ideal.Quotient.mk (Ideal.span {G}) (Polynomial.X - Polynomial.C c))

/-- Over an integral domain `R`, `coinvEndo G c` is injective whenever `G.eval c ≠ 0`. -/
theorem coinvEndo_injective_of_eval_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {G : Polynomial R} {c : R} (hG : G.eval c ≠ 0) : Function.Injective (coinvEndo G c) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rcases Ideal.Quotient.mk_surjective x with ⟨H, rfl⟩
  rw [LinearMap.mem_ker, coinvEndo, LinearMap.mulLeft_apply, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
  rcases hx with ⟨Q, hQ⟩
  have heval := congr_arg (Polynomial.eval c) hQ
  simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul] at heval
  rcases Polynomial.dvd_iff_isRoot.mpr ((mul_eq_zero.mp heval.symm).resolve_left hG) with ⟨Q1, rfl⟩
  have hH : H = G * Q1 := mul_left_cancel₀ (monic_X_sub_C c).ne_zero (by
    rw [hQ]
    ring)
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨Q1, hH⟩)

/-- The image of `coinvEndo G c` as an additive subgroup coincides with `(X - C c) · (R[X]/(G))`. -/
theorem range_coinvEndo_toAddSubgroup {R : Type*} [CommRing R] (G : Polynomial R) (c : R) :
    (LinearMap.range (coinvEndo G c)).toAddSubgroup =
      (Ideal.map (Ideal.Quotient.mk (Ideal.span {G}))
        (Ideal.span {Polynomial.X - Polynomial.C c})).toAddSubgroup := by
  ext x
  simp only [Submodule.mem_toAddSubgroup, LinearMap.mem_range, Ideal.map_span,
    Set.image_singleton, Ideal.mem_span_singleton]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩, fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩⟩

/-- Canonical `R`-algebra isomorphism `(R[X]/(G)) / (X - C c) ≃ₐ[R] R / (G.eval c)`. -/
noncomputable def coinvQuotEquiv {R : Type*} [CommRing R] (G : Polynomial R) (c : R) :
    ((Polynomial R ⧸ Ideal.span {G}) ⧸
        Ideal.map (Ideal.Quotient.mkₐ R (Ideal.span {G}))
          (Ideal.span {Polynomial.X - Polynomial.C c})) ≃ₐ[R]
      (R ⧸ Ideal.span {G.eval c}) :=
  (DoubleQuot.quotQuotEquivQuotSupₐ R (Ideal.span {G})
    (Ideal.span {Polynomial.X - Polynomial.C c})).trans <|
    (Ideal.quotientEquivAlgOfEq R (span_poly_sup_X_sub_C G c)).trans <|
      Polynomial.quotientSpanCXSubCAlgEquiv (G.eval c) c

/-- Cardinality equality `|(R[X]/(G)) / (X - C c)| = |R / (G.eval c)|` over any `CommRing R`. -/
theorem card_coinvQuot_eq_card_quot {R : Type*} [CommRing R] (G : Polynomial R) (c : R) :
    Nat.card ((Polynomial R ⧸ Ideal.span {G}) ⧸
        Ideal.map (Ideal.Quotient.mk (Ideal.span {G}))
          (Ideal.span {Polynomial.X - Polynomial.C c})) =
      Nat.card (R ⧸ Ideal.span {G.eval c}) :=
  Nat.card_congr (coinvQuotEquiv G c).toEquiv

/-- The canonical coinvariant isomorphism preserves the multiplicative identity `1`. -/
@[scoped simp] theorem coinvQuotEquiv_one {R : Type*} [CommRing R] (G : Polynomial R) (c : R) :
    coinvQuotEquiv G c 1 = 1 := map_one (coinvQuotEquiv G c)

/-- Ideal identity showing that `u^{i-1}(1 + X) - 1` generates `(X - C (u^{1-i} - 1))`. -/
theorem twisted_gen_span_eq_X_sub_coatesScalar {R : Type*} [CommRing R] (u : Rˣ) (i : ℕ) :
    Ideal.span ({Polynomial.C ((shiftUnit u ((i : ℤ) - 1) : Rˣ) : R) * (1 + Polynomial.X) - 1} :
        Set (Polynomial R)) =
      Ideal.span ({Polynomial.X - Polynomial.C (coatesScalar u i)} : Set (Polynomial R)) := by
  let v : R := (shiftUnit u ((i : ℤ) - 1) : Rˣ)
  let w : R := (coatesUnit u i : Rˣ)
  have hvw : v * w = 1 := by
    simpa [v, w, mul_comm] using congr_arg Units.val (coatesUnit_mul_opp u i)
  have hfac : Polynomial.C v * (1 + Polynomial.X) - 1 =
      Polynomial.C v * (Polynomial.X - Polynomial.C (coatesScalar u i)) := by
    change Polynomial.C v * (1 + Polynomial.X) - 1 =
      Polynomial.C v * (Polynomial.X - Polynomial.C (w - 1))
    calc
      Polynomial.C v * (1 + Polynomial.X) - 1 =
          Polynomial.C v * (1 + Polynomial.X) - Polynomial.C (v * w) := by rw [hvw, map_one]
      _ = Polynomial.C v * (Polynomial.X - Polynomial.C (w - 1)) := by
          rw [map_mul, map_sub, map_one]
          ring
  rw [hfac]
  exact Ideal.span_singleton_mul_left_unit ((shiftUnit u ((i : ℤ) - 1)).isUnit.map Polynomial.C) _

/-- The canonical pro-`l` topological generator unit `1 + l ∈ (ℤ_[l])ˣ` for a prime `l`. -/
noncomputable def padicGenUnit (l : ℕ) [Fact l.Prime] : (ℤ_[l])ˣ :=
  PadicInt.mkUnits (u := 1 + (l : ℚ_[l])) (by
    have hlt : ‖(l : ℚ_[l])‖ < ‖(1 : ℚ_[l])‖ := by
      rw [norm_one, Padic.norm_p]
      exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (Fact.out : l.Prime).one_lt)
    rw [add_comm, Padic.add_eq_max_of_ne hlt.ne, max_eq_right hlt.le, norm_one])

/-- Underlying value of `padicGenUnit l` in `ℤ_[l]` is `1 + l`. -/
@[scoped simp] theorem val_padicGenUnit (l : ℕ) [Fact l.Prime] :
    ((padicGenUnit l : (ℤ_[l])ˣ) : ℤ_[l]) = 1 + (l : ℤ_[l]) := by
  ext
  simp [padicGenUnit]

/-- For every integer exponent `a ∈ ℤ`, `(1 + l) ^ a - 1` is divisible by `l` in `ℤ_[l]`. -/
theorem dvd_twistScalar_padicGenUnit (l : ℕ) [Fact l.Prime] (a : ℤ) :
    (l : ℤ_[l]) ∣ twistScalar (padicGenUnit l) a := by
  have hp0 : PadicInt.toZMod ((l : ℕ) : ℤ_[l]) = 0 := by rw [map_natCast, CharP.cast_eq_zero]
  let φ : (ℤ_[l])ˣ →* (ZMod l)ˣ := Units.map (PadicInt.toZMod (p := l)).toMonoidHom
  have hφu : φ (padicGenUnit l) = 1 := by
    ext
    change PadicInt.toZMod ((padicGenUnit l : (ℤ_[l])ˣ) : ℤ_[l]) = 1
    rw [val_padicGenUnit, map_add, map_one, hp0, add_zero]
  have hval : PadicInt.toZMod ((shiftUnit (padicGenUnit l) a : (ℤ_[l])ˣ) : ℤ_[l]) = 1 :=
    congr_arg Units.val (by rw [shiftUnit, map_zpow, hφu, one_zpow] :
      φ (shiftUnit (padicGenUnit l) a) = 1)
  have hker : twistScalar (padicGenUnit l) a ∈ RingHom.ker (PadicInt.toZMod (p := l)) := by
    rw [RingHom.mem_ker, twistScalar, map_sub, hval, map_one, sub_self]
  rwa [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hker

/-- For every weight `i ∈ ℕ`, `l` divides `coatesScalar (padicGenUnit l) i` in `ℤ_[l]`. -/
theorem dvd_coatesScalar_padicGenUnit (l : ℕ) [Fact l.Prime] (i : ℕ) :
    (l : ℤ_[l]) ∣ coatesScalar (padicGenUnit l) i :=
  dvd_twistScalar_padicGenUnit l ((1 : ℤ) - (i : ℤ))

/-- `coatesScalar (padicGenUnit l) i` is topologically nilpotent (`‖c‖ < 1`) in `ℤ_[l]`. -/
theorem norm_coatesScalar_lt_one (l : ℕ) [Fact l.Prime] (i : ℕ) :
    ‖coatesScalar (padicGenUnit l) i‖ < 1 := by
  rcases dvd_coatesScalar_padicGenUnit l i with ⟨w, hw⟩
  rw [hw, mul_comm]
  refine PadicInt.norm_lt_one_mul ?_
  rw [PadicInt.norm_p]
  exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (Fact.out : l.Prime).one_lt)

/-- Ring isomorphism `ℤ_[l] ⧸ (x) ≃+* ZMod (l ^ x.valuation)` for nonzero `x ∈ ℤ_[l]`. -/
noncomputable def padicQuotEquiv (l : ℕ) [Fact l.Prime] {x : ℤ_[l]} (hx : x ≠ 0) :
    (ℤ_[l] ⧸ Ideal.span {x}) ≃+* ZMod (l ^ x.valuation) :=
  have hspan : Ideal.span ({x} : Set ℤ_[l]) =
      RingHom.ker (PadicInt.toZModPow x.valuation : ℤ_[l] →+* ZMod (l ^ x.valuation)) := by
    rw [PadicInt.ker_toZModPow]
    conv_lhs => rw [PadicInt.unitCoeff_spec hx]
    exact Ideal.span_singleton_mul_left_unit (PadicInt.unitCoeff hx).isUnit _
  (Ideal.quotEquivOfEq hspan).trans
    (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective (PadicInt.toZModPow _)))

/-- Exact finite quotient order `Nat.card (ℤ_[l] ⧸ (x)) = l ^ x.valuation` for `x ≠ 0`. -/
theorem card_padicQuot_eq_pow_valuation (l : ℕ) [Fact l.Prime] {x : ℤ_[l]} (hx : x ≠ 0) :
    Nat.card (ℤ_[l] ⧸ Ideal.span {x}) = l ^ x.valuation := by
  have h_inst_653 : NeZero (l ^ x.valuation) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  rw [Nat.card_congr (padicQuotEquiv l hx).toEquiv, Nat.card_zmod]

/-- The finite `ℤ_[l]` quotient ring isomorphism maps `1` to `1`. -/
@[scoped simp] theorem padicQuotEquiv_one (l : ℕ) [Fact l.Prime] {x : ℤ_[l]} (hx : x ≠ 0) :
    padicQuotEquiv l hx 1 = 1 := map_one (padicQuotEquiv l hx)

/-- **Cyclic Coates–Lichtenbaum Coinvariant Order Formula**. -/
theorem card_cyclic_coates_coinv (l : ℕ) [Fact l.Prime] (G : Polynomial ℤ_[l])
    (u : (ℤ_[l])ˣ) (i : ℕ) (hG : G.eval (coatesScalar u i) ≠ 0) :
    Nat.card ((Polynomial ℤ_[l] ⧸ Ideal.span {G}) ⧸
        Ideal.map (Ideal.Quotient.mk (Ideal.span {G}))
          (Ideal.span {Polynomial.X - Polynomial.C (coatesScalar u i)})) =
      l ^ (G.eval (coatesScalar u i)).valuation := by
  rw [card_coinvQuot_eq_card_quot, card_padicQuot_eq_pow_valuation l hG]

/-- Predicate characterizing polynomials `U ∈ ℤ_[l][X]` that become units in `ℤ_[l]⟦X⟧`. -/
def isIwasawaUnit (l : ℕ) [Fact l.Prime] (U : Polynomial ℤ_[l]) : Prop := IsUnit (U.eval 0)

/-- `U ∈ ℤ_[l][X]` satisfies `isIwasawaUnit` iff `(U : PowerSeries ℤ_[l])` is a unit. -/
theorem isIwasawaUnit_iff_powerSeries_isUnit (l : ℕ) [Fact l.Prime] (U : Polynomial ℤ_[l]) :
    isIwasawaUnit l U ↔ IsUnit (U : PowerSeries ℤ_[l]) := by
  rw [isIwasawaUnit, PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe,
    Polynomial.coeff_zero_eq_eval_zero]

/-- Evaluating an Iwasawa-invertible polynomial `U` at any `c ∈ ℤ_[l]` with `l ∣ c` gives a unit. -/
theorem isUnit_eval_of_isIwasawaUnit {l : ℕ} [Fact l.Prime] {U : Polynomial ℤ_[l]}
    {c : ℤ_[l]} (hU : isIwasawaUnit l U) (hc : (l : ℤ_[l]) ∣ c) : IsUnit (U.eval c) := by
  have hdvd : c ∣ U.eval c - U.eval 0 := by simpa using Polynomial.sub_dvd_eval_sub c 0 U
  rcases dvd_trans hc hdvd with ⟨w, hw⟩
  have hlt : ‖U.eval c - U.eval 0‖ < 1 := by
    rw [hw, mul_comm]
    refine PadicInt.norm_lt_one_mul ?_
    rw [PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (Fact.out : l.Prime).one_lt)
  have hu0 : ‖U.eval 0‖ = 1 := PadicInt.isUnit_iff.mp hU
  have hadd : ‖U.eval c + (-U.eval 0)‖ < ‖-U.eval 0‖ := by rwa [norm_neg, hu0, ← sub_eq_add_neg]
  have heq : ‖U.eval c‖ = ‖U.eval 0‖ := by simpa using PadicInt.norm_eq_of_norm_add_lt_right hadd
  exact PadicInt.isUnit_iff.mpr (heq.trans hu0)

private theorem valuation_unit_zero {l : ℕ} [Fact l.Prime] (v : (ℤ_[l])ˣ) :
    (v : ℤ_[l]).valuation = 0 := by
  have hn : ‖(v : ℤ_[l])‖ = 1 := PadicInt.norm_units v
  rw [PadicInt.norm_eq_zpow_neg_valuation v.ne_zero] at hn
  have hp1 : (1 : ℝ) < l := Nat.one_lt_cast.mpr (Fact.out : l.Prime).one_lt
  have hz : (-(v : ℤ_[l]).valuation : ℤ) = 0 :=
    (zpow_eq_one_iff_right₀ (by positivity) hp1.ne').mp hn
  omega

/-- **`l`-Adic Valuation Invariance under Iwasawa Units**. -/
theorem valuation_mul_isIwasawaUnit_eq {l : ℕ} [Fact l.Prime] {U G : Polynomial ℤ_[l]}
    {c : ℤ_[l]} (hU : isIwasawaUnit l U) (hc : (l : ℤ_[l]) ∣ c) (hG : G.eval c ≠ 0) :
    ((U * G).eval c).valuation = (G.eval c).valuation := by
  rcases isUnit_eval_of_isIwasawaUnit hU hc with ⟨v, hv⟩
  rw [Polynomial.eval_mul, ← hv, PadicInt.valuation_mul v.ne_zero hG, valuation_unit_zero v,
    zero_add]

/-- Valuation invariance under multiplication by any polynomial unit `U ∈ (ℤ_[l][X])ˣ`. -/
theorem valuation_mul_polyUnit_eq {l : ℕ} [Fact l.Prime] (U : (Polynomial ℤ_[l])ˣ)
    {G : Polynomial ℤ_[l]} {c : ℤ_[l]} (hG : G.eval c ≠ 0) :
    (((U : Polynomial ℤ_[l]) * G).eval c).valuation = (G.eval c).valuation := by
  rcases U.isUnit.map (Polynomial.evalRingHom c) with ⟨v, hv⟩
  simp only [coe_evalRingHom] at hv
  rw [Polynomial.eval_mul, ← hv, PadicInt.valuation_mul v.ne_zero hG, valuation_unit_zero v,
    zero_add]

/-- Integer `padicValInt` invariance under multiplication by `U` with `IsCoprime (U.eval 0) l`. -/
theorem padicValInt_mul_unit_eval_eq (l : ℕ) [Fact l.Prime] {U G : Polynomial ℤ} {c : ℤ}
    (hlc : (l : ℤ) ∣ c) (hU : IsCoprime (U.eval 0) (l : ℤ)) (hG : G.eval c ≠ 0) :
    padicValInt l ((U * G).eval c) = padicValInt l (G.eval c) := by
  have hldvd : (l : ℤ) ∣ U.eval c - U.eval 0 :=
    dvd_trans hlc (by simpa using Polynomial.sub_dvd_eval_sub c 0 U)
  have hnotdvd : ¬ ((l : ℤ) ∣ U.eval c) := by
    intro hdiv
    have h0div : (l : ℤ) ∣ U.eval 0 := by
      have hsub := dvd_sub hdiv hldvd
      rwa [sub_sub_cancel] at hsub
    have habs := Int.isUnit_iff_natAbs_eq.mp (hU.isUnit_of_dvd' h0div dvd_rfl)
    exact (Fact.out : l.Prime).ne_one (by simpa using habs)
  have hUc_ne : U.eval c ≠ 0 := fun hz ↦ hnotdvd (hz ▸ dvd_zero _)
  rw [Polynomial.eval_mul, padicValInt.mul hUc_ne hG, padicValInt.eq_zero_of_not_dvd hnotdvd,
    zero_add]

/-- Agreement between `x.valuation` on `ℤ_[l]` and `padicValRat l q` when `(x : ℚ_[l]) = q`. -/
theorem valuation_eq_padicValRat_of_coe (l : ℕ) [Fact l.Prime] {x : ℤ_[l]} {q : ℚ}
    (hxq : (x : ℚ_[l]) = (q : ℚ_[l])) (hq0 : q ≠ 0) :
    x ≠ 0 ∧ ((x.valuation : ℕ) : ℤ) = padicValRat l q := by
  refine ⟨fun hz ↦ hq0 (Rat.cast_eq_zero.mp (hxq.symm.trans (by rw [hz, PadicInt.coe_zero]))), ?_⟩
  rw [← PadicInt.valuation_coe, hxq, Padic.valuation_ratCast]

/-! ### Section 5: Pseudo-Isomorphism Invariance and Totally Real Coates–Lichtenbaum Descent -/

/-- Finite-index subgroup invariance `[I : τ(I)] = [D : τ(D)]` for injective `τ : D →+ D`. -/
theorem addSubgroup_coinv_index_eq {D : Type*} [AddCommGroup D] (τ : D →+ D)
    (I : AddSubgroup D) (hτ : Function.Injective τ) (hMap : I.map τ ≤ I) [Finite (D ⧸ I)] :
    (I.map τ).relIndex I = τ.range.index := by
  have h1 : (I.map τ).relIndex I * I.index = (I.map τ).index := AddSubgroup.relIndex_mul_index hMap
  rw [AddSubgroup.index_map_of_injective I hτ, mul_comm I.index] at h1
  exact mul_right_cancel₀ AddSubgroup.index_ne_zero_of_finite h1

/-- **Coates–Lichtenbaum Pseudo-Isomorphism Herbrand Formula (Lemma 1.3 / Theorem 1.2)**. -/
theorem pseudo_iso_coinv_index_eq {M D : Type*} [AddCommGroup M] [AddCommGroup D]
    (φ : M →+ D) (τM : M →+ M) (τD : D →+ D) (hComm : ∀ m : M, φ (τM m) = τD (φ m))
    (hτD : Function.Injective τD) [Finite φ.ker] [Finite (D ⧸ φ.range)] :
    τM.range.index = Nat.card τM.ker * τD.range.index := by
  have hMapI : φ.range.map τD ≤ φ.range := fun _ ⟨_, ⟨m, hm⟩, hy⟩ ↦
    ⟨τM m, by rw [← hy, ← hm, hComm]⟩
  have hI_idx := addSubgroup_coinv_index_eq τD φ.range hτD hMapI
  let ψ : M →+ φ.range := φ.rangeRestrict
  let τI : φ.range →+ φ.range :=
    ⟨⟨fun x ↦ ⟨τD x.1, hMapI ⟨x.1, x.2, rfl⟩⟩, Subtype.ext (map_zero τD)⟩,
      fun x y ↦ Subtype.ext (map_add τD x.1 y.1)⟩
  have hτI_range : τI.range.index = (φ.range.map τD).relIndex φ.range := by
    have hsub : τI.range = (φ.range.map τD).addSubgroupOf φ.range := by
      ext ⟨y, hy⟩
      simp only [AddMonoidHom.mem_range, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_map]
      exact ⟨fun ⟨⟨z, hz⟩, hzy⟩ ↦ ⟨z, hz, congr_arg Subtype.val hzy⟩,
        fun ⟨z, hz, hzy⟩ ↦ ⟨⟨z, hz⟩, Subtype.ext hzy⟩⟩
    rw [hsub]
    rfl
  let L : AddSubgroup M := τI.range.comap ψ
  have hle : τM.range ≤ L := fun _ ⟨m, hm⟩ ↦ hm ▸ ⟨ψ m, Subtype.ext (hComm m).symm⟩
  have hL_idx := AddSubgroup.index_comap_of_surjective τI.range φ.rangeRestrict_surjective
  have hL_eq : L = τM.range ⊔ φ.ker := by
    apply le_antisymm
    · rintro m ⟨⟨_, ⟨m0, rfl⟩⟩, hy⟩
      have hpm : φ m = φ (τM m0) := (congr_arg Subtype.val hy).symm.trans (hComm m0).symm
      rw [(add_sub_cancel (τM m0) m).symm]
      exact AddSubgroup.add_mem_sup ⟨m0, rfl⟩
        (by rw [AddMonoidHom.mem_ker, map_sub, hpm, sub_self])
    · refine sup_le hle fun k hk ↦ ⟨0, Subtype.ext ?_⟩
      change τD 0 = φ k
      rw [map_zero, AddMonoidHom.mem_ker.mp hk]
  have hrel : τM.range.relIndex L = τM.range.relIndex φ.ker := by
    rw [hL_eq, AddSubgroup.relIndex_sup_left]
  have hinf : (τM.range ⊓ φ.ker : AddSubgroup M) = φ.ker.map τM := by
    ext x
    simp only [AddSubgroup.mem_inf, AddMonoidHom.mem_range, AddMonoidHom.mem_ker,
      AddSubgroup.mem_map]
    refine ⟨fun ⟨⟨m, hm⟩, hpm⟩ ↦ ⟨m, hτD ?_, hm⟩, fun ⟨m, hm, hmx⟩ ↦ ⟨⟨m, hmx⟩, ?_⟩⟩
    · rw [← hComm m, hm, hpm, map_zero]
    · rw [← hmx, hComm m, hm, map_zero]
  have hker_sub : τM.ker ≤ φ.ker := fun m hm ↦ AddMonoidHom.mem_ker.mpr
    (hτD (by rw [← hComm m, AddMonoidHom.mem_ker.mp hm, map_zero, map_zero]))
  let τK : φ.ker →+ φ.ker.map τM :=
    ⟨⟨fun k ↦ ⟨τM k.1, ⟨k.1, k.2, rfl⟩⟩, Subtype.ext (map_zero τM)⟩,
      fun a b ↦ Subtype.ext (map_add τM a.1 b.1)⟩
  have hτK_ker : Nat.card τK.ker = Nat.card τM.ker := Nat.card_congr
    ⟨fun x ↦ ⟨x.1.1, congr_arg Subtype.val x.2⟩, fun y ↦ ⟨⟨y.1, hker_sub y.2⟩, Subtype.ext y.2⟩,
      fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext rfl⟩
  have hcardK1 : τM.range.relIndex φ.ker * Nat.card (φ.ker.map τM) = Nat.card φ.ker := by
    rw [← hinf]
    exact AddSubgroup.relIndex_mul_card τM.range φ.ker
  have hcardK2 : Nat.card τM.ker * Nat.card (φ.ker.map τM) = Nat.card φ.ker := by
    rw [← hτK_ker]
    exact AddSubgroup.card_ker_mul_card_of_surjective
      (f := τK) (fun ⟨_, ⟨k, hk, rfl⟩⟩ ↦ ⟨⟨k, hk⟩, rfl⟩)
  have hmap_pos : Nat.card (φ.ker.map τM) ≠ 0 := by
    have hfin : Finite (φ.ker.map τM) := Finite.Set.finite_image _ _
    exact Nat.pos_iff_ne_zero.mp (@Nat.card_pos _ _ hfin)
  have hrel_eq : τM.range.relIndex φ.ker = Nat.card τM.ker :=
    mul_right_cancel₀ hmap_pos (hcardK1.trans hcardK2.symm)
  calc
    τM.range.index = τM.range.relIndex L * L.index := (AddSubgroup.relIndex_mul_index hle).symm
    _ = Nat.card τM.ker * τD.range.index := by rw [hrel, hrel_eq, hL_idx, hτI_range, hI_idx]

/-- For injective `τM, τD`, any pseudo-isomorphism `φ` preserves `Nat.card` of coinvariants. -/
theorem pseudo_iso_coinv_card_of_injective {M D : Type*} [AddCommGroup M] [AddCommGroup D]
    (φ : M →+ D) (τM : M →+ M) (τD : D →+ D) (hComm : ∀ m : M, φ (τM m) = τD (φ m))
    (hτM : Function.Injective τM) (hτD : Function.Injective τD)
    [Finite φ.ker] [Finite (D ⧸ φ.range)] :
    Nat.card (M ⧸ τM.range) = Nat.card (D ⧸ τD.range) := by
  have hker1 : Nat.card τM.ker = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b ↦ Subtype.ext (hτM (a.2.trans b.2.symm))⟩, ⟨0⟩⟩
  have hidx := pseudo_iso_coinv_index_eq φ τM τD hComm hτD
  rwa [hker1, one_mul, AddSubgroup.index_eq_card, AddSubgroup.index_eq_card] at hidx

/-- Multi-factor diagonal product coinvariant cardinality formula over `ℤ_[l]`. -/
theorem card_pi_coates_coinv (l : ℕ) [Fact l.Prime] {ι : Type*} [Fintype ι]
    (f : ι → Polynomial ℤ_[l]) (u : (ℤ_[l])ˣ) (i : ℕ)
    (hProd : (∏ j : ι, f j).eval (coatesScalar u i) ≠ 0) :
    Nat.card (∀ j : ι, (Polynomial ℤ_[l] ⧸ Ideal.span {f j}) ⧸
        Ideal.map (Ideal.Quotient.mk (Ideal.span {f j}))
          (Ideal.span {Polynomial.X - Polynomial.C (coatesScalar u i)})) =
      l ^ ((∏ j : ι, f j).eval (coatesScalar u i)).valuation := by
  classical
  rw [Polynomial.eval_prod] at hProd ⊢
  have hj_ne : ∀ j : ι, (f j).eval (coatesScalar u i) ≠ 0 := fun j ↦
    Finset.prod_ne_zero_iff.mp hProd j (Finset.mem_univ j)
  rw [Nat.card_pi]
  simp_rw [fun j ↦ card_cyclic_coates_coinv l (f j) u i (hj_ne j)]
  have hval_prod : ∀ s : Finset ι, (∀ j ∈ s, (f j).eval (coatesScalar u i) ≠ 0) →
      ∏ j ∈ s, l ^ ((f j).eval (coatesScalar u i)).valuation =
        l ^ (∏ j ∈ s, (f j).eval (coatesScalar u i)).valuation := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      intro hs
      have ha0 := hs a (Finset.mem_insert_self a s)
      have hs0 : ∀ j ∈ s, (f j).eval (coatesScalar u i) ≠ 0 :=
        fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        PadicInt.valuation_mul ha0 (Finset.prod_ne_zero_iff.mpr hs0), pow_add, ih hs0]
  exact hval_prod Finset.univ (fun j _ ↦ hj_ne j)

/-- Odd parity character predicate `3 ≤ l ∧ χ (-1) = -1` on `MulChar (ZMod l) ℤ`. -/
def isOddChar {l : ℕ} (χ : MulChar (ZMod l) ℤ) : Prop := 3 ≤ l ∧ χ (-1) = -1

/-- Higher even Tate weight predicate `Even i ∧ 2 ≤ i`. -/
def isEvenWeight (i : ℕ) : Prop := Even i ∧ 2 ≤ i

/-- For any even integer `i`, `(1 : ℤ) - (i : ℤ)` is odd, so `((-1 : ℤˣ) ^ (1 - i) : ℤ) = -1`. -/
theorem neg_one_zpow_one_sub_of_even {i : ℕ} (hi : Even i) :
    ((shiftUnit (-1 : ℤˣ) ((1 : ℤ) - (i : ℤ)) : ℤˣ) : ℤ) = -1 := by
  rcases hi with ⟨k, rfl⟩
  have hodd : Odd ((1 : ℤ) - ((k + k : ℕ) : ℤ)) := by
    refine ⟨-(k : ℤ), ?_⟩
    push_cast
    ring
  rw [shiftUnit, Odd.neg_one_zpow hodd]
  rfl

/-! ### Section 6: Concrete Closed Ground Producers and Ground Theorems (`l = 3, 5, 7`) -/

/-- Closed unit `4 = 1 + 3 ∈ (ZMod 81)ˣ` with inverse `61`. -/
def zmod81Unit : (ZMod 81)ˣ := ⟨4, 61, by decide, by decide⟩

/-- Closed rational generator unit `4 = 1 + 3 ∈ ℚˣ` for `l = 3`. -/
def ratUnitThree : ℚˣ := Units.mk0 4 (by norm_num)

/-- Closed rational generator unit `6 = 1 + 5 ∈ ℚˣ` for `l = 5`. -/
def ratUnitFive : ℚˣ := Units.mk0 6 (by norm_num)

/-- Closed rational generator unit `8 = 1 + 7 ∈ ℚˣ` for `l = 7`. -/
def ratUnitSeven : ℚˣ := Units.mk0 8 (by norm_num)

/-- Closed ground `ElementaryPresentation` over `ℤ_[3]` with `[X + 3, X^2 + 3 X + 9]`. -/
noncomputable def presPadic3 : ElementaryPresentation ℤ_[3] :=
  ⟨padicGenUnit 3, [Polynomial.X + Polynomial.C 3,
    Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + Polynomial.C 9], 1, 3⟩

/-- Closed ground `ElementaryPresentation` over `ℤ_[5]` with `[X + 5, X + 25]`. -/
noncomputable def presPadic5 : ElementaryPresentation ℤ_[5] :=
  ⟨padicGenUnit 5, [Polynomial.X + Polynomial.C 5, Polynomial.X + Polynomial.C 25], 5, 5⟩

/-- Closed ground `ElementaryPresentation` over `ZMod 81` with `[X + 3, X + 9]`. -/
noncomputable def presMod81 : ElementaryPresentation (ZMod 81) :=
  ⟨zmod81Unit, [Polynomial.X + Polynomial.C 3, Polynomial.X + Polynomial.C 9], 3, 9⟩

private theorem isNilpotentUnit_zmod81 : isNilpotentUnit zmod81Unit := by
  refine ⟨4, ?_⟩
  change ((4 : ZMod 81) - 1) ^ 4 = 0
  rw [show ((4 : ZMod 81) - 1) ^ 4 = ((81 : ℕ) : ZMod 81) by norm_num]
  exact CharP.cast_eq_zero (ZMod 81) 81

/-- Positive witness that `zmod81Unit` satisfies `isNilpotentUnit` and ground `ZMod 81` checks. -/
theorem ground_zmod81_nilpotent_and_series_twist :
    isNilpotentUnit zmod81Unit ∧ coatesScalar zmod81Unit 2 = (60 : ZMod 81) ∧
      (charPoly presMod81).eval (coatesScalar zmod81Unit 2) = (54 : ZMod 81) ∧
      presMod81.kerOrder * presMod81.cokerOrder = 27 := by
  have hc : coatesScalar zmod81Unit 2 = (60 : ZMod 81) := by
    rw [coatesScalar_two]
    decide
  refine ⟨isNilpotentUnit_zmod81, hc, ?_, rfl⟩
  rw [hc]
  simp only [charPoly, presMod81, List.prod_cons, List.prod_nil, mul_one,
    eval_mul, eval_add, eval_X, eval_C]
  decide

/-- Power-series twist evaluation over `ZMod 81` using `twistSeriesEquiv`. -/
theorem ground_zmod81_powerSeries_eval :
    ∃ hu : isNilpotentUnit zmod81Unit,
      PowerSeries.constantCoeff (twistSeriesEquiv zmod81Unit hu (-1)
        ((Polynomial.X + Polynomial.C 6 : Polynomial (ZMod 81)) : PowerSeries (ZMod 81))) =
        (66 : ZMod 81) := by
  refine ⟨isNilpotentUnit_zmod81, ?_⟩
  rw [constantCoeff_twistSeriesEquiv_poly]
  have hs : twistScalar zmod81Unit (-1) = (60 : ZMod 81) := by
    change ((zmod81Unit⁻¹ : (ZMod 81)ˣ) : ZMod 81) - 1 = 60
    decide
  rw [hs]
  simp only [eval_add, eval_X, eval_C]
  decide

private theorem padicValRat_prime_pow (l k : ℕ) [Fact l.Prime] :
    padicValRat l (((l : ℕ) : ℚ) ^ k) = (k : ℤ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hl0 : ((l : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero
    rw [pow_succ, padicValRat.mul (pow_ne_zero m hl0) hl0, ih,
      padicValRat.self (Fact.out : l.Prime).one_lt]
    push_cast
    ring

private theorem padicValRat_prime_pow_div (l k a b : ℕ) [Fact l.Prime]
    (ha : ¬ (l ∣ a)) (hb : ¬ (l ∣ b)) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    padicValRat l ((((l : ℕ) : ℚ) ^ k) * ((a : ℚ) / (b : ℚ))) = (k : ℤ) := by
  have hnat : ∀ n : ℕ, ¬ (l ∣ n) → padicValRat l (n : ℚ) = 0 := fun n hn ↦ by
    rw [show (n : ℚ) = ((n : ℤ) : ℚ) by norm_cast, padicValRat.of_int]
    exact mod_cast padicValInt.eq_zero_of_not_dvd (Int.ofNat_dvd.not.mpr hn)
  have hlpow0 : (((l : ℕ) : ℚ) ^ k) ≠ 0 :=
    pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero)
  have haq0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha0
  have hbq0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  rw [padicValRat.mul hlpow0 (div_ne_zero haq0 hbq0), padicValRat_prime_pow l k,
    padicValRat.div haq0 hbq0, hnat a ha, hnat b hb, sub_zero, add_zero]

/-- Exact rational Coates–Lichtenbaum twist scalars and `padicValRat` values for `l = 3, 5, 7`. -/
theorem ground_rat_twist_scalars_and_padicVal :
    coatesScalar ratUnitThree 2 = (-3 / 4 : ℚ) ∧
      padicValRat 3 (coatesScalar ratUnitThree 4) = 2 ∧
      padicValRat 5 (coatesScalar ratUnitFive 2) = 1 ∧
      padicValRat 7 (coatesScalar ratUnitSeven 2) = 1 := by
  have hc3_2 : coatesScalar ratUnitThree 2 = (-3 / 4 : ℚ) := by
    simp only [coatesScalar, twistScalar, shiftUnit, ratUnitThree]
    norm_num
  have hc3_4 : coatesScalar ratUnitThree 4 = -(63 / 64 : ℚ) := by
    rw [coatesScalar, show (1 : ℤ) - ((4 : ℕ) : ℤ) = -3 by norm_num, twistScalar, shiftUnit,
      zpow_neg]
    change (((ratUnitThree ^ (3 : ℕ))⁻¹ : ℚˣ) : ℚ) - 1 = -(63 / 64)
    simp only [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, ratUnitThree, Units.val_mk0]
    norm_num
  have hc5_2 : coatesScalar ratUnitFive 2 = -(5 / 6 : ℚ) := by
    simp only [coatesScalar, twistScalar, shiftUnit, ratUnitFive]
    norm_num
  have hc7_2 : coatesScalar ratUnitSeven 2 = -(7 / 8 : ℚ) := by
    simp only [coatesScalar, twistScalar, shiftUnit, ratUnitSeven]
    norm_num
  refine ⟨hc3_2, ?_, ?_, ?_⟩
  · rw [hc3_4, padicValRat.neg, show (63 / 64 : ℚ) = (((3 : ℕ) : ℚ) ^ 2) * (7 / 64) by norm_num]
    exact padicValRat_prime_pow_div 3 2 7 64 (by decide) (by decide) (by decide) (by decide)
  · rw [hc5_2, padicValRat.neg, show (5 / 6 : ℚ) = (((5 : ℕ) : ℚ) ^ 1) * (1 / 6) by norm_num]
    exact padicValRat_prime_pow_div 5 1 1 6 (by decide) (by decide) (by decide) (by decide)
  · rw [hc7_2, padicValRat.neg, show (7 / 8 : ℚ) = (((7 : ℕ) : ℚ) ^ 1) * (1 / 8) by norm_num]
    exact padicValRat_prime_pow_div 7 1 1 8 (by decide) (by decide) (by decide) (by decide)

private theorem coe_padic_coatesScalar (l i : ℕ) [Fact l.Prime] (q : ℚ)
    (heq : q = ((1 + (l : ℚ)) ^ ((1 : ℤ) - (i : ℤ))) - 1) :
    ((coatesScalar (padicGenUnit l) i : ℤ_[l]) : ℚ_[l]) = (q : ℚ_[l]) := by
  rw [heq]
  simp only [coatesScalar, twistScalar, shiftUnit, PadicInt.coe_sub, PadicInt.coe_one]
  let ι : (ℤ_[l])ˣ →* (ℚ_[l])ˣ :=
    ⟨⟨fun v ↦ Units.mk0 (v.1 : ℚ_[l]) (PadicInt.coe_eq_zero.not.mpr v.ne_zero), Units.ext rfl⟩,
      fun _ _ ↦ Units.ext rfl⟩
  have hval : (((padicGenUnit l ^ ((1 : ℤ) - (i : ℤ)) : (ℤ_[l])ˣ) : ℤ_[l]) : ℚ_[l]) =
      (((padicGenUnit l : (ℤ_[l])ˣ) : ℤ_[l]) : ℚ_[l]) ^ ((1 : ℤ) - (i : ℤ)) := by
    simpa [ι] using congr_arg Units.val (map_zpow ι (padicGenUnit l) ((1 : ℤ) - (i : ℤ)))
  rw [hval, val_padicGenUnit]
  push_cast
  rfl

private theorem padic_ne_and_val_of_rat_eq (l k a b : ℕ) [Fact l.Prime] {x : ℤ_[l]}
    (hx : (x : ℚ_[l]) = (((((l : ℕ) : ℚ) ^ k) * ((a : ℚ) / (b : ℚ)) : ℚ) : ℚ_[l]))
    (ha : ¬ (l ∣ a)) (hb : ¬ (l ∣ b)) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    x ≠ 0 ∧ x.valuation = k := by
  let r : ℚ := (((l : ℕ) : ℚ) ^ k) * ((a : ℚ) / (b : ℚ))
  have hr0 : r ≠ 0 :=
    mul_ne_zero (pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero))
      (div_ne_zero (Nat.cast_ne_zero.mpr ha0) (Nat.cast_ne_zero.mpr hb0))
  obtain ⟨hne, hv⟩ := valuation_eq_padicValRat_of_coe l hx hr0
  exact ⟨hne, Int.ofNat.inj (hv.trans (padicValRat_prime_pow_div l k a b ha hb ha0 hb0))⟩

/-- Positive witnesses for `isOddChar` on `ZMod 3` and `ZMod 7` and `isEvenWeight` (`2, 4`). -/
theorem ground_odd_char_even_weight :
    isOddChar (quadraticChar (ZMod 3)) ∧ isOddChar (quadraticChar (ZMod 7)) ∧
      isEvenWeight 2 ∧ isEvenWeight 4 := by
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨⟨1, rfl⟩, by decide⟩, ⟨⟨2, rfl⟩, by decide⟩⟩
  · rw [quadraticChar_neg_one_iff_not_isSquare]
    decide
  · rw [quadraticChar_neg_one_iff_not_isSquare]
    decide

/-- Positive witness for `isWeierstrass 3` on `X^2 + 3 X + 9 ∈ ℤ_[3][X]`. -/
theorem isWeierstrass_quad_three :
    isWeierstrass 3
      (Polynomial.X ^ 2 + Polynomial.C (3 : ℤ_[3]) * Polynomial.X + Polynomial.C 9) := by
  set P : Polynomial ℤ_[3] :=
    Polynomial.X ^ 2 + Polynomial.C (3 : ℤ_[3]) * Polynomial.X + Polynomial.C 9
  have hlt : (Polynomial.C (3 : ℤ_[3]) * Polynomial.X + Polynomial.C 9).degree <
      (Polynomial.X ^ 2 : Polynomial ℤ_[3]).degree := by
    rw [degree_X_pow]
    exact (degree_add_le _ _).trans_lt (max_lt ((degree_C_mul_X_le _).trans_lt (by decide))
      (degree_C_le.trans_lt (by decide)))
  have hp_eq : P = Polynomial.X ^ 2 + (Polynomial.C (3 : ℤ_[3]) * Polynomial.X + Polynomial.C 9) :=
    by simp [P, add_assoc]
  have hdeg : P.degree = 2 := by
    rw [hp_eq, degree_add_eq_left_of_degree_lt hlt, degree_X_pow]
    rfl
  refine ⟨hp_eq ▸ (monic_X_pow 2).add_of_left hlt, fun k hk ↦ ?_⟩
  rw [hdeg] at hk
  have hklt : k < 2 := WithBot.coe_lt_coe.mp hk
  interval_cases k
  · rw [show P.coeff 0 = 9 by simp [P]]
    exact ⟨3, by norm_num⟩
  · rw [show P.coeff 1 = 3 by simp [P]]
    exact dvd_rfl

/-- Ground theorem for `presPadic3` and `presPadic5` at weight `i = 2`. -/
theorem ground_presentations_three_and_five :
    isAdmissiblePres presPadic3 2 ∧
      ((charPoly (tateTwistPres presPadic3 2)).eval 0).valuation = 4 ∧
      isAdmissiblePres presPadic5 2 ∧
      ((charPoly (tateTwistPres presPadic5 2)).eval 0).valuation = 3 := by
  let q3 : ℚ := -3 / 4
  have hs3 : ((coatesScalar presPadic3.genUnit 2 : ℤ_[3]) : ℚ_[3]) = (q3 : ℚ_[3]) :=
    coe_padic_coatesScalar 3 2 q3 (by norm_num [q3])
  have he3_coe : (((charPoly presPadic3).eval (coatesScalar presPadic3.genUnit 2) :
      ℤ_[3]) : ℚ_[3]) = (((((3 : ℕ) : ℚ) ^ 4) * ((13 : ℕ) / (64 : ℕ)) : ℚ) : ℚ_[3]) := by
    dsimp only [charPoly, presPadic3, List.prod_cons, List.prod_nil]
    rw [mul_one, eval_mul, eval_add, eval_add, eval_add, eval_pow, eval_mul, eval_X, eval_C,
      eval_C, PadicInt.coe_mul, PadicInt.coe_add, PadicInt.coe_add, PadicInt.coe_add,
      PadicInt.coe_pow, PadicInt.coe_mul]
    rw [show ((coatesScalar (padicGenUnit 3) 2 : ℤ_[3]) : ℚ_[3]) = (q3 : ℚ_[3]) from hs3]
    change ((q3 : ℚ_[3]) + ((3 : ℚ) : ℚ_[3])) *
      ((q3 : ℚ_[3]) ^ 2 + ((3 : ℚ) : ℚ_[3]) * (q3 : ℚ_[3]) + ((9 : ℚ) : ℚ_[3])) = _
    norm_cast
    norm_num [q3]
  obtain ⟨he3_ne, hv3⟩ := padic_ne_and_val_of_rat_eq 3 4 13 64 he3_coe
    (by decide) (by decide) (by decide) (by decide)
  let q5 : ℚ := -5 / 6
  have hs5 : ((coatesScalar presPadic5.genUnit 2 : ℤ_[5]) : ℚ_[5]) = (q5 : ℚ_[5]) :=
    coe_padic_coatesScalar 5 2 q5 (by norm_num [q5])
  have he5_coe : (((charPoly presPadic5).eval (coatesScalar presPadic5.genUnit 2) :
      ℤ_[5]) : ℚ_[5]) = (((((5 : ℕ) : ℚ) ^ 3) * ((29 : ℕ) / (36 : ℕ)) : ℚ) : ℚ_[5]) := by
    dsimp only [charPoly, presPadic5, List.prod_cons, List.prod_nil]
    rw [mul_one, eval_mul, eval_add, eval_add, eval_X, eval_C, eval_C,
      PadicInt.coe_mul, PadicInt.coe_add, PadicInt.coe_add]
    rw [show ((coatesScalar (padicGenUnit 5) 2 : ℤ_[5]) : ℚ_[5]) = (q5 : ℚ_[5]) from hs5]
    change ((q5 : ℚ_[5]) + ((5 : ℚ) : ℚ_[5])) * ((q5 : ℚ_[5]) + ((25 : ℚ) : ℚ_[5])) = _
    norm_cast
    norm_num [q5]
  obtain ⟨he5_ne, hv5⟩ := padic_ne_and_val_of_rat_eq 5 3 29 36 he5_coe
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨⟨by decide, by decide, by simp [presPadic3], he3_ne⟩, ?_,
    ⟨by decide, by decide, by simp [presPadic5], he5_ne⟩, ?_⟩
  · rw [eval_zero_charPoly_tateTwistPres, hv3]
  · rw [eval_zero_charPoly_tateTwistPres, hv5]

/-- Standalone positive witness for `isAdmissiblePres` on `presPadic3` at weight `2`. -/
theorem isAdmissiblePres_presPadic3 : isAdmissiblePres presPadic3 2 :=
  ground_presentations_three_and_five.1

/-- Positive witness for `isIwasawaUnit 3 (1 + X)` in `ℤ_[3][X]`. -/
theorem isIwasawaUnit_one_add_X : isIwasawaUnit 3 (1 + Polynomial.X) := by simp [isIwasawaUnit]

/-! ### Section 7: Sharpness Counterexamples and Negation Witnesses -/

/-- Negation witness for `isAdmissiblePres` when `X` divides `charPoly` at weight `i = 1`. -/
theorem not_isAdmissiblePres_pole_at_one :
    ¬ isAdmissiblePres ⟨padicGenUnit 3, [Polynomial.X], 1, 1⟩ 1 :=
  fun ⟨_, _, _, hev⟩ ↦ hev (by simp [charPoly])

/-- **Sharpness Counterexample (b)**: non-nilpotent shift breaks unit valuation invariance. -/
theorem sharpness_non_nilpotent_unit_eval_shift :
    isIwasawaUnit 3 (1 + Polynomial.X) ∧ ¬ ((3 : ℤ_[3]) ∣ (2 : ℤ_[3])) ∧
      (((1 + Polynomial.X : Polynomial ℤ_[3]) * 1).eval 2).valuation ≠
        ((1 : Polynomial ℤ_[3]).eval 2).valuation ∧
      padicValInt 3 (((1 + Polynomial.X : Polynomial ℤ) * 1).eval 2) ≠
        padicValInt 3 ((1 : Polynomial ℤ).eval 2) := by
  have hndvd : ¬ ((3 : ℤ_[3]) ∣ (2 : ℤ_[3])) := by
    rintro ⟨w, hw⟩
    have hn : ‖((2 : ℕ) : ℤ_[3])‖ < 1 := by
      rw [show ((2 : ℕ) : ℤ_[3]) = w * ((3 : ℕ) : ℤ_[3]) by simpa [mul_comm] using hw]
      refine PadicInt.norm_lt_one_mul ?_
      rw [PadicInt.norm_p]
      norm_num
    have hn1 : ‖((2 : ℕ) : ℤ_[3])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.mpr (by decide)
    linarith
  have hvpadic : (((1 + Polynomial.X : Polynomial ℤ_[3]) * 1).eval 2).valuation ≠
      ((1 : Polynomial ℤ_[3]).eval 2).valuation := by
    rw [show ((1 + Polynomial.X : Polynomial ℤ_[3]) * 1).eval 2 = ((3 : ℕ) : ℤ_[3]) by norm_num,
      show (1 : Polynomial ℤ_[3]).eval 2 = (1 : ℤ_[3]) by simp,
      PadicInt.valuation_p, PadicInt.valuation_one]
    decide
  have hvint : padicValInt 3 (((1 + Polynomial.X : Polynomial ℤ) * 1).eval 2) ≠
      padicValInt 3 ((1 : Polynomial ℤ).eval 2) := by
    rw [show ((1 + Polynomial.X : Polynomial ℤ) * 1).eval 2 = ((3 : ℕ) : ℤ) by norm_num,
      show (1 : Polynomial ℤ).eval 2 = 1 by simp, padicValInt.self (by decide), padicValInt.one]
    decide
  exact ⟨isIwasawaUnit_one_add_X, hndvd, hvpadic, hvint⟩

/-- Negation witnesses for `isNilpotentUnit`, `isWeierstrass`, and `isIwasawaUnit`. -/
theorem negation_witnesses_nilpotent_weierstrass_unit :
    ¬ isNilpotentUnit ratUnitThree ∧
      ¬ isWeierstrass 3 (Polynomial.X + Polynomial.C 2) ∧
      ¬ isIwasawaUnit 3 (Polynomial.C 3 + Polynomial.X) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨n, hn⟩
    have hr : (ratUnitThree : ℚ) - 1 = 3 := by
      simp only [ratUnitThree, Units.val_mk0]
      norm_num
    rw [hr] at hn
    exact pow_ne_zero n (by norm_num : (3 : ℚ) ≠ 0) hn
  · rw [isWeierstrass_X_add_C_iff]
    exact sharpness_non_nilpotent_unit_eval_shift.2.1
  · intro hU
    rw [isIwasawaUnit] at hU
    have he0 : (Polynomial.C (3 : ℤ_[3]) + Polynomial.X).eval 0 = ((3 : ℕ) : ℤ_[3]) := by simp
    rw [he0, PadicInt.isUnit_iff, PadicInt.norm_p] at hU
    norm_num at hU

/-- **Sharpness Counterexample (c) — Parity and `l = 2` Non-Odd-Prime Sign Obstruction**. -/
theorem sharpness_parity_and_prime_two_obstruction :
    (∀ χ : MulChar (ZMod 2) ℤ, χ (-1) = 1 ∧ ¬ isOddChar χ) ∧
      ¬ isOddChar (quadraticChar (ZMod 5)) ∧
      (((shiftUnit (-1 : ℤˣ) ((1 : ℤ) - (3 : ℤ)) : ℤˣ) : ℤ) = 1 ∧ ¬ isEvenWeight 3) := by
  refine ⟨fun χ ↦ ?_, ?_, ?_⟩
  · have hneg1 : (-1 : ZMod 2) = 1 := by decide
    exact ⟨by rw [hneg1, map_one], fun ⟨hle, _⟩ ↦ by omega⟩
  · rintro ⟨_, h5⟩
    rw [quadraticChar_neg_one_iff_not_isSquare] at h5
    exact h5 ⟨2, by decide⟩
  · have hpow : ((shiftUnit (-1 : ℤˣ) ((1 : ℤ) - (3 : ℤ)) : ℤˣ) : ℤ) = 1 := by
      rw [show (1 : ℤ) - (3 : ℤ) = -2 by norm_num, shiftUnit]
      decide
    exact ⟨hpow, fun ⟨⟨_, _⟩, _⟩ ↦ by omega⟩

end NumberTheory.IwasawaTheory.CoatesTwistSeries
