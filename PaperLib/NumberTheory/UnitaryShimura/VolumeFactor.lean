module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.NumberTheory.FundamentalDiscriminant
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization

import PaperLib.NumberTheory.DirichletCharacter.RealPrimitive
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Completed.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Conjugate
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Cotangent
import TauCeti.NumberTheory.DirichletCharacter.LValues
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.LFunction
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta
import TauCeti.NumberTheory.NumberField.Quadratic.Units

/-!
# Dirichlet L-Function Volume Factors and Faltings Height Constants

Analytic Dirichlet $L$-function volume factors, Faltings height constants, and arithmetic volume
constants arising in the computation of arithmetic volumes on unitary Shimura varieties associated
with an imaginary quadratic field $\mathbf{k}$ of fundamental discriminant $-D$.

## Main declarations

* `UnitaryShimura.quadChar`, `UnitaryShimura.unitaryLFunc`, `UnitaryShimura.volFactorA`:
  the primitive odd quadratic character $\varepsilon_D$ modulo $D$, the alternating $L$-function
  $L(s, \varepsilon_D^k)$, and the volume factor $\mathbf{a}_k(s)$.
* `UnitaryShimura.volFactorA_zero_im_eq_zero`, `UnitaryShimura.volFactorA_zero_re_pos`,
  `UnitaryShimura.volFactorA_zero_rational`, `UnitaryShimura.volFactorA_one_zero_eq`,
  `UnitaryShimura.volFactorA_two_zero_eq`, `UnitaryShimura.logDeriv_volFactorA_zero`:
  positivity, rationality, special values at $k = 1, 2$, and the logarithmic derivative identity
  at $s = 0$ via functional equations.
* `UnitaryShimura.faltingsHeightConst`, `UnitaryShimura.volConstC0`, `UnitaryShimura.volConstC1`,
  `UnitaryShimura.volConstC2`, `UnitaryShimura.volConstC3`, `UnitaryShimura.volConstC1_eq`,
  `UnitaryShimura.volConstC0_eq`, `UnitaryShimura.volConstC0_succ_sub`,
  `UnitaryShimura.two_mul_logDeriv_volFactorA_one`,
  `UnitaryShimura.logDeriv_volFactorA_one_add_two`:
  the Faltings height constant $h_{\mathbf{k}}^{\mathrm{Falt}}$, volume constants
  $C_0(n), C_1, C_2(n), C_3(n)$, and their logarithmic-derivative relations.
-/

public section

open Complex Filter Topology
open scoped Real Nat

namespace UnitaryShimura

/-! ### Odd negative fundamental discriminant character and $\mathbf{a}_k(s)$ -/

section CharacterAndVolFactorA

/-- A natural number `D` with `-D` a fundamental discriminant is nonzero. -/
theorem neZero_of_isFundamentalDiscr_neg {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    NeZero D := ⟨fun h ↦ hD.ne_zero (by simp [h])⟩

private lemma mod_four_eq_three_of_odd {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hodd : Odd D) : D % 4 = 3 := by
  have := hD.emod_four_eq_zero_or_one; have := Nat.odd_iff.mp hodd; omega

private lemma changeLevel_transport {R : Type*} [CommMonoidWithZero R]
    (P : ∀ n : ℕ, DirichletCharacter R n → Prop) {m n : ℕ} (h : m = n)
    {χ : DirichletCharacter R m} (hχ : P m χ) :
    P n (DirichletCharacter.changeLevel (dvd_of_eq h) χ) := by
  subst h; rwa [DirichletCharacter.changeLevel_self]

private lemma nat_cpow_half_eq_sqrt (n : ℕ) : (n : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt n : ℂ) := by
  rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (Nat.cast_nonneg n), Real.sqrt_eq_rpow]

private lemma nat_cpow_odd_half {n : ℕ} (hn : n ≠ 0) (m : ℕ) :
    (n : ℂ) ^ (((2 * m + 1 : ℕ) : ℂ) / 2) = (n : ℂ) ^ m * (Real.sqrt n : ℂ) := by
  rw [show ((2 * m + 1 : ℕ) : ℂ) / 2 = (m : ℂ) + (1 / 2 : ℂ) by push_cast; ring,
    Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn), Complex.cpow_natCast, nat_cpow_half_eq_sqrt]

private lemma nat_cpow_even_half (n m : ℕ) :
    (n : ℂ) ^ (((m + m : ℕ) : ℂ) / 2) = (n : ℂ) ^ m := by
  rw [← two_mul, Nat.cast_mul, Nat.cast_ofNat,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_natCast]

/-- The canonical primitive quadratic Dirichlet character modulo `D` attached to `-D`. -/
noncomputable def quadChar (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    DirichletCharacter ℂ D :=
  DirichletCharacter.changeLevel (dvd_of_eq (by simp : (-(D : ℤ)).natAbs = D))
    (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ (-(D : ℤ)) hD)

/-- Defining formula for `UnitaryShimura.quadChar`. -/
theorem quadChar_def (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    quadChar D hD =
      DirichletCharacter.changeLevel (dvd_of_eq (by simp : (-(D : ℤ)).natAbs = D))
        (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ (-(D : ℤ)) hD) := by
  rw [quadChar]

/-- `quadChar D hD` is primitive. -/
theorem quadChar_isPrimitive (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    (quadChar D hD).IsPrimitive :=
  changeLevel_transport (fun _ χ ↦ χ.IsPrimitive) (by simp)
    (TauCeti.Multiquadratic.isPrimitive_fundamentalDiscriminantCharCast hD)

/-- `quadChar D hD` is quadratic. -/
theorem quadChar_isQuadratic (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    (quadChar D hD).IsQuadratic :=
  changeLevel_transport (fun _ χ ↦ χ.IsQuadratic) (by simp)
    (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_isQuadratic hD)

/-- `quadChar D hD` is odd. -/
theorem quadChar_odd (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    (quadChar D hD).Odd := by
  refine changeLevel_transport (fun _ χ ↦ χ.Odd) (by simp) ?_
  have : NeZero D := neZero_of_isFundamentalDiscr_neg hD
  have hneg : -(D : ℤ) < 0 := neg_lt_zero.mpr (Int.natCast_pos.mpr (NeZero.pos D))
  rw [DirichletCharacter.Odd, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
    TauCeti.Multiquadratic.fundamentalDiscriminantChar_neg_one, Int.sign_eq_neg_one_of_neg hneg]
  simp

/-- `quadChar D hD` is nonprincipal. -/
theorem quadChar_ne_one (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    quadChar D hD ≠ 1 := by
  refine changeLevel_transport (fun _ χ ↦ χ ≠ 1) (by simp) ?_
  rw [Ne, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_eq_one_iff]; omega

/-- The global root number of `quadChar D hD` equals `1`. -/
theorem quadChar_rootNumber (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    have : NeZero D := neZero_of_isFundamentalDiscr_neg hD
    (quadChar D hD).rootNumber = 1 := by
  intro _
  exact DirichletCharacter.rootNumber_eq_one_of_isQuadratic_of_isPrimitive
    (quadChar_isPrimitive D hD) (quadChar_isQuadratic D hD)

/-- The Gauss sum of `quadChar D hD` against `ZMod.stdAddChar` is `I * √D`. -/
theorem quadChar_gaussSum (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    have : NeZero D := neZero_of_isFundamentalDiscr_neg hD
    gaussSum (quadChar D hD) ZMod.stdAddChar = Complex.I * (Real.sqrt D : ℂ) := by
  intro _; classical
  have h := DirichletCharacter.gaussSum_eq_I_pow_mul_sqrt_of_isQuadratic_of_isPrimitive
    (quadChar_isPrimitive D hD) (quadChar_isQuadratic D hD)
  rw [ite_eq_right (quadChar_odd D hD).not_even, pow_one] at h
  rw [h, nat_cpow_half_eq_sqrt]

/-- For odd `D` with `-D` fundamental, `quadChar D hD` evaluates at `a : ℤ` to `jacobiSym a D`. -/
theorem quadChar_intCast_eq_jacobiSym (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hodd : Odd D) (a : ℤ) :
    quadChar D hD (a : ZMod D) = (jacobiSym a D : ℂ) := by
  have hmod : -(D : ℤ) ≡ 1 [ZMOD 4] := by
    have := mod_four_eq_three_of_odd hD hodd; rw [Int.ModEq]; omega
  refine changeLevel_transport (fun m χ ↦ χ (a : ZMod m) = (jacobiSym a m : ℂ)) (by simp) ?_
  rw [TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
    TauCeti.Multiquadratic.fundamentalDiscriminantChar_intCast,
    TauCeti.kroneckerSym_eq_jacobiSym_natAbs hmod]

/-- For real `x ≥ 1`, `L(x, quadChar D hD)` is a positive real number. -/
theorem quadChar_LFunction_pos (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) {x : ℝ}
    (hx : 1 ≤ x) :
    have : NeZero D := neZero_of_isFundamentalDiscr_neg hD
    0 < ((quadChar D hD).LFunction x).re ∧ ((quadChar D hD).LFunction x).im = 0 := by
  intro _
  have : NeZero (-(D : ℤ)).natAbs := hD.neZero_natAbs
  have hpos := TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_LFunction_pos hD
    (by omega : -(D : ℤ) ≠ 1) hx
  have haux : ∀ (m : ℕ) [NeZero m] (hm : m = D) (χ : DirichletCharacter ℂ m),
      (DirichletCharacter.changeLevel (dvd_of_eq hm) χ).LFunction x = χ.LFunction x := by
    rintro m _ rfl χ; rw [DirichletCharacter.changeLevel_self]
  rw [quadChar_def, haux _ (by simp)]
  exact ⟨(Complex.pos_iff.mp hpos).1, (Complex.pos_iff.mp hpos).2.symm⟩

/-- The logarithmic derivative `L'/L(x, quadChar D hD)` is real at every real argument `x`. -/
theorem quadChar_logDeriv_LFunction_im_eq_zero (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (x : ℝ) :
    have : NeZero D := neZero_of_isFundamentalDiscr_neg hD
    (logDeriv (quadChar D hD).LFunction x).im = 0 := by
  intro _
  have h1 := DirichletCharacter.deriv_LFunction_im_eq_zero_of_isQuadratic
    (quadChar_isQuadratic D hD) x
  have h2 := DirichletCharacter.LFunction_im_eq_zero_of_isQuadratic
    (quadChar_isQuadratic D hD) x (Or.inr (quadChar_ne_one D hD))
  rw [logDeriv_apply,
    show deriv (quadChar D hD).LFunction x = ((deriv (quadChar D hD).LFunction x).re : ℂ) from
      Complex.ext rfl (by simp [h1]),
    show (quadChar D hD).LFunction x = (((quadChar D hD).LFunction x).re : ℂ) from
      Complex.ext rfl (by simp [h2]),
    ← Complex.ofReal_div, Complex.ofReal_im]

/-- The alternating Dirichlet $L$-function $L(s, \varepsilon_D^k)$. -/
noncomputable def unitaryLFunc (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (k : ℕ)
    (s : ℂ) : ℂ :=
  have : NeZero D := neZero_of_isFundamentalDiscr_neg hD;
  if Even k then riemannZeta s else (quadChar D hD).LFunction s

/-- Defining formula for `UnitaryShimura.unitaryLFunc`. -/
theorem unitaryLFunc_def (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (k : ℕ) (s : ℂ) :
    have : NeZero D := neZero_of_isFundamentalDiscr_neg hD
    unitaryLFunc D hD k s = if Even k then riemannZeta s else (quadChar D hD).LFunction s := by
  intro _; rw [unitaryLFunc]

/-- Evaluation of `unitaryLFunc` at even indices `k`. -/
@[simp] theorem unitaryLFunc_even (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) {k : ℕ}
    (hk : Even k) (s : ℂ) : unitaryLFunc D hD k s = riemannZeta s := by
  rw [unitaryLFunc_def, ite_eq_left hk]

/-- Evaluation of `unitaryLFunc` at odd indices `k`. -/
@[simp] theorem unitaryLFunc_odd (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) {k : ℕ}
    (hk : Odd k) (s : ℂ) :
    have : NeZero D := neZero_of_isFundamentalDiscr_neg hD
    unitaryLFunc D hD k s = (quadChar D hD).LFunction s := by
  intro _; rw [unitaryLFunc_def, ite_eq_right (Nat.not_even_iff_odd.mpr hk)]

/-- The analytic Dirichlet $L$-function volume factor
$\mathbf{a}_k(s) = D^{k/2} \Gamma(s + k) L(2s + k, \varepsilon_D^k) / (2^k \pi^{s + k})$. -/
noncomputable def volFactorA (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (k : ℕ)
    (s : ℂ) : ℂ :=
  (D : ℂ) ^ ((k : ℂ) / 2) * Complex.Gamma (s + k) * unitaryLFunc D hD k (2 * s + k) /
    ((2 : ℂ) ^ k * (Real.pi : ℂ) ^ (s + k))

/-- Defining formula for `UnitaryShimura.volFactorA`. -/
theorem volFactorA_def (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (k : ℕ) (s : ℂ) :
    volFactorA D hD k s =
      (D : ℂ) ^ ((k : ℂ) / 2) * Complex.Gamma (s + k) * unitaryLFunc D hD k (2 * s + k) /
        ((2 : ℂ) ^ k * (Real.pi : ℂ) ^ (s + k)) := by
  rw [volFactorA]

/-- For every `k ≥ 1`, `unitaryLFunc D hD k k` is a positive real number. -/
theorem unitaryLFunc_nat_pos (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) {k : ℕ}
    (hk : 1 ≤ k) :
    0 < (unitaryLFunc D hD k k).re ∧ (unitaryLFunc D hD k k).im = 0 := by
  have : NeZero D := neZero_of_isFundamentalDiscr_neg hD
  rcases Nat.even_or_odd k with he | ho
  · rw [unitaryLFunc_even D hD he]
    have hk1 : 1 < k := by obtain ⟨m, rfl⟩ := he; omega
    rw [zeta_nat_eq_tsum_of_gt_one hk1,
      show (∑' n : ℕ, 1 / (n : ℂ) ^ k) = ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ k : ℝ) : ℂ) by
        rw [Complex.ofReal_tsum]; exact tsum_congr fun n ↦ by push_cast; rfl,
      Complex.ofReal_re, Complex.ofReal_im]
    have hsum : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ k) := by
      simpa only [one_div] using Real.summable_nat_pow_inv.mpr hk1
    exact ⟨hsum.tsum_pos (fun _ ↦ by positivity) 1 (by positivity), rfl⟩
  · rw [unitaryLFunc_odd D hD ho]
    simpa only [Complex.ofReal_natCast] using
      quadChar_LFunction_pos D hD (x := (k : ℝ)) (by exact_mod_cast hk)

private lemma volFactorA_zero_eq_ofReal (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) {k : ℕ}
    (hk : 1 ≤ k) :
    volFactorA D hD k 0 =
      (((D : ℝ) ^ ((k : ℝ) / 2) * ((k - 1).factorial : ℝ) * (unitaryLFunc D hD k k).re /
        ((2 : ℝ) ^ k * Real.pi ^ k) : ℝ) : ℂ) := by
  have hL := unitaryLFunc_nat_pos D hD hk
  rw [volFactorA_def, zero_add, mul_zero, zero_add,
    show Complex.Gamma (k : ℂ) = ((k - 1).factorial : ℂ) by
      rw [show (k : ℂ) = ((k - 1 : ℕ) : ℂ) + 1 by norm_cast; omega, Complex.Gamma_nat_eq_factorial],
    show unitaryLFunc D hD k k = ((unitaryLFunc D hD k k).re : ℂ) from
      Complex.ext rfl (by simp [hL.2]),
    Complex.cpow_natCast,
    show (D : ℂ) ^ ((k : ℂ) / 2) = (((D : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) by
      rw [← Complex.ofReal_natCast, show ((k : ℂ) / 2) = (((k : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (Nat.cast_nonneg D)]]
  push_cast; rfl

/-- For every `k ≥ 1`, `volFactorA D hD k 0` has zero imaginary part. -/
theorem volFactorA_zero_im_eq_zero (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) {k : ℕ}
    (hk : 1 ≤ k) : (volFactorA D hD k 0).im = 0 := by
  rw [volFactorA_zero_eq_ofReal D hD hk, Complex.ofReal_im]

/-- For every `k ≥ 1`, `volFactorA D hD k 0` has strictly positive real part. -/
theorem volFactorA_zero_re_pos (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) {k : ℕ}
    (hk : 1 ≤ k) : 0 < (volFactorA D hD k 0).re := by
  have : NeZero D := neZero_of_isFundamentalDiscr_neg hD
  rw [volFactorA_zero_eq_ofReal D hD hk, Complex.ofReal_re]
  have : (0 : ℝ) < D := Nat.cast_pos.mpr (NeZero.pos D)
  have : 0 < (unitaryLFunc D hD k k).re := (unitaryLFunc_nat_pos D hD hk).1
  have : (0 : ℝ) < ((k - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

/-- For every `k ≥ 1`, `volFactorA D hD k 0 ≠ 0`. -/
theorem volFactorA_zero_ne_zero (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) {k : ℕ}
    (hk : 1 ≤ k) : volFactorA D hD k 0 ≠ 0 := fun h ↦ by
  have hpos := volFactorA_zero_re_pos D hD hk
  rw [h, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

private lemma quadChar_generalizedBernoulli_rat (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (k : ℕ) :
    have : NeZero D := neZero_of_isFundamentalDiscr_neg hD
    ∃ q : ℚ, (quadChar D hD).generalizedBernoulli k = (q : ℂ) := by
  intro _
  have : NeZero (-(D : ℤ)).natAbs := hD.neZero_natAbs
  let χQ : DirichletCharacter ℚ D :=
    DirichletCharacter.changeLevel (dvd_of_eq (by simp : (-(D : ℤ)).natAbs = D))
      (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℚ (-(D : ℤ)) hD)
  refine ⟨χQ.generalizedBernoulli k, ?_⟩
  have hmap := DirichletCharacter.map_generalizedBernoulli χQ (Algebra.ofId ℚ ℂ) k
  have haux : ∀ (m : ℕ) (hm : m = D) (ψ : DirichletCharacter ℚ m),
      (DirichletCharacter.changeLevel (dvd_of_eq hm) ψ).ringHomComp
          ((Algebra.ofId ℚ ℂ : ℚ →ₐ[ℚ] ℂ) : ℚ →+* ℂ) =
        DirichletCharacter.changeLevel (dvd_of_eq hm)
          (ψ.ringHomComp ((Algebra.ofId ℚ ℂ : ℚ →ₐ[ℚ] ℂ) : ℚ →+* ℂ)) := by
    rintro m rfl ψ; simp [DirichletCharacter.changeLevel_self]
  rw [show χQ.ringHomComp ((Algebra.ofId ℚ ℂ : ℚ →ₐ[ℚ] ℂ) : ℚ →+* ℂ) = quadChar D hD by
    rw [show χQ = _ from rfl, haux _ (by simp), quadChar_def]
    exact congrArg _
      (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_ringHomComp hD _)] at hmap
  simpa using hmap.symm

private lemma tsum_int_quadChar_inv_pow (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    {k : ℕ} (hk : 2 ≤ k) (hodd : Odd k) :
    have : NeZero D := neZero_of_isFundamentalDiscr_neg hD
    (∑' n : ℤ, (quadChar D hD)⁻¹ (n : ZMod D) * (n : ℂ) ^ (-(k : ℤ))) =
      2 * (quadChar D hD).LFunction k := by
  intro _
  have hinv : (quadChar D hD)⁻¹ = quadChar D hD :=
    (DirichletCharacter.isQuadratic_iff_inv_eq_self _).mp (quadChar_isQuadratic D hD)
  have hχodd := quadChar_odd D hD
  have hs : 1 < (k : ℂ).re := by simp; omega
  rw [hinv, DirichletCharacter.LFunction_eq_LSeries _ hs, LSeries]
  have hterm_nat (n : ℕ) : (quadChar D hD) (n : ZMod D) * (n : ℂ) ^ (-(k : ℤ)) =
      LSeries.term (fun m ↦ (quadChar D hD) m) (k : ℂ) n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term, zero_zpow _ (by omega : -(k : ℤ) ≠ 0)]
    · rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, zpow_neg, zpow_natCast, Complex.cpow_natCast]
  have hneg_eq (n : ℕ) : (quadChar D hD) ((-(n : ℤ) : ℤ) : ZMod D) *
      ((-(n : ℤ) : ℤ) : ℂ) ^ (-(k : ℤ)) =
      (quadChar D hD) (n : ZMod D) * (n : ℂ) ^ (-(k : ℤ)) := by
    rw [Int.cast_neg, Int.cast_natCast, hχodd.eval_neg, Int.cast_neg, Int.cast_natCast,
      zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, Odd.neg_pow hodd, inv_neg, mul_neg,
      neg_mul, neg_neg]
  have hsumL := DirichletCharacter.LSeriesSummable_of_one_lt_re (quadChar D hD) hs
  have hhas1 : HasSum (fun n : ℕ ↦ (quadChar D hD) ((n : ℤ) : ZMod D) * ((n : ℤ) : ℂ) ^ (-(k : ℤ)))
      (∑' n : ℕ, LSeries.term (fun m ↦ (quadChar D hD) m) (k : ℂ) n) :=
    hsumL.hasSum.congr_fun fun n ↦ by rw [Int.cast_natCast, Int.cast_natCast, hterm_nat n]
  have hhas2 : HasSum
      (fun n : ℕ ↦ (quadChar D hD) (((-((n : ℤ) + 1) : ℤ)) : ZMod D) *
        (((-((n : ℤ) + 1) : ℤ)) : ℂ) ^ (-(k : ℤ)))
      (∑' n : ℕ, LSeries.term (fun m ↦ (quadChar D hD) m) (k : ℂ) n) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hsumL.hasSum
    simp only [Finset.sum_range_one, LSeries.term_zero, sub_zero] at h1
    refine h1.congr_fun fun n ↦ ?_
    rw [show (-((n : ℤ) + 1) : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; rfl, hneg_eq (n + 1),
      hterm_nat (n + 1)]
  rw [(HasSum.of_nat_of_neg_add_one hhas1 hhas2).tsum_eq, two_mul]

/-- For every `k ≥ 1`, `volFactorA D hD k 0` is a positive rational number. -/
theorem volFactorA_zero_rational (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) {k : ℕ}
    (hk : 1 ≤ k) : ∃ q : ℚ, 0 < q ∧ volFactorA D hD k 0 = (q : ℂ) := by
  have : NeZero D := neZero_of_isFundamentalDiscr_neg hD
  have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  suffices ∃ q : ℚ, volFactorA D hD k 0 = (q : ℂ) by
    obtain ⟨q, hq⟩ := this; refine ⟨q, ?_, hq⟩
    have hre := volFactorA_zero_re_pos D hD hk; rw [hq, Complex.ratCast_re] at hre
    exact Rat.cast_pos.mp hre
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : m ≠ 0 := by omega
    rw [volFactorA_def, zero_add, mul_zero, zero_add, unitaryLFunc_even D hD ⟨m, rfl⟩,
      nat_cpow_even_half, ← two_mul,
      show Complex.Gamma ((2 * m : ℕ) : ℂ) = ((2 * m - 1).factorial : ℂ) by
        rw [show ((2 * m : ℕ) : ℂ) = ((2 * m - 1 : ℕ) : ℂ) + 1 by norm_cast; omega,
          Complex.Gamma_nat_eq_factorial],
      Complex.cpow_natCast, Nat.cast_mul, Nat.cast_ofNat, riemannZeta_two_mul_nat hm,
      show ((2 * m).factorial : ℂ) = (2 * m : ℂ) * ((2 * m - 1).factorial : ℂ) by
        exact_mod_cast (Nat.mul_factorial_pred (by omega : 2 * m ≠ 0)).symm,
      show (2 : ℂ) ^ (2 * m) = 2 * (2 : ℂ) ^ (2 * m - 1) by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]]
    refine ⟨(D : ℚ) ^ m * (-1 : ℚ) ^ (m + 1) * bernoulli (2 * m) / (4 * m), ?_⟩
    have : (Real.pi : ℂ) ^ (2 * m) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have : ((2 * m - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    push_cast; field_simp; ring
  · obtain ⟨B, hB⟩ := quadChar_generalizedBernoulli_rat D hD (2 * m + 1)
    have hprim := quadChar_isPrimitive D hD
    have hinv : (quadChar D hD)⁻¹ = quadChar D hD :=
      (DirichletCharacter.isQuadratic_iff_inv_eq_self _).mp (quadChar_isQuadratic D hD)
    have hτ := quadChar_gaussSum D hD
    have hsqrt_ne : (Real.sqrt D : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos D))).ne'
    have hsqrt_sq : (Real.sqrt D : ℂ) ^ 2 = (D : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg D), Complex.ofReal_natCast]
    rcases eq_or_ne m 0 with rfl | hm
    · have hL := (quadChar D hD).two_mul_LFunction_one_eq_sum_mul_cot (quadChar_odd D hD)
      have hcot := hprim.sum_inv_mul_pi_mul_cot (dvd_refl D) (quadChar_ne_one D hD)
      simp only [ZMod.natCast_zmod_val, hinv] at hcot
      simp_rw [div_mul_eq_mul_div] at hL
      rw [← Finset.sum_div, hcot, mul_div_cancel_left₀ _ hDne, hτ, hB] at hL
      have hL1 : (quadChar D hD).LFunction 1 =
          -((Real.pi : ℂ) * (Real.sqrt D : ℂ) / (D : ℂ)) * (B : ℂ) := by
        apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
        rw [hL]; linear_combination
          (2 * (Real.pi : ℂ) * (Real.sqrt D : ℂ) * (B : ℂ) / (D : ℂ)) * Complex.I_sq
      refine ⟨-B / 2, ?_⟩
      rw [volFactorA_def, show 2 * 0 + 1 = 1 by rfl, zero_add, mul_zero, zero_add,
        unitaryLFunc_odd D hD odd_one, Nat.cast_one, Complex.Gamma_one, hL1,
        Complex.cpow_one, pow_one, mul_one, nat_cpow_half_eq_sqrt]
      have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp; rw [hsqrt_sq]
    · have hgs := (quadChar D hD).gaussSum_mul_tsum_inv_pow_eq_generalizedBernoulli hprim
        (by omega : 2 ≤ 2 * m + 1)
      rw [tsum_int_quadChar_inv_pow D hD (by omega) ⟨m, rfl⟩, hτ, hB,
        show (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * m + 1) =
          (2 : ℂ) ^ (2 * m + 1) * (Real.pi : ℂ) ^ (2 * m + 1) * ((-1 : ℂ) ^ m * Complex.I) by
          rw [mul_pow, mul_pow, pow_succ Complex.I, pow_mul, Complex.I_sq],
        Nat.add_sub_cancel] at hgs
      have hLval : (quadChar D hD).LFunction (2 * m + 1 : ℕ) =
          -(2 : ℂ) ^ (2 * m + 1) * (Real.pi : ℂ) ^ (2 * m + 1) * (-1 : ℂ) ^ m * (B : ℂ) /
            (2 * (Real.sqrt D : ℂ) * ((2 * m + 1).factorial : ℂ) * (D : ℂ) ^ (2 * m)) := by
        apply mul_left_cancel₀
          (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hsqrt_ne) (by norm_num : (2 : ℂ) ≠ 0))
        rw [show Complex.I * (Real.sqrt D : ℂ) * 2 * (quadChar D hD).LFunction (2 * m + 1 : ℕ) =
          Complex.I * (Real.sqrt D : ℂ) * (2 * (quadChar D hD).LFunction (2 * m + 1 : ℕ)) by ring,
          hgs]
        field_simp
      refine ⟨-((-1 : ℚ) ^ m * B) / (2 * (2 * m + 1) * (D : ℚ) ^ m), ?_⟩
      rw [volFactorA_def, zero_add, mul_zero, zero_add, unitaryLFunc_odd D hD ⟨m, rfl⟩,
        nat_cpow_odd_half (NeZero.ne D) m, Complex.cpow_natCast, hLval,
        show Complex.Gamma ((2 * m + 1 : ℕ) : ℂ) = ((2 * m).factorial : ℂ) by
          rw [show ((2 * m + 1 : ℕ) : ℂ) = ((2 * m : ℕ) : ℂ) + 1 by norm_cast,
            Complex.Gamma_nat_eq_factorial],
        show ((2 * m + 1).factorial : ℂ) = (2 * m + 1 : ℂ) * ((2 * m).factorial : ℂ) by
          exact_mod_cast Nat.factorial_succ (2 * m),
        show (D : ℂ) ^ (2 * m) = (D : ℂ) ^ m * (D : ℂ) ^ m by rw [← pow_add, two_mul]]
      have : (Real.pi : ℂ) ^ (2 * m + 1) ≠ 0 :=
        pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      have : ((2 * m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have : (2 * (m : ℂ) + 1) ≠ 0 := by exact_mod_cast (show 2 * m + 1 ≠ 0 by omega)
      push_cast; field_simp

/-- At `k = 1`, `volFactorA D hD 1 0 = h_K / w_K` for any quadratic field `K` of
discriminant `-D`. -/
theorem volFactorA_one_zero_eq (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K = -(D : ℤ)) :
    volFactorA D hD 1 0 =
      (NumberField.classNumber K : ℂ) / (Nat.card (NumberField.RingOfIntegers K)ˣ : ℂ) := by
  have : NeZero D := neZero_of_isFundamentalDiscr_neg hD
  have hc := NumberField.InfinitePlace.nrComplexPlaces_eq_one_of_discr_lt_zero
    (K := K) (by rw [hdiscr]; have := NeZero.pos D; omega) (by omega)
  have : NumberField.IsTotallyComplex K := NumberField.nrRealPlaces_eq_zero_iff.mp
    (by have := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K; omega)
  have hcnf := TauCeti.NumberField.classNumber_eq_card_units_mul_LFunction_one hK
  have hL_eq : DirichletCharacter.LFunction
      ((TauCeti.Multiquadratic.fundamentalDiscriminantChar (NumberField.discr K)
        (TauCeti.Multiquadratic.isFundamentalDiscr_discr hK)).ringHomComp (Int.castRingHom ℂ)) 1 =
      (quadChar D hD).LFunction 1 := by
    have : NeZero (-(D : ℤ)).natAbs := hD.neZero_natAbs
    have haux1 : ∀ (m : ℕ) [NeZero m] (hm : m = D) (χ : DirichletCharacter ℂ m),
        (DirichletCharacter.changeLevel (dvd_of_eq hm) χ).LFunction 1 = χ.LFunction 1 := by
      rintro m _ rfl χ; rw [DirichletCharacter.changeLevel_self]
    have haux2 : ∀ (E : ℤ) (hE : Int.IsFundamentalDiscr E) (_ : E = -(D : ℤ)),
        have : NeZero E.natAbs := hE.neZero_natAbs
        DirichletCharacter.LFunction
          ((TauCeti.Multiquadratic.fundamentalDiscriminantChar E hE).ringHomComp
            (Int.castRingHom ℂ)) 1 =
        (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ (-(D : ℤ)) hD).LFunction 1 := by
      rintro E hE rfl; intro _; congr 1
      exact MulChar.ext' fun x ↦ by
        simp [TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
    rw [quadChar_def, haux1 _ (by simp)]; exact haux2 _ _ hdiscr
  rw [hL_eq, hdiscr] at hcnf
  have hw_ne : (Nat.card (NumberField.RingOfIntegers K)ˣ : ℂ) ≠ 0 := by
    rw [show Nat.card (NumberField.RingOfIntegers K)ˣ = NumberField.Units.torsionOrder K by
      rw [NumberField.Units.torsionOrder,
        TauCeti.NumberField.Units.torsion_eq_top_of_isTotallyComplex hK, Subgroup.card_top]]
    exact Nat.cast_ne_zero.mpr (NumberField.Units.torsionOrder_pos K).ne'
  rw [volFactorA_def, zero_add, mul_zero, zero_add, unitaryLFunc_odd D hD odd_one,
    Nat.cast_one, Complex.Gamma_one, Complex.cpow_one, pow_one, mul_one, nat_cpow_half_eq_sqrt,
    hcnf, show |((-(D : ℤ) : ℤ) : ℝ)| = (D : ℝ) by
      rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg D)]]
  field_simp

/-- At `k = 2`, `volFactorA D hD 2 0 = D / 24`. -/
theorem volFactorA_two_zero_eq (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    volFactorA D hD 2 0 = (D : ℂ) / 24 := by
  rw [volFactorA_def, zero_add, mul_zero, zero_add, unitaryLFunc_even D hD even_two,
    Nat.cast_ofNat, show (2 : ℂ) / 2 = 1 by norm_num, Complex.cpow_one,
    show Complex.Gamma (2 : ℂ) = 1 by simp, mul_one, riemannZeta_two, Complex.cpow_ofNat]
  have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp; ring

private lemma logDeriv_const_cpow_comp {c : ℂ} (hc : c ≠ 0) {g : ℂ → ℂ} {a s : ℂ}
    (hg : HasDerivAt g a s) : logDeriv (fun z ↦ c ^ g z) s = a * Complex.log c := by
  rw [logDeriv_apply, (hg.const_cpow (Or.inl hc)).deriv]
  have : c ^ g s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hc); field_simp

private lemma logDeriv_riemannZeta_even_nat {m : ℕ} (hm : m ≠ 0) :
    logDeriv riemannZeta (2 * m : ℂ) =
      -logDeriv riemannZeta (1 - (2 * m : ℂ)) - logDeriv Complex.Gamma (2 * m : ℂ) +
        Complex.log (2 * Real.pi) := by
  set k : ℂ := 2 * (m : ℂ)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  have hk_re : 1 < k.re := by simp [k]; linarith
  have h2π : (2 : ℂ) * Real.pi ≠ 0 := by simp [Real.pi_ne_zero]
  have hΓ_ne : ∀ n : ℕ, k ≠ -(n : ℂ) := fun n h ↦ by
    have hre := congrArg Complex.re h; simp [k] at hre
    linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hk1 : k ≠ 1 := fun h ↦ by have hre := congrArg Complex.re h; simp [k] at hre; linarith
  have hcos : Complex.cos (Real.pi * k / 2) ≠ 0 := by
    rw [show (Real.pi : ℂ) * k / 2 = ((m * Real.pi : ℝ) : ℂ) by simp only [k]; push_cast; ring,
      ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero m (by norm_num))
  have hfe : (fun z ↦ riemannZeta (1 - z)) =ᶠ[𝓝 k]
      (fun z ↦ 2 * (2 * Real.pi : ℂ) ^ (-z) * Complex.Gamma z *
        Complex.cos (Real.pi * z / 2) * riemannZeta z) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hk_re] with z hz
    exact riemannZeta_one_sub (fun n h ↦ by
      have hre := congrArg Complex.re h; simp at hre
      linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]) (by rintro rfl; simp at hz)
  have hld := (logDeriv_congr_nhds hfe).eq_of_nhds
  have h1k : 1 - k ≠ 1 := fun h ↦ hm (by
    have hre := congrArg Complex.re h
    simp only [k, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] at hre
    exact_mod_cast (by linarith : (m : ℝ) = 0))
  have hd_pow : DifferentiableAt ℂ (fun z : ℂ ↦ (2 * Real.pi : ℂ) ^ (-z)) k :=
    (hasDerivAt_neg' k).differentiableAt.const_cpow (Or.inl h2π)
  have hpow_ne : (2 * Real.pi : ℂ) ^ (-k) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl h2π)
  have hld_cos : logDeriv (fun z ↦ Complex.cos (Real.pi * z / 2)) k = 0 := by
    have hg : HasDerivAt (fun z : ℂ ↦ (Real.pi : ℂ) * z / 2) ((Real.pi : ℂ) / 2) k := by
      simpa using ((hasDerivAt_id' k).const_mul (Real.pi : ℂ)).div_const 2
    have hderiv : deriv (fun z ↦ Complex.cos (Real.pi * z / 2)) k =
        -Complex.sin (Real.pi * k / 2) * ((Real.pi : ℂ) / 2) :=
      ((Complex.hasDerivAt_cos _).comp k hg).deriv
    rw [logDeriv_apply, hderiv,
      show (Real.pi : ℂ) * k / 2 = ((m * Real.pi : ℝ) : ℂ) by simp only [k]; push_cast; ring,
      ← Complex.ofReal_sin, Real.sin_nat_mul_pi]; simp
  rw [logDeriv_fun_comp (differentiableAt_riemannZeta h1k) (by fun_prop),
    (hasDerivAt_id' k |>.const_sub 1).deriv, mul_neg_one,
    logDeriv_fun_mul (f := fun z ↦ 2 * (2 * Real.pi : ℂ) ^ (-z) * Complex.Gamma z *
        Complex.cos (Real.pi * z / 2)) (g := riemannZeta) k
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpow_ne) (Complex.Gamma_ne_zero hΓ_ne))
        hcos) (riemannZeta_ne_zero_of_one_lt_re hk_re)
      ((((differentiableAt_const _).mul hd_pow).mul (Complex.differentiableAt_Gamma _ hΓ_ne)).mul
        (by fun_prop)) (differentiableAt_riemannZeta hk1),
    logDeriv_fun_mul (f := fun z ↦ 2 * (2 * Real.pi : ℂ) ^ (-z) * Complex.Gamma z)
      (g := fun z ↦ Complex.cos (Real.pi * z / 2)) k
      (mul_ne_zero (mul_ne_zero (by norm_num) hpow_ne) (Complex.Gamma_ne_zero hΓ_ne)) hcos
      (((differentiableAt_const _).mul hd_pow).mul (Complex.differentiableAt_Gamma _ hΓ_ne))
      (by fun_prop),
    logDeriv_fun_mul (f := fun z ↦ 2 * (2 * Real.pi : ℂ) ^ (-z)) (g := Complex.Gamma) k
      (mul_ne_zero (by norm_num) hpow_ne) (Complex.Gamma_ne_zero hΓ_ne)
      ((differentiableAt_const _).mul hd_pow) (Complex.differentiableAt_Gamma _ hΓ_ne),
    logDeriv_const_mul k 2 (by norm_num),
    logDeriv_const_cpow_comp h2π (hasDerivAt_neg' k), neg_one_mul, hld_cos, add_zero] at hld
  linear_combination -hld

private lemma logDeriv_quadChar_LFunction_odd_nat (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) {k : ℕ} (hk : Odd k) :
    have : NeZero D := neZero_of_isFundamentalDiscr_neg hD
    logDeriv (quadChar D hD).LFunction (k : ℂ) =
      -logDeriv (quadChar D hD).LFunction (1 - (k : ℂ)) - logDeriv Complex.Gamma (k : ℂ) +
        Complex.log (2 * Real.pi) - Complex.log D := by
  intro _
  have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  set χ := quadChar D hD
  have hne := quadChar_ne_one D hD
  have hD1 : D ≠ 1 := fun h1 ↦ hne (χ.level_one' h1)
  have hLk : χ.LFunction (k : ℂ) ≠ 0 := fun h ↦ by
    have hpos := quadChar_LFunction_pos D hD (x := (k : ℝ)) (by exact_mod_cast hk.pos)
    have hre := congrArg Complex.re h
    simp only [Complex.ofReal_natCast, Complex.zero_re] at hpos hre; linarith [hpos.1]
  have hΓ_k1 : ∀ n : ℕ, (k : ℂ) + 1 ≠ -(2 * (n : ℂ)) := fun n h ↦ by
    have hre := congrArg Complex.re h; simp at hre
    linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k, show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hΓ_2k : ∀ n : ℕ, 2 - (k : ℂ) ≠ -(2 * (n : ℂ)) := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.re_ofNat, Complex.natCast_re, Complex.neg_re, Complex.mul_re,
      Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero] at hre
    obtain ⟨m, rfl⟩ := hk; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hre
    have : (2 * m + 1 : ℕ) = 2 + 2 * n := by
      exact_mod_cast (by linarith : 2 * (m : ℝ) + 1 = 2 + 2 * n)
    omega
  have hΓ_k1_ne : Gammaℝ ((k : ℂ) + 1) ≠ 0 := mt Gammaℝ_eq_zero_iff.mp (by push Not; exact hΓ_k1)
  have hΓ_2k_ne : Gammaℝ (2 - (k : ℂ)) ≠ 0 := mt Gammaℝ_eq_zero_iff.mp (by push Not; exact hΓ_2k)
  have hfe : (fun z ↦ χ.LFunction (1 - z)) =ᶠ[𝓝 (k : ℂ)]
      (fun z ↦ (D : ℂ) ^ (z - 1 / 2) * Gammaℝ (z + 1) * (Gammaℝ (2 - z))⁻¹ * χ.LFunction z) := by
    filter_upwards [(isOpen_lt continuous_const
      (by fun_prop : Continuous fun z : ℂ ↦ (z + 1).re)).mem_nhds (by
        simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.natCast_re, Complex.one_re]
        positivity : (k : ℂ) ∈ _)] with z hz
    have h1 := χ.LFunction_eq_completed_div_gammaFactor (1 - z) (Or.inr hD1)
    have h2 := (quadChar_isPrimitive D hD).completedLFunction_one_sub z
    have h3 := χ.LFunction_eq_completed_div_gammaFactor z (Or.inr hD1)
    rw [(quadChar_odd D hD).gammaFactor_def] at h1 h3
    rw [(DirichletCharacter.isQuadratic_iff_inv_eq_self _).mp (quadChar_isQuadratic D hD),
      quadChar_rootNumber D hD, mul_one] at h2
    rw [h1, h2, show χ.completedLFunction z = Gammaℝ (z + 1) * χ.LFunction z by
      rw [h3, mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hz)],
      show 1 - z + 1 = 2 - z by ring, div_eq_mul_inv]; ring
  have hld := (logDeriv_congr_nhds hfe).eq_of_nhds
  have hd_pow : DifferentiableAt ℂ (fun z : ℂ ↦ (D : ℂ) ^ (z - 1 / 2)) (k : ℂ) :=
    ((hasDerivAt_id' (k : ℂ)).sub_const (1 / 2)).differentiableAt.const_cpow (Or.inl hDne)
  have hpow_ne : (D : ℂ) ^ ((k : ℂ) - 1 / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hDne)
  have hd_G1_pt : DifferentiableAt ℂ Gammaℝ ((k : ℂ) + 1) := by
    have ha := (Complex.differentiable_Gammaℝ_inv.analyticAt ((k : ℂ) + 1)).inv
      (inv_ne_zero hΓ_k1_ne)
    exact (by simpa only [Pi.inv_def, inv_inv] using ha : AnalyticAt ℂ Gammaℝ _).differentiableAt
  have hd_G2_pt : DifferentiableAt ℂ Gammaℝ (2 - (k : ℂ)) := by
    have ha := (Complex.differentiable_Gammaℝ_inv.analyticAt (2 - (k : ℂ))).inv
      (inv_ne_zero hΓ_2k_ne)
    exact (by simpa only [Pi.inv_def, inv_inv] using ha : AnalyticAt ℂ Gammaℝ _).differentiableAt
  have hd_G1 : DifferentiableAt ℂ (fun z ↦ Gammaℝ (z + 1)) (k : ℂ) :=
    DifferentiableAt.fun_comp' (k : ℂ) (g := Gammaℝ) (f := fun z ↦ z + 1) hd_G1_pt
      ((hasDerivAt_id' (k : ℂ)).add_const 1).differentiableAt
  have hd_G2inv : DifferentiableAt ℂ (fun z ↦ (Gammaℝ (2 - z))⁻¹) (k : ℂ) :=
    DifferentiableAt.fun_comp' (k : ℂ) (g := fun w ↦ (Gammaℝ w)⁻¹) (f := fun z ↦ 2 - z)
      (Complex.differentiable_Gammaℝ_inv _)
      ((hasDerivAt_id' (k : ℂ)).const_sub 2).differentiableAt
  have hld_G2inv : logDeriv (fun z ↦ (Gammaℝ (2 - z))⁻¹) (k : ℂ) =
      Complex.digamma ((2 - (k : ℂ)) / 2) / 2 - (Real.log Real.pi : ℂ) / 2 := by
    have hinv_ld : logDeriv (fun z ↦ (Gammaℝ (2 - z))⁻¹) (k : ℂ) =
        -logDeriv (fun z ↦ Gammaℝ (2 - z)) (k : ℂ) := by
      simpa using logDeriv_fun_zpow (f := fun z ↦ Gammaℝ (2 - z)) (x := (k : ℂ))
        (DifferentiableAt.fun_comp' (k : ℂ) (g := Gammaℝ) (f := fun z ↦ 2 - z) hd_G2_pt
          ((hasDerivAt_id' (k : ℂ)).const_sub 2).differentiableAt) (-1)
    rw [hinv_ld, logDeriv_fun_comp (f := Gammaℝ) (g := fun z : ℂ ↦ 2 - z) hd_G2_pt (by fun_prop),
      (hasDerivAt_id' (k : ℂ) |>.const_sub 2).deriv, mul_neg_one, neg_neg,
      Complex.logDeriv_Gammaℝ hΓ_2k]
  have hdigamma_refl : Complex.digamma ((2 - (k : ℂ)) / 2) = Complex.digamma ((k : ℂ) / 2) := by
    rw [show (2 - (k : ℂ)) / 2 = 1 - (k : ℂ) / 2 by ring]
    obtain ⟨m, rfl⟩ := hk
    have hnotint : ∀ n : ℤ, ((2 * m + 1 : ℕ) : ℂ) / 2 ≠ n := fun n h ↦ by
      have hre := congrArg Complex.re h
      simp only [Complex.div_ofNat_re, Complex.intCast_re, Complex.natCast_re] at hre
      have hm' : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
      have : (2 * m + 1 : ℤ) = 2 * n := by
        exact_mod_cast (by linarith : ((2 * m + 1 : ℕ) : ℝ) = 2 * n)
      omega
    rw [Complex.digamma_one_sub hnotint, Complex.cot,
      show Complex.cos ((Real.pi : ℂ) * (((2 * m + 1 : ℕ) : ℂ) / 2)) = 0 by
        rw [show (Real.pi : ℂ) * (((2 * m + 1 : ℕ) : ℂ) / 2) =
          (Real.pi : ℂ) / 2 + (m : ℂ) * Real.pi by push_cast; ring,
          Complex.cos_add, Complex.cos_pi_div_two, Complex.sin_nat_mul_pi]; ring,
      zero_div, mul_zero, add_zero]
  have hdigamma_dup : (1 / 2 : ℂ) * (Complex.digamma ((k : ℂ) / 2) +
      Complex.digamma (((k : ℂ) + 1) / 2)) = Complex.digamma (k : ℂ) - Complex.log 2 := by
    have hdup := Complex.digamma_two_mul (s := (k : ℂ) / 2) (fun m h ↦ by
      have hre := congrArg Complex.re h; simp at hre
      linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk.pos, show (0 : ℝ) ≤ m from Nat.cast_nonneg m])
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0),
      show (k : ℂ) / 2 + 1 / 2 = ((k : ℂ) + 1) / 2 by ring] at hdup
    linear_combination -hdup
  have hlog2π : Complex.log (2 * Real.pi) = Complex.log 2 + (Real.log Real.pi : ℂ) := by
    rw [show (2 : ℂ) * Real.pi = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log (by positivity), Real.log_mul (by norm_num) Real.pi_ne_zero,
      Complex.ofReal_add, Complex.ofReal_log (by norm_num), Complex.ofReal_ofNat]
  rw [logDeriv_fun_comp ((DirichletCharacter.differentiable_LFunction hne) _) (by fun_prop),
    (hasDerivAt_id' (k : ℂ) |>.const_sub 1).deriv, mul_neg_one,
    logDeriv_fun_mul (f := fun z ↦ (D : ℂ) ^ (z - 1 / 2) * Gammaℝ (z + 1) * (Gammaℝ (2 - z))⁻¹)
      (g := χ.LFunction) (k : ℂ)
      (mul_ne_zero (mul_ne_zero hpow_ne hΓ_k1_ne) (inv_ne_zero hΓ_2k_ne)) hLk
      ((hd_pow.mul hd_G1).mul hd_G2inv) ((DirichletCharacter.differentiable_LFunction hne) _),
    logDeriv_fun_mul (f := fun z ↦ (D : ℂ) ^ (z - 1 / 2) * Gammaℝ (z + 1))
      (g := fun z ↦ (Gammaℝ (2 - z))⁻¹) (k : ℂ)
      (mul_ne_zero hpow_ne hΓ_k1_ne) (inv_ne_zero hΓ_2k_ne) (hd_pow.mul hd_G1) hd_G2inv,
    logDeriv_fun_mul (f := fun z ↦ (D : ℂ) ^ (z - 1 / 2)) (g := fun z ↦ Gammaℝ (z + 1)) (k : ℂ)
      hpow_ne hΓ_k1_ne hd_pow hd_G1,
    logDeriv_const_cpow_comp hDne ((hasDerivAt_id' (k : ℂ)).sub_const (1 / 2)), one_mul,
    logDeriv_fun_comp (f := Gammaℝ) (g := fun z : ℂ ↦ z + 1) hd_G1_pt (by fun_prop),
    (hasDerivAt_id' (k : ℂ) |>.add_const 1).deriv, mul_one, Complex.logDeriv_Gammaℝ hΓ_k1,
    hld_G2inv, hdigamma_refl] at hld
  rw [← Complex.digamma_def, hlog2π]
  linear_combination -hld - hdigamma_dup

/-- For every `k ≥ 1`, `volFactorA D hD k` is complex-differentiable at `s = 0`. -/
theorem differentiableAt_volFactorA_zero (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) {k : ℕ}
    (hk : 1 ≤ k) : DifferentiableAt ℂ (volFactorA D hD k) 0 := by
  have : NeZero D := neZero_of_isFundamentalDiscr_neg hD
  have hπne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hΓ_ne : ∀ m : ℕ, ((0 : ℂ) + k) ≠ -(m : ℂ) := fun m h ↦ by
    have hre := congrArg Complex.re h; simp at hre
    linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk, show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
  have hdL : DifferentiableAt ℂ (unitaryLFunc D hD k) (2 * (0 : ℂ) + k) := by
    rcases Nat.even_or_odd k with he | ho
    · have hk2 : 2 ≤ k := by obtain ⟨m, rfl⟩ := he; omega
      rw [show unitaryLFunc D hD k = riemannZeta from funext (unitaryLFunc_even D hD he)]
      refine differentiableAt_riemannZeta fun h ↦ ?_
      have hre := congrArg Complex.re h; simp at hre
      linarith [show (2 : ℝ) ≤ k from by exact_mod_cast hk2]
    · rw [show unitaryLFunc D hD k = (quadChar D hD).LFunction from
        funext (unitaryLFunc_odd D hD ho)]
      exact DirichletCharacter.differentiable_LFunction (quadChar_ne_one D hD) _
  rw [show volFactorA D hD k = fun s ↦ ((D : ℂ) ^ ((k : ℂ) / 2) * Complex.Gamma (s + k) *
      unitaryLFunc D hD k (2 * s + k)) / ((2 : ℂ) ^ k * (Real.pi : ℂ) ^ (s + k)) from
    funext (volFactorA_def D hD k)]
  refine (((differentiableAt_const _).mul (DifferentiableAt.fun_comp' (0 : ℂ)
    (g := Complex.Gamma) (f := fun s ↦ s + k) (Complex.differentiableAt_Gamma _ hΓ_ne)
    ((hasDerivAt_id' (0 : ℂ)).add_const (k : ℂ)).differentiableAt)).mul
    (DifferentiableAt.fun_comp' (0 : ℂ) (g := unitaryLFunc D hD k) (f := fun s ↦ 2 * s + k) hdL
      (((hasDerivAt_id' (0 : ℂ)).const_mul 2).add_const (k : ℂ)).differentiableAt)).div
    ((differentiableAt_const _).mul
      (((hasDerivAt_id' (0 : ℂ)).add_const (k : ℂ)).differentiableAt.const_cpow (Or.inl hπne)))
    (mul_ne_zero (pow_ne_zero k (by norm_num : (2 : ℂ) ≠ 0))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl hπne)))

/-- Logarithmic derivative of `volFactorA D hD k` at `s = 0` for every `k ≥ 1`. -/
theorem logDeriv_volFactorA_zero (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) {k : ℕ}
    (hk : 1 ≤ k) :
    logDeriv (volFactorA D hD k) 0 =
      -2 * logDeriv (unitaryLFunc D hD k) (1 - (k : ℂ)) - logDeriv Complex.Gamma (k : ℂ) +
        Complex.log (4 * Real.pi / D) + ((-1 : ℂ) ^ k) * Complex.log D := by
  have : NeZero D := neZero_of_isFundamentalDiscr_neg hD
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (NeZero.pos D)
  have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  have hπne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hΓ_ne : ∀ m : ℕ, (k : ℂ) ≠ -(m : ℂ) := fun m h ↦ by
    have hre := congrArg Complex.re h; simp at hre
    linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk, show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
  have hLne : unitaryLFunc D hD k k ≠ 0 := fun h ↦ by
    have hpos := unitaryLFunc_nat_pos D hD hk
    have hre := congrArg Complex.re h; rw [Complex.zero_re] at hre; linarith [hpos.1]
  have hdL : DifferentiableAt ℂ (unitaryLFunc D hD k) k := by
    rcases Nat.even_or_odd k with he | ho
    · have hk2 : 2 ≤ k := by obtain ⟨m, rfl⟩ := he; omega
      rw [show unitaryLFunc D hD k = riemannZeta from funext (unitaryLFunc_even D hD he)]
      exact differentiableAt_riemannZeta (by exact_mod_cast (by omega : k ≠ 1))
    · rw [show unitaryLFunc D hD k = (quadChar D hD).LFunction from
        funext (unitaryLFunc_odd D hD ho)]
      exact DirichletCharacter.differentiable_LFunction (quadChar_ne_one D hD) _
  have hstep1 : logDeriv (volFactorA D hD k) 0 =
      logDeriv Complex.Gamma (k : ℂ) + 2 * logDeriv (unitaryLFunc D hD k) (k : ℂ) -
        Complex.log Real.pi := by
    have hdG : DifferentiableAt ℂ (fun s ↦ Complex.Gamma (s + k)) 0 :=
      DifferentiableAt.fun_comp' (0 : ℂ) (g := Complex.Gamma) (f := fun s ↦ s + k)
        (Complex.differentiableAt_Gamma _ (by simpa using hΓ_ne))
        ((hasDerivAt_id' (0 : ℂ)).add_const (k : ℂ)).differentiableAt
    have hdL2 : DifferentiableAt ℂ (fun s ↦ unitaryLFunc D hD k (2 * s + k)) 0 :=
      DifferentiableAt.fun_comp' (0 : ℂ) (g := unitaryLFunc D hD k) (f := fun s ↦ 2 * s + k)
        (by simpa using hdL : DifferentiableAt ℂ (unitaryLFunc D hD k) (2 * (0 : ℂ) + k))
        (((hasDerivAt_id' (0 : ℂ)).const_mul 2).add_const (k : ℂ)).differentiableAt
    have hdπ : DifferentiableAt ℂ (fun s : ℂ ↦ (Real.pi : ℂ) ^ (s + k)) 0 :=
      ((hasDerivAt_id' (0 : ℂ)).add_const (k : ℂ)).differentiableAt.const_cpow (Or.inl hπne)
    rw [show volFactorA D hD k = fun s ↦ ((D : ℂ) ^ ((k : ℂ) / 2) * Complex.Gamma (s + k) *
        unitaryLFunc D hD k (2 * s + k)) / ((2 : ℂ) ^ k * (Real.pi : ℂ) ^ (s + k)) from
        funext (volFactorA_def D hD k),
      logDeriv_fun_div (f := fun s ↦ (D : ℂ) ^ ((k : ℂ) / 2) * Complex.Gamma (s + k) *
          unitaryLFunc D hD k (2 * s + k)) (g := fun s ↦ (2 : ℂ) ^ k * (Real.pi : ℂ) ^ (s + k)) 0
        (mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hDne))
          (Complex.Gamma_ne_zero (by simpa using hΓ_ne))) (by simpa using hLne))
        (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Complex.cpow_ne_zero_iff.mpr (Or.inl hπne)))
        (((differentiableAt_const _).mul hdG).mul hdL2) ((differentiableAt_const _).mul hdπ),
      logDeriv_fun_mul (f := fun s ↦ (D : ℂ) ^ ((k : ℂ) / 2) * Complex.Gamma (s + k))
        (g := fun s ↦ unitaryLFunc D hD k (2 * s + k)) 0
        (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hDne))
          (Complex.Gamma_ne_zero (by simpa using hΓ_ne))) (by simpa using hLne)
        ((differentiableAt_const _).mul hdG) hdL2,
      logDeriv_const_mul 0 ((D : ℂ) ^ ((k : ℂ) / 2)) (Complex.cpow_ne_zero_iff.mpr (Or.inl hDne)),
      logDeriv_const_mul 0 ((2 : ℂ) ^ k) (pow_ne_zero _ (by norm_num)),
      logDeriv_fun_comp (f := Complex.Gamma) (g := fun s : ℂ ↦ s + k) (x := (0 : ℂ))
        (Complex.differentiableAt_Gamma _ (by simpa using hΓ_ne)) (by fun_prop),
      (hasDerivAt_id' (0 : ℂ) |>.add_const (k : ℂ)).deriv, mul_one, zero_add,
      logDeriv_fun_comp (f := unitaryLFunc D hD k) (g := fun s : ℂ ↦ 2 * s + k) (x := (0 : ℂ))
        (by simpa using hdL) (by fun_prop),
      (((hasDerivAt_id' (0 : ℂ)).const_mul 2).add_const (k : ℂ)).deriv, mul_zero, zero_add,
      logDeriv_const_cpow_comp hπne ((hasDerivAt_id' (0 : ℂ)).add_const (k : ℂ))]; ring
  have hlog_4πD : Complex.log (4 * Real.pi / D) =
      2 * Complex.log (2 * Real.pi) - Complex.log Real.pi - Complex.log D := by
    rw [show (4 * (Real.pi : ℂ) / (D : ℂ)) = ((4 * Real.pi / (D : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      show (D : ℂ) = ((D : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_log (by positivity),
      ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log Real.pi_pos.le,
      ← Complex.ofReal_log hDpos.le,
      show Real.log (4 * Real.pi / D) =
          2 * Real.log (2 * Real.pi) - Real.log Real.pi - Real.log D by
        rw [Real.log_div (by positivity) hDpos.ne',
          show (4 : ℝ) * Real.pi = 2 ^ 2 * Real.pi by ring,
          Real.log_mul (by positivity) Real.pi_ne_zero, Real.log_pow,
          Real.log_mul (by norm_num) Real.pi_ne_zero]; push_cast; ring]
    push_cast; ring
  rw [hstep1, hlog_4πD]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ho
  · rw [show unitaryLFunc D hD (m + m) = riemannZeta from funext (unitaryLFunc_even D hD ⟨m, rfl⟩),
      ← two_mul, show ((2 * m : ℕ) : ℂ) = 2 * (m : ℂ) by push_cast; rfl,
      logDeriv_riemannZeta_even_nat (by omega : m ≠ 0), Even.neg_one_pow (even_two_mul m)]; ring
  · rw [show unitaryLFunc D hD k = (quadChar D hD).LFunction from funext (unitaryLFunc_odd D hD ho),
      logDeriv_quadChar_LFunction_odd_nat D hD ho, Odd.neg_one_pow ho]; ring

end CharacterAndVolFactorA

/-! ### Faltings height constant and arithmetic volume constants $C_0, C_1, C_2, C_3$ -/

section VolumeConstants

/-- The Faltings height constant $h_{\mathbf{k}}^{\mathrm{Falt}}$. -/
noncomputable def faltingsHeightConst (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) : ℝ :=
  have : NeZero D := neZero_of_isFundamentalDiscr_neg hD;
  -(1 / 2 : ℝ) * (logDeriv (quadChar D hD).LFunction 0).re -
    (1 / 4 : ℝ) * Real.log (4 * Real.pi ^ 2 * D)

/-- Defining formula for `UnitaryShimura.faltingsHeightConst`. -/
theorem faltingsHeightConst_def (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    have : NeZero D := neZero_of_isFundamentalDiscr_neg hD
    faltingsHeightConst D hD =
      -(1 / 2 : ℝ) * (logDeriv (quadChar D hD).LFunction 0).re -
        (1 / 4 : ℝ) * Real.log (4 * Real.pi ^ 2 * D) := by
  intro _; rw [faltingsHeightConst]

/-- The arithmetic volume constant $C_0(n)$. -/
noncomputable def volConstC0 (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℕ) : ℝ :=
  have : NeZero D := neZero_of_isFundamentalDiscr_neg hD;
  2 * Real.log (4 * Real.pi * Real.exp Real.eulerMascheroniConstant / Real.sqrt D) +
    ((n : ℝ) - 4) * ((logDeriv (quadChar D hD).LFunction 0).re + Real.log D / 2)

/-- Defining formula for `UnitaryShimura.volConstC0`. -/
theorem volConstC0_def (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℕ) :
    have : NeZero D := neZero_of_isFundamentalDiscr_neg hD
    volConstC0 D hD n =
      2 * Real.log (4 * Real.pi * Real.exp Real.eulerMascheroniConstant / Real.sqrt D) +
        ((n : ℝ) - 4) * ((logDeriv (quadChar D hD).LFunction 0).re + Real.log D / 2) := by
  intro _; rw [volConstC0]

/-- The constant $C_1 = \log(2\pi) + 2 h_{\mathbf{k}}^{\mathrm{Falt}}$. -/
noncomputable def volConstC1 (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) : ℝ :=
  Real.log (2 * Real.pi) + 2 * faltingsHeightConst D hD

/-- Defining formula for `UnitaryShimura.volConstC1`. -/
theorem volConstC1_def (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    volConstC1 D hD = Real.log (2 * Real.pi) + 2 * faltingsHeightConst D hD := by
  rw [volConstC1]

/-- The constant $C_2(n) = 2\log(2 e^\gamma / D) + (2 - n)\log(2\pi)$. -/
noncomputable def volConstC2 (D : ℕ) (n : ℕ) : ℝ :=
  2 * Real.log (2 * Real.exp Real.eulerMascheroniConstant / D) +
    (2 - (n : ℝ)) * Real.log (2 * Real.pi)

/-- Defining formula for `UnitaryShimura.volConstC2`. -/
theorem volConstC2_def (D : ℕ) (n : ℕ) :
    volConstC2 D n =
      2 * Real.log (2 * Real.exp Real.eulerMascheroniConstant / D) +
        (2 - (n : ℝ)) * Real.log (2 * Real.pi) := by
  rw [volConstC2]

/-- The constant $C_3(n) = (4 - 2n) h_{\mathbf{k}}^{\mathrm{Falt}} + \log(4\pi^2 D)$. -/
noncomputable def volConstC3 (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℕ) : ℝ :=
  (4 - 2 * (n : ℝ)) * faltingsHeightConst D hD + Real.log (4 * Real.pi ^ 2 * D)

/-- Defining formula for `UnitaryShimura.volConstC3`. -/
theorem volConstC3_def (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℕ) :
    volConstC3 D hD n =
      (4 - 2 * (n : ℝ)) * faltingsHeightConst D hD + Real.log (4 * Real.pi ^ 2 * D) := by
  rw [volConstC3]

private lemma log_four_pi_sq_mul (D : ℕ) (hD : 0 < D) :
    Real.log (4 * Real.pi ^ 2 * D) = 2 * Real.log (2 * Real.pi) + Real.log D := by
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  rw [show (4 : ℝ) * Real.pi ^ 2 * D = (2 * Real.pi) ^ 2 * D by ring,
    Real.log_mul (by positivity) hDpos.ne', Real.log_pow]; push_cast; ring

private lemma log_four_pi_exp_div_sqrt (D : ℕ) (hD : 0 < D) :
    Real.log (4 * Real.pi * Real.exp Real.eulerMascheroniConstant / Real.sqrt D) =
      Real.log (4 * Real.pi / D) + Real.eulerMascheroniConstant + Real.log D / 2 := by
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  rw [Real.log_div (by positivity) (Real.sqrt_pos.mpr hDpos).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_sqrt hDpos.le, Real.log_div (by positivity) hDpos.ne']; ring

private lemma re_logDeriv_volFactorA_one (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    have : NeZero D := neZero_of_isFundamentalDiscr_neg hD
    (logDeriv (volFactorA D hD 1) 0).re =
      -2 * (logDeriv (quadChar D hD).LFunction 0).re + Real.eulerMascheroniConstant +
        Real.log (4 * Real.pi / D) - Real.log D := by
  intro _
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (NeZero.pos D)
  have hld := logDeriv_volFactorA_zero D hD le_rfl
  rw [show unitaryLFunc D hD 1 = (quadChar D hD).LFunction from
      funext (unitaryLFunc_odd D hD odd_one),
    Nat.cast_one, sub_self, pow_one, ← Complex.digamma_def, Complex.digamma_one,
    show (4 * (Real.pi : ℂ) / (D : ℂ)) = ((4 * Real.pi / (D : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    show (D : ℂ) = ((D : ℝ) : ℂ) by norm_cast,
    ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log hDpos.le] at hld
  have hre := congrArg Complex.re hld
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_mul, sub_zero, neg_zero] at hre
  linarith

/-- Explicit formula $C_1 = -L'(0, \varepsilon_D)/L(0, \varepsilon_D) - \frac{1}{2}\log D$. -/
theorem volConstC1_eq (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    have : NeZero D := neZero_of_isFundamentalDiscr_neg hD
    volConstC1 D hD = -(logDeriv (quadChar D hD).LFunction 0).re - Real.log D / 2 := by
  intro _
  rw [volConstC1_def, faltingsHeightConst_def, log_four_pi_sq_mul D (NeZero.pos D)]; ring

/-- Decomposition $C_0(n) = 2 C_1 + C_2(n) + C_3(n)$. -/
theorem volConstC0_eq (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℕ) :
    volConstC0 D hD n = 2 * volConstC1 D hD + volConstC2 D n + volConstC3 D hD n := by
  have : NeZero D := neZero_of_isFundamentalDiscr_neg hD
  have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr (NeZero.pos D)
  rw [volConstC0_def, volConstC1_def, volConstC2_def, volConstC3_def, faltingsHeightConst_def,
    log_four_pi_sq_mul D (NeZero.pos D), log_four_pi_exp_div_sqrt D (NeZero.pos D),
    show Real.log (4 * Real.pi / D) = Real.log 2 + Real.log (2 * Real.pi) - Real.log D by
      rw [Real.log_div (by positivity) hDr.ne', show (4 : ℝ) * Real.pi = 2 * (2 * Real.pi) by ring,
        Real.log_mul (by norm_num) (by positivity)],
    show Real.log (2 * Real.exp Real.eulerMascheroniConstant / D) =
        Real.log 2 + Real.eulerMascheroniConstant - Real.log D by
      rw [Real.log_div (by positivity) hDr.ne',
        Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]]
  ring

/-- Step recurrence $C_0(n + 1) - C_0(n) = -C_1$. -/
theorem volConstC0_succ_sub (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℕ) :
    volConstC0 D hD (n + 1) - volConstC0 D hD n = -volConstC1 D hD := by
  rw [volConstC0_def, volConstC0_def, volConstC1_eq]; push_cast; ring

/-- Base-case relation $2 (\mathbf{a}_1'/\mathbf{a}_1)(0) - C_0(1) + \log D = C_1$. -/
theorem two_mul_logDeriv_volFactorA_one (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    2 * (logDeriv (volFactorA D hD 1) 0).re - volConstC0 D hD 1 + Real.log D =
      volConstC1 D hD := by
  have : NeZero D := neZero_of_isFundamentalDiscr_neg hD
  rw [re_logDeriv_volFactorA_one D hD, volConstC0_def, volConstC1_eq,
    log_four_pi_exp_div_sqrt D (NeZero.pos D)]; norm_num; ring

/-- Surface-case relation
$(\mathbf{a}_1'/\mathbf{a}_1)(0) + (\mathbf{a}_2'/\mathbf{a}_2)(0) =
-1 + C_0(2) - 2 (\zeta'/\zeta)(-1)$. -/
theorem logDeriv_volFactorA_one_add_two (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    (logDeriv (volFactorA D hD 1) 0).re + (logDeriv (volFactorA D hD 2) 0).re =
      -1 + volConstC0 D hD 2 - 2 * (logDeriv riemannZeta (-1)).re := by
  have : NeZero D := neZero_of_isFundamentalDiscr_neg hD
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (NeZero.pos D)
  have hld2 := logDeriv_volFactorA_zero D hD (k := 2) (by decide)
  rw [show unitaryLFunc D hD 2 = riemannZeta from funext (unitaryLFunc_even D hD even_two),
    Nat.cast_ofNat, show (1 : ℂ) - 2 = -1 by ring, neg_one_sq, one_mul, ← Complex.digamma_def,
    show Complex.digamma 2 = 1 - Real.eulerMascheroniConstant by
      rw [show (2 : ℂ) = ((1 : ℕ) : ℂ) + 1 by norm_num, Complex.digamma_nat_add_one 1]
      simp [harmonic],
    show (4 * (Real.pi : ℂ) / (D : ℂ)) = ((4 * Real.pi / (D : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    show (D : ℂ) = ((D : ℝ) : ℂ) by norm_cast,
    ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log hDpos.le] at hld2
  have hre2 := congrArg Complex.re hld2
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.ofReal_re, zero_mul, sub_zero,
    neg_zero] at hre2
  rw [re_logDeriv_volFactorA_one D hD, hre2, volConstC0_def,
    log_four_pi_exp_div_sqrt D (NeZero.pos D)]; norm_num; ring

end VolumeConstants

end UnitaryShimura
