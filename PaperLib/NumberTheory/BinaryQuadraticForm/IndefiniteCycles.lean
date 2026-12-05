module

public import TauCeti.NumberTheory.BinaryQuadraticForm.IndefiniteReduction
public import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Narrow.Equivalence
import Mathlib.Data.Int.Order.Lemmas
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Cycles of Gauss Reduced Indefinite Binary Quadratic Forms and Narrow Class Bijections

An integral binary quadratic form $f(x, y) = a x^2 + b x y + c y^2$ of positive nonsquare
discriminant $D = b^2 - 4 a c$ has two irrational real roots
$\xi(f) = (-b + \sqrt{D}) / (2 a)$ (`firstRoot`) and $\eta(f) = (-b - \sqrt{D}) / (2 a)$
(`secondRoot`). Under the proper left action $(f \mapsto f \circ \gamma^{-1})$ of
$\mathrm{SL}_2(\mathbb{Z})$, both roots transform covariantly by fractional linear transformations
(`firstRoot_smul`, `secondRoot_smul`), and $f$ is Gauss reduced (`IsGaussReduced`) if and only if
$|\xi(f)| < 1 < |\eta(f)|$ and $\xi(f) \eta(f) < 0$ (`isGaussReduced_iff_roots`).

This module establishes:

* the root characterization of Gauss reducedness and $\mathrm{SL}_2(\mathbb{Z})$ Möbius
  equivariance of `firstRoot` and `secondRoot`;
* Gauss's cycle completeness theorem (`sameCycle_reductionPerm_of_smul_eq`,
  `exists_smul_eq_iff_sameCycle_reductionPerm`): two Gauss reduced forms of nonsquare discriminant
  $D$ are $\mathrm{SL}_2(\mathbb{Z})$-equivalent if and only if they lie in the same cycle of
  `reductionPerm D`, proved by strong induction on the bottom-row $\ell^1$ complexity
  $|\gamma_{1,0}| + |\gamma_{1,1}|$;
* restriction of the reduction permutation to primitive Gauss reduced forms
  (`primitiveGaussReducedForms`, `primitiveReductionPerm`, `primitiveGaussCycleSetoid`), explicit
  bijections with proper equivalence classes (`primitiveGaussCycleEquivProperClass`) and with the
  narrow Picard group of the quadratic order (`primitiveGaussCycleEquivNarrowPic`), finite cycle
  cardinality certificates (`natCard_properClass_eq_of_cycles`, `natCard_narrowPic_eq_of_cycles`),
  computable reduction and reducedness helpers (`reductionStepExplicit`,
  `isPrimitiveGaussReducedBool`), and concrete narrow class counts at $D = 5$ and $D = 12$ under
  standard Lean axioms.

## Main declarations

* `TauCeti.BinaryQuadraticForm.firstRoot`, `TauCeti.BinaryQuadraticForm.secondRoot`,
  `TauCeti.BinaryQuadraticForm.isGaussReduced_iff_roots`,
  `TauCeti.BinaryQuadraticForm.firstRoot_smul`, `TauCeti.BinaryQuadraticForm.secondRoot_smul`.
* `TauCeti.BinaryQuadraticForm.sameCycle_reductionPerm_of_smul_eq`,
  `TauCeti.BinaryQuadraticForm.exists_smul_eq_iff_sameCycle_reductionPerm`.
* `TauCeti.BinaryQuadraticForm.primitiveGaussReducedForms`,
  `TauCeti.BinaryQuadraticForm.primitiveReductionPerm`,
  `TauCeti.BinaryQuadraticForm.primitiveGaussCycleSetoid`,
  `TauCeti.BinaryQuadraticForm.primitiveGaussCycleEquivProperClass`,
  `TauCeti.BinaryQuadraticForm.primitiveGaussCycleEquivNarrowPic`,
  `TauCeti.BinaryQuadraticForm.natCard_properClass_eq_of_cycles`,
  `TauCeti.BinaryQuadraticForm.natCard_narrowPic_eq_of_cycles`,
  `TauCeti.BinaryQuadraticForm.reductionStepExplicit`,
  `TauCeti.BinaryQuadraticForm.isPrimitiveGaussReducedBool`.

## Source correspondence

### Literature references

* C. F. Gauss, *Disquisitiones Arithmeticae*, arts. 183–197.
* H. Cohen, *A Course in Computational Algebraic Number Theory*, Graduate Texts in Mathematics
  138, Springer, 1993, §5.6.
* J. Buchmann and U. Vollmer, *Binary Quadratic Forms: An Algorithmic Approach*, Springer, 2007,
  Chapter 6.
-/

public section

open Finset Matrix MulAction
open scoped MatrixGroups

namespace TauCeti.BinaryQuadraticForm

/-! ### Roots of Indefinite Forms and Möbius Equivariance -/

/-- The first real root `(-b + √D) / (2 a)` of the binary quadratic form `a x² + b x y + c y²`
of discriminant `D = b² - 4 a c`. -/
noncomputable def firstRoot (f : BinaryQuadraticForm ℤ) : ℝ :=
  (-(f.b : ℝ) + √(f.discrim : ℝ)) / (2 * f.a)

/-- Definitional formula for `firstRoot`. -/
theorem firstRoot_def (f : BinaryQuadraticForm ℤ) :
    f.firstRoot = (-(f.b : ℝ) + √(f.discrim : ℝ)) / (2 * f.a) := by
  rfl

/-- The second real root `(-b - √D) / (2 a)` of the binary quadratic form `a x² + b x y + c y²`
of discriminant `D = b² - 4 a c`. -/
noncomputable def secondRoot (f : BinaryQuadraticForm ℤ) : ℝ :=
  (-(f.b : ℝ) - √(f.discrim : ℝ)) / (2 * f.a)

/-- Definitional formula for `secondRoot`. -/
theorem secondRoot_def (f : BinaryQuadraticForm ℤ) :
    f.secondRoot = (-(f.b : ℝ) - √(f.discrim : ℝ)) / (2 * f.a) := by
  rfl

/-- Vieta sum formula `ξ(f) + η(f) = -b / a` when `a ≠ 0`. -/
theorem firstRoot_add_secondRoot {f : BinaryQuadraticForm ℤ} (ha : f.a ≠ 0) :
    f.firstRoot + f.secondRoot = -(f.b : ℝ) / f.a := by
  have ha' : (f.a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  rw [firstRoot_def, secondRoot_def]
  field_simp
  ring

/-- Root difference formula `ξ(f) - η(f) = √D / a` when `a ≠ 0`. -/
theorem firstRoot_sub_secondRoot {f : BinaryQuadraticForm ℤ} (ha : f.a ≠ 0) :
    f.firstRoot - f.secondRoot = √(f.discrim : ℝ) / f.a := by
  have ha' : (f.a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  rw [firstRoot_def, secondRoot_def]
  field_simp
  ring

private theorem sq_sqrt_discrim {f : BinaryQuadraticForm ℤ} (hd : 0 ≤ f.discrim) :
    √(f.discrim : ℝ) ^ 2 = (f.b : ℝ) ^ 2 - 4 * f.a * f.c := by
  have hd' : (0 : ℝ) ≤ f.discrim := by exact_mod_cast hd
  rw [Real.sq_sqrt hd', discrim_def, discrim]
  push_cast
  ring

/-- Vieta product formula `ξ(f) η(f) = c / a` when `a ≠ 0` and `0 ≤ f.discrim`. -/
theorem firstRoot_mul_secondRoot {f : BinaryQuadraticForm ℤ} (ha : f.a ≠ 0)
    (hd : 0 ≤ f.discrim) : f.firstRoot * f.secondRoot = (f.c : ℝ) / f.a := by
  have ha' : (f.a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hsq := sq_sqrt_discrim hd
  rw [firstRoot_def, secondRoot_def]
  field_simp
  linear_combination -hsq

/-- For a form of nonnegative nonsquare discriminant, `firstRoot` is nonzero. -/
theorem firstRoot_ne_zero {f : BinaryQuadraticForm ℤ} (hd : 0 ≤ f.discrim)
    (hD : ¬ IsSquare f.discrim) : f.firstRoot ≠ 0 := by
  have ha := a_ne_zero_of_not_isSquare_discrim hD
  have hc := c_ne_zero_of_not_isSquare_discrim hD
  have hmul := firstRoot_mul_secondRoot ha hd
  intro h0
  rw [h0, zero_mul] at hmul
  exact div_ne_zero (Int.cast_ne_zero.mpr hc) (Int.cast_ne_zero.mpr ha) hmul.symm

/-- For a form of nonnegative nonsquare discriminant, `secondRoot` is nonzero. -/
theorem secondRoot_ne_zero {f : BinaryQuadraticForm ℤ} (hd : 0 ≤ f.discrim)
    (hD : ¬ IsSquare f.discrim) : f.secondRoot ≠ 0 := by
  have ha := a_ne_zero_of_not_isSquare_discrim hD
  have hc := c_ne_zero_of_not_isSquare_discrim hD
  have hmul := firstRoot_mul_secondRoot ha hd
  intro h0
  rw [h0, mul_zero] at hmul
  exact div_ne_zero (Int.cast_ne_zero.mpr hc) (Int.cast_ne_zero.mpr ha) hmul.symm

/-- For a Gauss reduced form `f`, `f.a` and `f.firstRoot` have the same strict sign. -/
theorem IsGaussReduced.mul_firstRoot_pos {f : BinaryQuadraticForm ℤ} (hf : f.IsGaussReduced) :
    0 < (f.a : ℝ) * f.firstRoot := by
  have ha : (f.a : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (left_ne_zero_of_mul (isGaussReduced_iff.mp hf).1.ne)
  have hb := (isGaussReduced_iff_abs_sqrt_sub_lt.mp hf).2
  have hmul : (f.a : ℝ) * f.firstRoot = (-(f.b : ℝ) + √(f.discrim : ℝ)) / 2 := by
    rw [firstRoot_def]; field_simp
  linarith

/-- For a Gauss reduced form `f`, `f.a` and `f.secondRoot` have opposite strict signs. -/
theorem IsGaussReduced.mul_secondRoot_neg {f : BinaryQuadraticForm ℤ} (hf : f.IsGaussReduced) :
    (f.a : ℝ) * f.secondRoot < 0 := by
  have ha : (f.a : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (left_ne_zero_of_mul (isGaussReduced_iff.mp hf).1.ne)
  have hb₀ : (0 : ℝ) < f.b := Int.cast_pos.mpr hf.b_pos
  have hs₀ : 0 ≤ √(f.discrim : ℝ) := Real.sqrt_nonneg _
  have hmul : (f.a : ℝ) * f.secondRoot = (-(f.b : ℝ) - √(f.discrim : ℝ)) / 2 := by
    rw [secondRoot_def]; field_simp
  linarith

/-- **Root characterization of Gauss reducedness**: an integral binary quadratic form `f` of
positive nonsquare discriminant is Gauss reduced if and only if `|ξ(f)| < 1`, `1 < |η(f)|`, and
`ξ(f) η(f) < 0`. -/
theorem isGaussReduced_iff_roots {f : BinaryQuadraticForm ℤ} (hpos : 0 < f.discrim)
    (hD : ¬ IsSquare f.discrim) :
    f.IsGaussReduced ↔
      |f.firstRoot| < 1 ∧ 1 < |f.secondRoot| ∧ f.firstRoot * f.secondRoot < 0 := by
  have ha : f.a ≠ 0 := a_ne_zero_of_not_isSquare_discrim hD
  have haR : (f.a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have h2a : (0 : ℝ) < 2 * |(f.a : ℝ)| := by positivity
  have hs_pos : 0 < √(f.discrim : ℝ) := Real.sqrt_pos.mpr (Int.cast_pos.mpr hpos)
  have hsq := sq_sqrt_discrim hpos.le
  have hξ_abs : |f.firstRoot| = |-(f.b : ℝ) + √(f.discrim : ℝ)| / (2 * |(f.a : ℝ)|) := by
    rw [firstRoot_def, abs_div, abs_mul, abs_of_pos (zero_lt_two' ℝ)]
  have hη_abs : |f.secondRoot| = |-(f.b : ℝ) - √(f.discrim : ℝ)| / (2 * |(f.a : ℝ)|) := by
    rw [secondRoot_def, abs_div, abs_mul, abs_of_pos (zero_lt_two' ℝ)]
  have hprod_eq : 4 * (f.a : ℝ) ^ 2 * (f.firstRoot * f.secondRoot) =
      (f.b : ℝ) ^ 2 - (f.discrim : ℝ) := by
    rw [firstRoot_mul_secondRoot ha hpos.le, discrim_def, discrim]
    push_cast
    field_simp
    ring
  rw [isGaussReduced_iff_abs_sqrt_sub_lt]
  constructor
  · rintro ⟨habs, hb_lt⟩
    have hb_pos : (0 : ℝ) < f.b := (abs_nonneg _).trans_lt habs
    obtain ⟨hl, hr⟩ := abs_lt.mp habs
    refine ⟨?_, ?_, ?_⟩
    · rw [hξ_abs, div_lt_one h2a, abs_of_pos (by linarith)]
      linarith
    · rw [hη_abs, one_lt_div h2a,
        show -(f.b : ℝ) - √(f.discrim : ℝ) = -((f.b : ℝ) + √(f.discrim : ℝ)) by ring, abs_neg,
        abs_of_pos (add_pos hb_pos hs_pos)]
      linarith
    · have hbd : (f.b : ℝ) ^ 2 - (f.discrim : ℝ) < 0 := by
        have := Real.sq_sqrt (Int.cast_pos.mpr hpos).le
        nlinarith
      have h4a : (0 : ℝ) < 4 * (f.a : ℝ) ^ 2 := by positivity
      nlinarith
  · rintro ⟨hξ, hη, hneg⟩
    rw [hξ_abs, div_lt_one h2a] at hξ
    rw [hη_abs, one_lt_div h2a] at hη
    have hsq_lt : (-(f.b : ℝ) + √(f.discrim : ℝ)) ^ 2 <
        (-(f.b : ℝ) - √(f.discrim : ℝ)) ^ 2 := by
      have hlt : |-(f.b : ℝ) + √(f.discrim : ℝ)| < |-(f.b : ℝ) - √(f.discrim : ℝ)| :=
        hξ.trans hη
      nlinarith [abs_nonneg (-(f.b : ℝ) + √(f.discrim : ℝ)),
        sq_abs (-(f.b : ℝ) + √(f.discrim : ℝ)), sq_abs (-(f.b : ℝ) - √(f.discrim : ℝ))]
    have hb_pos : (0 : ℝ) < f.b := by nlinarith
    have hbd : (f.b : ℝ) ^ 2 < (f.discrim : ℝ) := by
      have h4a : (0 : ℝ) < 4 * (f.a : ℝ) ^ 2 := by positivity
      nlinarith
    have hb_lt : (f.b : ℝ) < √(f.discrim : ℝ) := by
      have := Real.sq_sqrt (Int.cast_pos.mpr hpos).le
      nlinarith
    rw [abs_of_pos (by linarith : 0 < -(f.b : ℝ) + √(f.discrim : ℝ))] at hξ
    rw [show -(f.b : ℝ) - √(f.discrim : ℝ) = -((f.b : ℝ) + √(f.discrim : ℝ)) by ring, abs_neg,
      abs_of_pos (add_pos hb_pos hs_pos)] at hη
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, hb_lt⟩

/-- Factorization of `(γ • f).a` through the Möbius denominators at `firstRoot` and
`secondRoot`. -/
theorem mul_denom_firstRoot_mul_denom_secondRoot {f : BinaryQuadraticForm ℤ} (ha : f.a ≠ 0)
    (hd : 0 ≤ f.discrim) (γ : SL(2, ℤ)) :
    (f.a : ℝ) * ((γ 1 0 : ℝ) * f.firstRoot + γ 1 1) *
        ((γ 1 0 : ℝ) * f.secondRoot + γ 1 1) = ((γ • f).a : ℝ) := by
  have ha' : (f.a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hsq := sq_sqrt_discrim hd
  rw [firstRoot_def, secondRoot_def, smul_a]
  push_cast
  field_simp
  linear_combination -(γ 1 0 : ℝ) ^ 2 * hsq

/-- For a form of positive nonsquare discriminant, `(γ 1 0 : ℝ) * f.firstRoot + γ 1 1 ≠ 0` for
every `γ : SL(2, ℤ)`. -/
theorem denom_firstRoot_ne_zero {f : BinaryQuadraticForm ℤ} (hpos : 0 < f.discrim)
    (hD : ¬ IsSquare f.discrim) (γ : SL(2, ℤ)) :
    (γ 1 0 : ℝ) * f.firstRoot + γ 1 1 ≠ 0 := by
  have ha : f.a ≠ 0 := a_ne_zero_of_not_isSquare_discrim hD
  have haγ : (γ • f).a ≠ 0 := a_ne_zero_of_not_isSquare_discrim (by rwa [discrim_smul])
  have hprod := mul_denom_firstRoot_mul_denom_secondRoot ha hpos.le γ
  intro h0
  rw [h0, mul_zero, zero_mul] at hprod
  exact Int.cast_ne_zero.mpr haγ hprod.symm

/-- For a form of positive nonsquare discriminant, `(γ 1 0 : ℝ) * f.secondRoot + γ 1 1 ≠ 0` for
every `γ : SL(2, ℤ)`. -/
theorem denom_secondRoot_ne_zero {f : BinaryQuadraticForm ℤ} (hpos : 0 < f.discrim)
    (hD : ¬ IsSquare f.discrim) (γ : SL(2, ℤ)) :
    (γ 1 0 : ℝ) * f.secondRoot + γ 1 1 ≠ 0 := by
  have ha : f.a ≠ 0 := a_ne_zero_of_not_isSquare_discrim hD
  have haγ : (γ • f).a ≠ 0 := a_ne_zero_of_not_isSquare_discrim (by rwa [discrim_smul])
  have hprod := mul_denom_firstRoot_mul_denom_secondRoot ha hpos.le γ
  intro h0
  rw [h0, mul_zero] at hprod
  exact Int.cast_ne_zero.mpr haγ hprod.symm

private theorem moebius_root_aux {f : BinaryQuadraticForm ℤ} (ha : f.a ≠ 0) (γ : SL(2, ℤ))
    (haγ : (γ • f).a ≠ 0) {sD : ℝ} (hsD : sD ^ 2 = (f.b : ℝ) ^ 2 - 4 * f.a * f.c)
    (hden : (γ 1 0 : ℝ) * ((-(f.b : ℝ) + sD) / (2 * f.a)) + γ 1 1 ≠ 0) :
    (-((γ • f).b : ℝ) + sD) / (2 * (γ • f).a) =
      ((γ 0 0 : ℝ) * ((-(f.b : ℝ) + sD) / (2 * f.a)) + γ 0 1) /
        ((γ 1 0 : ℝ) * ((-(f.b : ℝ) + sD) / (2 * f.a)) + γ 1 1) := by
  have haR : (f.a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have haγR : ((γ • f).a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr haγ
  have hdet : (γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    exact_mod_cast SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ
  rw [div_eq_div_iff (by positivity [haγR] : (2 : ℝ) * (γ • f).a ≠ 0) hden]
  simp only [smul_a, smul_b, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat]
  field_simp
  linear_combination (γ 1 0 : ℝ) * hsD +
    (((f.b : ℝ) * γ 1 0 - 2 * f.a * γ 1 1) * sD -
      ((f.b : ℝ) ^ 2 - 4 * f.a * f.c) * γ 1 0) * hdet

/-- **Möbius equivariance of `firstRoot`**: for `0 < f.discrim`, `¬ IsSquare f.discrim`, and
`γ : SL(2, ℤ)`, `ξ(γ • f) = (γ₀₀ ξ(f) + γ₀₁) / (γ₁₀ ξ(f) + γ₁₁)`. -/
theorem firstRoot_smul {f : BinaryQuadraticForm ℤ} (hpos : 0 < f.discrim)
    (hD : ¬ IsSquare f.discrim) (γ : SL(2, ℤ)) :
    (γ • f).firstRoot =
      ((γ 0 0 : ℝ) * f.firstRoot + γ 0 1) / ((γ 1 0 : ℝ) * f.firstRoot + γ 1 1) := by
  have ha : f.a ≠ 0 := a_ne_zero_of_not_isSquare_discrim hD
  have haγ : (γ • f).a ≠ 0 := a_ne_zero_of_not_isSquare_discrim (by rwa [discrim_smul])
  have hden := denom_firstRoot_ne_zero hpos hD γ
  rw [firstRoot_def, discrim_smul, firstRoot_def]
  exact moebius_root_aux ha γ haγ (sq_sqrt_discrim hpos.le) hden

/-- **Möbius equivariance of `secondRoot`**: for `0 < f.discrim`, `¬ IsSquare f.discrim`, and
`γ : SL(2, ℤ)`, `η(γ • f) = (γ₀₀ η(f) + γ₀₁) / (γ₁₀ η(f) + γ₁₁)`. -/
theorem secondRoot_smul {f : BinaryQuadraticForm ℤ} (hpos : 0 < f.discrim)
    (hD : ¬ IsSquare f.discrim) (γ : SL(2, ℤ)) :
    (γ • f).secondRoot =
      ((γ 0 0 : ℝ) * f.secondRoot + γ 0 1) / ((γ 1 0 : ℝ) * f.secondRoot + γ 1 1) := by
  have ha : f.a ≠ 0 := a_ne_zero_of_not_isSquare_discrim hD
  have haγ : (γ • f).a ≠ 0 := a_ne_zero_of_not_isSquare_discrim (by rwa [discrim_smul])
  have hden : (γ 1 0 : ℝ) * ((-(f.b : ℝ) + -√(f.discrim : ℝ)) / (2 * f.a)) + γ 1 1 ≠ 0 := by
    simpa only [← sub_eq_add_neg, ← secondRoot_def] using denom_secondRoot_ne_zero hpos hD γ
  have hsq : (-√(f.discrim : ℝ)) ^ 2 = (f.b : ℝ) ^ 2 - 4 * f.a * f.c := by
    rw [neg_sq]; exact sq_sqrt_discrim hpos.le
  rw [secondRoot_def, discrim_smul, secondRoot_def]
  simpa only [sub_eq_add_neg] using moebius_root_aux ha γ haγ hsq hden

/-! ### Gauss's Cycle Completeness Theorem -/

/-- Explicit `SL(2, ℤ)` matrix formula for `reductionStep`. -/
theorem reductionStep_eq_smul (f : BinaryQuadraticForm ℤ) :
    f.reductionStep =
      (ModularGroup.T ^ (-((Int.sqrt f.discrim + f.b) / (2 * f.c))) * ModularGroup.S) • f := by
  ext
  · rw [reductionStep_a, mul_smul, S_smul, T_zpow_smul]
  · rw [reductionStep_b, mul_smul, S_smul, T_zpow_smul]; dsimp only
    linear_combination -Int.mul_ediv_add_emod (Int.sqrt f.discrim + f.b) (2 * f.c)
  · rw [reductionStep_c, mul_smul, S_smul, T_zpow_smul]; dsimp only; ring

private theorem coe_T_zpow_mul_S (k : ℤ) :
    ((ModularGroup.T ^ k * ModularGroup.S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![k, -1], ![1, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, ModularGroup.coe_S,
      Matrix.mul_apply, Fin.sum_univ_two]

private theorem coe_T_zpow_mul_S_inv (k : ℤ) :
    (((ModularGroup.T ^ k * ModularGroup.S : SL(2, ℤ))⁻¹ : SL(2, ℤ)) :
        Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![0, 1], ![-1, k]] := by
  ext i j
  rw [SpecialLinearGroup.SL2_inv_expl]
  fin_cases i <;> fin_cases j <;>
    simp [SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, ModularGroup.coe_S,
      Matrix.mul_apply, Fin.sum_univ_two]

private theorem mul_T_zpow_mul_S_apply (γ : SL(2, ℤ)) (k : ℤ) :
    (γ * (ModularGroup.T ^ k * ModularGroup.S)) 1 0 = γ 1 0 * k + γ 1 1 ∧
      (γ * (ModularGroup.T ^ k * ModularGroup.S)) 1 1 = -γ 1 0 := by
  have h := coe_T_zpow_mul_S k
  refine ⟨?_, ?_⟩ <;>
    (rw [SpecialLinearGroup.coe_mul, h, Matrix.mul_apply, Fin.sum_univ_two]; simp)

private theorem mul_T_zpow_mul_S_inv_apply (γ : SL(2, ℤ)) (k : ℤ) :
    (γ * (ModularGroup.T ^ k * ModularGroup.S)⁻¹) 1 0 = -γ 1 1 ∧
      (γ * (ModularGroup.T ^ k * ModularGroup.S)⁻¹) 1 1 = γ 1 0 + γ 1 1 * k := by
  have h := coe_T_zpow_mul_S_inv k
  refine ⟨?_, ?_⟩ <;>
    (rw [SpecialLinearGroup.coe_mul, h, Matrix.mul_apply, Fin.sum_univ_two]; simp)

/-- Action of `reductionStep` on `firstRoot`: `ξ(f.reductionStep) = k - 1 / ξ(f)` where
`k = -((⌊√D⌋ + b) / (2 c))`. -/
theorem firstRoot_reductionStep {f : BinaryQuadraticForm ℤ} (hpos : 0 < f.discrim)
    (hD : ¬ IsSquare f.discrim) :
    f.reductionStep.firstRoot =
      -(((Int.sqrt f.discrim + f.b) / (2 * f.c) : ℤ) : ℝ) - 1 / f.firstRoot := by
  set k : ℤ := -((Int.sqrt f.discrim + f.b) / (2 * f.c))
  have hξ := firstRoot_ne_zero hpos.le hD
  have hmat := coe_T_zpow_mul_S k
  rw [reductionStep_eq_smul, firstRoot_smul hpos hD,
    congrFun (congrFun hmat 0) 0, congrFun (congrFun hmat 0) 1,
    congrFun (congrFun hmat 1) 0, congrFun (congrFun hmat 1) 1]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, k, Int.cast_neg,
    Int.cast_one, Int.cast_zero, one_mul, add_zero]
  field_simp; ring

/-- Action of `reductionStep` on `secondRoot`: `η(f.reductionStep) = k - 1 / η(f)` where
`k = -((⌊√D⌋ + b) / (2 c))`. -/
theorem secondRoot_reductionStep {f : BinaryQuadraticForm ℤ} (hpos : 0 < f.discrim)
    (hD : ¬ IsSquare f.discrim) :
    f.reductionStep.secondRoot =
      -(((Int.sqrt f.discrim + f.b) / (2 * f.c) : ℤ) : ℝ) - 1 / f.secondRoot := by
  set k : ℤ := -((Int.sqrt f.discrim + f.b) / (2 * f.c))
  have hη := secondRoot_ne_zero hpos.le hD
  have hmat := coe_T_zpow_mul_S k
  rw [reductionStep_eq_smul, secondRoot_smul hpos hD,
    congrFun (congrFun hmat 0) 0, congrFun (congrFun hmat 0) 1,
    congrFun (congrFun hmat 1) 0, congrFun (congrFun hmat 1) 1]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, k, Int.cast_neg,
    Int.cast_one, Int.cast_zero, one_mul, add_zero]
  field_simp; ring

private theorem neg_smul_eq (γ : SL(2, ℤ)) (f : BinaryQuadraticForm ℤ) : (-γ) • f = γ • f := by
  ext <;> simp [smul_a, smul_b, smul_c]

private theorem eq_of_smul_eq_of_apply_one_zero_eq_zero {D : ℤ} [Fact (¬ IsSquare D)]
    {f g : gaussReducedForms D} {γ : SL(2, ℤ)} (hγ : γ • (f : BinaryQuadraticForm ℤ) = g)
    (hr : γ 1 0 = 0) : f = g := by
  obtain ⟨hfD, hf⟩ := mem_gaussReducedForms.mp f.2
  obtain ⟨hgD, hg⟩ := mem_gaussReducedForms.mp g.2
  have hD : ¬ IsSquare f.1.discrim := by rw [hfD]; exact Fact.out
  have hDg : ¬ IsSquare g.1.discrim := by rw [hgD]; exact Fact.out
  have ha0 : f.1.a ≠ 0 := a_ne_zero_of_not_isSquare_discrim hD
  have hdet := SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ
  rw [hr, mul_zero, sub_zero] at hdet
  have h00_sq : γ 0 0 ^ 2 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with h | h <;> simp [h]
  have h11_sq : γ 1 1 ^ 2 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm (γ 0 0) (γ 1 1) ▸ hdet) with h | h <;>
      simp [h]
  have ha_eq : g.1.a = f.1.a := by
    have := congrArg BinaryQuadraticForm.a hγ; simp only [smul_a, hr, h11_sq] at this; linarith
  have hb_eq_shift : g.1.b - f.1.b = -2 * f.1.a * (γ 0 1 * γ 1 1) := by
    have := congrArg BinaryQuadraticForm.b hγ; simp only [smul_b, hr, hdet] at this; linarith
  obtain ⟨hf₁, hf₂, -⟩ := (isGaussReduced_iff_le_sqrt hD).mp hf
  obtain ⟨hg₁, hg₂, -⟩ := (isGaussReduced_iff_le_sqrt hDg).mp hg
  rw [hfD] at hf₁ hf₂
  rw [hgD] at hg₁ hg₂
  rw [ha_eq] at hg₂
  have hdvd : 2 * |f.1.a| ∣ g.1.b - f.1.b := by
    rw [← abs_two, ← abs_mul, abs_dvd, hb_eq_shift]
    exact ⟨-(γ 0 1 * γ 1 1), by ring⟩
  have hb_sub : g.1.b - f.1.b = 0 :=
    Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have h01 : γ 0 1 = 0 := by
    rw [hb_sub] at hb_eq_shift
    have h11_ne : γ 1 1 ≠ 0 := fun h0 ↦ by simp [h0] at hdet
    have : 2 * f.1.a * (γ 0 1 * γ 1 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h2a | hprod
    · exact absurd (mul_eq_zero.mp h2a |>.resolve_left two_ne_zero) ha0
    · exact (mul_eq_zero.mp hprod).resolve_right h11_ne
  have hc_eq : g.1.c = f.1.c := by
    have := congrArg BinaryQuadraticForm.c hγ
    simp only [smul_c, h01, h00_sq] at this
    linarith
  exact Subtype.ext (BinaryQuadraticForm.ext ha_eq.symm (by linarith) hc_eq.symm)

private theorem reductionStep_shift_bounds {D : ℤ} [Fact (¬ IsSquare D)]
    (f : gaussReducedForms D) :
    let k : ℤ := -((Int.sqrt D + f.1.b) / (2 * f.1.c))
    0 < f.1.a * k ∧ |(k : ℝ)| < 1 / |f.1.firstRoot| ∧
      |(k : ℝ)| < |(reductionPerm D f : BinaryQuadraticForm ℤ).secondRoot| := by
  intro k
  obtain ⟨hfD, hf⟩ := mem_gaussReducedForms.mp f.2
  have hD : ¬ IsSquare f.1.discrim := by rw [hfD]; exact Fact.out
  have hpos : 0 < f.1.discrim := hf.discrim_pos
  set f₁ := reductionPerm D f
  obtain ⟨hf₁D, hf₁⟩ := mem_gaussReducedForms.mp f₁.2
  have hD₁ : ¬ IsSquare f₁.1.discrim := by rw [hf₁D]; exact Fact.out
  have hpos₁ : 0 < f₁.1.discrim := hf₁.discrim_pos
  obtain ⟨hξ_lt, hη_gt, -⟩ := (isGaussReduced_iff_roots hpos hD).mp hf
  obtain ⟨hξ₁_lt, hη₁_gt, -⟩ := (isGaussReduced_iff_roots hpos₁ hD₁).mp hf₁
  have haξ := hf.mul_firstRoot_pos
  have haη := hf.mul_secondRoot_neg
  have ha₁ξ₁ := hf₁.mul_firstRoot_pos
  have ha₁η₁ := hf₁.mul_secondRoot_neg
  have ha₁_eq : f₁.1.a = f.1.c := by rw [coe_reductionPerm_apply, reductionStep_a]
  have hac : f.1.a * f.1.c < 0 := (isGaussReduced_iff.mp hf).1
  have hξ_step : f₁.1.firstRoot = (k : ℝ) - 1 / f.1.firstRoot := by
    rw [coe_reductionPerm_apply, firstRoot_reductionStep hpos hD, hfD]
    simp [k]
  have hη_step : f₁.1.secondRoot = (k : ℝ) - 1 / f.1.secondRoot := by
    rw [coe_reductionPerm_apply, secondRoot_reductionStep hpos hD, hfD]
    simp [k]
  rcases lt_or_gt_of_ne (a_ne_zero_of_not_isSquare_discrim hD) with ha | ha
  · have haR : (f.1.a : ℝ) < 0 := Int.cast_lt_zero.mpr ha
    have hc : 0 < f.1.c := by nlinarith
    have ha₁R : (0 : ℝ) < f₁.1.a := Int.cast_pos.mpr (ha₁_eq ▸ hc)
    have hξ_neg : f.1.firstRoot < 0 := by nlinarith
    have hη_pos : 1 < f.1.secondRoot := by
      have : 0 < f.1.secondRoot := by nlinarith
      rwa [abs_of_pos this] at hη_gt
    have hξ₁_pos : 0 < f₁.1.firstRoot ∧ f₁.1.firstRoot < 1 := by
      have h0 : 0 < f₁.1.firstRoot := by nlinarith
      exact ⟨h0, by rwa [abs_of_pos h0] at hξ₁_lt⟩
    have hη₁_neg : f₁.1.secondRoot < -1 := by
      have h0 : f₁.1.secondRoot < 0 := by nlinarith
      rw [abs_of_neg h0] at hη₁_gt
      linarith
    have hinv_η : 0 < 1 / f.1.secondRoot ∧ 1 / f.1.secondRoot < 1 :=
      ⟨by positivity, div_lt_one (by linarith) |>.mpr hη_pos⟩
    have hk_neg : (k : ℝ) < 0 := by linarith
    have hkZ : k < 0 := Int.cast_lt_zero.mp hk_neg
    refine ⟨by nlinarith, ?_, ?_⟩
    · rw [abs_of_neg hk_neg, abs_of_neg hξ_neg]
      have : 1 / (-f.1.firstRoot) = -(1 / f.1.firstRoot) := by ring
      linarith
    · rw [abs_of_neg hk_neg, abs_of_neg (by linarith : f₁.1.secondRoot < 0)]
      linarith
  · have haR : (0 : ℝ) < f.1.a := Int.cast_pos.mpr ha
    have hc : f.1.c < 0 := by nlinarith
    have ha₁R : (f₁.1.a : ℝ) < 0 := Int.cast_lt_zero.mpr (ha₁_eq ▸ hc)
    have hξ_pos : 0 < f.1.firstRoot := by nlinarith
    have hη_neg : f.1.secondRoot < -1 := by
      have h0 : f.1.secondRoot < 0 := by nlinarith
      rw [abs_of_neg h0] at hη_gt
      linarith
    have hξ₁_neg : -1 < f₁.1.firstRoot ∧ f₁.1.firstRoot < 0 := by
      have h0 : f₁.1.firstRoot < 0 := by nlinarith
      rw [abs_of_neg h0] at hξ₁_lt
      exact ⟨by linarith, h0⟩
    have hη₁_pos : 1 < f₁.1.secondRoot := by
      have h0 : 0 < f₁.1.secondRoot := by nlinarith
      rwa [abs_of_pos h0] at hη₁_gt
    have hinv_η : -1 < 1 / f.1.secondRoot ∧ 1 / f.1.secondRoot < 0 := by
      have h1 : 1 / (-f.1.secondRoot) < 1 := div_lt_one (by linarith) |>.mpr (by linarith)
      have h2 : 0 < 1 / (-f.1.secondRoot) := one_div_pos.mpr (by linarith)
      have h3 : 1 / (-f.1.secondRoot) = -(1 / f.1.secondRoot) := by ring
      exact ⟨by linarith, by linarith⟩
    have hk_pos : 0 < (k : ℝ) := by linarith
    have hkZ : 0 < k := Int.cast_pos.mp hk_pos
    refine ⟨by nlinarith, ?_, ?_⟩
    · rw [abs_of_pos hk_pos, abs_of_pos hξ_pos]
      linarith
    · rw [abs_of_pos hk_pos, abs_of_pos (by linarith : 0 < f₁.1.secondRoot)]
      linarith

private theorem moebius_sub_div {γ : SL(2, ℤ)} (hr : (γ 1 0 : ℝ) ≠ 0) {z : ℝ}
    (hden : (γ 1 0 : ℝ) * z + γ 1 1 ≠ 0) :
    ((γ 0 0 : ℝ) * z + γ 0 1) / ((γ 1 0 : ℝ) * z + γ 1 1) - (γ 0 0 : ℝ) / γ 1 0 =
      -1 / ((γ 1 0 : ℝ) * ((γ 1 0 : ℝ) * z + γ 1 1)) := by
  have hdet : (γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    exact_mod_cast SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ
  rw [div_sub_div _ _ hden hr, div_eq_div_iff (mul_ne_zero hden hr) (mul_ne_zero hr hden)]
  linear_combination -(γ 1 0 : ℝ) * ((γ 1 0 : ℝ) * z + γ 1 1) * hdet

private theorem abs_add_mul_lt_of_a_mul_neg {D : ℤ} [Fact (¬ IsSquare D)]
    {f g : gaussReducedForms D} {γ : SL(2, ℤ)} (hγ : γ • (f : BinaryQuadraticForm ℤ) = g)
    (hr : 0 < γ 1 0) (has : f.1.a * γ 1 1 < 0) :
    |γ 1 0 + γ 1 1 * (-((Int.sqrt D + f.1.b) / (2 * f.1.c)))| < γ 1 0 := by
  obtain ⟨hak, hk_ξ, -⟩ := reductionStep_shift_bounds f
  set r := γ 1 0
  set s := γ 1 1
  set p := γ 0 0
  set k : ℤ := -((Int.sqrt D + f.1.b) / (2 * f.1.c))
  obtain ⟨hfD, hf⟩ := mem_gaussReducedForms.mp f.2
  obtain ⟨hgD, hg⟩ := mem_gaussReducedForms.mp g.2
  have hD : ¬ IsSquare f.1.discrim := by rw [hfD]; exact Fact.out
  have hpos : 0 < f.1.discrim := hf.discrim_pos
  have hDg : ¬ IsSquare g.1.discrim := by rw [hgD]; exact Fact.out
  have hposg : 0 < g.1.discrim := hg.discrim_pos
  obtain ⟨hξ_lt, hη_gt, -⟩ := (isGaussReduced_iff_roots hpos hD).mp hf
  obtain ⟨hξg_lt, hηg_gt, hprodg⟩ := (isGaussReduced_iff_roots hposg hDg).mp hg
  have hs_ne : s ≠ 0 := right_ne_zero_of_mul has.ne
  have hsk_neg : s * k < 0 := by
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul has.ne) with ha | ha
    · exact mul_neg_of_pos_of_neg (pos_of_mul_neg_right has ha.le)
        (neg_of_mul_pos_right hak ha.le)
    · exact mul_neg_of_neg_of_pos (neg_of_mul_neg_right has ha.le)
        (pos_of_mul_pos_right hak ha.le)
  rw [abs_lt]
  refine ⟨?_, by linarith only [hsk_neg]⟩
  by_contra! hle
  have h2r : 2 * (r : ℝ) ≤ |(s : ℝ)| * |(k : ℝ)| := by
    have hcast : (2 : ℝ) * r ≤ -((s : ℝ) * k) := by exact_mod_cast (show 2 * r ≤ -(s * k) by omega)
    have habs : |(s : ℝ)| * |(k : ℝ)| = -((s : ℝ) * k) := by
      rw [← abs_mul, ← Int.cast_mul, abs_of_neg (Int.cast_lt_zero.mpr hsk_neg), Int.cast_mul]
    linarith only [hcast, habs]
  have hrR : (0 : ℝ) < r := Int.cast_pos.mpr hr
  have hs_abs_pos : (0 : ℝ) < |(s : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hs_ne)
  have hξ_pos_abs : 0 < |f.1.firstRoot| := abs_pos.mpr (firstRoot_ne_zero hpos.le hD)
  have hrξ : (r : ℝ) * |f.1.firstRoot| < |(s : ℝ)| / 2 := by
    have h1 : 2 * (r : ℝ) < |(s : ℝ)| * (1 / |f.1.firstRoot|) :=
      h2r.trans_lt (mul_lt_mul_of_pos_left hk_ξ hs_abs_pos)
    rw [lt_div_iff₀ two_pos]
    have h2 := mul_lt_mul_of_pos_right h1 hξ_pos_abs
    field_simp at h2
    linarith only [h2]
  set σZ : ℤ := if s < 0 then 1 else -1
  set σ : ℝ := (σZ : ℝ)
  have hσ_sq : σ ^ 2 = 1 := by dsimp only [σ, σZ]; split_ifs <;> norm_num
  have hσ_abs : |σ| = 1 := by dsimp only [σ, σZ]; split_ifs <;> norm_num
  have hσs : -σ * (s : ℝ) = |(s : ℝ)| := by
    dsimp only [σ, σZ]; split_ifs with hslt
    · rw [abs_of_neg (Int.cast_lt_zero.mpr hslt)]; push_cast; ring
    · have hsgt : 0 < s := lt_of_le_of_ne (not_lt.mp hslt) hs_ne.symm
      rw [abs_of_pos (Int.cast_pos.mpr hsgt)]; push_cast; ring
  have hσa : 0 < σ * (f.1.a : ℝ) := by
    dsimp only [σ, σZ]; split_ifs with hslt
    · rw [Int.cast_one, one_mul]; exact Int.cast_pos.mpr (pos_of_mul_neg_left has hslt.le)
    · have hsgt : 0 < s := lt_of_le_of_ne (not_lt.mp hslt) hs_ne.symm
      rw [Int.cast_neg, Int.cast_one, neg_one_mul, neg_pos]
      exact Int.cast_lt_zero.mpr (neg_of_mul_neg_left has hsgt.le)
  have hσξ : σ * f.1.firstRoot = |f.1.firstRoot| := by
    have h0 : 0 < σ * f.1.firstRoot := by
      refine pos_of_mul_pos_right ?_ hσa.le
      have hpos_aξ := hf.mul_firstRoot_pos
      calc (0 : ℝ) < σ ^ 2 * ((f.1.a : ℝ) * f.1.firstRoot) := by rw [hσ_sq]; linarith only [hpos_aξ]
        _ = (σ * f.1.a) * (σ * f.1.firstRoot) := by ring
    have habs : |σ * f.1.firstRoot| = |f.1.firstRoot| := by rw [abs_mul, hσ_abs, one_mul]
    linarith only [habs, abs_of_pos h0]
  have hση : σ * f.1.secondRoot = -|f.1.secondRoot| := by
    have h0 : σ * f.1.secondRoot < 0 := by
      refine neg_of_mul_neg_right ?_ hσa.le
      have hneg_aη := hf.mul_secondRoot_neg
      calc (σ * f.1.a) * (σ * f.1.secondRoot) =
          σ ^ 2 * ((f.1.a : ℝ) * f.1.secondRoot) := by ring
        _ < 0 := by rw [hσ_sq]; linarith only [hneg_aη]
    have habs : |σ * f.1.secondRoot| = |f.1.secondRoot| := by rw [abs_mul, hσ_abs, one_mul]
    linarith only [habs, abs_of_neg h0]
  set Dξ : ℝ := -σ * ((r : ℝ) * f.1.firstRoot + s)
  set Dη : ℝ := -σ * ((r : ℝ) * f.1.secondRoot + s)
  have hDξ_gt : |(s : ℝ)| / 2 < Dξ := by
    have : Dξ = -(r : ℝ) * (σ * f.1.firstRoot) + (-σ * s) := by dsimp [Dξ]; ring
    rw [this, hσξ, hσs]; linarith only [hrξ]
  have hDη_gt_Dξ : Dξ < Dη := by
    have hsub : Dη - Dξ = (r : ℝ) * (|f.1.secondRoot| + |f.1.firstRoot|) := by
      have h1 : Dη = -(r : ℝ) * (σ * f.1.secondRoot) + (-σ * s) := by dsimp [Dη]; ring
      have h2 : Dξ = -(r : ℝ) * (σ * f.1.firstRoot) + (-σ * s) := by dsimp [Dξ]; ring
      rw [h1, h2, hση, hσξ]; ring
    have hpos_rhs : 0 < (r : ℝ) * (|f.1.secondRoot| + |f.1.firstRoot|) := by positivity
    linarith only [hsub, hpos_rhs]
  have hσ0 : σ ≠ 0 := by intro h0; rw [h0] at hσ_sq; norm_num at hσ_sq
  have hδξ_eq : σ * (g.1.firstRoot - (p : ℝ) / r) = 1 / ((r : ℝ) * Dξ) := by
    have hden : (r : ℝ) * f.1.firstRoot + s ≠ 0 := denom_firstRoot_ne_zero hpos hD γ
    have hgξ : g.1.firstRoot - (p : ℝ) / r =
        -1 / ((r : ℝ) * ((r : ℝ) * f.1.firstRoot + s)) := by
      simpa only [r, s, p] using
        (congrArg (· - (γ 0 0 : ℝ) / γ 1 0)
          ((congrArg firstRoot hγ).symm.trans (firstRoot_smul hpos hD γ))).trans
          (moebius_sub_div hrR.ne' (denom_firstRoot_ne_zero hpos hD γ))
    rw [hgξ, ← mul_div_assoc]; dsimp only [Dξ]
    rw [div_eq_div_iff (mul_ne_zero hrR.ne' hden)
      (mul_ne_zero hrR.ne' (mul_ne_zero (neg_ne_zero.mpr hσ0) hden))]
    linear_combination (r : ℝ) * ((r : ℝ) * f.1.firstRoot + s) * hσ_sq
  have hδη_eq : σ * (g.1.secondRoot - (p : ℝ) / r) = 1 / ((r : ℝ) * Dη) := by
    have hden : (r : ℝ) * f.1.secondRoot + s ≠ 0 := denom_secondRoot_ne_zero hpos hD γ
    have hgη : g.1.secondRoot - (p : ℝ) / r =
        -1 / ((r : ℝ) * ((r : ℝ) * f.1.secondRoot + s)) := by
      simpa only [r, s, p] using
        (congrArg (· - (γ 0 0 : ℝ) / γ 1 0)
          ((congrArg secondRoot hγ).symm.trans (secondRoot_smul hpos hD γ))).trans
          (moebius_sub_div hrR.ne' (denom_secondRoot_ne_zero hpos hD γ))
    rw [hgη, ← mul_div_assoc]; dsimp only [Dη]
    rw [div_eq_div_iff (mul_ne_zero hrR.ne' hden)
      (mul_ne_zero hrR.ne' (mul_ne_zero (neg_ne_zero.mpr hσ0) hden))]
    linear_combination (r : ℝ) * ((r : ℝ) * f.1.secondRoot + s) * hσ_sq
  have hDξ_pos : 0 < Dξ := (div_pos hs_abs_pos two_pos).trans hDξ_gt
  have hDη_pos : 0 < Dη := hDξ_pos.trans hDη_gt_Dξ
  have hδη_pos : 0 < σ * (g.1.secondRoot - (p : ℝ) / r) := by rw [hδη_eq]; positivity
  have hδη_lt_δξ : σ * (g.1.secondRoot - (p : ℝ) / r) < σ * (g.1.firstRoot - (p : ℝ) / r) := by
    rw [hδη_eq, hδξ_eq]
    exact one_div_lt_one_div_of_lt (mul_pos hrR hDξ_pos) (mul_lt_mul_of_pos_left hDη_gt_Dξ hrR)
  have hδξ_ub : σ * (g.1.firstRoot - (p : ℝ) / r) < 2 / ((r : ℝ) * |(s : ℝ)|) := by
    rw [hδξ_eq]
    have hlt : (r : ℝ) * (|(s : ℝ)| / 2) < (r : ℝ) * Dξ := mul_lt_mul_of_pos_left hDξ_gt hrR
    have h1 := one_div_lt_one_div_of_lt (mul_pos hrR (div_pos hs_abs_pos two_pos)) hlt
    have h2 : 1 / ((r : ℝ) * (|(s : ℝ)| / 2)) = 2 / ((r : ℝ) * |(s : ℝ)|) := by field_simp
    linarith only [h1, h2]
  have hσξg_lt : σ * g.1.firstRoot < 1 :=
    (le_abs_self _).trans_lt (by rwa [abs_mul, hσ_abs, one_mul])
  have hσηg_lt_one : σ * g.1.secondRoot < 1 := by
    have hlin : σ * (g.1.firstRoot - (p : ℝ) / r) - σ * (g.1.secondRoot - (p : ℝ) / r) =
        σ * g.1.firstRoot - σ * g.1.secondRoot := by ring
    linarith only [hδη_lt_δξ, hσξg_lt, hlin]
  have hσηg_lt_neg_one : σ * g.1.secondRoot < -1 := by
    have : 1 < |σ * g.1.secondRoot| := by rwa [abs_mul, hσ_abs, one_mul]
    rcases lt_or_ge (σ * g.1.secondRoot) 0 with hneg | hge
    · rw [abs_of_neg hneg] at this; linarith only [this]
    · rw [abs_of_nonneg hge] at this; linarith only [this, hσηg_lt_one]
  have hσξg_pos : 0 < σ * g.1.firstRoot := by
    have hprod_σ : (σ * g.1.firstRoot) * (σ * g.1.secondRoot) < 0 := by
      calc (σ * g.1.firstRoot) * (σ * g.1.secondRoot) =
          σ ^ 2 * (g.1.firstRoot * g.1.secondRoot) := by ring
        _ < 0 := by rw [hσ_sq]; linarith only [hprodg]
    exact pos_of_mul_neg_left hprod_σ (hσηg_lt_neg_one.trans neg_one_lt_zero).le
  have hσpr_lt : σ * ((p : ℝ) / r) < -1 := by
    have hlin : σ * (g.1.secondRoot - (p : ℝ) / r) =
        σ * g.1.secondRoot - σ * ((p : ℝ) / r) := by ring
    linarith only [hδη_pos, hσηg_lt_neg_one, hlin]
  have hpZ_lt : σZ * p < -r := by
    have : ((σZ * p : ℤ) : ℝ) < -(r : ℝ) := by
      push_cast
      have hmul := mul_lt_mul_of_pos_right hσpr_lt hrR
      have heq : σ * ((p : ℝ) / r) * r = σ * p := by field_simp
      linarith only [hmul, heq]
    exact_mod_cast this
  have hpZ_le : σZ * p ≤ -r - 1 := by omega
  have hσpr_le : σ * ((p : ℝ) / r) ≤ (-(r : ℝ) - 1) / r := by
    have hcast : (σZ : ℝ) * p ≤ -(r : ℝ) - 1 := by exact_mod_cast hpZ_le
    rw [show σ * ((p : ℝ) / r) = ((σZ : ℝ) * p) / r by ring]
    exact div_le_div_of_nonneg_right hcast hrR.le
  have hδξ_lb : ((r : ℝ) + 1) / r < σ * (g.1.firstRoot - (p : ℝ) / r) := by
    have h1 : (-(r : ℝ) - 1) / r + ((r : ℝ) + 1) / r = 0 := by field_simp; ring
    have h2 : σ * (g.1.firstRoot - (p : ℝ) / r) =
        σ * g.1.firstRoot - σ * ((p : ℝ) / r) := by ring
    linarith only [h1, h2, hσξg_pos, hσpr_le]
  have hcomb : ((r : ℝ) + 1) / r < 2 / ((r : ℝ) * |(s : ℝ)|) := hδξ_lb.trans hδξ_ub
  have hmul_comb : ((r : ℝ) + 1) * |(s : ℝ)| < 2 := by
    rw [div_lt_div_iff₀ hrR (mul_pos hrR hs_abs_pos)] at hcomb
    nlinarith only [hcomb, hrR]
  have hr_ge : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hs_ge : (1 : ℝ) ≤ |(s : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hs_ne
  nlinarith only [hmul_comb, hr_ge, hs_ge]

private theorem abs_mul_add_lt_of_a_mul_pos {D : ℤ} [Fact (¬ IsSquare D)]
    {f g : gaussReducedForms D} {γ : SL(2, ℤ)} (hγ : γ • (f : BinaryQuadraticForm ℤ) = g)
    (hr : 0 < γ 1 0) (has : 0 < f.1.a * γ 1 1) :
    let f₀ := (reductionPerm D)⁻¹ f
    |γ 1 0 * (-((Int.sqrt D + f₀.1.b) / (2 * f₀.1.c))) + γ 1 1| < |γ 1 1| := by
  dsimp only
  set f₀ := (reductionPerm D)⁻¹ f
  have hf_eq : reductionPerm D f₀ = f := Equiv.apply_symm_apply _ _
  obtain ⟨hak₀, -, hk₀_η⟩ := reductionStep_shift_bounds f₀
  set r := γ 1 0
  set s := γ 1 1
  set p := γ 0 0
  set k₀ : ℤ := -((Int.sqrt D + f₀.1.b) / (2 * f₀.1.c))
  rw [hf_eq] at hk₀_η
  obtain ⟨hf₀D, hf₀⟩ := mem_gaussReducedForms.mp f₀.2
  obtain ⟨hfD, hf⟩ := mem_gaussReducedForms.mp f.2
  obtain ⟨hgD, hg⟩ := mem_gaussReducedForms.mp g.2
  have hD : ¬ IsSquare f.1.discrim := by rw [hfD]; exact Fact.out
  have hpos : 0 < f.1.discrim := hf.discrim_pos
  have hDg : ¬ IsSquare g.1.discrim := by rw [hgD]; exact Fact.out
  have hposg : 0 < g.1.discrim := hg.discrim_pos
  obtain ⟨hξ_lt, hη_gt, -⟩ := (isGaussReduced_iff_roots hpos hD).mp hf
  obtain ⟨hξg_lt, hηg_gt, hprodg⟩ := (isGaussReduced_iff_roots hposg hDg).mp hg
  have hs_ne : s ≠ 0 := right_ne_zero_of_mul has.ne'
  have ha_eq : f.1.a = f₀.1.c := by rw [← hf_eq, coe_reductionPerm_apply, reductionStep_a]
  have ha₀c₀ : f₀.1.a * f.1.a < 0 := ha_eq ▸ (isGaussReduced_iff.mp hf₀).1
  have hak₀_f : f.1.a * k₀ < 0 := by
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul ha₀c₀.ne) with ha₀ | ha₀
    · exact mul_neg_of_pos_of_neg (pos_of_mul_neg_right ha₀c₀ ha₀.le)
        (neg_of_mul_pos_right hak₀ ha₀.le)
    · exact mul_neg_of_neg_of_pos (neg_of_mul_neg_right ha₀c₀ ha₀.le)
        (pos_of_mul_pos_right hak₀ ha₀.le)
  have hsk₀_neg : s * k₀ < 0 := by
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul has.ne') with ha | ha
    · exact mul_neg_of_neg_of_pos (neg_of_mul_pos_right has ha.le)
        (pos_of_mul_neg_right hak₀_f ha.le)
    · exact mul_neg_of_pos_of_neg (pos_of_mul_pos_right has ha.le)
        (neg_of_mul_neg_right hak₀_f ha.le)
  by_contra! hge
  have h2s : 2 * |(s : ℝ)| ≤ (r : ℝ) * |(k₀ : ℝ)| := by
    rcases lt_or_gt_of_ne hs_ne with hs | hs
    · have hk₀_pos : 0 < k₀ := pos_of_mul_neg_right hsk₀_neg hs.le
      rw [abs_of_neg hs] at hge
      have hrk : 0 < r * k₀ := mul_pos hr hk₀_pos
      have : -s ≤ r * k₀ + s := by
        rcases le_or_gt 0 (r * k₀ + s) with h0 | h0
        · rwa [abs_of_nonneg h0] at hge
        · rw [abs_of_neg h0] at hge; omega
      have hZ : 2 * (-s) ≤ r * k₀ := by omega
      have hR : (2 : ℝ) * (-s : ℤ) ≤ (r : ℝ) * k₀ := by exact_mod_cast hZ
      rw [abs_of_neg (Int.cast_lt_zero.mpr hs), abs_of_pos (Int.cast_pos.mpr hk₀_pos)]
      push_cast at hR ⊢; linarith only [hR]
    · have hk₀_neg : k₀ < 0 := neg_of_mul_neg_right hsk₀_neg hs.le
      rw [abs_of_pos hs] at hge
      have hrk : r * k₀ < 0 := mul_neg_of_pos_of_neg hr hk₀_neg
      have : s ≤ -(r * k₀ + s) := by
        rcases le_or_gt 0 (r * k₀ + s) with h0 | h0
        · rw [abs_of_nonneg h0] at hge; omega
        · rwa [abs_of_neg h0] at hge
      have hZ : 2 * s ≤ -(r * k₀) := by omega
      have hR : (2 : ℝ) * s ≤ -((r : ℝ) * k₀) := by exact_mod_cast hZ
      rw [abs_of_pos (Int.cast_pos.mpr hs), abs_of_neg (Int.cast_lt_zero.mpr hk₀_neg), mul_neg]
      linarith only [hR]
  have hrR : (0 : ℝ) < r := Int.cast_pos.mpr hr
  have hs_abs_pos : (0 : ℝ) < |(s : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hs_ne)
  have hrη : 2 * |(s : ℝ)| < (r : ℝ) * |f.1.secondRoot| :=
    h2s.trans_lt (mul_lt_mul_of_pos_left hk₀_η hrR)
  set τZ : ℤ := if 0 < s then 1 else -1
  set τ : ℝ := (τZ : ℝ)
  have hτ_sq : τ ^ 2 = 1 := by dsimp only [τ, τZ]; split_ifs <;> norm_num
  have hτ_abs : |τ| = 1 := by dsimp only [τ, τZ]; split_ifs <;> norm_num
  have hτs : τ * (s : ℝ) = |(s : ℝ)| := by
    dsimp only [τ, τZ]; split_ifs with hsgt
    · rw [abs_of_pos (Int.cast_pos.mpr hsgt)]; push_cast; ring
    · have hslt : s < 0 := lt_of_le_of_ne (not_lt.mp hsgt) hs_ne
      rw [abs_of_neg (Int.cast_lt_zero.mpr hslt)]; push_cast; ring
  have hτa : 0 < τ * (f.1.a : ℝ) := by
    dsimp only [τ, τZ]; split_ifs with hsgt
    · rw [Int.cast_one, one_mul]; exact Int.cast_pos.mpr (pos_of_mul_pos_left has hsgt.le)
    · have hslt : s < 0 := lt_of_le_of_ne (not_lt.mp hsgt) hs_ne
      rw [Int.cast_neg, Int.cast_one, neg_one_mul, neg_pos]
      exact Int.cast_lt_zero.mpr (neg_of_mul_pos_left has hslt.le)
  have hτξ : τ * f.1.firstRoot = |f.1.firstRoot| := by
    have h0 : 0 < τ * f.1.firstRoot := by
      refine pos_of_mul_pos_right ?_ hτa.le
      have hpos_aξ := hf.mul_firstRoot_pos
      calc (0 : ℝ) < τ ^ 2 * ((f.1.a : ℝ) * f.1.firstRoot) := by rw [hτ_sq]; linarith only [hpos_aξ]
        _ = (τ * f.1.a) * (τ * f.1.firstRoot) := by ring
    have habs : |τ * f.1.firstRoot| = |f.1.firstRoot| := by rw [abs_mul, hτ_abs, one_mul]
    linarith only [habs, abs_of_pos h0]
  have hτη : τ * f.1.secondRoot = -|f.1.secondRoot| := by
    have h0 : τ * f.1.secondRoot < 0 := by
      refine neg_of_mul_neg_right ?_ hτa.le
      have hneg_aη := hf.mul_secondRoot_neg
      calc (τ * f.1.a) * (τ * f.1.secondRoot) =
          τ ^ 2 * ((f.1.a : ℝ) * f.1.secondRoot) := by ring
        _ < 0 := by rw [hτ_sq]; linarith only [hneg_aη]
    have habs : |τ * f.1.secondRoot| = |f.1.secondRoot| := by rw [abs_mul, hτ_abs, one_mul]
    linarith only [habs, abs_of_neg h0]
  set Eξ : ℝ := τ * ((r : ℝ) * f.1.firstRoot + s)
  set Eη : ℝ := -τ * ((r : ℝ) * f.1.secondRoot + s)
  have hEξ_gt : |(s : ℝ)| < Eξ := by
    have hξ0 : 0 < |f.1.firstRoot| := abs_pos.mpr (firstRoot_ne_zero hpos.le hD)
    have heq : Eξ = (r : ℝ) * (τ * f.1.firstRoot) + τ * s := by dsimp [Eξ]; ring
    rw [heq, hτξ, hτs]
    have hrξ_pos : 0 < (r : ℝ) * |f.1.firstRoot| := mul_pos hrR hξ0
    linarith only [hrξ_pos]
  have hEη_gt : |(s : ℝ)| < Eη := by
    have heq : Eη = -(r : ℝ) * (τ * f.1.secondRoot) - τ * s := by dsimp [Eη]; ring
    rw [heq, hτη, hτs]; linarith only [hrη]
  have hτ0 : τ ≠ 0 := by intro h0; rw [h0] at hτ_sq; norm_num at hτ_sq
  have hδξ_eq : τ * (g.1.firstRoot - (p : ℝ) / r) = -1 / ((r : ℝ) * Eξ) := by
    have hden : (r : ℝ) * f.1.firstRoot + s ≠ 0 := denom_firstRoot_ne_zero hpos hD γ
    have hgξ : g.1.firstRoot - (p : ℝ) / r =
        -1 / ((r : ℝ) * ((r : ℝ) * f.1.firstRoot + s)) := by
      simpa only [r, s, p] using
        (congrArg (· - (γ 0 0 : ℝ) / γ 1 0)
          ((congrArg firstRoot hγ).symm.trans (firstRoot_smul hpos hD γ))).trans
          (moebius_sub_div hrR.ne' (denom_firstRoot_ne_zero hpos hD γ))
    rw [hgξ, ← mul_div_assoc]; dsimp only [Eξ]
    rw [div_eq_div_iff (mul_ne_zero hrR.ne' hden)
      (mul_ne_zero hrR.ne' (mul_ne_zero hτ0 hden))]
    linear_combination -(r : ℝ) * ((r : ℝ) * f.1.firstRoot + s) * hτ_sq
  have hδη_eq : τ * (g.1.secondRoot - (p : ℝ) / r) = 1 / ((r : ℝ) * Eη) := by
    have hden : (r : ℝ) * f.1.secondRoot + s ≠ 0 := denom_secondRoot_ne_zero hpos hD γ
    have hgη : g.1.secondRoot - (p : ℝ) / r =
        -1 / ((r : ℝ) * ((r : ℝ) * f.1.secondRoot + s)) := by
      simpa only [r, s, p] using
        (congrArg (· - (γ 0 0 : ℝ) / γ 1 0)
          ((congrArg secondRoot hγ).symm.trans (secondRoot_smul hpos hD γ))).trans
          (moebius_sub_div hrR.ne' (denom_secondRoot_ne_zero hpos hD γ))
    rw [hgη, ← mul_div_assoc]; dsimp only [Eη]
    rw [div_eq_div_iff (mul_ne_zero hrR.ne' hden)
      (mul_ne_zero hrR.ne' (mul_ne_zero (neg_ne_zero.mpr hτ0) hden))]
    linear_combination (r : ℝ) * ((r : ℝ) * f.1.secondRoot + s) * hτ_sq
  have hEξ_pos : 0 < Eξ := hs_abs_pos.trans hEξ_gt
  have hEη_pos : 0 < Eη := hs_abs_pos.trans hEη_gt
  have hδξ_neg : τ * (g.1.firstRoot - (p : ℝ) / r) < 0 := by
    rw [hδξ_eq, neg_div]; exact neg_lt_zero.mpr (by positivity)
  have hδξ_lb : -1 / ((r : ℝ) * |(s : ℝ)|) < τ * (g.1.firstRoot - (p : ℝ) / r) := by
    rw [hδξ_eq, neg_div, neg_div, neg_lt_neg_iff]
    exact one_div_lt_one_div_of_lt (mul_pos hrR hs_abs_pos) (mul_lt_mul_of_pos_left hEξ_gt hrR)
  have hδη_pos : 0 < τ * (g.1.secondRoot - (p : ℝ) / r) := by rw [hδη_eq]; positivity
  have hδη_ub : τ * (g.1.secondRoot - (p : ℝ) / r) < 1 / ((r : ℝ) * |(s : ℝ)|) := by
    rw [hδη_eq]
    exact one_div_lt_one_div_of_lt (mul_pos hrR hs_abs_pos) (mul_lt_mul_of_pos_left hEη_gt hrR)
  have hdiff_pos : 0 < τ * g.1.secondRoot - τ * g.1.firstRoot := by
    have hsub : τ * (g.1.secondRoot - (p : ℝ) / r) - τ * (g.1.firstRoot - (p : ℝ) / r) =
        τ * g.1.secondRoot - τ * g.1.firstRoot := by ring
    linarith only [hδξ_neg, hδη_pos, hsub]
  have hτ_prod : (τ * g.1.firstRoot) * (τ * g.1.secondRoot) < 0 := by
    calc (τ * g.1.firstRoot) * (τ * g.1.secondRoot) =
        τ ^ 2 * (g.1.firstRoot * g.1.secondRoot) := by ring
      _ < 0 := by rw [hτ_sq]; linarith only [hprodg]
  have hτξg_neg : τ * g.1.firstRoot < 0 := by nlinarith only [hdiff_pos, hτ_prod]
  have hτηg_pos : 0 < τ * g.1.secondRoot := by nlinarith only [hdiff_pos, hτ_prod]
  have hτηg_gt_one : 1 < τ * g.1.secondRoot := by
    have : 1 < |τ * g.1.secondRoot| := by rwa [abs_mul, hτ_abs, one_mul]
    rwa [abs_of_pos hτηg_pos] at this
  have hdiff_ub : 1 < 2 / ((r : ℝ) * |(s : ℝ)|) := by
    have hsub : τ * (g.1.secondRoot - (p : ℝ) / r) - τ * (g.1.firstRoot - (p : ℝ) / r) =
        τ * g.1.secondRoot - τ * g.1.firstRoot := by ring
    have hdiv : 1 / ((r : ℝ) * |(s : ℝ)|) - (-1 / ((r : ℝ) * |(s : ℝ)|)) =
        2 / ((r : ℝ) * |(s : ℝ)|) := by ring
    linarith only [hδξ_lb, hδη_ub, hτξg_neg, hτηg_gt_one, hsub, hdiv]
  have hrs_lt_two : (r : ℝ) * |(s : ℝ)| < 2 := by
    rwa [one_lt_div (mul_pos hrR hs_abs_pos)] at hdiff_ub
  have hrsZ_lt_two : r * |s| < 2 := by
    rw [← Int.cast_abs, ← Int.cast_mul] at hrs_lt_two; exact_mod_cast hrs_lt_two
  have hsZ_ge : 1 ≤ |s| := Int.one_le_abs hs_ne
  have hr_eq_one : r = 1 := by nlinarith only [hrsZ_lt_two, hr, hsZ_ge]
  have hs_eq_one : |s| = 1 := by nlinarith only [hrsZ_lt_two, hr, hsZ_ge]
  have hrsR_eq_one : (r : ℝ) * |(s : ℝ)| = 1 := by
    rw [hr_eq_one, ← Int.cast_abs, hs_eq_one]; norm_num
  rw [hrsR_eq_one, div_one] at hδξ_lb hδη_ub
  have hpr_eq : τ * ((p : ℝ) / r) = ((τZ * p : ℤ) : ℝ) := by
    rw [hr_eq_one, Int.cast_one, div_one]; push_cast; rfl
  have hlin₁ : τ * (g.1.firstRoot - (p : ℝ) / r) =
      τ * g.1.firstRoot - ((τZ * p : ℤ) : ℝ) := by rw [← hpr_eq]; ring
  have hlin₂ : τ * (g.1.secondRoot - (p : ℝ) / r) =
      τ * g.1.secondRoot - ((τZ * p : ℤ) : ℝ) := by rw [← hpr_eq]; ring
  have hM_lt_one : ((τZ * p : ℤ) : ℝ) < 1 := by linarith only [hδξ_lb, hτξg_neg, hlin₁]
  have hM_gt_zero : (0 : ℝ) < ((τZ * p : ℤ) : ℝ) := by linarith only [hδη_ub, hτηg_gt_one, hlin₂]
  have hMZ_lt : τZ * p < 1 := by exact_mod_cast hM_lt_one
  have hMZ_gt : 0 < τZ * p := by exact_mod_cast hM_gt_zero
  omega

/-- **Gauss's cycle completeness theorem (forward direction)**: any two properly equivalent Gauss
reduced forms of nonsquare discriminant `D` lie in the same cycle of `reductionPerm D`. -/
theorem sameCycle_reductionPerm_of_smul_eq {D : ℤ} [Fact (¬ IsSquare D)]
    {f g : gaussReducedForms D} {γ : SL(2, ℤ)}
    (hγ : γ • (f : BinaryQuadraticForm ℤ) = g) :
    (reductionPerm D).SameCycle f g := by
  suffices ∀ (n : ℕ) {f g : gaussReducedForms D} {γ : SL(2, ℤ)},
      (γ 1 0).natAbs + (γ 1 1).natAbs = n → γ • (f : BinaryQuadraticForm ℤ) = g →
        (reductionPerm D).SameCycle f g from
    this ((γ 1 0).natAbs + (γ 1 1).natAbs) rfl hγ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f g γ hn hγ
    by_cases hr0 : γ 1 0 = 0
    · obtain rfl := eq_of_smul_eq_of_apply_one_zero_eq_zero hγ hr0
      exact Equiv.Perm.SameCycle.rfl
    have ⟨γ', hn', hγ', hr_pos⟩ :
        ∃ γ' : SL(2, ℤ), (γ' 1 0).natAbs + (γ' 1 1).natAbs = n ∧
          γ' • (f : BinaryQuadraticForm ℤ) = g ∧ 0 < γ' 1 0 := by
      rcases lt_or_gt_of_ne hr0 with hr_neg | hr_pos
      · refine ⟨-γ, ?_, (neg_smul_eq γ f.1).trans hγ, by simp; omega⟩
        simpa [SpecialLinearGroup.coe_neg] using hn
      · exact ⟨γ, hn, hγ, hr_pos⟩
    clear hn hγ hr0 γ
    by_cases hs0 : γ' 1 1 = 0
    · set k : ℤ := -((Int.sqrt D + f.1.b) / (2 * f.1.c))
      set δ : SL(2, ℤ) := γ' * (ModularGroup.T ^ k * ModularGroup.S)⁻¹
      have hδ_act : δ • (reductionPerm D f : BinaryQuadraticForm ℤ) = g := by
        obtain ⟨hfD, -⟩ := mem_gaussReducedForms.mp f.2; dsimp only [δ]
        rw [coe_reductionPerm_apply, reductionStep_eq_smul, hfD, mul_smul, inv_smul_smul, hγ']
      have hδ10 : δ 1 0 = 0 := by rw [(mul_T_zpow_mul_S_inv_apply γ' k).1, hs0, neg_zero]
      exact ⟨1, by simpa using eq_of_smul_eq_of_apply_one_zero_eq_zero hδ_act hδ10⟩
    obtain ⟨hfD, -⟩ := mem_gaussReducedForms.mp f.2
    have ha0 : f.1.a ≠ 0 := a_ne_zero_of_not_isSquare_discrim (by rw [hfD]; exact Fact.out)
    rcases lt_or_gt_of_ne (mul_ne_zero ha0 hs0) with has | has
    · set k : ℤ := -((Int.sqrt D + f.1.b) / (2 * f.1.c))
      set f₁ := reductionPerm D f
      set δ : SL(2, ℤ) := γ' * (ModularGroup.T ^ k * ModularGroup.S)⁻¹
      have hδ_act : δ • (f₁ : BinaryQuadraticForm ℤ) = g := by
        dsimp only [δ, f₁]
        rw [coe_reductionPerm_apply, reductionStep_eq_smul, hfD, mul_smul, inv_smul_smul, hγ']
      obtain ⟨hδ10, hδ11⟩ := mul_T_zpow_mul_S_inv_apply γ' k
      have hlt : |γ' 1 0 + γ' 1 1 * k| < γ' 1 0 :=
        abs_add_mul_lt_of_a_mul_neg hγ' hr_pos has
      have hm_lt : (δ 1 0).natAbs + (δ 1 1).natAbs < n := by
        rw [← hn', hδ10, hδ11, Int.natAbs_neg]
        have : (γ' 1 0 + γ' 1 1 * k).natAbs < (γ' 1 0).natAbs := by
          rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos hr_pos]
          exact hlt
        omega
      exact Equiv.Perm.SameCycle.trans ⟨1, by simp [f₁]⟩ (ih _ hm_lt rfl hδ_act)
    · set f₀ := (reductionPerm D)⁻¹ f
      have hf₀_eq : reductionPerm D f₀ = f := Equiv.apply_symm_apply _ _
      obtain ⟨hf₀D, -⟩ := mem_gaussReducedForms.mp f₀.2
      set k₀ : ℤ := -((Int.sqrt D + f₀.1.b) / (2 * f₀.1.c))
      set δ : SL(2, ℤ) := γ' * (ModularGroup.T ^ k₀ * ModularGroup.S)
      have hδ_act : δ • (f₀ : BinaryQuadraticForm ℤ) = g := by
        have hf_step : (f : BinaryQuadraticForm ℤ) =
            (ModularGroup.T ^ k₀ * ModularGroup.S) • (f₀ : BinaryQuadraticForm ℤ) := by
          rw [← hf₀_eq, coe_reductionPerm_apply, reductionStep_eq_smul, hf₀D]
        dsimp only [δ]; rw [mul_smul, ← hf_step, hγ']
      obtain ⟨hδ10, hδ11⟩ := mul_T_zpow_mul_S_apply γ' k₀
      have hlt : |γ' 1 0 * k₀ + γ' 1 1| < |γ' 1 1| :=
        abs_mul_add_lt_of_a_mul_pos hγ' hr_pos has
      have hm_lt : (δ 1 0).natAbs + (δ 1 1).natAbs < n := by
        rw [← hn', hδ10, hδ11, Int.natAbs_neg]
        have : (γ' 1 0 * k₀ + γ' 1 1).natAbs < (γ' 1 1).natAbs := by
          rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs]
          exact hlt
        omega
      exact Equiv.Perm.SameCycle.trans ⟨-1, by simp [f₀]⟩ (ih _ hm_lt rfl hδ_act)

/-- **Gauss's cycle completeness theorem**: two Gauss reduced forms of nonsquare discriminant `D`
are properly equivalent under `SL(2, ℤ)` if and only if they lie in the same cycle of
`reductionPerm D`. -/
theorem exists_smul_eq_iff_sameCycle_reductionPerm {D : ℤ} [Fact (¬ IsSquare D)]
    {f g : gaussReducedForms D} :
    (∃ γ : SL(2, ℤ), γ • (f : BinaryQuadraticForm ℤ) = g) ↔
      (reductionPerm D).SameCycle f g :=
  ⟨fun ⟨_, hγ⟩ ↦ sameCycle_reductionPerm_of_smul_eq hγ, exists_smul_eq_of_sameCycle⟩

/-! ### Primitive Reduced Forms, Cycle Quotient, and Narrow Picard Bijection -/

/-- The reduction step preserves primitivity. -/
@[scoped simp] theorem isPrimitive_reductionStep_iff (f : BinaryQuadraticForm ℤ) :
    f.reductionStep.IsPrimitive ↔ f.IsPrimitive := by
  rw [reductionStep_eq_smul]
  exact isPrimitive_smul_iff f _

/-- The finite set of primitive Gauss reduced forms of discriminant `D`. -/
def primitiveGaussReducedForms (D : ℤ) : Finset (BinaryQuadraticForm ℤ) :=
  {f ∈ gaussReducedForms D | Int.gcd f.a (Int.gcd f.b f.c) = 1}

/-- Membership in `primitiveGaussReducedForms D` is having discriminant `D`, being Gauss reduced,
and being primitive. -/
@[simp] theorem mem_primitiveGaussReducedForms {D : ℤ} {f : BinaryQuadraticForm ℤ} :
    f ∈ primitiveGaussReducedForms D ↔
      f.discrim = D ∧ f.IsGaussReduced ∧ f.IsPrimitive := by
  rw [primitiveGaussReducedForms, mem_filter, mem_gaussReducedForms, isPrimitive_iff, content_def,
    and_assoc]

/-- `primitiveGaussReducedForms D` is a subset of `gaussReducedForms D`. -/
theorem primitiveGaussReducedForms_subset_gaussReducedForms (D : ℤ) :
    primitiveGaussReducedForms D ⊆ gaussReducedForms D :=
  filter_subset _ _

/-- Every primitive form of positive nonsquare discriminant `D` is properly equivalent to a
primitive Gauss reduced form of discriminant `D`. -/
theorem exists_smul_mem_primitiveGaussReducedForms {f : BinaryQuadraticForm ℤ}
    (hpos : 0 < f.discrim) (hD : ¬ IsSquare f.discrim) (hp : f.IsPrimitive) :
    ∃ γ : SL(2, ℤ), γ • f ∈ primitiveGaussReducedForms f.discrim := by
  obtain ⟨γ, hγ⟩ := exists_smul_mem_gaussReducedForms f hpos hD
  obtain ⟨hdisc, hred⟩ := mem_gaussReducedForms.mp hγ
  exact ⟨γ, mem_primitiveGaussReducedForms.mpr ⟨hdisc, hred, (isPrimitive_smul_iff f γ).mpr hp⟩⟩

/-- For nonsquare discriminant `D`, the Gauss reduction step as a permutation of the finite set
`primitiveGaussReducedForms D`. -/
noncomputable def primitiveReductionPerm (D : ℤ) [Fact (¬ IsSquare D)] :
    Equiv.Perm (primitiveGaussReducedForms D) :=
  Equiv.ofBijective
    (fun f ↦ ⟨f.1.reductionStep, by
      obtain ⟨hD, hf, hp⟩ := mem_primitiveGaussReducedForms.mp f.2
      exact mem_primitiveGaussReducedForms.mpr
        ⟨by rw [discrim_reductionStep, hD], hf.reductionStep (by rw [hD]; exact Fact.out),
          (isPrimitive_reductionStep_iff f.1).mpr hp⟩⟩)
    (Finite.injective_iff_bijective.mp fun f g h ↦ by
      obtain ⟨hDf, hf, -⟩ := mem_primitiveGaussReducedForms.mp f.2
      obtain ⟨hDg, hg, -⟩ := mem_primitiveGaussReducedForms.mp g.2
      exact Subtype.ext <|
        reductionStep_injOn ⟨hf, by rw [hDf]; exact Fact.out⟩ ⟨hg, by rw [hDg]; exact Fact.out⟩
          (congrArg Subtype.val h))

/-- `primitiveReductionPerm D` acts on underlying forms via `reductionStep`. -/
@[simp] theorem coe_primitiveReductionPerm_apply {D : ℤ} [Fact (¬ IsSquare D)]
    (f : primitiveGaussReducedForms D) :
    (primitiveReductionPerm D f : BinaryQuadraticForm ℤ) =
      (f : BinaryQuadraticForm ℤ).reductionStep := by
  simp only [primitiveReductionPerm, Equiv.ofBijective_apply]

/-- Iterating `primitiveReductionPerm D` `n` times acts via `reductionStep^[n]`. -/
@[simp] theorem coe_primitiveReductionPerm_pow_apply {D : ℤ} [Fact (¬ IsSquare D)] (n : ℕ)
    (f : primitiveGaussReducedForms D) :
    ((primitiveReductionPerm D ^ n) f : BinaryQuadraticForm ℤ) =
      (reductionStep^[n]) (f : BinaryQuadraticForm ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, coe_primitiveReductionPerm_apply, ih,
      Function.iterate_succ_apply']

private theorem coe_reductionPerm_pow_apply {D : ℤ} [Fact (¬ IsSquare D)] (n : ℕ)
    (f : gaussReducedForms D) :
    ((reductionPerm D ^ n) f : BinaryQuadraticForm ℤ) =
      (reductionStep^[n]) (f : BinaryQuadraticForm ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, coe_reductionPerm_apply, ih,
      Function.iterate_succ_apply']

/-- Two primitive Gauss reduced forms lie in the same cycle of `primitiveReductionPerm D` if and
only if an iterate of `reductionStep` sends one to the other. -/
theorem sameCycle_primitiveReductionPerm_iff_exists_iterate {D : ℤ} [Fact (¬ IsSquare D)]
    {f g : primitiveGaussReducedForms D} :
    (primitiveReductionPerm D).SameCycle f g ↔
      ∃ n : ℕ, (reductionStep^[n]) (f : BinaryQuadraticForm ℤ) = g := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    exact ⟨n, (coe_primitiveReductionPerm_pow_apply n f).symm⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, Subtype.ext ?_⟩
    rw [zpow_natCast, coe_primitiveReductionPerm_pow_apply, hn]

/-- Two primitive Gauss reduced forms of nonsquare discriminant `D` are properly equivalent under
`SL(2, ℤ)` if and only if they lie in the same cycle of `primitiveReductionPerm D`. -/
theorem exists_smul_eq_iff_sameCycle_primitiveReductionPerm {D : ℤ} [Fact (¬ IsSquare D)]
    {f g : primitiveGaussReducedForms D} :
    (∃ γ : SL(2, ℤ), γ • (f : BinaryQuadraticForm ℤ) = g) ↔
      (primitiveReductionPerm D).SameCycle f g := by
  let f' : gaussReducedForms D :=
    ⟨f.1, primitiveGaussReducedForms_subset_gaussReducedForms D f.2⟩
  let g' : gaussReducedForms D :=
    ⟨g.1, primitiveGaussReducedForms_subset_gaussReducedForms D g.2⟩
  change (∃ γ : SL(2, ℤ), γ • (f' : BinaryQuadraticForm ℤ) = g') ↔ _
  rw [exists_smul_eq_iff_sameCycle_reductionPerm,
    sameCycle_primitiveReductionPerm_iff_exists_iterate]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    exact ⟨n, by simpa [coe_reductionPerm_pow_apply] using congrArg Subtype.val hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, Subtype.ext <| by simpa [zpow_natCast, coe_reductionPerm_pow_apply] using hn⟩

/-- Cycle equivalence setoid on `primitiveGaussReducedForms D` induced by
`(primitiveReductionPerm D).SameCycle`. -/
noncomputable def primitiveGaussCycleSetoid (D : ℤ) [Fact (¬ IsSquare D)] :
    Setoid (primitiveGaussReducedForms D) where
  r := (primitiveReductionPerm D).SameCycle
  iseqv := ⟨fun _ ↦ Equiv.Perm.SameCycle.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Two primitive Gauss reduced forms are related by `primitiveGaussCycleSetoid D` iff they lie in
the same cycle of `primitiveReductionPerm D`. -/
@[simp] theorem primitiveGaussCycleSetoid_rel {D : ℤ} [Fact (¬ IsSquare D)]
    (f g : primitiveGaussReducedForms D) :
    (primitiveGaussCycleSetoid D).r f g ↔ (primitiveReductionPerm D).SameCycle f g := by
  rfl

/-- Inclusion of `primitiveGaussReducedForms D` into the `SL(2, ℤ)`-subaction `primitiveForms D`. -/
def toPrimitiveForms {D : ℤ} (f : primitiveGaussReducedForms D) : primitiveForms D :=
  ⟨f.1, (mem_primitiveForms D f.1).mpr
    ⟨(mem_primitiveGaussReducedForms.mp f.2).1, (mem_primitiveGaussReducedForms.mp f.2).2.2⟩⟩

/-- Coercing `toPrimitiveForms f` back to `BinaryQuadraticForm ℤ` recovers `f`. -/
@[simp] theorem coe_toPrimitiveForms {D : ℤ} (f : primitiveGaussReducedForms D) :
    (toPrimitiveForms f : BinaryQuadraticForm ℤ) = f := by
  rfl

/-- **Bijection between cycles of primitive Gauss reduced forms and proper equivalence classes**:
for positive nonsquare discriminant `D`, the cycle quotient of `primitiveGaussReducedForms D` is
naturally in bijection with `MulAction.orbitRel.Quotient SL(2, ℤ) (primitiveForms D)`. -/
noncomputable def primitiveGaussCycleEquivProperClass (D : ℤ) [Fact (¬ IsSquare D)]
    (hpos : 0 < D) :
    Quotient (primitiveGaussCycleSetoid D) ≃
      MulAction.orbitRel.Quotient SL(2, ℤ) (primitiveForms D) :=
  Equiv.ofBijective
    (Quotient.lift (fun f ↦ Quotient.mk'' (toPrimitiveForms f)) fun f g h ↦ by
      obtain ⟨γ, hγ⟩ := exists_smul_eq_iff_sameCycle_primitiveReductionPerm.mpr h
      exact Quotient.sound ⟨γ⁻¹, Subtype.ext <| by simp [← hγ]⟩)
    ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun f g h ↦ by
      apply Quotient.sound
      change (primitiveReductionPerm D).SameCycle f g
      rw [← exists_smul_eq_iff_sameCycle_primitiveReductionPerm]
      obtain ⟨γ, hγ⟩ := Quotient.exact h
      have hγ' : γ • (g : BinaryQuadraticForm ℤ) = f := by simpa using congrArg Subtype.val hγ
      exact ⟨γ⁻¹, by rw [← hγ', inv_smul_smul]⟩,
      fun q ↦ Quotient.inductionOn q fun f₀ ↦ by
        obtain ⟨hf₀D, hf₀p⟩ := (mem_primitiveForms D f₀.1).mp f₀.2
        obtain ⟨γ, hγ⟩ := exists_smul_mem_primitiveGaussReducedForms
          (by rw [hf₀D]; exact hpos) (by rw [hf₀D]; exact Fact.out) hf₀p
        rw [hf₀D] at hγ
        exact ⟨Quotient.mk (primitiveGaussCycleSetoid D) ⟨γ • f₀.1, hγ⟩,
          Quotient.sound ⟨γ, Subtype.ext <| by simp⟩⟩⟩

/-- `primitiveGaussCycleEquivProperClass` sends the cycle class of `f` to the `SL(2, ℤ)`-orbit of
`toPrimitiveForms f`. -/
@[simp] theorem primitiveGaussCycleEquivProperClass_mk {D : ℤ} [Fact (¬ IsSquare D)]
    (hpos : 0 < D) (f : primitiveGaussReducedForms D) :
    primitiveGaussCycleEquivProperClass D hpos (Quotient.mk (primitiveGaussCycleSetoid D) f) =
      Quotient.mk'' (toPrimitiveForms f) := by rfl

/-- **Bijection between cycles of primitive Gauss reduced forms and the narrow Picard group**:
for `D > 0` nonsquare with `D ≡ 0, 1 (mod 4)`, cycles of `primitiveReductionPerm D` are in
bijection with `NarrowPic` of the quadratic order of discriminant `D`. -/
noncomputable def primitiveGaussCycleEquivNarrowPic (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] (hpos : 0 < D) :
    Quotient (primitiveGaussCycleSetoid D) ≃
      GlobalNumberFields.NarrowPic (QuadraticOrder.numberFieldOrder D hD) :=
  (primitiveGaussCycleEquivProperClass D hpos).trans (properClassEquivNarrowPic D hD hpos)

/-- Definitional evaluation of `primitiveGaussCycleEquivNarrowPic` via `properClassEquivNarrowPic`.
-/
@[simp] theorem primitiveGaussCycleEquivNarrowPic_apply {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] (hpos : 0 < D) (q : Quotient (primitiveGaussCycleSetoid D)) :
    primitiveGaussCycleEquivNarrowPic D hD hpos q =
      properClassEquivNarrowPic D hD hpos (primitiveGaussCycleEquivProperClass D hpos q) := by rfl

/-- Given a finite transversal `reps : Finset (primitiveGaussReducedForms D)` of the cycles of
`primitiveReductionPerm D`, the number of proper equivalence classes of primitive forms of
discriminant `D` equals `reps.card`. -/
theorem natCard_properClass_eq_of_finset_reps {D : ℤ} [Fact (¬ IsSquare D)] (hpos : 0 < D)
    (reps : Finset (primitiveGaussReducedForms D))
    (hcov : ∀ f : primitiveGaussReducedForms D, ∃ r ∈ reps,
      (primitiveReductionPerm D).SameCycle r f)
    (hdisj : (reps : Set (primitiveGaussReducedForms D)).Pairwise fun r₁ r₂ ↦
      ¬ (primitiveReductionPerm D).SameCycle r₁ r₂) :
    Nat.card (MulAction.orbitRel.Quotient SL(2, ℤ) (primitiveForms D)) = reps.card := by
  have heq : Quotient (primitiveGaussCycleSetoid D) ≃ reps :=
    (Equiv.ofBijective (fun r : reps ↦ Quotient.mk (primitiveGaussCycleSetoid D) r.1)
      ⟨fun r₁ r₂ h ↦ by
        by_contra hne
        exact hdisj r₁.2 r₂.2 (Subtype.coe_ne_coe.mpr hne) (Quotient.exact h),
       fun q ↦ Quotient.inductionOn q fun f ↦ by
        obtain ⟨r, hr, hrf⟩ := hcov f; exact ⟨⟨r, hr⟩, Quotient.sound hrf⟩⟩).symm
  rw [← Nat.card_congr (primitiveGaussCycleEquivProperClass D hpos), Nat.card_congr heq,
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Finite-certificate formula for the number of proper classes of primitive forms of positive
nonsquare discriminant `D` from a `Finset` of cycle representatives under `reductionStep`. -/
theorem natCard_properClass_eq_of_cycles {D : ℤ} [Fact (¬ IsSquare D)] (hpos : 0 < D)
    (reps : Finset (BinaryQuadraticForm ℤ))
    (hsub : reps ⊆ primitiveGaussReducedForms D)
    (hcov : ∀ f ∈ primitiveGaussReducedForms D, ∃ r ∈ reps, ∃ n : ℕ, (reductionStep^[n]) r = f)
    (hdisj : (reps : Set (BinaryQuadraticForm ℤ)).Pairwise fun r₁ r₂ ↦
      ∀ n : ℕ, (reductionStep^[n]) r₁ ≠ r₂) :
    Nat.card (MulAction.orbitRel.Quotient SL(2, ℤ) (primitiveForms D)) = reps.card := by
  classical
  let reps' : Finset (primitiveGaussReducedForms D) := reps.attach.map
    ⟨fun r ↦ ⟨r.1, hsub r.2⟩, fun r₁ r₂ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  rw [← (by simp [reps'] : reps'.card = reps.card)]
  refine natCard_properClass_eq_of_finset_reps hpos reps' (fun f ↦ ?_) (fun r₁ hr₁ r₂ hr₂ hne ↦ ?_)
  · obtain ⟨r, hr, n, hn⟩ := hcov f.1 f.2
    refine ⟨⟨r, hsub hr⟩, ?_, sameCycle_primitiveReductionPerm_iff_exists_iterate.mpr ⟨n, hn⟩⟩
    simp only [reps', mem_map, mem_attach, true_and]; exact ⟨⟨r, hr⟩, rfl⟩
  · simp only [mem_coe, reps', mem_map, mem_attach, true_and] at hr₁ hr₂
    obtain ⟨⟨a₁, ha₁⟩, rfl⟩ := hr₁; obtain ⟨⟨a₂, ha₂⟩, rfl⟩ := hr₂
    rw [sameCycle_primitiveReductionPerm_iff_exists_iterate]
    rintro ⟨n, hn⟩; exact hdisj ha₁ ha₂ (fun h ↦ hne (Subtype.ext h)) n hn

/-- Finite-certificate formula for the narrow class number of the quadratic order of positive
nonsquare discriminant `D ≡ 0, 1 (mod 4)` from a `Finset` of Gauss cycle representatives. -/
theorem natCard_narrowPic_eq_of_cycles {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] (hpos : 0 < D) (reps : Finset (BinaryQuadraticForm ℤ))
    (hsub : reps ⊆ primitiveGaussReducedForms D)
    (hcov : ∀ f ∈ primitiveGaussReducedForms D, ∃ r ∈ reps, ∃ n : ℕ, (reductionStep^[n]) r = f)
    (hdisj : (reps : Set (BinaryQuadraticForm ℤ)).Pairwise fun r₁ r₂ ↦
      ∀ n : ℕ, (reductionStep^[n]) r₁ ≠ r₂) :
    Nat.card (GlobalNumberFields.NarrowPic (QuadraticOrder.numberFieldOrder D hD)) = reps.card := by
  rw [← Nat.card_congr (properClassEquivNarrowPic D hD hpos),
    natCard_properClass_eq_of_cycles hpos reps hsub hcov hdisj]

/-- Explicit computable Gauss reduction step at a given discriminant `D`, avoiding repeated
recomputation of `f.discrim`. Agrees with `f.reductionStep` whenever `f.discrim = D`. -/
@[expose] def reductionStepExplicit (D : ℤ) (f : BinaryQuadraticForm ℤ) :
    BinaryQuadraticForm ℤ :=
  ⟨f.c, Int.sqrt D - (Int.sqrt D + f.b) % (2 * f.c),
    f.c * ((Int.sqrt D + f.b) / (2 * f.c)) ^ 2 -
      f.b * ((Int.sqrt D + f.b) / (2 * f.c)) + f.a⟩

/-- Definitional formula for `reductionStepExplicit`. -/
theorem reductionStepExplicit_def (D : ℤ) (f : BinaryQuadraticForm ℤ) :
    reductionStepExplicit D f =
      ⟨f.c, Int.sqrt D - (Int.sqrt D + f.b) % (2 * f.c),
        f.c * ((Int.sqrt D + f.b) / (2 * f.c)) ^ 2 -
          f.b * ((Int.sqrt D + f.b) / (2 * f.c)) + f.a⟩ := rfl

/-- On any form of discriminant `D`, `reductionStepExplicit D f` equals `f.reductionStep`. -/
@[simp] theorem reductionStepExplicit_eq_reductionStep {D : ℤ} {f : BinaryQuadraticForm ℤ}
    (hD : f.discrim = D) : reductionStepExplicit D f = f.reductionStep := by
  ext <;> simp [reductionStepExplicit_def, reductionStep_a, reductionStep_b, reductionStep_c, hD]

private theorem discrim_reductionStep_iterate (f : BinaryQuadraticForm ℤ) (n : ℕ) :
    ((reductionStep^[n]) f).discrim = f.discrim := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', discrim_reductionStep, ih]

/-- Iterating `reductionStepExplicit D` agrees with iterating `reductionStep` on any form of
discriminant `D`. -/
theorem reductionStepExplicit_iterate_eq {D : ℤ} {f : BinaryQuadraticForm ℤ}
    (hD : f.discrim = D) (n : ℕ) :
    (reductionStepExplicit D)^[n] f = (reductionStep^[n]) f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      reductionStepExplicit_eq_reductionStep ((discrim_reductionStep_iterate f n).trans hD)]

/-- Computable Boolean test for membership in `primitiveGaussReducedForms D`. -/
@[expose] def isPrimitiveGaussReducedBool (D : ℤ) (f : BinaryQuadraticForm ℤ) : Bool :=
  (f.b ^ 2 - 4 * f.a * f.c == D) && decide (f.a * f.c < 0) && decide (|f.a + f.c| < f.b) &&
    (Int.gcd f.a (Int.gcd f.b f.c) == 1)

/-- Definitional formula for `isPrimitiveGaussReducedBool`. -/
theorem isPrimitiveGaussReducedBool_def (D : ℤ) (f : BinaryQuadraticForm ℤ) :
    isPrimitiveGaussReducedBool D f =
      ((f.b ^ 2 - 4 * f.a * f.c == D) && decide (f.a * f.c < 0) &&
        decide (|f.a + f.c| < f.b) && (Int.gcd f.a (Int.gcd f.b f.c) == 1)) := rfl

/-- `isPrimitiveGaussReducedBool D f` returns `true` iff `f ∈ primitiveGaussReducedForms D`. -/
@[simp] theorem isPrimitiveGaussReducedBool_eq_true_iff {D : ℤ} {f : BinaryQuadraticForm ℤ} :
    isPrimitiveGaussReducedBool D f = true ↔ f ∈ primitiveGaussReducedForms D := by
  simp [isPrimitiveGaussReducedBool_def, mem_primitiveGaussReducedForms, discrim_def, discrim,
    isGaussReduced_iff, isPrimitive_iff, content_def, and_assoc]

/-- Computable `Finset` characterization of `primitiveGaussReducedForms D` over the grid
`(a, b) ∈ [-⌊√D⌋, ⌊√D⌋] × [1, ⌊√D⌋]` with `c = (b² - D) / (4 a)`. -/
theorem primitiveGaussReducedForms_eq_filter_map (D : ℤ) :
    primitiveGaussReducedForms D =
      {f ∈ (Icc (-Int.sqrt D) (Int.sqrt D) ×ˢ Icc 1 (Int.sqrt D)).map
          ⟨fun p : ℤ × ℤ ↦ (⟨p.1, p.2, (p.2 ^ 2 - D) / (4 * p.1)⟩ : BinaryQuadraticForm ℤ),
            fun p₁ p₂ h ↦ Prod.ext (congrArg BinaryQuadraticForm.a h : p₁.1 = p₂.1)
              (congrArg BinaryQuadraticForm.b h : p₁.2 = p₂.2)⟩ |
        isPrimitiveGaussReducedBool D f} := by
  ext f; simp only [mem_filter, isPrimitiveGaussReducedBool_eq_true_iff]
  refine ⟨fun hf ↦ ⟨?_, hf⟩, fun h ↦ h.2⟩
  obtain ⟨hd, hred, -⟩ := mem_primitiveGaussReducedForms.mp hf; subst hd
  have hb := hred.b_pos
  have hsq := hred.sq_abs_add_abs_lt
  have hb' := (isGaussReduced_iff_sq_lt.mp hred).2.1
  have hD₀ := hred.discrim_pos.le
  have ha_le : |f.a| ≤ Int.sqrt f.discrim := (Int.abs_le_sqrt hD₀).mpr
    (by have := sq_abs f.a; have := abs_nonneg f.a; have := abs_nonneg f.c; nlinarith)
  have hb_le : f.b ≤ Int.sqrt f.discrim :=
    (le_abs_self _).trans ((Int.abs_le_sqrt hD₀).mpr (by nlinarith))
  have ha0 : 4 * f.a ≠ 0 :=
    mul_ne_zero (by norm_num) (left_ne_zero_of_mul (isGaussReduced_iff.mp hred).1.ne)
  have hc_eq : (f.b ^ 2 - f.discrim) / (4 * f.a) = f.c := by
    rw [show f.b ^ 2 - f.discrim = 4 * f.a * f.c by rw [discrim_def, discrim]; ring,
      Int.mul_ediv_cancel_left _ ha0]
  rw [mem_map]
  exact ⟨(f.a, f.b), mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp ha_le), mem_Icc.mpr ⟨hb, hb_le⟩⟩,
    BinaryQuadraticForm.ext rfl rfl hc_eq⟩

/-! ### Concrete Cycle Computations at Discriminants 5 and 12 -/

private theorem not_isSquare_five : ¬ IsSquare (5 : ℤ) := by
  rintro ⟨n, hn⟩
  have : -2 ≤ n ∧ n ≤ 2 := ⟨by by_contra h; nlinarith, by by_contra h; nlinarith⟩
  rcases this with ⟨hlo, hhi⟩; interval_cases n <;> omega

private theorem not_isSquare_twelve : ¬ IsSquare (12 : ℤ) := by
  rintro ⟨n, hn⟩
  have : -3 ≤ n ∧ n ≤ 3 := ⟨by by_contra h; nlinarith, by by_contra h; nlinarith⟩
  rcases this with ⟨hlo, hhi⟩; interval_cases n <;> omega

local instance instFactNotIsSquareFive : Fact (¬ IsSquare (5 : ℤ)) := ⟨not_isSquare_five⟩

local instance instFactNotIsSquareTwelve : Fact (¬ IsSquare (12 : ℤ)) := ⟨not_isSquare_twelve⟩

private theorem iterate_mem_of_closed {C : Set (BinaryQuadraticForm ℤ)}
    (hC : ∀ f ∈ C, f.reductionStep ∈ C) {f : BinaryQuadraticForm ℤ} (hf : f ∈ C) (n : ℕ) :
    (reductionStep^[n]) f ∈ C := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact hC _ ih

/-- The primitive Gauss reduced forms of discriminant `5` are `(1, 1, -1)` and `(-1, 1, 1)`. -/
theorem primitiveGaussReducedForms_five :
    primitiveGaussReducedForms 5 = {⟨1, 1, -1⟩, ⟨-1, 1, 1⟩} := by
  have hs : Int.sqrt 5 = 2 :=
    congrArg Nat.cast (Nat.eq_sqrt.mpr (by norm_num) : 2 = Nat.sqrt 5).symm
  ext f; rw [mem_insert, mem_singleton]; constructor
  · intro hf
    obtain ⟨hd, hred, -⟩ := mem_primitiveGaussReducedForms.mp hf
    obtain ⟨hb₁, hb₂, hb₃⟩ := (isGaussReduced_iff_le_sqrt (hd ▸ not_isSquare_five)).mp hred
    have hb_pos := hred.b_pos
    rw [hd, hs] at hb₁ hb₂ hb₃; rw [discrim_def, discrim] at hd
    have hb_eq : f.b = 1 := by
      interval_cases f.b
      · rfl
      · exfalso; have : 4 * (f.a * f.c) = -1 := by linarith
        omega
    rw [hb_eq] at hd hb₂ hb₃
    have hac : f.a * f.c = -1 := by linarith
    obtain ⟨a, b, c⟩ := f; dsimp only at hb_eq hac hb₃; subst hb_eq
    have hlo : -2 ≤ a := by linarith [le_abs_self (-a), abs_neg a]
    have hhi : a ≤ 2 := by linarith [le_abs_self a]
    interval_cases a
    · exfalso; omega
    · right; exact BinaryQuadraticForm.ext rfl rfl (show c = 1 by omega)
    · exfalso; omega
    · left; exact BinaryQuadraticForm.ext rfl rfl (show c = -1 by omega)
    · exfalso; omega
  · rintro (rfl | rfl) <;> exact isPrimitiveGaussReducedBool_eq_true_iff.mp (by decide)

/-- The quadratic order of discriminant `5` has narrow class number `1` (a single primitive Gauss
cycle of length `2`). -/
theorem natCard_narrowPic_five :
    Nat.card (GlobalNumberFields.NarrowPic (QuadraticOrder.numberFieldOrder 5 (Or.inr rfl))) =
      1 := by
  have hs : Nat.sqrt 5 = 2 := (Nat.eq_sqrt.mpr (by norm_num)).symm
  have hstep : (⟨1, 1, -1⟩ : BinaryQuadraticForm ℤ).reductionStep = ⟨-1, 1, 1⟩ := by
    ext <;> simp [discrim_def, discrim, hs]
  refine (natCard_narrowPic_eq_of_cycles (Or.inr rfl) (by norm_num) {⟨1, 1, -1⟩} ?_ ?_ ?_).trans
    (card_singleton _)
  · rw [singleton_subset_iff, primitiveGaussReducedForms_five]; simp
  · intro f hf; rw [primitiveGaussReducedForms_five, mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact ⟨⟨1, 1, -1⟩, mem_singleton_self _, 0, rfl⟩
    · exact ⟨⟨1, 1, -1⟩, mem_singleton_self _, 1, hstep⟩
  · simp

/-- The primitive Gauss reduced forms of discriminant `12` are `(1, 2, -2)`, `(-2, 2, 1)`,
`(-1, 2, 2)`, and `(2, 2, -1)`. -/
theorem primitiveGaussReducedForms_twelve :
    primitiveGaussReducedForms 12 = {⟨1, 2, -2⟩, ⟨-2, 2, 1⟩, ⟨-1, 2, 2⟩, ⟨2, 2, -1⟩} := by
  have hs : Int.sqrt 12 = 3 :=
    congrArg Nat.cast (Nat.eq_sqrt.mpr (by norm_num) : 3 = Nat.sqrt 12).symm
  ext f; simp only [mem_insert, mem_singleton]; constructor
  · intro hf
    obtain ⟨hd, hred, -⟩ := mem_primitiveGaussReducedForms.mp hf
    obtain ⟨hb₁, hb₂, hb₃⟩ := (isGaussReduced_iff_le_sqrt (hd ▸ not_isSquare_twelve)).mp hred
    have hb_pos := hred.b_pos
    rw [hd, hs] at hb₁ hb₂ hb₃; rw [discrim_def, discrim] at hd
    have hb_eq : f.b = 2 := by
      interval_cases f.b
      · exfalso; have : 4 * (f.a * f.c) = -11 := by linarith
        omega
      · rfl
      · exfalso; have : 4 * (f.a * f.c) = -3 := by linarith
        omega
    rw [hb_eq] at hd hb₂ hb₃
    have hac : f.a * f.c = -2 := by linarith
    obtain ⟨a, b, c⟩ := f; dsimp only at hb_eq hac hb₃; subst hb_eq
    have hlo : -2 ≤ a := by linarith [le_abs_self (-a), abs_neg a]
    have hhi : a ≤ 2 := by linarith [le_abs_self a]
    interval_cases a
    · right; left; exact BinaryQuadraticForm.ext rfl rfl (show c = 1 by omega)
    · right; right; left; exact BinaryQuadraticForm.ext rfl rfl (show c = 2 by omega)
    · exfalso; omega
    · left; exact BinaryQuadraticForm.ext rfl rfl (show c = -2 by omega)
    · right; right; right; exact BinaryQuadraticForm.ext rfl rfl (show c = -1 by omega)
  · rintro (rfl | rfl | rfl | rfl) <;>
      exact isPrimitiveGaussReducedBool_eq_true_iff.mp (by decide)

/-- The quadratic order of discriminant `12` has narrow class number `2` (two primitive Gauss
cycles of length `2`). -/
theorem natCard_narrowPic_twelve :
    Nat.card (GlobalNumberFields.NarrowPic (QuadraticOrder.numberFieldOrder 12 (Or.inl rfl))) =
      2 := by
  have hs : Nat.sqrt 12 = 3 := (Nat.eq_sqrt.mpr (by norm_num)).symm
  have hstep₁ : (⟨1, 2, -2⟩ : BinaryQuadraticForm ℤ).reductionStep = ⟨-2, 2, 1⟩ := by
    ext <;> simp [discrim_def, discrim, hs]
  have hstep₂ : (⟨-2, 2, 1⟩ : BinaryQuadraticForm ℤ).reductionStep = ⟨1, 2, -2⟩ := by
    ext <;> simp [discrim_def, discrim, hs]
  have hstep₃ : (⟨-1, 2, 2⟩ : BinaryQuadraticForm ℤ).reductionStep = ⟨2, 2, -1⟩ := by
    ext <;> simp [discrim_def, discrim, hs]
  have hstep₄ : (⟨2, 2, -1⟩ : BinaryQuadraticForm ℤ).reductionStep = ⟨-1, 2, 2⟩ := by
    ext <;> simp [discrim_def, discrim, hs]
  have hC₁ : ∀ f ∈ ({⟨1, 2, -2⟩, ⟨-2, 2, 1⟩} : Set (BinaryQuadraticForm ℤ)),
      f.reductionStep ∈ ({⟨1, 2, -2⟩, ⟨-2, 2, 1⟩} : Set (BinaryQuadraticForm ℤ)) := by
    rintro f (rfl | rfl); exacts [Or.inr hstep₁, Or.inl hstep₂]
  have hC₂ : ∀ f ∈ ({⟨-1, 2, 2⟩, ⟨2, 2, -1⟩} : Set (BinaryQuadraticForm ℤ)),
      f.reductionStep ∈ ({⟨-1, 2, 2⟩, ⟨2, 2, -1⟩} : Set (BinaryQuadraticForm ℤ)) := by
    rintro f (rfl | rfl); exacts [Or.inr hstep₃, Or.inl hstep₄]
  refine (natCard_narrowPic_eq_of_cycles (Or.inl rfl) (by norm_num)
    {⟨1, 2, -2⟩, ⟨-1, 2, 2⟩} ?_ ?_ ?_).trans
      (card_pair fun h ↦ by have := congrArg BinaryQuadraticForm.a h; norm_num at this)
  · intro f hf; rw [primitiveGaussReducedForms_twelve]
    simp only [mem_insert, mem_singleton] at hf ⊢
    rcases hf with rfl | rfl; exacts [Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))]
  · intro f hf; rw [primitiveGaussReducedForms_twelve] at hf
    simp only [mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨⟨1, 2, -2⟩, by simp, 0, rfl⟩
    · exact ⟨⟨1, 2, -2⟩, by simp, 1, hstep₁⟩
    · exact ⟨⟨-1, 2, 2⟩, by simp, 0, rfl⟩
    · exact ⟨⟨-1, 2, 2⟩, by simp, 1, hstep₃⟩
  · intro r₁ hr₁ r₂ hr₂ hne n heq
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hr₁ hr₂
    rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl
    · exact hne rfl
    · have hmem := heq ▸ iterate_mem_of_closed hC₁ (Or.inl rfl) n
      rcases hmem with h | h <;> exact absurd (congrArg BinaryQuadraticForm.a h) (by norm_num)
    · have hmem := heq ▸ iterate_mem_of_closed hC₂ (Or.inl rfl) n
      rcases hmem with h | h <;> exact absurd (congrArg BinaryQuadraticForm.a h) (by norm_num)
    · exact hne rfl

end TauCeti.BinaryQuadraticForm
