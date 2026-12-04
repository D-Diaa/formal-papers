module

public import PaperLib.Analysis.PainleveI.Defs
public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.RootedMap.Basic
public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Mathlib.RingTheory.PowerSeries.Binomial

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Generating Series, Radical Identities, and Painlevé I / Bender–Canfield Constants

This module develops the formal generating-series theory of rooted orientable maps under
standard Lean axioms, including the formal map radical `√(1 - 12 * X)`, the algebraic
parameterizations in genera `0`, `1`, and `2`, Tutte's closed-form planar coefficient extraction,
the Garoufalidis–Lê–Mariño quadratic convolutional recurrence `orientableMapB`, and its
power-rescaling equivalence with the formal Painlevé I recurrence `ODE.painleveIAlpha` governing
the Bender–Canfield constants `orientableMapConst`:

1. **Genus generating series**: `PaperLib.RootedMap.rootedOrientableMapSeries g : ℚ⟦X⟧`
   packaging `PaperLib.RootedMap.rootedOrientableMapCount g n`, the formal square root
   `PaperLib.RootedMap.mapRadical : ℚ⟦X⟧ := PowerSeries.posSqrt (1 - 12 * X)`, the genus-`2`
   quartic numerator `PaperLib.RootedMap.genusTwoNumeratorPoly : Polynomial ℚ`, and the rational
   radical parameterizations `PaperLib.RootedMap.planarMapSeries`,
   `PaperLib.RootedMap.toroidalMapSeries`, and `PaperLib.RootedMap.genusTwoMapSeries`.
2. **Invertibility and clearing-denominator identities**: unit and low-degree characterizations of
   `mapRadical`, comparison with
   `PowerSeries.rescale (-12 : ℚ) (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ))`, unit denominators
   and cleared radical equations for `planarMapSeries`, `toroidalMapSeries`, `genusTwoMapSeries`,
   constant coefficients `1, 0, 0`, and Tutte's closed formula
   `PowerSeries.coeff n planarMapSeries = (2 * 3 ^ n * (2 * n)! : ℚ) / (n! * (n + 2)!)`.
3. **Map recurrence and Bender–Canfield constants**: `PaperLib.RootedMap.orientableMapB : ℕ → ℚ`
   (`b_0 = 1`, `b_{g+1} = (25 g^2 - 1) / 48 * b_g - (1 / 2) * ∑ m ∈ Icc 1 g, b_m * b_{g + 1 - m}`),
   `PaperLib.RootedMap.orientableMapConst (g : ℕ) : ℝ := -b_g / (2 ^ (g - 2) * Γ((5g - 1) / 2))`,
   explicit evaluations `b_0 = 1`, `b_1 = -1/48`, `b_2 = -49/4608`, the rescaling identity
   `orientableMapB g = -2 * (25 / 48) ^ g * ODE.painleveIAlpha g`, strict negativity
   `orientableMapB g < 0` for `g ≥ 1`, strict positivity `0 < orientableMapConst g`, and
   explicit constants `2 / √π`, `1 / 24`, and `7 / (4320 * √π)`.

## Main definitions

* `PaperLib.RootedMap.rootedOrientableMapSeries`: ordinary generating series of
  `PaperLib.RootedMap.rootedOrientableMapCount g n`.
* `PaperLib.RootedMap.mapRadical`: the formal square root `√(1 - 12 * X)` in `ℚ⟦X⟧`.
* `PaperLib.RootedMap.genusTwoNumeratorPoly`, `PaperLib.RootedMap.planarMapSeries`,
  `PaperLib.RootedMap.toroidalMapSeries`, `PaperLib.RootedMap.genusTwoMapSeries`: algebraic map
  series in genera `0`, `1`, and `2`.
* `PaperLib.RootedMap.orientableMapB`, `PaperLib.RootedMap.orientableMapConst`:
  Garoufalidis–Lê–Mariño map recurrence and Bender–Canfield constants.

## Main results

* `PaperLib.RootedMap.coeff_rootedOrientableMapSeries`,
  `PaperLib.RootedMap.constantCoeff_mapRadical`, `PaperLib.RootedMap.coeff_one_mapRadical`,
  `PaperLib.RootedMap.mapRadical_sq`, `PaperLib.RootedMap.isUnit_mapRadical`,
  `PaperLib.RootedMap.mapRadical_eq_rescale_binomialSeries`: unit and binomial properties of
  `mapRadical`.
* `PaperLib.RootedMap.planarMapDenom_mul_planarMapSeries`,
  `PaperLib.RootedMap.toroidalMapDenom_mul_toroidalMapSeries`,
  `PaperLib.RootedMap.genusTwoMapDenom_mul_genusTwoMapSeries`,
  `PaperLib.RootedMap.coeff_planarMapSeries`: cleared radical identities and Tutte's planar
  coefficient formula.
* `PaperLib.RootedMap.orientableMapB_eq_painleveIAlpha`,
  `PaperLib.RootedMap.orientableMapB_neg_of_pos`, `PaperLib.RootedMap.orientableMapConst_pos`,
  `PaperLib.RootedMap.orientableMapConst_zero`, `PaperLib.RootedMap.orientableMapConst_one`,
  `PaperLib.RootedMap.orientableMapConst_two`: Painlevé I scaling equivalence, sign
  definiteness, and low-genus Bender–Canfield constants.

## Implementation notes

Bibliographic annotations are in
`annotations/PaperLib/Combinatorics/SimpleGraph/RibbonGraph/RootedMap/GeneratingSeries.jsonl`.

## References

* W. T. Tutte, *A Census of Planar Maps*, Canad. J. Math. **15** (1963), 249–271,
  `doi:10.4153/cjm-1963-029-x`.
* E. A. Bender and E. R. Canfield, *The asymptotic number of rooted maps on a surface*,
  J. Combin. Theory Ser. A **43** (1986), no. 2, 244–257, `doi:10.1016/0097-3165(86)90065-8`.
* E. A. Bender, Z. Gao, and L. B. Richmond, *The map asymptotics constant $t_g$*, Electron. J.
  Combin. **15** (2008), no. 1, R51, `doi:10.37236/775`.
* S. Garoufalidis, *Analyticity of the free energy of a closed 3-manifold*, SIGMA **4** (2008),
  080, `doi:10.3842/sigma.2008.080`.
* S. K. Lando and A. K. Zvonkin, *Graphs on Surfaces and Their Applications*, Encyclopaedia Math.
  Sci. **141**, Springer, 2004, `doi:10.1007/978-3-540-38361-1`.
-/

public section

namespace PaperLib.RootedMap

open Finset
open scoped Nat PowerSeries

/-! ### 1. Genus Generating Series and Radical Parameterizations -/

section GeneratingSeries

/-- The genus-`g` rooted orientable map ordinary generating series
`G_g(X) = ∑_{n ≥ 0} T_g(n) X^n ∈ ℚ⟦X⟧`. -/
@[expose] noncomputable def rootedOrientableMapSeries (g : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (rootedOrientableMapCount g n : ℚ)

lemma rootedOrientableMapSeries_def (g : ℕ) :
    rootedOrientableMapSeries g = PowerSeries.mk fun n ↦ (rootedOrientableMapCount g n : ℚ) := rfl

/-- The `n`-th coefficient of `rootedOrientableMapSeries g` is `(rootedOrientableMapCount g n : ℚ)`.
-/
@[simp]
theorem coeff_rootedOrientableMapSeries (g n : ℕ) :
    PowerSeries.coeff n (rootedOrientableMapSeries g) = (rootedOrientableMapCount g n : ℚ) :=
  PowerSeries.coeff_mk n _

/-- The formal map radical `r(X) = √(1 - 12 X) ∈ ℚ⟦X⟧` with constant coefficient `1`. -/
@[expose] noncomputable def mapRadical : ℚ⟦X⟧ :=
  PowerSeries.posSqrt (1 - 12 * PowerSeries.X)

lemma mapRadical_def :
    mapRadical = PowerSeries.posSqrt (1 - 12 * PowerSeries.X) := rfl

private lemma constantCoeff_one_sub_twelve_X :
    PowerSeries.constantCoeff (1 - 12 * PowerSeries.X : ℚ⟦X⟧) = 1 := by
  simp

/-- The constant coefficient of `mapRadical` is `1`. -/
@[simp, grind =]
theorem constantCoeff_mapRadical : PowerSeries.constantCoeff mapRadical = 1 :=
  PowerSeries.constantCoeff_posSqrt _

/-- The degree-`0` coefficient of `mapRadical` is `1`. -/
@[simp]
theorem coeff_zero_mapRadical : PowerSeries.coeff 0 mapRadical = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_mapRadical]

/-- The linear coefficient of `mapRadical` is `-6`. -/
@[simp]
theorem coeff_one_mapRadical : PowerSeries.coeff 1 mapRadical = -6 := by
  rw [mapRadical_def, PowerSeries.coeff_one_posSqrt]
  have hc : PowerSeries.coeff 1 (1 - 12 * PowerSeries.X : ℚ⟦X⟧) = -12 := by
    simp [PowerSeries.coeff_one, PowerSeries.coeff_X]
  rw [hc]
  norm_num

/-- Fundamental quadratic identity `mapRadical ^ 2 = 1 - 12 * PowerSeries.X`. -/
theorem mapRadical_sq : mapRadical ^ 2 = 1 - 12 * PowerSeries.X :=
  PowerSeries.posSqrt_sq constantCoeff_one_sub_twelve_X

/-- `mapRadical` is a unit in `ℚ⟦X⟧`. -/
theorem isUnit_mapRadical : IsUnit mapRadical :=
  PowerSeries.isUnit_posSqrt _

/-- Identification of `mapRadical` with the rescaled binomial series
`PowerSeries.rescale (-12 : ℚ) (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ))`. -/
theorem mapRadical_eq_rescale_binomialSeries :
    mapRadical =
      PowerSeries.rescale (-12 : ℚ) (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) := by
  refine (PowerSeries.eq_posSqrt_of_sq_eq ?_ ?_).symm
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]
    simp [PowerSeries.binomialSeries_coeff]
  · have hbin : (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) ^ 2 = 1 + PowerSeries.X := by
      rw [sq, ← PowerSeries.binomialSeries_add,
        show (1 / 2 : ℚ) + 1 / 2 = ((1 : ℕ) : ℚ) by norm_num, PowerSeries.binomialSeries_nat,
        pow_one]
    have h := congrArg (PowerSeries.rescale (-12 : ℚ)) hbin
    rw [map_pow, map_add, map_one, PowerSeries.rescale_X,
      show PowerSeries.C (-12 : ℚ) = -(12 : ℚ⟦X⟧) by rw [map_neg, map_ofNat]] at h
    rw [h]
    ring

/-- The quartic polynomial `R(Y) = 49 Y^4 + 122 Y^3 + 225 Y^2 + 248 Y + 112 ∈ ℚ[Y]` appearing
in the genus-`2` generating series. -/
@[expose] noncomputable def genusTwoNumeratorPoly : Polynomial ℚ :=
  49 * Polynomial.X ^ 4 + 122 * Polynomial.X ^ 3 + 225 * Polynomial.X ^ 2 +
    248 * Polynomial.X + 112

lemma genusTwoNumeratorPoly_def :
    genusTwoNumeratorPoly =
      49 * Polynomial.X ^ 4 + 122 * Polynomial.X ^ 3 + 225 * Polynomial.X ^ 2 +
        248 * Polynomial.X + 112 := rfl

/-- Tutte's algebraic planar map series `G_0^{alg}(X) = 4(2r + 1) / (3(r + 1)^2)` in `ℚ⟦X⟧`. -/
@[expose] noncomputable def planarMapSeries : ℚ⟦X⟧ :=
  4 * (2 * mapRadical + 1) * (3 * (mapRadical + 1) ^ 2)⁻¹

lemma planarMapSeries_def :
    planarMapSeries = 4 * (2 * mapRadical + 1) * (3 * (mapRadical + 1) ^ 2)⁻¹ := rfl

/-- Arquès–Bender–Canfield's algebraic toroidal map series
`G_1^{alg}(X) = (r - 1)^2 / (12 r^2 (r + 2))` in `ℚ⟦X⟧`. -/
@[expose] noncomputable def toroidalMapSeries : ℚ⟦X⟧ :=
  (mapRadical - 1) ^ 2 * (12 * mapRadical ^ 2 * (mapRadical + 2))⁻¹

lemma toroidalMapSeries_def :
    toroidalMapSeries = (mapRadical - 1) ^ 2 * (12 * mapRadical ^ 2 * (mapRadical + 2))⁻¹ := rfl

/-- Bender–Canfield's algebraic genus-`2` map series
`G_2^{alg}(X) = (r - 1)^4 (r + 1)^2 R(r) / (2304 r^7 (r + 2)^4)` in `ℚ⟦X⟧`. -/
@[expose] noncomputable def genusTwoMapSeries : ℚ⟦X⟧ :=
  (mapRadical - 1) ^ 4 * (mapRadical + 1) ^ 2 *
    Polynomial.aeval mapRadical genusTwoNumeratorPoly *
    (2304 * mapRadical ^ 7 * (mapRadical + 2) ^ 4)⁻¹

lemma genusTwoMapSeries_def :
    genusTwoMapSeries =
      (mapRadical - 1) ^ 4 * (mapRadical + 1) ^ 2 *
        Polynomial.aeval mapRadical genusTwoNumeratorPoly *
        (2304 * mapRadical ^ 7 * (mapRadical + 2) ^ 4)⁻¹ := rfl

/-- Constant coefficient `12` of the planar denominator `3 * (mapRadical + 1) ^ 2`. -/
@[simp]
theorem constantCoeff_planarMapDenom :
    PowerSeries.constantCoeff (3 * (mapRadical + 1) ^ 2) = 12 := by
  simp only [map_mul, map_ofNat, map_pow, map_add, constantCoeff_mapRadical, map_one]
  norm_num

/-- Constant coefficient `36` of the toroidal denominator
`12 * mapRadical ^ 2 * (mapRadical + 2)`. -/
@[simp]
theorem constantCoeff_toroidalMapDenom :
    PowerSeries.constantCoeff (12 * mapRadical ^ 2 * (mapRadical + 2)) = 36 := by
  simp only [map_mul, map_ofNat, map_pow, map_add, constantCoeff_mapRadical]
  norm_num

/-- Constant coefficient `186624` of the genus-`2` denominator
`2304 * mapRadical ^ 7 * (mapRadical + 2) ^ 4`. -/
@[simp]
theorem constantCoeff_genusTwoMapDenom :
    PowerSeries.constantCoeff (2304 * mapRadical ^ 7 * (mapRadical + 2) ^ 4) = 186624 := by
  simp only [map_mul, map_ofNat, map_pow, map_add, constantCoeff_mapRadical]
  norm_num

/-- `3 * (mapRadical + 1) ^ 2` is a unit in `ℚ⟦X⟧`. -/
theorem isUnit_planarMapDenom : IsUnit (3 * (mapRadical + 1) ^ 2) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_planarMapDenom]; norm_num)

/-- `12 * mapRadical ^ 2 * (mapRadical + 2)` is a unit in `ℚ⟦X⟧`. -/
theorem isUnit_toroidalMapDenom : IsUnit (12 * mapRadical ^ 2 * (mapRadical + 2)) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_toroidalMapDenom]; norm_num)

/-- `2304 * mapRadical ^ 7 * (mapRadical + 2) ^ 4` is a unit in `ℚ⟦X⟧`. -/
theorem isUnit_genusTwoMapDenom : IsUnit (2304 * mapRadical ^ 7 * (mapRadical + 2) ^ 4) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_genusTwoMapDenom]; norm_num)

/-- Cleared radical identity
`3 * (mapRadical + 1) ^ 2 * planarMapSeries = 4 * (2 * mapRadical + 1)`. -/
theorem planarMapDenom_mul_planarMapSeries :
    3 * (mapRadical + 1) ^ 2 * planarMapSeries = 4 * (2 * mapRadical + 1) := by
  rw [planarMapSeries_def, mul_comm (3 * (mapRadical + 1) ^ 2), mul_assoc,
    PowerSeries.inv_mul_cancel _ (by rw [constantCoeff_planarMapDenom]; norm_num), mul_one]

/-- Cleared radical identity
`12 * mapRadical ^ 2 * (mapRadical + 2) * toroidalMapSeries = (mapRadical - 1) ^ 2`. -/
theorem toroidalMapDenom_mul_toroidalMapSeries :
    12 * mapRadical ^ 2 * (mapRadical + 2) * toroidalMapSeries = (mapRadical - 1) ^ 2 := by
  rw [toroidalMapSeries_def, mul_comm (12 * mapRadical ^ 2 * (mapRadical + 2)), mul_assoc,
    PowerSeries.inv_mul_cancel _ (by rw [constantCoeff_toroidalMapDenom]; norm_num), mul_one]

/-- Cleared radical identity
`2304 * mapRadical ^ 7 * (mapRadical + 2) ^ 4 * genusTwoMapSeries =`
`(mapRadical - 1) ^ 4 * (mapRadical + 1) ^ 2 * Polynomial.aeval mapRadical genusTwoNumeratorPoly`.
-/
theorem genusTwoMapDenom_mul_genusTwoMapSeries :
    2304 * mapRadical ^ 7 * (mapRadical + 2) ^ 4 * genusTwoMapSeries =
      (mapRadical - 1) ^ 4 * (mapRadical + 1) ^ 2 *
        Polynomial.aeval mapRadical genusTwoNumeratorPoly := by
  rw [genusTwoMapSeries_def, mul_comm (2304 * mapRadical ^ 7 * (mapRadical + 2) ^ 4), mul_assoc,
    PowerSeries.inv_mul_cancel _ (by rw [constantCoeff_genusTwoMapDenom]; norm_num), mul_one]

/-- The constant coefficient of `planarMapSeries` is `1`. -/
@[simp]
theorem constantCoeff_planarMapSeries : PowerSeries.constantCoeff planarMapSeries = 1 := by
  have h := congrArg PowerSeries.constantCoeff planarMapDenom_mul_planarMapSeries
  rw [map_mul, constantCoeff_planarMapDenom] at h
  simp only [map_mul, map_ofNat, map_add, constantCoeff_mapRadical, map_one] at h
  linarith

/-- The constant coefficient of `toroidalMapSeries` is `0`. -/
@[simp]
theorem constantCoeff_toroidalMapSeries : PowerSeries.constantCoeff toroidalMapSeries = 0 := by
  have h := congrArg PowerSeries.constantCoeff toroidalMapDenom_mul_toroidalMapSeries
  rw [map_mul, constantCoeff_toroidalMapDenom] at h
  simp only [map_pow, map_sub, constantCoeff_mapRadical, map_one, sub_self] at h
  linarith

/-- The constant coefficient of `genusTwoMapSeries` is `0`. -/
@[simp]
theorem constantCoeff_genusTwoMapSeries : PowerSeries.constantCoeff genusTwoMapSeries = 0 := by
  have h := congrArg PowerSeries.constantCoeff genusTwoMapDenom_mul_genusTwoMapSeries
  rw [map_mul, constantCoeff_genusTwoMapDenom] at h
  simp only [map_mul, map_pow, map_sub, constantCoeff_mapRadical, map_one, sub_self, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at h
  linarith

private lemma smeval_int_ratCast (p : Polynomial ℤ) (a : ℚ) :
    p.smeval a = Polynomial.eval a (p.map (Int.castRingHom ℚ)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.smeval_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | monomial n c => simp [Polynomial.smeval_monomial, zsmul_eq_mul]

private lemma ring_choose_succ (a : ℚ) (n : ℕ) :
    Ring.choose a (n + 1) = ((a - (n : ℚ)) / ((n : ℚ) + 1)) * Ring.choose a n := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, smul_eq_mul, smul_eq_mul,
    smeval_int_ratCast, smeval_int_ratCast, descPochhammer_succ_right,
    Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_natCast,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast,
    Nat.factorial_succ]
  push_cast
  field_simp

private lemma centralBinom_succ_rat (n : ℕ) :
    ((n + 1).centralBinom : ℚ) =
      2 * (2 * (n : ℚ) + 1) / ((n : ℚ) + 1) * (n.centralBinom : ℚ) := by
  have h := congrArg (Nat.cast (R := ℚ)) (Nat.succ_mul_centralBinom_succ n)
  push_cast at h
  have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  linarith

private lemma centralBinom_mul_fac_sq (n : ℕ) :
    n.centralBinom * Nat.factorial n * Nat.factorial n = Nat.factorial (2 * n) := by
  rw [Nat.centralBinom]
  simpa [Nat.two_mul, Nat.add_sub_cancel] using
    Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left n zero_lt_two)

private lemma factorial_add_two_eq (n : ℕ) :
    Nat.factorial (n + 2) = (n + 2) * (n + 1) * Nat.factorial n := by
  rw [show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  ring

private noncomputable def mapRadicalInv : ℚ⟦X⟧ :=
  PowerSeries.rescale (-12 : ℚ) (PowerSeries.binomialSeries ℚ (-1 / 2 : ℚ))

private lemma mapRadical_mul_mapRadicalInv : mapRadical * mapRadicalInv = 1 := by
  rw [mapRadical_eq_rescale_binomialSeries, mapRadicalInv, ← map_mul,
    ← PowerSeries.binomialSeries_add]
  have hhalf : (1 / 2 : ℚ) + (-1 / 2 : ℚ) = 0 := by norm_num
  rw [hhalf, PowerSeries.binomialSeries_zero, map_one]

private lemma coeff_mapRadicalInv (n : ℕ) :
    PowerSeries.coeff n mapRadicalInv = (3 : ℚ) ^ n * (n.centralBinom : ℚ) := by
  rw [mapRadicalInv, PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff,
    smul_eq_mul, mul_one]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ring_choose_succ,
      show (-12 : ℚ) ^ n * -12 *
          (((-1 / 2 : ℚ) - (n : ℚ)) / ((n : ℚ) + 1) * Ring.choose (-1 / 2 : ℚ) n) =
        (3 : ℚ) * (2 * (2 * (n : ℚ) + 1) / ((n : ℚ) + 1)) *
          ((-12 : ℚ) ^ n * Ring.choose (-1 / 2 : ℚ) n) by ring,
      ih, pow_succ, centralBinom_succ_rat n]
    ring

private lemma coeff_mapRadical_succ (n : ℕ) :
    PowerSeries.coeff (n + 1) mapRadical =
      PowerSeries.coeff (n + 1) mapRadicalInv - 12 * PowerSeries.coeff n mapRadicalInv := by
  have hr : mapRadical = (1 - 12 * PowerSeries.X) * mapRadicalInv := by
    calc mapRadical
      _ = mapRadical ^ 2 * mapRadicalInv := by
          rw [sq, mul_assoc, mapRadical_mul_mapRadicalInv, mul_one]
      _ = (1 - 12 * PowerSeries.X) * mapRadicalInv := by rw [mapRadical_sq]
  rw [hr, sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_succ_X_mul]

private lemma powerSeries_nat_ne_zero {n : ℕ} (hn : n ≠ 0) : (n : ℚ⟦X⟧) ≠ 0 := by
  intro h
  have hc := congrArg PowerSeries.constantCoeff h
  simp only [map_natCast, map_zero] at hc
  exact hn (Nat.cast_injective hc)

/-- **Tutte's closed-form planar coefficient identity**: for every `n : ℕ`,
`PowerSeries.coeff n planarMapSeries = (2 * 3 ^ n * (2 * n)! : ℚ) / (n! * (n + 2)!)`. -/
theorem coeff_planarMapSeries (n : ℕ) :
    PowerSeries.coeff n planarMapSeries =
      (2 * 3 ^ n * (2 * n).factorial : ℚ) / (n.factorial * (n + 2).factorial : ℚ) := by
  have h12X : (12 : ℚ⟦X⟧) * PowerSeries.X = 1 - mapRadical ^ 2 := by
    rw [mapRadical_sq]
    ring
  have hshift : 54 * PowerSeries.X ^ 2 * planarMapSeries =
      (1 - 12 * PowerSeries.X) * mapRadical - 1 + 18 * PowerSeries.X := by
    have h144 : (144 : ℚ⟦X⟧) * (3 * (mapRadical + 1) ^ 2 *
          (54 * PowerSeries.X ^ 2 * planarMapSeries)) =
        (144 : ℚ⟦X⟧) * (3 * (mapRadical + 1) ^ 2 *
          ((1 - 12 * PowerSeries.X) * mapRadical - 1 + 18 * PowerSeries.X)) := by
      calc (144 : ℚ⟦X⟧) * (3 * (mapRadical + 1) ^ 2 *
            (54 * PowerSeries.X ^ 2 * planarMapSeries))
        _ = 144 * (54 * PowerSeries.X ^ 2 * (3 * (mapRadical + 1) ^ 2 * planarMapSeries)) := by
            ring
        _ = 54 * (1 - mapRadical ^ 2) ^ 2 * (4 * (2 * mapRadical + 1)) := by
            rw [planarMapDenom_mul_planarMapSeries, ← h12X]
            ring
        _ = 3 * (mapRadical + 1) ^ 2 *
              (144 * (1 - 12 * PowerSeries.X) * mapRadical - 144 + 216 * (12 * PowerSeries.X)) := by
            rw [h12X]
            ring
        _ = _ := by ring
    have hne : (144 : ℚ⟦X⟧) ≠ 0 := by
      rw [← Nat.cast_ofNat]
      exact powerSeries_nat_ne_zero (by decide)
    have h := congrArg ((3 * (mapRadical + 1) ^ 2)⁻¹ * ·) (mul_left_cancel₀ hne h144)
    simpa only [← mul_assoc,
      PowerSeries.inv_mul_cancel _ (by rw [constantCoeff_planarMapDenom]; norm_num), one_mul]
      using h
  have hc := congrArg (PowerSeries.coeff (n + 2)) hshift
  have hlhs : PowerSeries.coeff (n + 2) (54 * PowerSeries.X ^ 2 * planarMapSeries) =
      54 * PowerSeries.coeff n planarMapSeries := by
    rw [mul_assoc, PowerSeries.coeff_ofNat_mul, mul_comm (PowerSeries.X ^ 2),
      PowerSeries.coeff_mul_X_pow]
  have hrhs : PowerSeries.coeff (n + 2)
      ((1 - 12 * PowerSeries.X) * mapRadical - 1 + 18 * PowerSeries.X) =
      PowerSeries.coeff (n + 2) mapRadical - 12 * PowerSeries.coeff (n + 1) mapRadical := by
    have hX : PowerSeries.coeff (n + 2) (PowerSeries.X : ℚ⟦X⟧) = 0 := by
      rw [PowerSeries.coeff_X, ite_eq_right (by omega)]
    have h1 : PowerSeries.coeff (n + 2) (1 : ℚ⟦X⟧) = 0 := by
      rw [PowerSeries.coeff_one, ite_eq_right (by omega)]
    rw [map_add, map_sub, PowerSeries.coeff_ofNat_mul, hX, mul_zero, add_zero, h1, sub_zero,
      sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_ofNat_mul,
      show n + 2 = (n + 1) + 1 by omega, PowerSeries.coeff_succ_X_mul]
  have hsub : PowerSeries.coeff n planarMapSeries =
      (PowerSeries.coeff (n + 2) mapRadical - 12 * PowerSeries.coeff (n + 1) mapRadical) / 54 := by
    rw [hlhs, hrhs] at hc
    linarith
  rw [hsub, coeff_mapRadical_succ (n + 1), coeff_mapRadical_succ n, coeff_mapRadicalInv,
    coeff_mapRadicalInv, coeff_mapRadicalInv]
  have hchoose : (n.centralBinom : ℚ) * (Nat.factorial n : ℚ) * (Nat.factorial n : ℚ) =
      (Nat.factorial (2 * n) : ℚ) := by
    exact_mod_cast centralBinom_mul_fac_sq n
  have hfac : (Nat.factorial (n + 2) : ℚ) =
      ((n : ℚ) + 2) * ((n : ℚ) + 1) * (Nat.factorial n : ℚ) := by
    exact_mod_cast factorial_add_two_eq n
  have hnf : (Nat.factorial n : ℚ) ≠ 0 := by positivity
  have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℚ) + 2 ≠ 0 := by positivity
  have hp2 : (3 : ℚ) ^ (n + 1 + 1) = 9 * (3 : ℚ) ^ n := by rw [pow_succ, pow_succ]; ring
  have hp1 : (3 : ℚ) ^ (n + 1) = 3 * (3 : ℚ) ^ n := by rw [pow_succ]; ring
  rw [← hchoose, hfac, hp2, hp1, centralBinom_succ_rat (n + 1), centralBinom_succ_rat n]
  push_cast
  field_simp
  ring

end GeneratingSeries

/-! ### 2. Garoufalidis–Lê–Mariño Map Recurrence and Bender–Canfield Constants -/

section MapRecurrenceAndConstants

/-- The Garoufalidis–Lê–Mariño orientable map recurrence sequence `(b_g)_{g ≥ 0}` in `ℚ`,
defined by `b_0 = 1` and
`b_{g+1} = (25 g^2 - 1) / 48 * b_g - (1 / 2) * ∑ m ∈ Icc 1 g, b_m * b_{g + 1 - m}`. -/
@[expose] def orientableMapB (g : ℕ) : ℚ :=
  if g = 0 then 1
  else
    (25 * ((g - 1 : ℕ) : ℚ) ^ 2 - 1) / 48 * orientableMapB (g - 1) -
      (1 / 2) *
        ∑ m ∈ (Icc 1 (g - 1)).attach,
          have : m.1 < g := by rcases mem_Icc.mp m.2 with ⟨_, hm2⟩; omega
          have : g - m.1 < g := by rcases mem_Icc.mp m.2 with ⟨hm1, _⟩; omega
          orientableMapB m.1 * orientableMapB (g - m.1)
termination_by g

/-- Initial value `orientableMapB 0 = 1`. -/
@[simp]
theorem orientableMapB_zero : orientableMapB 0 = 1 := by
  rw [orientableMapB]
  simp

/-- Convolutional recurrence for `orientableMapB (g + 1)` (`g ≥ 0`). -/
theorem orientableMapB_succ (g : ℕ) :
    orientableMapB (g + 1) =
      (25 * (g : ℚ) ^ 2 - 1) / 48 * orientableMapB g -
        (1 / 2) * ∑ m ∈ Icc 1 g, orientableMapB m * orientableMapB (g + 1 - m) := by
  rw [orientableMapB]
  simp only [show g + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
  rw [sum_attach (Icc 1 (g + 1 - 1)) (fun m ↦ orientableMapB m * orientableMapB (g + 1 - m)),
    Nat.add_sub_cancel]

/-- Evaluation `orientableMapB 1 = -1 / 48`. -/
@[simp]
theorem orientableMapB_one : orientableMapB 1 = -1 / 48 := by
  rw [orientableMapB_succ 0, orientableMapB_zero]
  simp

/-- Evaluation `orientableMapB 2 = -49 / 4608`. -/
@[simp]
theorem orientableMapB_two : orientableMapB 2 = -49 / 4608 := by
  have hIcc : Icc 1 1 = {1} := rfl
  rw [orientableMapB_succ 1, hIcc, sum_singleton, orientableMapB_one]
  norm_num

/-- Power-rescaling equivalence between `orientableMapB` and the formal Painlevé I coefficient
sequence `ODE.painleveIAlpha`: `b_g = -2 * (25 / 48) ^ g * α_g` for all `g : ℕ`. -/
theorem orientableMapB_eq_painleveIAlpha (g : ℕ) :
    orientableMapB g = -2 * (25 / 48 : ℚ) ^ g * ODE.painleveIAlpha g := by
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    rcases lt_or_ge g 2 with hg2 | hg2
    · interval_cases g
      · simp; norm_num
      · simp; norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
      have hk1 : 1 ≤ k := by omega
      have ih_k : orientableMapB k = -2 * (25 / 48 : ℚ) ^ k * ODE.painleveIAlpha k :=
        ih k (by omega)
      have hsum : ∑ m ∈ Icc 1 k, orientableMapB m * orientableMapB (k + 1 - m) =
          4 * (25 / 48 : ℚ) ^ (k + 1) *
            ∑ m ∈ Icc 1 k, ODE.painleveIAlpha m * ODE.painleveIAlpha (k + 1 - m) := by
        rw [mul_sum]
        refine sum_congr rfl fun m hm ↦ ?_
        rcases mem_Icc.mp hm with ⟨hm1, hmk⟩
        have ih_m := ih m (by omega)
        have ih_km := ih (k + 1 - m) (by omega)
        rw [ih_m, ih_km]
        have hpow : (25 / 48 : ℚ) ^ m * (25 / 48 : ℚ) ^ (k + 1 - m) = (25 / 48 : ℚ) ^ (k + 1) := by
          rw [← pow_add]
          congr 1
          omega
        calc (-2 * (25 / 48 : ℚ) ^ m * ODE.painleveIAlpha m) *
              (-2 * (25 / 48 : ℚ) ^ (k + 1 - m) * ODE.painleveIAlpha (k + 1 - m))
          _ = 4 * ((25 / 48 : ℚ) ^ m * (25 / 48 : ℚ) ^ (k + 1 - m)) *
                (ODE.painleveIAlpha m * ODE.painleveIAlpha (k + 1 - m)) := by ring
          _ = 4 * (25 / 48 : ℚ) ^ (k + 1) *
                (ODE.painleveIAlpha m * ODE.painleveIAlpha (k + 1 - m)) := by rw [hpow]
      rw [orientableMapB_succ k, ODE.painleveIAlpha_succ_full hk1, ih_k, hsum, pow_succ]
      ring

/-- Strict negativity `orientableMapB g < 0` for every `g ≥ 1`. -/
theorem orientableMapB_neg_of_pos {g : ℕ} (hg : 1 ≤ g) : orientableMapB g < 0 := by
  rw [orientableMapB_eq_painleveIAlpha g]
  have ha : 0 < ODE.painleveIAlpha g := ODE.painleveIAlpha_pos hg
  have hp : 0 < (25 / 48 : ℚ) ^ g := by positivity
  nlinarith

/-- The Bender–Canfield orientable map asymptotic constant
`t_g = -b_g / (2 ^ (g - 2) * Γ((5g - 1) / 2))` in `ℝ`. -/
@[expose] noncomputable def orientableMapConst (g : ℕ) : ℝ :=
  -(orientableMapB g : ℝ) / ((2 : ℝ) ^ ((g : ℤ) - 2) * Real.Gamma ((5 * (g : ℝ) - 1) / 2))

lemma orientableMapConst_def (g : ℕ) :
    orientableMapConst g =
      -(orientableMapB g : ℝ) / ((2 : ℝ) ^ ((g : ℤ) - 2) * Real.Gamma ((5 * (g : ℝ) - 1) / 2)) :=
  rfl

private lemma gamma_neg_one_half : Real.Gamma (-1 / 2 : ℝ) = -2 * Real.sqrt Real.pi := by
  have h := Real.Gamma_add_one (s := (-1 / 2 : ℝ)) (by norm_num)
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at h
  linarith

/-- Evaluation `orientableMapConst 0 = 2 / Real.sqrt Real.pi`. -/
@[simp]
theorem orientableMapConst_zero : orientableMapConst 0 = 2 / Real.sqrt Real.pi := by
  rw [orientableMapConst_def, orientableMapB_zero]
  simp only [Nat.cast_zero, zero_sub, mul_zero, Rat.cast_one, gamma_neg_one_half]
  norm_num [zpow_neg]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp
  ring

/-- Evaluation `orientableMapConst 1 = 1 / 24`. -/
@[simp]
theorem orientableMapConst_one : orientableMapConst 1 = 1 / 24 := by
  rw [orientableMapConst_def, orientableMapB_one]
  push_cast
  have hg2 : Real.Gamma 2 = 1 := by simp
  rw [show (5 * (1 : ℝ) - 1) / 2 = 2 by ring, hg2]
  norm_num [zpow_neg]

/-- Evaluation `orientableMapConst 2 = 7 / (4320 * Real.sqrt Real.pi)`. -/
@[simp]
theorem orientableMapConst_two :
    orientableMapConst 2 = 7 / (4320 * Real.sqrt Real.pi) := by
  have h92 : Real.Gamma (9 / 2 : ℝ) = 105 * Real.sqrt Real.pi / 16 := by
    have h32 : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring
    have h52 : Real.Gamma (5 / 2 : ℝ) = 3 * Real.sqrt Real.pi / 4 := by
      rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), h32]
      ring
    have h72 : Real.Gamma (7 / 2 : ℝ) = 15 * Real.sqrt Real.pi / 8 := by
      rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), h52]
      ring
    rw [show (9 / 2 : ℝ) = 7 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), h72]
    ring
  rw [orientableMapConst_def, orientableMapB_two]
  push_cast
  rw [show (5 * (2 : ℝ) - 1) / 2 = 9 / 2 by ring, h92]
  norm_num
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp
  ring

/-- Strict positivity `0 < orientableMapConst g` for every genus `g : ℕ`. -/
theorem orientableMapConst_pos (g : ℕ) : 0 < orientableMapConst g := by
  rcases eq_or_ne g 0 with rfl | hg0
  · rw [orientableMapConst_zero]
    exact div_pos two_pos (Real.sqrt_pos.mpr Real.pi_pos)
  · have hg1 : 1 ≤ g := Nat.pos_of_ne_zero hg0
    have hb_neg : (orientableMapB g : ℝ) < 0 := by exact_mod_cast orientableMapB_neg_of_pos hg1
    have harg : 0 < (5 * (g : ℝ) - 1) / 2 := by
      have : (1 : ℝ) ≤ g := by exact_mod_cast hg1
      linarith
    have hgam : 0 < Real.Gamma ((5 * (g : ℝ) - 1) / 2) := Real.Gamma_pos_of_pos harg
    have hpow : 0 < (2 : ℝ) ^ ((g : ℤ) - 2) := by positivity
    rw [orientableMapConst_def]
    exact div_pos (neg_pos.mpr hb_neg) (mul_pos hpow hgam)

end MapRecurrenceAndConstants

end PaperLib.RootedMap
