module

public import PaperLib.AlgebraicGeometry.Moduli.StableCurve
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CurvePicardCone.PicardSlope

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tautological Divisors, Khosla--Farkas Pushforwards, and Hurwitz Cone Bigness

Under standard Lean axioms, tautological divisor slope computations, universal $\rho = 0$
Khosla--Farkas
pushforwards, $7\lambda - \delta_0$ cone bigness, Hurwitz twist elimination, and excision lifting
on `AlgebraicGeometry.CurveModuliPicQ`:

1. **Classical Tautological Divisor Classes**: Teixidor's theta-null class
   `teixidorThetaNullClass`, Harris--Mumford's odd-genus Brill--Noether divisor
   `harrisMumfordBrillNoetherClass` (slope equal to `brillNoetherSlope (2 * m - 1)`),
   Eisenbud--Harris's partial class `eisenbudHarrisPetriPartialClass`, and Farkas's next-to-extremal
   Petri slope `farkasPetriSlope` ($< 7 \iff m \ge 8$).
2. **Khosla--Farkas $\rho = 0$ Pushforwards**: `khoslaGenus`, `khoslaDegree`,
   `khoslaQuadricExpectedDim`, normalized pushforwards `khoslaNormalizedPush*`, equal-rank Koszul
   partial class `khoslaEqualRankKoszulPartial`, slope elimination, and the Farkas--Popa genus-$10$
   and Farkas genus-$12$ slope counterexamples.
3. **$7\lambda - \delta_0$ Bigness, Hurwitz Twist Elimination, and Excision Lifting**:
   `seven_lambda_sub_deltaZero_decomp`, `seven_lambda_sub_deltaZero_isBigOn`, `hurwitzGamma`,
   `hurwitz_weightedChern_canonical_decomp`, `exists_compactType_perturbation_isBigOn`, and
   `exists_compactType_perturbation_mem_cone`.

## Main declarations

* `AlgebraicGeometry.teixidorThetaNullClass`,
  `AlgebraicGeometry.curveDivisorSlope_teixidorThetaNullClass`,
  `AlgebraicGeometry.harrisMumfordBrillNoetherClass`,
  `AlgebraicGeometry.curveDivisorSlope_harrisMumfordBrillNoetherClass`,
  `AlgebraicGeometry.eisenbudHarrisPetriPartialClass`,
  `AlgebraicGeometry.farkasPetriSlope`, `AlgebraicGeometry.farkasPetriSlope_lt_seven_iff`,
  `AlgebraicGeometry.farkasPetriSlope_lt_seven`,
  `AlgebraicGeometry.farkasPetriSlope_seven_eight_witness`
* `AlgebraicGeometry.khoslaGenus`, `AlgebraicGeometry.khoslaDegree`,
  `AlgebraicGeometry.khoslaQuadricExpectedDim`,
  `AlgebraicGeometry.two_mul_khoslaQuadricExpectedDim`,
  `AlgebraicGeometry.khoslaQuadricExpectedDim_eq_choose_iff`,
  `AlgebraicGeometry.khoslaQuadricExpectedDim_eq_zero_iff`,
  `AlgebraicGeometry.khoslaQuadricExpectedDim_eq_two_iff`,
  `AlgebraicGeometry.khoslaNormalizedPushLambda`, `AlgebraicGeometry.khoslaNormalizedPushB`,
  `AlgebraicGeometry.khoslaNormalizedPushA`, `AlgebraicGeometry.khoslaNormalizedPushChernE`,
  `AlgebraicGeometry.khoslaNormalizedPushChernF`,
  `AlgebraicGeometry.khoslaEqualRankKoszulPartial`,
  `AlgebraicGeometry.farkasPopa_genus10_slope_lt_brillNoetherSlope`,
  `AlgebraicGeometry.farkas_genus12_pencil_slope_lt_brillNoetherSlope`
* `AlgebraicGeometry.seven_lambda_sub_deltaZero_decomp`,
  `AlgebraicGeometry.seven_lambda_sub_deltaZero_isBigOn`,
  `AlgebraicGeometry.hurwitzGamma`, `AlgebraicGeometry.hurwitz_weightedChern_canonical_decomp`,
  `AlgebraicGeometry.exists_compactType_perturbation_isBigOn`,
  `AlgebraicGeometry.exists_compactType_perturbation_mem_cone`
-/

@[expose] public section

namespace AlgebraicGeometry

/-! ### 4. Classical tautological divisor classes and exact slope identities -/

section ClassicalTautologicalDivisors

/-- Teixidor i Bigas's theta-null divisor class
$2^{g-3}\bigl((2^g + 1)\lambda - 2^{g-3}\delta_0 - \sum_{i=1}^{\lfloor g/2 \rfloor}
(2^{g-i} - 1)(2^i - 1)\delta_i\bigr)$ (canonical for $g \ge 3$). -/
def teixidorThetaNullClass (g : ℕ) : CurveModuliPicQ g where
  lambdaCoeff := (2 : ℚ) ^ (g - 3) * ((2 : ℚ) ^ g + 1)
  boundaryNegCoeff i :=
    if i.val = 0 then (2 : ℚ) ^ (g - 3) * (2 : ℚ) ^ (g - 3)
    else (2 : ℚ) ^ (g - 3) * (((2 : ℚ) ^ (g - i.val) - 1) * ((2 : ℚ) ^ i.val - 1))

/-- Definitional unfolding of `teixidorThetaNullClass`. -/
lemma teixidorThetaNullClass_def (g : ℕ) :
    teixidorThetaNullClass g =
      ⟨(2 : ℚ) ^ (g - 3) * ((2 : ℚ) ^ g + 1),
        fun i ↦ if i.val = 0 then (2 : ℚ) ^ (g - 3) * (2 : ℚ) ^ (g - 3)
        else (2 : ℚ) ^ (g - 3) * (((2 : ℚ) ^ (g - i.val) - 1) * ((2 : ℚ) ^ i.val - 1))⟩ := rfl

/-- The Hodge coefficient of `teixidorThetaNullClass g` is $2^{g - 3}(2^g + 1)$. -/
@[simp, grind =] lemma teixidorThetaNullClass_lambdaCoeff (g : ℕ) :
    (teixidorThetaNullClass g).lambdaCoeff = (2 : ℚ) ^ (g - 3) * ((2 : ℚ) ^ g + 1) := rfl

/-- The $\delta_0$-coefficient of `teixidorThetaNullClass g` is $2^{g - 3} \cdot 2^{g - 3}$. -/
@[simp, grind =] lemma teixidorThetaNullClass_boundaryNegCoeff_zero (g : ℕ) :
    (teixidorThetaNullClass g).boundaryNegCoeff 0 = (2 : ℚ) ^ (g - 3) * (2 : ℚ) ^ (g - 3) := rfl

/-- For $i \neq 0$, the $\delta_i$-coefficient of `teixidorThetaNullClass g` is
$2^{g - 3}(2^{g - i} - 1)(2^i - 1)$. -/
@[simp, grind =] lemma teixidorThetaNullClass_boundaryNegCoeff_of_ne_zero (g : ℕ)
    {i : Fin (g / 2 + 1)} (hi : i ≠ 0) :
    (teixidorThetaNullClass g).boundaryNegCoeff i =
      (2 : ℚ) ^ (g - 3) * (((2 : ℚ) ^ (g - i.val) - 1) * ((2 : ℚ) ^ i.val - 1)) := by
  simp [teixidorThetaNullClass_def, hi]

private lemma two_pow_sub_three_le_teixidor_factor {g i : ℕ} (hg : 3 ≤ g) (hi1 : 1 ≤ i)
    (hi2 : i ≤ g / 2) :
    (2 : ℚ) ^ (g - 3) ≤ ((2 : ℚ) ^ (g - i) - 1) * ((2 : ℚ) ^ i - 1) := by
  have hsub : g - i + i = g := by omega
  have hpow : (2 : ℚ) ^ (g - i) * (2 : ℚ) ^ i = (2 : ℚ) ^ g := by rw [← pow_add, hsub]
  have hexp : ((2 : ℚ) ^ (g - i) - 1) * ((2 : ℚ) ^ i - 1) =
      (2 : ℚ) ^ g - (2 : ℚ) ^ (g - i) - (2 : ℚ) ^ i + 1 := by
    linarith [show ((2 : ℚ) ^ (g - i) - 1) * ((2 : ℚ) ^ i - 1) =
        (2 : ℚ) ^ (g - i) * (2 : ℚ) ^ i - (2 : ℚ) ^ (g - i) - (2 : ℚ) ^ i + 1 by ring]
  rw [hexp]
  have hpow3 : (2 : ℚ) ^ g = 8 * (2 : ℚ) ^ (g - 3) := by
    conv_lhs => rw [show g = (g - 3) + 3 by omega, pow_add]
    ring
  have hpow3_ge : (1 : ℚ) ≤ (2 : ℚ) ^ (g - 3) := one_le_pow₀ (by norm_num)
  by_cases hi_eq : i = 1
  · subst hi_eq
    have hpow1 : (2 : ℚ) ^ (g - 1) = 4 * (2 : ℚ) ^ (g - 3) := by
      rw [show g - 1 = (g - 3) + 2 by omega, pow_add]; ring
    rw [hpow3, hpow1, pow_one]; linarith
  · have h1 : (2 : ℚ) ^ (g - i) ≤ (2 : ℚ) ^ (g - 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℚ) ^ i ≤ (2 : ℚ) ^ (g - 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow2 : (2 : ℚ) ^ (g - 2) = 2 * (2 : ℚ) ^ (g - 3) := by
      rw [show g - 2 = (g - 3) + 1 by omega, pow_add]; ring
    linarith

/-- For $g \ge 3$, the minimal boundary coefficient of `teixidorThetaNullClass g` is at
$\delta_0$. -/
theorem teixidorThetaNullClass_boundary_le {g : ℕ} (hg : 3 ≤ g) (i : Fin (g / 2 + 1)) :
    (teixidorThetaNullClass g).boundaryNegCoeff 0 ≤
      (teixidorThetaNullClass g).boundaryNegCoeff i := by
  by_cases hi : i = 0
  · subst hi; exact le_rfl
  · rw [teixidorThetaNullClass_boundaryNegCoeff_zero,
      teixidorThetaNullClass_boundaryNegCoeff_of_ne_zero g hi]
    exact mul_le_mul_of_nonneg_left
      (two_pow_sub_three_le_teixidor_factor hg (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi))
        (Nat.lt_succ_iff.mp i.isLt)) (by positivity)

/-- For $g \ge 3$, `teixidorThetaNullClass g` has positive boundary. -/
theorem hasPositiveBoundary_teixidorThetaNullClass {g : ℕ} (hg : 3 ≤ g) :
    (teixidorThetaNullClass g).HasPositiveBoundary :=
  CurveModuliPicQ.hasPositiveBoundary_of_zero_pos_of_le
    (by rw [teixidorThetaNullClass_boundaryNegCoeff_zero]; positivity)
    (teixidorThetaNullClass_boundary_le hg)

/-- For $g \ge 3$, the Harris--Morrison slope of `teixidorThetaNullClass g` is
$(2^g + 1) / 2^{g - 3}$. -/
theorem curveDivisorSlope_teixidorThetaNullClass {g : ℕ} (hg : 3 ≤ g) :
    (teixidorThetaNullClass g).curveDivisorSlope =
      ((2 : ℚ) ^ g + 1) / (2 : ℚ) ^ (g - 3) := by
  rw [CurveModuliPicQ.curveDivisorSlope_eq_div_zero_of_le (teixidorThetaNullClass_boundary_le hg),
    teixidorThetaNullClass_lambdaCoeff, teixidorThetaNullClass_boundaryNegCoeff_zero,
    mul_div_mul_left _ _ (by positivity)]

/-- At genus $4$, the Harris--Morrison slope of `teixidorThetaNullClass 4` equals $17 / 2$. -/
@[simp, grind =] theorem curveDivisorSlope_teixidorThetaNullClass_four :
    (teixidorThetaNullClass 4).curveDivisorSlope = 17 / 2 := by
  rw [curveDivisorSlope_teixidorThetaNullClass (by omega)]; norm_num

/-- Partial-moduli restrictions of `teixidorThetaNullClass` at low genera $g \in \{4, 5, 6\}$. -/
theorem partialRestrict_teixidorThetaNullClass_low_genera :
    partialRestrict 4 (teixidorThetaNullClass 4) = (34, 4) ∧
      partialRestrict 5 (teixidorThetaNullClass 5) = (132, 16) ∧
      partialRestrict 6 (teixidorThetaNullClass 6) = (520, 64) := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext <;> simp <;> norm_num)

/-- Harris--Mumford's odd-genus Brill--Noether divisor class on $\overline{\mathcal{M}}_{2m - 1}$
($m \ge 3$): $\frac{(2m - 4)!}{m!(m - 2)!}\bigl(6(m + 1)\lambda - m\delta_0 -
\sum_{i=1}^{m - 1} 3i(2m - 1 - i)\delta_i\bigr)$. -/
def harrisMumfordBrillNoetherClass (m : ℕ) : CurveModuliPicQ (2 * m - 1) :=
  let c : ℚ := ((2 * m - 4).factorial : ℚ) / ((m.factorial : ℚ) * ((m - 2).factorial : ℚ))
  { lambdaCoeff := c * (6 * ((m : ℚ) + 1))
    boundaryNegCoeff := fun i ↦
      if i.val = 0 then c * (m : ℚ)
      else c * (3 * (i.val : ℚ) * (2 * (m : ℚ) - 1 - (i.val : ℚ))) }

/-- Definitional unfolding of `harrisMumfordBrillNoetherClass`. -/
lemma harrisMumfordBrillNoetherClass_def (m : ℕ) :
    harrisMumfordBrillNoetherClass m =
      let c : ℚ := ((2 * m - 4).factorial : ℚ) / ((m.factorial : ℚ) * ((m - 2).factorial : ℚ))
      ⟨c * (6 * ((m : ℚ) + 1)), fun i ↦
        if i.val = 0 then c * (m : ℚ)
        else c * (3 * (i.val : ℚ) * (2 * (m : ℚ) - 1 - (i.val : ℚ)))⟩ := rfl

/-- The Hodge coefficient of `harrisMumfordBrillNoetherClass m`. -/
@[simp, grind =] lemma harrisMumfordBrillNoetherClass_lambdaCoeff (m : ℕ) :
    (harrisMumfordBrillNoetherClass m).lambdaCoeff =
      ((2 * m - 4).factorial : ℚ) / ((m.factorial : ℚ) * ((m - 2).factorial : ℚ)) *
        (6 * ((m : ℚ) + 1)) := rfl

/-- The $\delta_0$-coefficient of `harrisMumfordBrillNoetherClass m`. -/
@[simp, grind =] lemma harrisMumfordBrillNoetherClass_boundaryNegCoeff_zero (m : ℕ) :
    (harrisMumfordBrillNoetherClass m).boundaryNegCoeff 0 =
      ((2 * m - 4).factorial : ℚ) / ((m.factorial : ℚ) * ((m - 2).factorial : ℚ)) *
        (m : ℚ) := rfl

/-- For $i \neq 0$, the $\delta_i$-coefficient of `harrisMumfordBrillNoetherClass m`. -/
@[simp, grind =] lemma harrisMumfordBrillNoetherClass_boundaryNegCoeff_of_ne_zero (m : ℕ)
    {i : Fin ((2 * m - 1) / 2 + 1)} (hi : i ≠ 0) :
    (harrisMumfordBrillNoetherClass m).boundaryNegCoeff i =
      ((2 * m - 4).factorial : ℚ) / ((m.factorial : ℚ) * ((m - 2).factorial : ℚ)) *
        (3 * (i.val : ℚ) * (2 * (m : ℚ) - 1 - (i.val : ℚ))) := by
  simp [harrisMumfordBrillNoetherClass_def, hi]

private lemma harrisMumford_prefactor_pos (m : ℕ) :
    (0 : ℚ) < ((2 * m - 4).factorial : ℚ) / ((m.factorial : ℚ) * ((m - 2).factorial : ℚ)) := by
  have h1 : (0 : ℚ) < ((2 * m - 4).factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h2 : (0 : ℚ) < (m.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h3 : (0 : ℚ) < ((m - 2).factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

/-- For $m \ge 3$, the minimal boundary coefficient of `harrisMumfordBrillNoetherClass m` is at
$\delta_0$. -/
theorem harrisMumfordBrillNoetherClass_boundary_le {m : ℕ} (hm : 3 ≤ m)
    (i : Fin ((2 * m - 1) / 2 + 1)) :
    (harrisMumfordBrillNoetherClass m).boundaryNegCoeff 0 ≤
      (harrisMumfordBrillNoetherClass m).boundaryNegCoeff i := by
  by_cases hi : i = 0
  · subst hi; exact le_rfl
  · rw [harrisMumfordBrillNoetherClass_boundaryNegCoeff_zero,
      harrisMumfordBrillNoetherClass_boundaryNegCoeff_of_ne_zero m hi]
    have hi1 : (1 : ℚ) ≤ (i.val : ℚ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi)
    have hi2 : (i.val : ℚ) ≤ (m : ℚ) - 1 := by
      have hle : (i.val : ℚ) ≤ ((m - 1 : ℕ) : ℚ) := by exact_mod_cast (by have := i.isLt; omega)
      rwa [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hle
    have hm0 : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
    exact mul_le_mul_of_nonneg_left (by nlinarith) (harrisMumford_prefactor_pos m).le

/-- For $m \ge 3$, `harrisMumfordBrillNoetherClass m` has positive boundary. -/
theorem hasPositiveBoundary_harrisMumfordBrillNoetherClass {m : ℕ} (hm : 3 ≤ m) :
    (harrisMumfordBrillNoetherClass m).HasPositiveBoundary :=
  CurveModuliPicQ.hasPositiveBoundary_of_zero_pos_of_le
    (by
      rw [harrisMumfordBrillNoetherClass_boundaryNegCoeff_zero]
      exact mul_pos (harrisMumford_prefactor_pos m) (by exact_mod_cast (by omega : 0 < m)))
    (harrisMumfordBrillNoetherClass_boundary_le hm)

/-- For $m \ge 3$, the Harris--Morrison slope of `harrisMumfordBrillNoetherClass m` equals
`brillNoetherSlope (2 * m - 1) = 6 + 12 / (2m)`. -/
theorem curveDivisorSlope_harrisMumfordBrillNoetherClass {m : ℕ} (hm : 3 ≤ m) :
    (harrisMumfordBrillNoetherClass m).curveDivisorSlope = brillNoetherSlope (2 * m - 1) := by
  rw [CurveModuliPicQ.curveDivisorSlope_eq_div_zero_of_le
      (harrisMumfordBrillNoetherClass_boundary_le hm),
    harrisMumfordBrillNoetherClass_lambdaCoeff,
    harrisMumfordBrillNoetherClass_boundaryNegCoeff_zero,
    mul_div_mul_left _ _ (harrisMumford_prefactor_pos m).ne', brillNoetherSlope_def]
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((2 * m - 1 : ℕ) : ℚ) + 1 = 2 * (m : ℚ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * m), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
  rw [hcast]; field_simp [hm_ne]; ring

/-- At $m = 3$ (genus $5$), the partial-moduli restriction of `harrisMumfordBrillNoetherClass 3`
equals $(8, 1)$. -/
@[simp, grind =] theorem partialRestrict_harrisMumfordBrillNoetherClass_three :
    partialRestrict 5 (harrisMumfordBrillNoetherClass 3) = (8, 1) := by
  ext <;> simp [Nat.factorial] <;> norm_num

/-- Eisenbud--Harris's even-genus ($g = 2m$, $m \ge 2$) Petri partial-moduli class
$\frac{2(2m - 2)!}{(m - 1)!(m + 1)!}\bigl((6m^2 + 13m + 1)\lambda - m(m + 1)\delta_0\bigr)$
in $\mathbb{Q} \times \mathbb{Q}$. -/
def eisenbudHarrisPetriPartialClass (m : ℕ) : ℚ × ℚ :=
  let c : ℚ := (2 * ((2 * m - 2).factorial : ℚ)) /
    (((m - 1).factorial : ℚ) * ((m + 1).factorial : ℚ))
  (c * (6 * (m : ℚ) ^ 2 + 13 * (m : ℚ) + 1), c * ((m : ℚ) * ((m : ℚ) + 1)))

/-- Definitional unfolding of `eisenbudHarrisPetriPartialClass`. -/
lemma eisenbudHarrisPetriPartialClass_def (m : ℕ) :
    eisenbudHarrisPetriPartialClass m =
      let c : ℚ := (2 * ((2 * m - 2).factorial : ℚ)) /
        (((m - 1).factorial : ℚ) * ((m + 1).factorial : ℚ))
      (c * (6 * (m : ℚ) ^ 2 + 13 * (m : ℚ) + 1), c * ((m : ℚ) * ((m : ℚ) + 1))) := rfl

/-- At $m = 2$ (genus $4$), `eisenbudHarrisPetriPartialClass 2` equals $(34, 4)$. -/
@[simp, grind =] theorem eisenbudHarrisPetriPartialClass_two :
    eisenbudHarrisPetriPartialClass 2 = (34, 4) := by
  ext <;> simp [eisenbudHarrisPetriPartialClass_def, Nat.factorial] <;> norm_num

/-- At $m = 3$ (genus $6$), `eisenbudHarrisPetriPartialClass 3` equals $(94, 12)$. -/
@[simp, grind =] theorem eisenbudHarrisPetriPartialClass_three :
    eisenbudHarrisPetriPartialClass 3 = (94, 12) := by
  ext <;> simp [eisenbudHarrisPetriPartialClass_def, Nat.factorial] <;> norm_num

/-- Farkas's next-to-extremal odd-genus Petri slope $(6m^2 + 14m + 3) / (m(m + 1))$. -/
def farkasPetriSlope (m : ℕ) : ℚ :=
  (6 * (m : ℚ) ^ 2 + 14 * (m : ℚ) + 3) / ((m : ℚ) * ((m : ℚ) + 1))

/-- Definitional unfolding of `farkasPetriSlope`. -/
lemma farkasPetriSlope_def (m : ℕ) :
    farkasPetriSlope m =
      (6 * (m : ℚ) ^ 2 + 14 * (m : ℚ) + 3) / ((m : ℚ) * ((m : ℚ) + 1)) := rfl

/-- Sharp threshold: for $m \ge 1$, `farkasPetriSlope m < 7 ↔ 8 ≤ m`. -/
theorem farkasPetriSlope_lt_seven_iff {m : ℕ} (hm : 1 ≤ m) :
    farkasPetriSlope m < 7 ↔ 8 ≤ m := by
  rw [farkasPetriSlope_def, div_lt_iff₀ (by positivity)]
  constructor
  · intro hlt; by_contra hnot
    have hle : (m : ℚ) ≤ 7 := by exact_mod_cast (by omega : m ≤ 7)
    have h1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    nlinarith
  · intro hm8
    have h8 : (8 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm8
    nlinarith

/-- For every $m \ge 8$, Farkas's next-to-extremal Petri slope is strictly less than $7$. -/
theorem farkasPetriSlope_lt_seven {m : ℕ} (hm : 8 ≤ m) : farkasPetriSlope m < 7 :=
  (farkasPetriSlope_lt_seven_iff (by omega)).mpr hm

/-- Boundary-sharpness witness for `farkasPetriSlope`: the strict bound `< 7` fails at $m = 7$
and holds at $m = 8$. -/
theorem farkasPetriSlope_seven_eight_witness :
    ¬ farkasPetriSlope 7 < 7 ∧ farkasPetriSlope 8 < 7 := by
  constructor <;> norm_num [farkasPetriSlope_def]

end ClassicalTautologicalDivisors

/-! ### 5. Khosla--Farkas $\rho = 0$ expected quadric dimension and normalized pushforwards -/

section KhoslaFarkasPushforward

/-- Genus $g(r, s) = rs + s$ of the $\rho = 0$ Brill--Noether regime. -/
def khoslaGenus (r s : ℕ) : ℕ := r * s + s

/-- Definitional unfolding of `khoslaGenus`. -/
@[simp, grind =] lemma khoslaGenus_def (r s : ℕ) : khoslaGenus r s = r * s + s := rfl

/-- Degree $d(r, s) = rs + r$ of the $\rho = 0$ Brill--Noether regime. -/
def khoslaDegree (r s : ℕ) : ℕ := r * s + r

/-- Definitional unfolding of `khoslaDegree`. -/
@[simp, grind =] lemma khoslaDegree_def (r s : ℕ) : khoslaDegree r s = r * s + r := rfl

/-- Expected quadric kernel dimension $\binom{r + 2}{2} - (2d + 1 - g) \in \mathbb{Z}$ at
$\rho(g, r, d) = 0$. -/
def khoslaQuadricExpectedDim (r s : ℕ) : ℤ :=
  ((r + 2).choose 2 : ℤ) - (2 * (khoslaDegree r s : ℤ) + 1 - (khoslaGenus r s : ℤ))

/-- Definitional unfolding of `khoslaQuadricExpectedDim`. -/
lemma khoslaQuadricExpectedDim_def (r s : ℕ) :
    khoslaQuadricExpectedDim r s =
      ((r + 2).choose 2 : ℤ) - (2 * (khoslaDegree r s : ℤ) + 1 - (khoslaGenus r s : ℤ)) := rfl

private lemma two_mul_choose_two_int (m : ℕ) :
    2 * (m.choose 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, mul_add, ih]; push_cast; ring

/-- Closed polynomial identity $2\,\iota_{\mathrm{quad}}(r, s) = (r - 1)(r - 2s)$. -/
theorem two_mul_khoslaQuadricExpectedDim (r s : ℕ) :
    2 * khoslaQuadricExpectedDim r s = ((r : ℤ) - 1) * ((r : ℤ) - 2 * (s : ℤ)) := by
  rw [khoslaQuadricExpectedDim_def, khoslaDegree_def, khoslaGenus_def]
  have h := two_mul_choose_two_int (r + 2); push_cast at h ⊢; linarith

/-- At $r = 0$, the expected quadric kernel dimension equals $s$. -/
@[simp, grind =] lemma khoslaQuadricExpectedDim_zero_left (s : ℕ) :
    khoslaQuadricExpectedDim 0 s = s := by have := two_mul_khoslaQuadricExpectedDim 0 s; omega

/-- At $r = 1$, the expected quadric kernel dimension vanishes for every $s$. -/
@[simp, grind =] lemma khoslaQuadricExpectedDim_one_left (s : ℕ) :
    khoslaQuadricExpectedDim 1 s = 0 := by have := two_mul_khoslaQuadricExpectedDim 1 s; omega

/-- Along the equal-rank diagonal $r = 2s$, the expected quadric kernel dimension vanishes. -/
@[simp, grind =] lemma khoslaQuadricExpectedDim_two_mul_left (s : ℕ) :
    khoslaQuadricExpectedDim (2 * s) s = 0 := by
  have h := two_mul_khoslaQuadricExpectedDim (2 * s) s; push_cast at h; linarith

/-- Symmetric-corank expected-divisor criterion: for $a \le r$,
`khoslaQuadricExpectedDim r s = (r - a).choose 2 ↔ 2(r - 1)s = a(2r - 1 - a)`. -/
theorem khoslaQuadricExpectedDim_eq_choose_iff {r s a : ℕ} (ha : a ≤ r) :
    khoslaQuadricExpectedDim r s = ((r - a).choose 2 : ℤ) ↔
      2 * ((r : ℤ) - 1) * (s : ℤ) = (a : ℤ) * (2 * (r : ℤ) - 1 - (a : ℤ)) := by
  have h1 := two_mul_khoslaQuadricExpectedDim r s
  have h2 := two_mul_choose_two_int (r - a)
  rw [Nat.cast_sub ha] at h2
  constructor <;> intro h <;> linarith

/-- Equal-rank Koszul criterion: for $r \ge 2$, `khoslaQuadricExpectedDim r s = 0 ↔ r = 2 * s`. -/
theorem khoslaQuadricExpectedDim_eq_zero_iff {r s : ℕ} (hr : 2 ≤ r) :
    khoslaQuadricExpectedDim r s = 0 ↔ r = 2 * s := by
  have h2 := two_mul_khoslaQuadricExpectedDim r s
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ khoslaQuadricExpectedDim_two_mul_left s⟩
  rw [h0, mul_zero, eq_comm, mul_eq_zero] at h2; omega

/-- Unique quadric-pencil criterion: for $r \ge 3$,
`khoslaQuadricExpectedDim r s = 2 ↔ r = 5 ∧ s = 2`. -/
theorem khoslaQuadricExpectedDim_eq_two_iff {r s : ℕ} (hr : 3 ≤ r) :
    khoslaQuadricExpectedDim r s = 2 ↔ r = 5 ∧ s = 2 := by
  have h2 := two_mul_khoslaQuadricExpectedDim r s
  refine ⟨fun heq ↦ ?_, fun ⟨hr5, hs2⟩ ↦ by subst hr5; subst hs2; omega⟩
  rw [heq] at h2
  have : 0 < (r : ℤ) - 2 * (s : ℤ) := by nlinarith
  have : r ≤ 5 := by nlinarith
  rcases (by omega : r = 3 ∨ r = 4 ∨ r = 5) with rfl | rfl | rfl <;> omega

/-- Normalized ($\beta = 1$) pushforward $\sigma_*^{\beta=1}(\sigma^*\lambda) = \lambda$ in
$\mathbb{Q} \times \mathbb{Q}$ ($(a, b_0)$ for $a\lambda - b_0\delta_0$). -/
def khoslaNormalizedPushLambda (_r _s : ℕ) : ℚ × ℚ := (1, 0)

/-- Definitional unfolding of `khoslaNormalizedPushLambda`. -/
@[simp, grind =] lemma khoslaNormalizedPushLambda_def (r s : ℕ) :
    khoslaNormalizedPushLambda r s = (1, 0) := rfl

/-- Normalized pushforward $\sigma_*^{\beta=1}(\mathfrak{b}) =
\frac{d}{g - 1}(6\lambda - \frac{1}{2}\delta_0)$ in $\mathbb{Q} \times \mathbb{Q}$. -/
def khoslaNormalizedPushB (r s : ℕ) : ℚ × ℚ :=
  let g : ℚ := khoslaGenus r s; let d : ℚ := khoslaDegree r s
  (6 * d / (g - 1), d / (2 * (g - 1)))

/-- Definitional unfolding of `khoslaNormalizedPushB`. -/
lemma khoslaNormalizedPushB_def (r s : ℕ) :
    khoslaNormalizedPushB r s =
      (6 * (khoslaDegree r s : ℚ) / ((khoslaGenus r s : ℚ) - 1),
        (khoslaDegree r s : ℚ) / (2 * ((khoslaGenus r s : ℚ) - 1))) := rfl

/-- Normalized pushforward $\sigma_*^{\beta=1}(\mathfrak{a})$ in $\mathbb{Q} \times \mathbb{Q}$
(canonical for $g \ge 3$). -/
def khoslaNormalizedPushA (r s : ℕ) : ℚ × ℚ :=
  let g : ℚ := khoslaGenus r s; let d : ℚ := khoslaDegree r s
  (d * (d * g - 2 * g ^ 2 + 8 * d - 8 * g + 4) / ((g - 1) * (g - 2)),
    d * (d * g - 2 * g ^ 2 + 4 * d - 3 * g + 2) / (6 * (g - 1) * (g - 2)))

/-- Definitional unfolding of `khoslaNormalizedPushA`. -/
lemma khoslaNormalizedPushA_def (r s : ℕ) :
    khoslaNormalizedPushA r s =
      let g : ℚ := khoslaGenus r s; let d : ℚ := khoslaDegree r s
      (d * (d * g - 2 * g ^ 2 + 8 * d - 8 * g + 4) / ((g - 1) * (g - 2)),
        d * (d * g - 2 * g ^ 2 + 4 * d - 3 * g + 2) / (6 * (g - 1) * (g - 2))) := rfl

/-- Normalized pushforward $\sigma_*^{\beta=1}(c_1(\mathcal{E}))$ in $\mathbb{Q} \times \mathbb{Q}$
(canonical for $r \ge 3, s \ge 1$). -/
def khoslaNormalizedPushChernE (r s : ℕ) : ℚ × ℚ :=
  let rq : ℚ := r; let sq : ℚ := s; let g : ℚ := khoslaGenus r s
  (-(rq * (rq + 2) * (rq ^ 2 * sq ^ 3 + 2 * rq * sq ^ 3 - rq ^ 2 * sq + 6 * rq * sq ^ 2 + sq ^ 3 -
      2 * rq * sq + 6 * sq ^ 2 - 8 * rq + 3 * sq - 8)) / (2 * (rq + sq + 1) * (g - 2) * (g - 1)),
    -(rq * (sq - 1) * (sq + 1) * (rq + 2) * (rq + 1) * (g + 4)) /
      (12 * (rq + sq + 1) * (g - 2) * (g - 1)))

/-- Definitional unfolding of `khoslaNormalizedPushChernE`. -/
lemma khoslaNormalizedPushChernE_def (r s : ℕ) :
    khoslaNormalizedPushChernE r s =
      let rq : ℚ := r; let sq : ℚ := s; let g : ℚ := khoslaGenus r s
      (-(rq * (rq + 2) * (rq ^ 2 * sq ^ 3 + 2 * rq * sq ^ 3 - rq ^ 2 * sq + 6 * rq * sq ^ 2 +
          sq ^ 3 - 2 * rq * sq + 6 * sq ^ 2 - 8 * rq + 3 * sq - 8)) /
          (2 * (rq + sq + 1) * (g - 2) * (g - 1)),
        -(rq * (sq - 1) * (sq + 1) * (rq + 2) * (rq + 1) * (g + 4)) /
          (12 * (rq + sq + 1) * (g - 2) * (g - 1))) := rfl

/-- Normalized pushforward $\sigma_*^{\beta=1}(c_1(\mathcal{F})) =
\sigma_*^{\beta=1}(\sigma^*\lambda) - \sigma_*^{\beta=1}(\mathfrak{b}) +
2\,\sigma_*^{\beta=1}(\mathfrak{a})$. -/
def khoslaNormalizedPushChernF (r s : ℕ) : ℚ × ℚ :=
  khoslaNormalizedPushLambda r s - khoslaNormalizedPushB r s +
    (2 : ℚ) • khoslaNormalizedPushA r s

/-- Definitional unfolding of `khoslaNormalizedPushChernF`. -/
lemma khoslaNormalizedPushChernF_def (r s : ℕ) :
    khoslaNormalizedPushChernF r s =
      khoslaNormalizedPushLambda r s - khoslaNormalizedPushB r s +
        (2 : ℚ) • khoslaNormalizedPushA r s := rfl

/-- Normalized equal-rank Koszul determinant partial class
$\sigma_*^{\beta=1}(c_1(\mathcal{F})) - (r + 2)\,\sigma_*^{\beta=1}(c_1(\mathcal{E}))$. -/
def khoslaEqualRankKoszulPartial (r s : ℕ) : ℚ × ℚ :=
  khoslaNormalizedPushChernF r s - ((r : ℚ) + 2) • khoslaNormalizedPushChernE r s

/-- Definitional unfolding of `khoslaEqualRankKoszulPartial`. -/
lemma khoslaEqualRankKoszulPartial_def (r s : ℕ) :
    khoslaEqualRankKoszulPartial r s =
      khoslaNormalizedPushChernF r s - ((r : ℚ) + 2) • khoslaNormalizedPushChernE r s := rfl

/-- Cover-degree- and scale-independent slope elimination for Khosla--Farkas weighted partial
classes with minimal boundary coefficient at $\delta_0$. -/
theorem curveDivisorSlope_of_khosla_weighted_partial {r s : ℕ}
    {D : CurveModuliPicQ (khoslaGenus r s)}
    (hle : ∀ i, D.boundaryNegCoeff 0 ≤ D.boundaryNegCoeff i)
    {β u v : ℚ} (hβ : 0 < β) (hu : 0 < u)
    (hres : partialRestrict (khoslaGenus r s) D =
      β • (u • khoslaNormalizedPushChernF r s - v • khoslaNormalizedPushChernE r s)) :
    D.curveDivisorSlope =
      (khoslaNormalizedPushChernF r s - (v / u) • khoslaNormalizedPushChernE r s).1 /
        (khoslaNormalizedPushChernF r s - (v / u) • khoslaNormalizedPushChernE r s).2 := by
  rw [CurveModuliPicQ.curveDivisorSlope_eq_div_zero_of_le hle, ← partialRestrict_fst,
    ← partialRestrict_snd, hres]
  have hscale : u • khoslaNormalizedPushChernF r s - v • khoslaNormalizedPushChernE r s =
      u • (khoslaNormalizedPushChernF r s - (v / u) • khoslaNormalizedPushChernE r s) := by
    rw [smul_sub, smul_smul, mul_div_cancel₀ v hu.ne']
  rw [hscale, smul_smul]
  exact mul_div_mul_left _ _ (mul_pos hβ hu).ne'

/-- At $(r, s) = (4, 2)$ (genus $10$), `khoslaEqualRankKoszulPartial 4 2` equals $(7, 1)$. -/
@[simp, grind =] theorem khoslaEqualRankKoszulPartial_four_two :
    khoslaEqualRankKoszulPartial 4 2 = (7, 1) := by
  ext <;>
    simp [khoslaEqualRankKoszulPartial_def, khoslaNormalizedPushChernF_def,
      khoslaNormalizedPushChernE_def, khoslaNormalizedPushA_def, khoslaNormalizedPushB_def] <;>
    norm_num

/-- **Farkas--Popa genus-$10$ slope theorem**: at $(r, s) = (4, 2)$ ($g = 10$, $d = 12$), the
equal-rank Koszul determinant partial class has slope $7 < 6 + 12 / 11 =
\mathrm{brillNoetherSlope}(10)$. -/
theorem farkasPopa_genus10_slope_lt_brillNoetherSlope :
    (khoslaEqualRankKoszulPartial 4 2).1 / (khoslaEqualRankKoszulPartial 4 2).2 = 7 ∧
      (khoslaEqualRankKoszulPartial 4 2).1 / (khoslaEqualRankKoszulPartial 4 2).2 <
        brillNoetherSlope 10 := by
  rw [khoslaEqualRankKoszulPartial_four_two, brillNoetherSlope_def]
  constructor <;> norm_num

/-- **Farkas genus-$12$ quadric-pencil slope theorem**: at $(r, s) = (5, 2)$ ($g = 12$, $d = 15$,
weight $w = 38 / 6$), the normalized partial class equals $(373 / 33, 18 / 11)$ with slope
$373 / 54 < 6 + 12 / 13 = \mathrm{brillNoetherSlope}(12)$. -/
theorem farkas_genus12_pencil_slope_lt_brillNoetherSlope :
    khoslaNormalizedPushChernF 5 2 - (38 / 6 : ℚ) • khoslaNormalizedPushChernE 5 2 =
        (373 / 33, 18 / 11) ∧
      (373 / 33 : ℚ) / (18 / 11 : ℚ) < brillNoetherSlope 12 := by
  constructor
  · ext <;>
      simp [khoslaNormalizedPushChernF_def, khoslaNormalizedPushChernE_def,
        khoslaNormalizedPushA_def, khoslaNormalizedPushB_def] <;>
      norm_num
  · rw [brillNoetherSlope_def]; norm_num

end KhoslaFarkasPushforward

/-! ### 6. $7\lambda - \delta_0$ decomposition, Hurwitz twist elimination, and excision lifting -/

section BignessAndHurwitz

/-- Explicit ample-plus-avoiding-plus-boundary decomposition of $7\lambda - \delta_0 \in
\mathrm{Pic}(\overline{\mathcal{M}}_g)_{\mathbb{Q}}$ from $\kappa_1 \in \mathrm{amp}$ and
$D \in \mathrm{avoiding}$ with positive boundary and slope $s < 7$, with convex weights
$t = (7 - s) / (12 - s)$ and $1 - t = 5 / (12 - s)$. -/
theorem seven_lambda_sub_deltaZero_decomp {g : ℕ}
    {amp avoiding : ConvexCone ℚ (CurveModuliPicQ g)}
    (hκ : mumfordKappaOne g ∈ amp)
    {D : CurveModuliPicQ g} (hD : D ∈ avoiding) (hDpos : D.HasPositiveBoundary)
    (hs : D.curveDivisorSlope < 7) :
    ∃ (H D_av : CurveModuliPicQ g) (w : Fin (g / 2 + 1) → ℚ),
      H ∈ amp ∧ D_av ∈ avoiding ∧ (∀ i, 0 ≤ w i) ∧
      (7 : ℚ) • hodgeClass g - boundaryClass g 0 =
        H + D_av + ∑ i : Fin (g / 2 + 1), w i • boundaryClass g i := by
  set m : ℚ := D.minBoundaryCoeff
  have hm : 0 < m := hDpos.minBoundaryCoeff_pos
  set s : ℚ := D.curveDivisorSlope
  have h12s : 0 < 12 - s := by linarith
  set t : ℚ := (7 - s) / (12 - s)
  have ht_pos : 0 < t := div_pos (by linarith) h12s
  have h1t_eq : 1 - t = 5 / (12 - s) := by simp only [t]; field_simp [h12s.ne']; ring
  have h1t_pos : 0 < 1 - t := by rw [h1t_eq]; exact div_pos (by norm_num) h12s
  let w : Fin (g / 2 + 1) → ℚ := fun i ↦
    if i = 0 then (1 - t) * (m⁻¹ * D.boundaryNegCoeff 0 - 1)
    else t + (1 - t) * (m⁻¹ * D.boundaryNegCoeff i)
  have hw : ∀ i : Fin (g / 2 + 1), 0 ≤ w i := fun i ↦ by
    dsimp only [w]
    split_ifs
    · exact mul_nonneg h1t_pos.le
        (sub_nonneg.mpr ((one_le_inv_mul₀ hm).mpr (D.minBoundaryCoeff_le 0)))
    · exact add_nonneg ht_pos.le
        (mul_nonneg h1t_pos.le (mul_nonneg (inv_nonneg.mpr hm.le) (hDpos i).le))
  refine ⟨t • mumfordKappaOne g, ((1 - t) * m⁻¹) • D, w,
    amp.smul_mem ht_pos hκ, avoiding.smul_mem (mul_pos h1t_pos (inv_pos.mpr hm)) hD, hw, ?_⟩
  ext j
  · simp only [CurveModuliPicQ.sub_lambdaCoeff, CurveModuliPicQ.add_lambdaCoeff,
      CurveModuliPicQ.smul_lambdaCoeff, hodgeClass_lambdaCoeff, boundaryClass_lambdaCoeff,
      mumfordKappaOne_lambdaCoeff, CurveModuliPicQ.sum_lambdaCoeff, mul_one, mul_zero,
      sub_zero, Finset.sum_const_zero, add_zero]
    have hlam : D.lambdaCoeff = s * m := (div_eq_iff hm.ne').mp rfl
    rw [hlam, h1t_eq]; simp only [t]; field_simp [h12s.ne', hm.ne']; ring
  · simp only [CurveModuliPicQ.sub_boundaryNegCoeff, CurveModuliPicQ.add_boundaryNegCoeff,
      CurveModuliPicQ.smul_boundaryNegCoeff, hodgeClass_boundaryNegCoeff,
      boundaryClass_boundaryNegCoeff, mumfordKappaOne_boundaryNegCoeff,
      CurveModuliPicQ.sum_boundaryNegCoeff, mul_zero, zero_sub, mul_one, mul_ite, mul_neg,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    dsimp only [w]
    rcases eq_or_ne j 0 with rfl | hj <;> [simp only [↓reduceIte]; simp only [hj, ↓reduceIte]] <;>
      ring

/-- **Bigness of $7\lambda - \delta_0$**: whenever $\kappa_1 \in \mathrm{amp}$, every boundary
class $\delta_i$ lies in $\mathrm{eff}$, and some $D \in \mathrm{eff}$ has positive boundary and
slope $< 7$, the class $7\lambda - \delta_0$ satisfies `amp.IsBigOn eff` (in particular on
$\overline{\mathcal{M}}_{2k - 1}$ for $k \ge 12$). -/
theorem seven_lambda_sub_deltaZero_isBigOn {g : ℕ}
    {amp eff : ConvexCone ℚ (CurveModuliPicQ g)}
    (hκ : mumfordKappaOne g ∈ amp)
    (hδ : ∀ i : Fin (g / 2 + 1), boundaryClass g i ∈ eff)
    (hD : ∃ D ∈ eff, D.HasPositiveBoundary ∧ D.curveDivisorSlope < 7) :
    amp.IsBigOn eff ((7 : ℚ) • hodgeClass g - boundaryClass g 0) := by
  rcases hD with ⟨D, hDeff, hDpos, hs⟩
  obtain ⟨H, D_av, w, hH, hDav, hw, hdecomp⟩ :=
    seven_lambda_sub_deltaZero_decomp hκ hDeff hDpos hs
  refine ⟨H, hH, D_av + ∑ i : Fin (g / 2 + 1), w i • boundaryClass g i,
    ConvexCone.add_sum_nonneg_smul_mem hDav Finset.univ (fun i _ ↦ hw i) (fun i _ ↦ hδ i), ?_⟩
  rw [hdecomp, add_assoc]

/-- Non-vacuity and non-tautology witnesses for `ConvexCone.IsBigOn` on the `[Nontrivial]`
rational Picard space `CurveModuliPicQ g`. -/
theorem exists_and_exists_not_isBigOn (g : ℕ) :
    let amp : ConvexCone ℚ (CurveModuliPicQ g) :=
      { carrier := {D | 0 < D.lambdaCoeff}
        smul_mem' _ hc _ hx := by simpa using mul_pos hc hx
        add_mem' _ hx _ hy := by simpa using add_pos hx hy }
    let eff : ConvexCone ℚ (CurveModuliPicQ g) :=
      { carrier := {D | 0 ≤ D.lambdaCoeff}
        smul_mem' _ hc _ hx := by simpa using mul_nonneg hc.le hx
        add_mem' _ hx _ hy := by simpa using add_nonneg hx hy }
    amp.IsBigOn eff (hodgeClass g) ∧ ¬ amp.IsBigOn eff (0 : CurveModuliPicQ g) := by
  dsimp only
  refine ⟨⟨hodgeClass g, by simp, 0, by simp, (add_zero _).symm⟩, ?_⟩
  rintro ⟨H, hH, F, hF, h0⟩
  have hlam : (0 : ℚ) = H.lambdaCoeff + F.lambdaCoeff := congrArg CurveModuliPicQ.lambdaCoeff h0
  have hH' : 0 < H.lambdaCoeff := hH
  have hF' : 0 ≤ F.lambdaCoeff := hF
  linarith

section HurwitzTwistElimination

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

/-- Twist-invariant Hurwitz tautological combination
$\gamma_k(\mathfrak{a}, \mathfrak{b}) = \mathfrak{b} - \frac{2k - 2}{k}\mathfrak{a}$. -/
def hurwitzGamma (k : ℕ) (a b : M) : M := b - ((2 * (k : ℚ) - 2) / (k : ℚ)) • a

/-- Definitional unfolding of `hurwitzGamma`. -/
lemma hurwitzGamma_def (k : ℕ) (a b : M) :
    hurwitzGamma k a b = b - ((2 * (k : ℚ) - 2) / (k : ℚ)) • a := rfl

/-- Twist-separated expansion of $c_1(\mathcal{E})$ in terms of `hurwitzGamma`. -/
theorem hurwitz_chernE_eq_gamma {k : ℕ} (hk : k ≠ 0) {lam a b cE : M}
    (hcE : cE = lam - (1 / 2 : ℚ) • b + (((k : ℚ) - 2) / (2 * (k : ℚ))) • a) :
    cE = lam - (1 / 2 : ℚ) • hurwitzGamma k a b - (1 / 2 : ℚ) • a := by
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hc : ((k : ℚ) - 2) / (2 * (k : ℚ)) =
      (1 / 2 : ℚ) * ((2 * (k : ℚ) - 2) / (k : ℚ)) - (1 / 2 : ℚ) := by field_simp [hk_ne]; ring
  rw [hcE, hurwitzGamma_def, hc]; module

/-- Twist-separated expansion of $c_1(\mathcal{F})$ in terms of `hurwitzGamma`. -/
theorem hurwitz_chernF_eq_gamma {k : ℕ} (hk : k ≠ 0) {lam a b d0 cF : M}
    (hcF : cF = (13 : ℚ) • lam + (2 : ℚ) • a - (3 : ℚ) • b - d0) :
    cF = (13 : ℚ) • lam - (3 : ℚ) • hurwitzGamma k a b - d0 -
      ((4 * (k : ℚ) - 6) / (k : ℚ)) • a := by
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hc : (2 : ℚ) = (3 : ℚ) * ((2 * (k : ℚ) - 2) / (k : ℚ)) -
      (4 * (k : ℚ) - 6) / (k : ℚ) := by field_simp [hk_ne]; ring
  rw [hcF, hurwitzGamma_def]; conv_lhs => rw [hc]
  module

/-- **Hurwitz weighted Chern canonical decomposition**: in any `ℚ`-module `M`, for $k \neq 0$
(in particular $k \ge 4$) and classes satisfying the GRR and KKZ equations,
$u\,c_1(\mathcal{F}) - v\,c_1(\mathcal{E}) = (\frac{v}{2} - 3u) K + (7u - v)(7\lambda - d_0) +
(\frac{v}{2} - \frac{4k - 6}{k}u)\mathfrak{a}$. -/
theorem hurwitz_weightedChern_canonical_decomp {k : ℕ} (hk : k ≠ 0)
    {lam a b d0 cE cF K : M}
    (hcE : cE = lam - (1 / 2 : ℚ) • b + (((k : ℚ) - 2) / (2 * (k : ℚ))) • a)
    (hcF : cF = (13 : ℚ) • lam + (2 : ℚ) • a - (3 : ℚ) • b - d0)
    (hK : K = (12 : ℚ) • lam - (2 : ℚ) • d0 + hurwitzGamma k a b)
    (u v : ℚ) :
    u • cF - v • cE =
      (v / 2 - 3 * u) • K +
        (7 * u - v) • ((7 : ℚ) • lam - d0) +
        (v / 2 - ((4 * (k : ℚ) - 6) / (k : ℚ)) * u) • a := by
  rw [hurwitz_chernF_eq_gamma hk hcF, hurwitz_chernE_eq_gamma hk hcE, hK]; module

end HurwitzTwistElimination

section ExcisionLifting

variable {ι A B : Type*} [Fintype ι] [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]

private lemma exists_nonneg_excision_split {res : A →ₗ[ℚ] B} {eff : ConvexCone ℚ A}
    {D : ι → A} (h0 : (0 : A) ∈ eff)
    (hker : LinearMap.ker res = Submodule.span ℚ (Set.range D))
    (hD : ∀ α, D α ∈ eff) {X Y : A} {c : ℚ} (hc : 0 < c)
    (hres : res (c • X) = res Y) :
    ∃ (w : ι → ℚ) (En : A), (∀ α, 0 ≤ w α) ∧ (∑ α, w α • D α) ∈ eff ∧ En ∈ eff ∧
      c • (X + ∑ α, w α • D α) = Y + En := by
  have hmem : Y - c • X ∈ LinearMap.ker res := by rw [LinearMap.mem_ker, map_sub, hres, sub_self]
  rw [hker] at hmem
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem
  let w : ι → ℚ := fun α ↦ c⁻¹ * max (f α) 0
  have hw : ∀ α, 0 ≤ w α := fun _ ↦ mul_nonneg (inv_nonneg.mpr hc.le) (le_max_right _ _)
  let En : A := ∑ α, max (-f α) 0 • D α
  have hEn : En ∈ eff :=
    ConvexCone.sum_nonneg_smul_mem h0 Finset.univ (fun _ _ ↦ le_max_right _ _) (fun α _ ↦ hD α)
  have hE : (∑ α, w α • D α) ∈ eff :=
    ConvexCone.sum_nonneg_smul_mem h0 Finset.univ (fun α _ ↦ hw α) (fun α _ ↦ hD α)
  refine ⟨w, En, hw, hE, hEn, ?_⟩
  have hsum_eq : c • (∑ α, w α • D α) = (∑ α, f α • D α) + En := by
    simp only [En, w, Finset.smul_sum, ← mul_smul, mul_inv_cancel_left₀ hc.ne',
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← add_smul]; congr 1
    rcases le_total 0 (f α) with hx | hx
    · rw [max_eq_left hx, max_eq_right (by linarith : -f α ≤ 0)]; ring
    · rw [max_eq_right hx, max_eq_left (by linarith : 0 ≤ -f α)]; ring
  rw [smul_add, hsum_eq, hf]; abel

/-- **Excision-lifting bigness perturbation**: for any `ℚ`-linear restriction `res : A →ₗ[ℚ] B`,
cones `amp, eff` with `0 ∈ eff`, and finite boundary family `D : ι → A` in `eff` spanning
`ker res`, if `res (c • X) = res (D_big + E_eff)` with `c > 0`, `amp.IsBigOn eff D_big`, and
`E_eff ∈ eff`, then there exists `E = ∑ α, w α • D α ∈ eff` (`w α ≥ 0`) with
`amp.IsBigOn eff (X + E)`. -/
theorem exists_compactType_perturbation_isBigOn {res : A →ₗ[ℚ] B}
    {amp eff : ConvexCone ℚ A} {D : ι → A} (h0 : (0 : A) ∈ eff)
    (hker : LinearMap.ker res = Submodule.span ℚ (Set.range D))
    (hD : ∀ α, D α ∈ eff) {X D_big E_eff : A} {c : ℚ} (hc : 0 < c)
    (hbig : amp.IsBigOn eff D_big) (heff : E_eff ∈ eff)
    (hres : res (c • X) = res (D_big + E_eff)) :
    ∃ E ∈ eff,
      (∃ w : ι → ℚ, (∀ α, 0 ≤ w α) ∧ E = ∑ α, w α • D α) ∧
      amp.IsBigOn eff (X + E) := by
  obtain ⟨w, En, hw, hE, hEn, hrel⟩ := exists_nonneg_excision_split h0 hker hD hc hres
  refine ⟨∑ α, w α • D α, hE, ⟨w, hw, rfl⟩, ?_⟩
  have hc_big : amp.IsBigOn eff (c • (X + ∑ α, w α • D α)) := by
    rw [hrel, add_assoc]; exact hbig.add_right (eff.add_mem heff hEn)
  simpa [inv_smul_smul₀ hc.ne'] using hc_big.smul (inv_pos.mpr hc)

/-- **Excision-lifting effectivity perturbation**: under the same excision hypotheses, if
`res (c • X) = res E_eff` with `c > 0` and `E_eff ∈ eff`, then there exists
`E = ∑ α, w α • D α ∈ eff` (`w α ≥ 0`) with `X + E ∈ eff`. -/
theorem exists_compactType_perturbation_mem_cone {res : A →ₗ[ℚ] B}
    {eff : ConvexCone ℚ A} {D : ι → A} (h0 : (0 : A) ∈ eff)
    (hker : LinearMap.ker res = Submodule.span ℚ (Set.range D))
    (hD : ∀ α, D α ∈ eff) {X E_eff : A} {c : ℚ} (hc : 0 < c)
    (heff : E_eff ∈ eff) (hres : res (c • X) = res E_eff) :
    ∃ E ∈ eff,
      (∃ w : ι → ℚ, (∀ α, 0 ≤ w α) ∧ E = ∑ α, w α • D α) ∧
      X + E ∈ eff := by
  obtain ⟨w, En, hw, hE, hEn, hrel⟩ := exists_nonneg_excision_split h0 hker hD hc hres
  refine ⟨∑ α, w α • D α, hE, ⟨w, hw, rfl⟩, ?_⟩
  have hc_eff : c • (X + ∑ α, w α • D α) ∈ eff := by rw [hrel]; exact eff.add_mem heff hEn
  simpa [inv_smul_smul₀ hc.ne'] using eff.smul_mem (inv_pos.mpr hc) hc_eff

end ExcisionLifting

end BignessAndHurwitz

end AlgebraicGeometry
