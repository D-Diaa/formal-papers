module

public import PaperLib.Geometry.StrebelDessinModuli.StrebelPredicate.Defs
public import PaperLib.Geometry.StrebelDessinModuli.StrebelPredicate.Mobius
public import PaperLib.Geometry.StrebelDessinModuli.StrebelPredicate.ThreePole

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Four-Pole Legendre Normal Form, $\mathfrak{S}_3$ Orbit, and Real Coaxial Folding

Theory (under standard Lean axioms) of four-pole unit-residue meromorphic quadratic differentials on
`OnePoint ℂ`,
their Legendre normal form `fourPoleQuadDiff w μ`, $\mathfrak{S}_3$ anharmonic cross-ratio orbit,
Klein four-group invariance, zero-locus rigidity, and real coaxial folding.

## Main declarations

* `fourPoleSet`, `fourPoleNumerator`, `fourPoleQuadDiff`, `existsUnique_fourPoleQuadDiff`.
* `pullback_one_sub_fourPoleQuadDiff`, `pullback_inv_fourPoleQuadDiff`, `exists_klein_gl_to_param`,
  `eq_of_zeroSet_fourPoleQuadDiff_eq`, `isMobiusEquiv_fourPoleQuadDiff_iff`.
* `realStrebelMu`, `realFourPoleFold`, `isMobiusEquiv_realFourPoleFold`,
  `im_eq_zero_of_isMobiusEquiv_fourPole`, `eq_realStrebelMu_of_isMobiusEquiv_fourPole`.
-/

@[expose] public noncomputable section

open Filter Function IsManifold OnePoint Polynomial Set Topology
open scoped Manifold MatrixGroups

namespace TauCeti.RiemannSurface

open AlgebraicGeometry WeilDivisor

/-! ### 4. Four-Pole Legendre Normal Form, $\mathfrak{S}_3$ Orbit, and Real Coaxial Folding -/

/-- The Legendre-normalized four-pole set `{0, 1, w, ∞}` on `OnePoint ℂ`. -/
def fourPoleSet (w : ℂ) : Finset (OnePoint ℂ) := by
  classical exact {((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (w : OnePoint ℂ), ∞}

/-- Membership characterization of the four-pole set `fourPoleSet w = {0, 1, w, ∞}`. -/
@[simp, grind =]
theorem mem_fourPoleSet (w : ℂ) (x : OnePoint ℂ) :
    x ∈ fourPoleSet w ↔
      x = ((0 : ℂ) : OnePoint ℂ) ∨ x = ((1 : ℂ) : OnePoint ℂ) ∨ x = (w : OnePoint ℂ) ∨ x = ∞ := by
  classical simp [fourPoleSet]

/-- For `w ∉ {0, 1}`, `fourPoleSet w` has cardinality `4`. -/
theorem card_fourPoleSet {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) : (fourPoleSet w).card = 4 := by
  classical
  change ({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (w : OnePoint ℂ), ∞} :
    Finset (OnePoint ℂ)).card = 4
  rw [Finset.card_insert_of_notMem (by simp [hw0.symm]),
    Finset.card_insert_of_notMem (by simp [hw1.symm]),
    Finset.card_insert_of_notMem (by simp), Finset.card_singleton]

private theorem pi_ne_zero_C : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

/-- The monic quartic numerator polynomial of `fourPoleQuadDiff w μ`. -/
def fourPoleNumerator (w μ : ℂ) : Polynomial ℂ :=
  (X - 1) ^ 2 * (X - C w) ^ 2 + X ^ 2 * (X - C w) ^ 2 + X ^ 2 * (X - 1) ^ 2 +
    (C μ - 2 * X) * X * (X - 1) * (X - C w)

/-- Definitional expansion of `fourPoleNumerator w μ`. -/
theorem fourPoleNumerator_def (w μ : ℂ) :
    fourPoleNumerator w μ =
      (X - 1) ^ 2 * (X - C w) ^ 2 + X ^ 2 * (X - C w) ^ 2 + X ^ 2 * (X - 1) ^ 2 +
        (C μ - 2 * X) * X * (X - 1) * (X - C w) := rfl

private theorem fourPoleNumerator_eq_expanded (w μ : ℂ) :
    fourPoleNumerator w μ = X ^ 4 + C (μ - 2 * w - 2) * X ^ 3 +
      C (2 * w ^ 2 + 2 * w + 2 - μ * w - μ) * X ^ 2 + C (w * (μ - 2 * w - 2)) * X + C (w ^ 2) := by
  rw [fourPoleNumerator]; simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]; ring

private theorem analyticAt_eval_poly (P : Polynomial ℂ) (z : ℂ) :
    AnalyticAt ℂ (fun u ↦ P.eval u) z := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; fun_prop
  | monomial n a => simp only [Polynomial.eval_monomial]; fun_prop

/-- `fourPoleNumerator w μ` is a monic polynomial. -/
theorem monic_fourPoleNumerator (w μ : ℂ) : (fourPoleNumerator w μ).Monic := by
  rw [fourPoleNumerator_eq_expanded, add_assoc, add_assoc, add_assoc]
  refine (monic_X_pow 4).add_of_left ?_
  have hle : (C (μ - 2 * w - 2) * X ^ 3 + (C (2 * w ^ 2 + 2 * w + 2 - μ * w - μ) * X ^ 2 +
      (C (w * (μ - 2 * w - 2)) * X + C (w ^ 2)))).degree ≤ 3 := by compute_degree!
  exact lt_of_le_of_lt hle (by rw [degree_X_pow]; decide)

/-- `fourPoleNumerator w μ` has degree `4`. -/
@[simp, grind =]
theorem natDegree_fourPoleNumerator (w μ : ℂ) : (fourPoleNumerator w μ).natDegree = 4 := by
  rw [fourPoleNumerator_eq_expanded]; compute_degree!

private theorem fourPoleNumerator_exceptional (w : ℂ) :
    fourPoleNumerator w (2 * (1 - w)) = (X ^ 2 - C (2 * w) * X + C w) ^ 2 ∧
    fourPoleNumerator w (2 * (1 + w)) = (X ^ 2 - C w) ^ 2 ∧
    fourPoleNumerator w (2 * (w - 1)) = (X ^ 2 - 2 * X + C w) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [fourPoleNumerator]; simp only [map_add, map_sub, map_mul, map_one, map_ofNat]; ring)

/-- For `w ∉ {0, 1}`, `fourPoleNumerator w μ` is separable iff `μ` avoids the three double-zero
accessory values `2(1 - w)`, `2(1 + w)`, and `2(w - 1)`. -/
theorem separable_fourPoleNumerator_iff {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) (μ : ℂ) :
    (fourPoleNumerator w μ).Separable ↔
      ¬ (μ = 2 * (1 - w) ∨ μ = 2 * (1 + w) ∨ μ = 2 * (w - 1)) := by
  rw [Polynomial.Separable, Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) (K := ℂ)]
  have hder : ∀ z : ℂ, (fourPoleNumerator w μ).derivative.eval z =
      4 * z ^ 3 + 3 * (μ - 2 * w - 2) * z ^ 2 + 2 * (2 * w ^ 2 + 2 * w + 2 - μ * w - μ) * z +
        w * (μ - 2 * w - 2) := fun z ↦ by
    rw [fourPoleNumerator_eq_expanded]; simp [Polynomial.derivative_pow]; ring
  have hev : ∀ z : ℂ, (fourPoleNumerator w μ).eval z =
      (z - 1) ^ 2 * (z - w) ^ 2 + z ^ 2 * (z - w) ^ 2 + z ^ 2 * (z - 1) ^ 2 +
        (μ - 2 * z) * z * (z - 1) * (z - w) := fun z ↦ by simp [fourPoleNumerator]
  constructor
  · intro hsep hexc
    have hsq : ∃ Q : Polynomial ℂ, Q.natDegree = 2 ∧ fourPoleNumerator w μ = Q ^ 2 := by
      rcases hexc with rfl | rfl | rfl
      · exact ⟨_, by compute_degree!, (fourPoleNumerator_exceptional w).1⟩
      · exact ⟨_, by compute_degree!, (fourPoleNumerator_exceptional w).2.1⟩
      · exact ⟨_, by compute_degree!, (fourPoleNumerator_exceptional w).2.2⟩
    obtain ⟨Q, hQdeg, hQeq⟩ := hsq
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root Q (by rw [Polynomial.degree_eq_natDegree (by
      intro h0; rw [h0] at hQdeg; simp at hQdeg), hQdeg]; decide)
    rcases hsep z with h1 | h2
    · exact h1 (by simp [hQeq, Polynomial.IsRoot.def.mp hz])
    · exact h2 (by simp [hQeq, Polynomial.derivative_pow, Polynomial.IsRoot.def.mp hz])
  · intro hnot z; by_contra hboth; push Not at hboth
    have hN : (fourPoleNumerator w μ).eval z = 0 := by simpa using hboth.1
    have hN' : (fourPoleNumerator w μ).derivative.eval z = 0 := by simpa using hboth.2
    have hz0 : z ≠ 0 := fun h0 ↦ hw0 (sq_eq_zero_iff.mp (by simpa [hev, h0] using hN))
    have hz1 : z - 1 ≠ 0 := fun h1 ↦ hw1 (by
      have h1' : z = 1 := sub_eq_zero.mp h1
      exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (by simpa [hev, h1'] using hN))).symm)
    have hzw : z - w ≠ 0 := fun hzw' ↦ by
      have hzw'' : z = w := sub_eq_zero.mp hzw'
      rcases mul_eq_zero.mp (by simpa [hev, hzw''] using hN : w ^ 2 * (w - 1) ^ 2 = 0) with h | h
      · exact hw0 (sq_eq_zero_iff.mp h)
      · exact hw1 (sub_eq_zero.mp (sq_eq_zero_iff.mp h))
    have hR : z * (z - 1) * (z - w) ≠ 0 := mul_ne_zero (mul_ne_zero hz0 hz1) hzw
    have hprod : (z ^ 2 - w) * (z ^ 2 - 2 * w * z + w) * (z ^ 2 - 2 * z + w) = 0 := by
      have h0 : (fourPoleNumerator w μ).derivative.eval z * (z * (z - 1) * (z - w)) -
          (fourPoleNumerator w μ).eval z * (3 * z ^ 2 - 2 * (w + 1) * z + w) = 0 := by
        rw [hN, hN']; ring
      rw [hder, hev] at h0; linear_combination h0
    rcases mul_eq_zero.mp hprod with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · refine hnot (Or.inr (Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_right hR))))
        rw [hev] at hN; linear_combination hN - (z ^ 2 - w) * h1
      · refine hnot (Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_right hR)))
        rw [hev] at hN; linear_combination hN - (z ^ 2 - 2 * w * z + w) * h2
    · refine hnot (Or.inr (Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_right hR))))
      rw [hev] at hN; linear_combination hN - (z ^ 2 - 2 * z + w) * h3

/-- Rational coefficient function of `fourPoleQuadDiff w μ` on `OnePoint ℂ`. -/
def fourPoleCoeff (w μ : ℂ) : OnePoint ℂ → ℂ :=
  fun x ↦ OnePoint.rec 0 (fun z : ℂ ↦ -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
    (fourPoleNumerator w μ).eval z / (z ^ 2 * (z - 1) ^ 2 * (z - w) ^ 2)) x

/-- The Legendre-normalized four-pole quadratic differential `q_{w, μ}` on `OnePoint ℂ`. -/
def fourPoleQuadDiff (w μ : ℂ) : QuadraticDifferential (OnePoint ℂ) :=
  fourPoleCoeff w μ • sphereCoordinateDifferential.sq

/-- Affine-chart rational coefficient formula for `fourPoleQuadDiff w μ`. -/
@[simp, grind =]
theorem coeff_fourPoleQuadDiff_affineChart (w μ z : ℂ) :
    (fourPoleQuadDiff w μ).coeff affineChart z = -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
      (fourPoleNumerator w μ).eval z / (z ^ 2 * (z - 1) ^ 2 * (z - w) ^ 2) := by
  rw [fourPoleQuadDiff, QuadraticDifferential.coeff_smul, QuadraticDifferential.coeff_sq,
    coeff_sphereCoordinateDifferential_affineChart]
  simp only [Pi.mul_apply, comp_apply, OnePoint.affineChart_symm_apply, Pi.pow_apply, one_pow,
    mul_one]; rfl

/-- `fourPoleQuadDiff w μ` takes the canonical totalized value `0` at every pole in
`fourPoleSet w`. -/
theorem fourPoleQuadDiff_apply_eq_zero {w μ : ℂ} {p : OnePoint ℂ} (hp : p ∈ fourPoleSet w) :
    fourPoleQuadDiff w μ p = 0 := by
  have h0 : fourPoleCoeff w μ p = 0 := by
    rw [mem_fourPoleSet] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · change -(1 / (4 * (Real.pi : ℂ) ^ 2)) * _ / ((0 : ℂ) ^ 2 * _ * _) = 0; simp
    · change -(1 / (4 * (Real.pi : ℂ) ^ 2)) * _ / (_ * ((1 : ℂ) - 1) ^ 2 * _) = 0; simp
    · change -(1 / (4 * (Real.pi : ℂ) ^ 2)) * _ / (_ * _ * (w - w) ^ 2) = 0; simp
    · rfl
  exact ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by
    change (fourPoleCoeff w μ p • sphereCoordinateDifferential.sq p) _ _ = 0; simp [h0]

private theorem coeff_fourPoleQuadDiff_partialFrac (w μ : ℂ) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hzw : z ≠ w) :
    (fourPoleQuadDiff w μ).coeff affineChart z = -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
      (1 / z ^ 2 + 1 / (z - 1) ^ 2 + 1 / (z - w) ^ 2 + (μ - 2 * z) / (z * (z - 1) * (z - w))) := by
  rw [coeff_fourPoleQuadDiff_affineChart]; simp only [fourPoleNumerator, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_ofNat]
  field_simp [hz0, sub_ne_zero.mpr hz1, sub_ne_zero.mpr hzw, pi_ne_zero_C]

private theorem coeff_fourPoleQuadDiff_invChart (w μ : ℂ) {u : ℂ} (hu : u ≠ 0) :
    (fourPoleQuadDiff w μ).coeff invChart u = -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
      ((1 - u) ^ 2 * (1 - w * u) ^ 2 + (1 - w * u) ^ 2 + (1 - u) ^ 2 +
        (μ * u - 2) * (1 - u) * (1 - w * u)) / (u ^ 2 * (1 - u) ^ 2 * (1 - w * u) ^ 2) := by
  rw [coeff_invChart_of_affineChart _ hu, coeff_fourPoleQuadDiff_affineChart]
  simp only [fourPoleNumerator, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_ofNat]
  by_cases h1 : 1 - u = 0
  · have hu1 : u = 1 := (sub_eq_zero.mp h1).symm; subst hu1; simp
  · by_cases h2 : 1 - w * u = 0
    · have hwu : u⁻¹ = w := by
        have := (sub_eq_zero.mp h2).symm; field_simp [hu]; linear_combination -this
      simp [h2, hwu]
    · have h1' : u⁻¹ - 1 ≠ 0 := fun h ↦ h1 (by
        have := sub_eq_zero.mp h; rw [inv_eq_one] at this; simp [this])
      have h2' : u⁻¹ - w ≠ 0 := fun h ↦ h2 (by
        have h' := sub_eq_zero.mp h; have := congrArg (· * u) h'
        rw [inv_mul_cancel₀ hu] at this; linear_combination this)
      field_simp [hu, h1, h2, h1', h2', pi_ne_zero_C]

/-- `fourPoleQuadDiff w μ` is meromorphic at every point of `OnePoint ℂ`. -/
theorem meromorphicAt_fourPoleQuadDiff (w μ : ℂ) (x : OnePoint ℂ) :
    (fourPoleQuadDiff w μ).MeromorphicAt x := by
  induction x using OnePoint.rec with
  | infty =>
    rw [QuadraticDifferential.meromorphicAt_def, OnePoint.chartAt_infty, OnePoint.invChart_infty]
    exact _root_.MeromorphicAt.congr (f := fun u : ℂ ↦ -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
        ((1 - u) ^ 2 * (1 - w * u) ^ 2 + (1 - w * u) ^ 2 + (1 - u) ^ 2 +
          (μ * u - 2) * (1 - u) * (1 - w * u)) / (u ^ 2 * (1 - u) ^ 2 * (1 - w * u) ^ 2))
      (by fun_prop) (eventually_nhdsWithin_of_forall fun _ hu ↦
        (coeff_fourPoleQuadDiff_invChart w μ hu).symm)
  | coe z =>
    rw [QuadraticDifferential.meromorphicAt_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe,
      show (fourPoleQuadDiff w μ).coeff affineChart = fun u : ℂ ↦ -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
        (fourPoleNumerator w μ).eval u / (u ^ 2 * (u - 1) ^ 2 * (u - w) ^ 2) from
        funext (coeff_fourPoleQuadDiff_affineChart w μ)]
    exact (analyticAt_const.meromorphicAt.mul
      (analyticAt_eval_poly (fourPoleNumerator w μ) z).meromorphicAt).div (by fun_prop)

/-- `fourPoleQuadDiff w μ` is holomorphic away from `fourPoleSet w`. -/
theorem holomorphicAt_fourPoleQuadDiff_of_notMem (w μ : ℂ) {x : OnePoint ℂ}
    (hx : x ∉ fourPoleSet w) : (fourPoleQuadDiff w μ).HolomorphicAt x := by
  induction x using OnePoint.rec with
  | infty => exact (hx (by simp)).elim
  | coe z =>
    have hz0 : z ≠ 0 := fun h ↦ hx (by simp [h])
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (by simp [h])
    have hzw : z - w ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (by simp [h])
    rw [QuadraticDifferential.holomorphicAt_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe,
      show (fourPoleQuadDiff w μ).coeff affineChart = fun u : ℂ ↦ -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
        (fourPoleNumerator w μ).eval u / (u ^ 2 * (u - 1) ^ 2 * (u - w) ^ 2) from
        funext (coeff_fourPoleQuadDiff_affineChart w μ)]
    exact (analyticAt_const.mul (analyticAt_eval_poly (fourPoleNumerator w μ) z)).div
      (by fun_prop) (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hz0) (pow_ne_zero 2 hz1))
        (pow_ne_zero 2 hzw))

/-- For `w ∉ {0, 1}`, `fourPoleQuadDiff w μ` has unit-circumference Jenkins--Strebel ring poles
at every `p ∈ fourPoleSet w`. -/
theorem isStrebelRingPole_fourPoleQuadDiff {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) (μ : ℂ)
    {p : OnePoint ℂ} (hp : p ∈ fourPoleSet w) : (fourPoleQuadDiff w μ).IsStrebelRingPole p 1 := by
  rw [mem_fourPoleSet] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · refine isStrebelRingPole_of_coeff_eventuallyEq zero_lt_one
      (meromorphicAt_fourPoleQuadDiff w μ _)
      (g := fun z ↦ -(1 / (4 * (Real.pi : ℂ) ^ 2)) * (fourPoleNumerator w μ).eval z /
        ((z - 1) ^ 2 * (z - w) ^ 2))
      (by
        rw [OnePoint.chartAt_coe, OnePoint.affineChart_coe]
        exact (analyticAt_const.mul (analyticAt_eval_poly (fourPoleNumerator w μ) 0)).div
          (by fun_prop) (mul_ne_zero (by norm_num) (pow_ne_zero 2 (sub_ne_zero.mpr hw0.symm))))
      (by simp [fourPoleNumerator]; field_simp [hw0, pi_ne_zero_C]; ring) ?_
    rw [OnePoint.chartAt_coe, OnePoint.affineChart_coe]
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [coeff_fourPoleQuadDiff_affineChart]; simp only [sub_zero, zpow_neg, zpow_ofNat, smul_eq_mul]
    have hz' : z ≠ 0 := hz; field_simp [hz', pi_ne_zero_C]
  · refine isStrebelRingPole_of_coeff_eventuallyEq zero_lt_one
      (meromorphicAt_fourPoleQuadDiff w μ _)
      (g := fun z ↦ -(1 / (4 * (Real.pi : ℂ) ^ 2)) * (fourPoleNumerator w μ).eval z /
        (z ^ 2 * (z - w) ^ 2))
      (by
        rw [OnePoint.chartAt_coe, OnePoint.affineChart_coe]
        exact (analyticAt_const.mul (analyticAt_eval_poly (fourPoleNumerator w μ) 1)).div
          (by fun_prop) (mul_ne_zero (by norm_num) (pow_ne_zero 2 (sub_ne_zero.mpr hw1.symm))))
      (by simp [fourPoleNumerator]; field_simp [sub_ne_zero.mpr hw1.symm, pi_ne_zero_C]; ring) ?_
    rw [OnePoint.chartAt_coe, OnePoint.affineChart_coe]
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [coeff_fourPoleQuadDiff_affineChart]; simp only [zpow_neg, zpow_ofNat, smul_eq_mul]
    have hz' : z - 1 ≠ 0 := sub_ne_zero.mpr hz; field_simp [hz', pi_ne_zero_C]
  · refine isStrebelRingPole_of_coeff_eventuallyEq zero_lt_one
      (meromorphicAt_fourPoleQuadDiff w μ _)
      (g := fun z ↦ -(1 / (4 * (Real.pi : ℂ) ^ 2)) * (fourPoleNumerator w μ).eval z /
        (z ^ 2 * (z - 1) ^ 2))
      (by
        rw [OnePoint.chartAt_coe, OnePoint.affineChart_coe]
        exact (analyticAt_const.mul (analyticAt_eval_poly (fourPoleNumerator w μ) w)).div
          (by fun_prop) (mul_ne_zero (pow_ne_zero 2 hw0) (pow_ne_zero 2 (sub_ne_zero.mpr hw1))))
      (by simp [fourPoleNumerator]; field_simp [hw0, sub_ne_zero.mpr hw1, pi_ne_zero_C]; ring) ?_
    rw [OnePoint.chartAt_coe, OnePoint.affineChart_coe]
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [coeff_fourPoleQuadDiff_affineChart]; simp only [zpow_neg, zpow_ofNat, smul_eq_mul]
    have hz' : z - w ≠ 0 := sub_ne_zero.mpr hz; field_simp [hz', pi_ne_zero_C]
  · refine isStrebelRingPole_of_coeff_eventuallyEq zero_lt_one
      (meromorphicAt_fourPoleQuadDiff w μ _)
      (g := fun u ↦ -(1 / (4 * (Real.pi : ℂ) ^ 2)) * ((1 - u) ^ 2 * (1 - w * u) ^ 2 +
        (1 - w * u) ^ 2 + (1 - u) ^ 2 + (μ * u - 2) * (1 - u) * (1 - w * u)) /
        ((1 - u) ^ 2 * (1 - w * u) ^ 2))
      (by rw [OnePoint.chartAt_infty, OnePoint.invChart_infty]; fun_prop (disch := norm_num))
      (by simp only [OnePoint.chartAt_infty, OnePoint.invChart_infty]; push_cast; ring) ?_
    rw [OnePoint.chartAt_infty, OnePoint.invChart_infty]
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [coeff_fourPoleQuadDiff_invChart w μ hu]
    simp only [sub_zero, zpow_neg, zpow_ofNat, smul_eq_mul]
    have hu' : u ≠ 0 := hu; field_simp [hu', pi_ne_zero_C]

/-- Away from `fourPoleSet w`, the meromorphic order of `fourPoleQuadDiff w μ` equals the root
multiplicity of `fourPoleNumerator w μ`. -/
theorem order_fourPoleQuadDiff_coe_of_notMem (w μ : ℂ) {z : ℂ}
    (hz : (z : OnePoint ℂ) ∉ fourPoleSet w) :
    (fourPoleQuadDiff w μ).order (z : OnePoint ℂ) =
      (((fourPoleNumerator w μ).rootMultiplicity z : ℤ) : WithTop ℤ) := by
  have hz0 : z ≠ 0 := fun h ↦ hz (by simp [h])
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hz (by simp [h])
  have hzw : z - w ≠ 0 := sub_ne_zero.mpr fun h ↦ hz (by simp [h])
  set k := (fourPoleNumerator w μ).rootMultiplicity z
  set Q := (fourPoleNumerator w μ) /ₘ (X - C z) ^ k
  have hQne : Q.eval z ≠ 0 :=
    Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero z (monic_fourPoleNumerator w μ).ne_zero
  have hden : z ^ 2 * (z - 1) ^ 2 * (z - w) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hz0) (pow_ne_zero 2 hz1)) (pow_ne_zero 2 hzw)
  rw [QuadraticDifferential.order_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe,
    _root_.meromorphicOrderAt_eq_int_iff (by
      simpa [QuadraticDifferential.meromorphicAt_def] using
        meromorphicAt_fourPoleQuadDiff w μ (z : OnePoint ℂ))]
  refine ⟨fun u ↦ -(1 / (4 * (Real.pi : ℂ) ^ 2)) * Q.eval u / (u ^ 2 * (u - 1) ^ 2 * (u - w) ^ 2),
    (analyticAt_const.mul (analyticAt_eval_poly Q z)).div
      (show AnalyticAt ℂ (fun u ↦ u ^ 2 * (u - 1) ^ 2 * (u - w) ^ 2) z by fun_prop) hden,
    div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (one_div_ne_zero
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 pi_ne_zero_C)))) hQne) hden,
    Eventually.of_forall fun u ↦ ?_⟩
  rw [coeff_fourPoleQuadDiff_affineChart, zpow_natCast, smul_eq_mul]
  have hfac := congrArg (Polynomial.eval u)
    (Polynomial.pow_mul_divByMonic_rootMultiplicity_eq (fourPoleNumerator w μ) z)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at hfac
  rw [← hfac]; ring

/-- Injectivity of the Legendre parametrization `(w, μ) ↦ fourPoleQuadDiff w μ` for `w ∉ {0, 1}`. -/
theorem fourPoleQuadDiff_eq_iff {w₁ w₂ μ₁ μ₂ : ℂ} (hw₁0 : w₁ ≠ 0) (hw₁1 : w₁ ≠ 1)
    (hw₂0 : w₂ ≠ 0) (hw₂1 : w₂ ≠ 1) :
    fourPoleQuadDiff w₁ μ₁ = fourPoleQuadDiff w₂ μ₂ ↔ w₁ = w₂ ∧ μ₁ = μ₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨rfl, rfl⟩ ↦ rfl⟩
  have hw_mem : (w₁ : OnePoint ℂ) ∈ fourPoleSet w₂ := by
    by_contra hnot
    have h1 := (isStrebelRingPole_fourPoleQuadDiff hw₁0 hw₁1 μ₁
      (p := (w₁ : OnePoint ℂ)) (by simp)).2.2.1
    have h2 := (holomorphicAt_fourPoleQuadDiff_of_notMem w₂ μ₂ hnot).order_nonneg
    rw [heq] at h1; rw [h1] at h2
    exact (by decide : ¬ ((0 : WithTop ℤ) ≤ ((-2 : ℤ) : WithTop ℤ))) h2
  have hw_eq : w₁ = w₂ := by
    rw [mem_fourPoleSet] at hw_mem
    rcases hw_mem with h | h | h | h
    · exact (hw₁0 (OnePoint.coe_injective h)).elim
    · exact (hw₁1 (OnePoint.coe_injective h)).elim
    · exact OnePoint.coe_injective h
    · exact (OnePoint.coe_ne_infty w₁ h).elim
  subst hw_eq; refine ⟨rfl, ?_⟩
  obtain ⟨z, -, hzn⟩ := (Set.infinite_univ.sdiff (Set.toFinite ({0, 1, w₁} : Set ℂ))).nonempty
  have hz0 : z ≠ 0 := fun h ↦ hzn (Or.inl h)
  have hz1 : z ≠ 1 := fun h ↦ hzn (Or.inr (Or.inl h))
  have hzw : z ≠ w₁ := fun h ↦ hzn (Or.inr (Or.inr h))
  have hc := congrArg (fun q : QuadraticDifferential (OnePoint ℂ) ↦ q.coeff affineChart z) heq
  rw [coeff_fourPoleQuadDiff_partialFrac w₁ μ₁ hz0 hz1 hzw,
    coeff_fourPoleQuadDiff_partialFrac w₁ μ₂ hz0 hz1 hzw] at hc
  have hpi : -(1 / (4 * (Real.pi : ℂ) ^ 2)) ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 pi_ne_zero_C)))
  have hR : z * (z - 1) * (z - w₁) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hz0 (sub_ne_zero.mpr hz1)) (sub_ne_zero.mpr hzw)
  have hsub := (div_left_inj₀ hR).mp (add_left_cancel (mul_left_cancel₀ hpi hc))
  linear_combination hsub

/-- **Riemann--Roch four-pole normal form (away from poles)**: every meromorphic quadratic
differential on `OnePoint ℂ` holomorphic off `fourPoleSet w` (`w ∉ {0, 1}`) with unit-circumference
Jenkins--Strebel ring poles on `fourPoleSet w` agrees outside `fourPoleSet w` with
`fourPoleQuadDiff w μ` for a unique `μ : ℂ`. -/
theorem existsUnique_fourPoleQuadDiff_of_notMem {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1)
    {q : QuadraticDifferential (OnePoint ℂ)} (hm : ∀ x, q.MeromorphicAt x)
    (hh : ∀ x, x ∉ fourPoleSet w → q.HolomorphicAt x)
    (hp : ∀ p ∈ fourPoleSet w, q.IsStrebelRingPole p 1) :
    ∃! μ : ℂ, ∀ x, x ∉ fourPoleSet w → q x = fourPoleQuadDiff w μ x := by
  have hord_m1 : ∀ μ : ℂ, ∀ p ∈ fourPoleSet w,
      ((-1 : ℤ) : WithTop ℤ) ≤ (q - fourPoleQuadDiff w μ).order p := fun μ p hp' ↦
    neg_one_le_order_sub_of_quadResidue_eq (hm p) (meromorphicAt_fourPoleQuadDiff w μ p)
      (by rw [(hp p hp').2.2.1]; exact le_rfl)
      (by rw [(isStrebelRingPole_fourPoleQuadDiff hw0 hw1 μ hp').2.2.1]; exact le_rfl)
      ((hp p hp').2.2.2.trans (isStrebelRingPole_fourPoleQuadDiff hw0 hw1 μ hp').2.2.2.symm)
  let r₀ := q - fourPoleQuadDiff w 0
  obtain ⟨g, hg_an, hg_ev⟩ := Contour.exists_analyticAt_eventuallyEq_zpow_smul (m := -1)
    ((QuadraticDifferential.meromorphicAt_def r₀ ((0 : ℂ) : OnePoint ℂ)).1
      ((hm _).sub (meromorphicAt_fourPoleQuadDiff w 0 _)))
    (by
      have h0 := hord_m1 0 ((0 : ℂ) : OnePoint ℂ) (by simp)
      rwa [QuadraticDifferential.order_def] at h0)
  rw [OnePoint.chartAt_coe, OnePoint.affineChart_coe] at hg_an hg_ev
  let μ : ℂ := -4 * (Real.pi : ℂ) ^ 2 * w * g 0
  have hr_ord0 : (0 : WithTop ℤ) ≤ (q - fourPoleQuadDiff w μ).order ((0 : ℂ) : OnePoint ℂ) := by
    let h : ℂ → ℂ := fun z ↦ g z - g 0 * w / ((z - 1) * (z - w))
    have hh_an : AnalyticAt ℂ h 0 := hg_an.sub (analyticAt_const.div (by fun_prop)
      (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hw0.symm)))
    have hh0 : h 0 = 0 := by dsimp only [h]; field_simp [hw0]; ring
    have hge1 := one_le_meromorphicOrderAt_of_analyticAt_zero hh_an hh0
    have hev : (q - fourPoleQuadDiff w μ).coeff affineChart =ᶠ[𝓝[≠] (0 : ℂ)]
        fun z ↦ (z - 0) ^ (-1 : ℤ) • h z := by
      filter_upwards [hg_ev, nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (0 : ℂ) ≠ 1)),
        nhdsWithin_le_nhds (isOpen_ne.mem_nhds hw0.symm), self_mem_nhdsWithin]
        with z hgz hz1 hzw hz0
      have hz0' : z ≠ 0 := hz0
      have hsub : (q - fourPoleQuadDiff w μ).coeff affineChart z =
          r₀.coeff affineChart z + (fourPoleQuadDiff w 0).coeff affineChart z -
            (fourPoleQuadDiff w μ).coeff affineChart z := by
        simp only [r₀, QuadraticDifferential.coeff_sub, Pi.sub_apply]; ring
      rw [hsub, hgz, coeff_fourPoleQuadDiff_partialFrac w 0 hz0' hz1 hzw,
        coeff_fourPoleQuadDiff_partialFrac w μ hz0' hz1 hzw]
      simp only [h, μ, sub_zero, zpow_neg_one, smul_eq_mul]
      field_simp [hz0', sub_ne_zero.mpr hz1, sub_ne_zero.mpr hzw, pi_ne_zero_C]; ring
    rw [QuadraticDifferential.order_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe,
      _root_.meromorphicOrderAt_congr hev]
    have hid : _root_.MeromorphicAt (fun z : ℂ ↦ z - 0) 0 :=
      (analyticAt_id.sub analyticAt_const).meromorphicAt
    change (0 : WithTop ℤ) ≤ _root_.meromorphicOrderAt (((fun z : ℂ ↦ z - 0) ^ (-1 : ℤ)) • h) 0
    rw [_root_.meromorphicOrderAt_smul (hid.zpow (-1)) hh_an.meromorphicAt,
      _root_.meromorphicOrderAt_zpow hid, meromorphicOrderAt_id_sub_const]
    calc (0 : WithTop ℤ) = (-1 : ℤ) + (1 : WithTop ℤ) := rfl
      _ ≤ (-1 : ℤ) * (1 : WithTop ℤ) + _root_.meromorphicOrderAt h 0 := by
        simpa [add_comm] using add_le_add_left hge1 ((-1 : ℤ) : WithTop ℤ)
  have hex : ∀ x, x ∉ fourPoleSet w → q x = fourPoleQuadDiff w μ x := fun x hx ↦ by
    classical
    let S : Finset (OnePoint ℂ) := {((1 : ℂ) : OnePoint ℂ), (w : OnePoint ℂ), ∞}
    have hS : S.card ≤ 3 := (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (by simp)) 1)
    have hsub0 : (q - fourPoleQuadDiff w μ) x = 0 :=
      apply_eq_zero_of_holomorphicAt_of_order_eq_top' (q := q - fourPoleQuadDiff w μ)
        ((hh x hx).sub (holomorphicAt_fourPoleQuadDiff_of_notMem w μ hx)) <|
        order_eq_top_of_divisor_lower_bound (q := q - fourPoleQuadDiff w μ) (S := S)
          (c := fun _ ↦ -1) (fun y ↦ (hm y).sub (meromorphicAt_fourPoleQuadDiff w μ y))
          (fun y hy ↦ by
            by_cases hy0 : y = ((0 : ℂ) : OnePoint ℂ)
            · exact hy0 ▸ hr_ord0
            · have hy4 : y ∉ fourPoleSet w := by
                rw [mem_fourPoleSet]; push Not
                exact ⟨hy0, fun h ↦ hy (by simp [S, h]), fun h ↦ hy (by simp [S, h]),
                  fun h ↦ hy (by simp [S, h])⟩
              exact ((hh y hy4).sub
                (holomorphicAt_fourPoleQuadDiff_of_notMem w μ hy4)).order_nonneg)
          (fun p hp' ↦ hord_m1 μ p (by
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp'
            rcases hp' with rfl | rfl | rfl <;> simp))
          (by simp only [Finset.sum_const, nsmul_eq_mul, mul_neg_one]; omega) x
    exact sub_eq_zero.mp hsub0
  refine ⟨μ, hex, fun μ' hμ' ↦ ?_⟩
  obtain ⟨z, -, hzn⟩ := (Set.infinite_univ.sdiff (Set.toFinite ({0, 1, w} : Set ℂ))).nonempty
  have hz0 : z ≠ 0 := fun h ↦ hzn (Or.inl h)
  have hz1 : z ≠ 1 := fun h ↦ hzn (Or.inr (Or.inl h))
  have hzw : z ≠ w := fun h ↦ hzn (Or.inr (Or.inr h))
  have hz4 : (z : OnePoint ℂ) ∉ fourPoleSet w := by simp [hz0, hz1, hzw]
  have hc : (fourPoleQuadDiff w μ').coeff affineChart z =
      (fourPoleQuadDiff w μ).coeff affineChart z := by
    rw [QuadraticDifferential.coeff_def, QuadraticDifferential.coeff_def,
      OnePoint.affineChart_symm_apply, (hμ' _ hz4).symm.trans (hex _ hz4)]
  rw [coeff_fourPoleQuadDiff_partialFrac w μ' hz0 hz1 hzw,
    coeff_fourPoleQuadDiff_partialFrac w μ hz0 hz1 hzw] at hc
  have hpi : -(1 / (4 * (Real.pi : ℂ) ^ 2)) ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 pi_ne_zero_C)))
  have hR : z * (z - 1) * (z - w) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hz0 (sub_ne_zero.mpr hz1)) (sub_ne_zero.mpr hzw)
  linear_combination (div_left_inj₀ hR).mp (add_left_cancel (mul_left_cancel₀ hpi hc))

/-- **Riemann--Roch four-pole normal form**: every meromorphic quadratic differential on
`OnePoint ℂ` holomorphic off `fourPoleSet w` (`w ∉ {0, 1}`) with unit-circumference
Jenkins--Strebel ring poles and value `0` on `fourPoleSet w` equals `fourPoleQuadDiff w μ` for a
unique `μ : ℂ`. -/
theorem existsUnique_fourPoleQuadDiff {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1)
    {q : QuadraticDifferential (OnePoint ℂ)} (hm : ∀ x, q.MeromorphicAt x)
    (hh : ∀ x, x ∉ fourPoleSet w → q.HolomorphicAt x)
    (hp : ∀ p ∈ fourPoleSet w, q.IsStrebelRingPole p 1)
    (hzero : ∀ p ∈ fourPoleSet w, q p = 0) : ∃! μ : ℂ, q = fourPoleQuadDiff w μ := by
  obtain ⟨μ, hμ, huniq⟩ := existsUnique_fourPoleQuadDiff_of_notMem hw0 hw1 hm hh hp
  refine ⟨μ, funext fun x ↦ ?_, fun μ' hμ' ↦ huniq μ' fun x _ ↦ congrFun hμ' x⟩
  by_cases hx : x ∈ fourPoleSet w
  · rw [hzero x hx, fourPoleQuadDiff_apply_eq_zero hx]
  · exact hμ x hx

private theorem pullback_fourPoleQuadDiff_eq {w₁ μ₁ w₂ μ₂ : ℂ} {g : GL (Fin 2) ℂ}
    (hmap : ∀ p ∈ fourPoleSet w₂, g • p ∈ fourPoleSet w₁)
    (hmap_inv : ∀ p ∈ fourPoleSet w₁, g⁻¹ • p ∈ fourPoleSet w₂)
    (hcoeff : ∀ z : ℂ, (z : OnePoint ℂ) ∉ fourPoleSet w₂ → g 1 0 * z + g 1 1 ≠ 0 →
      (fourPoleQuadDiff w₁ μ₁).coeff affineChart ((g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1)) *
        ((g : Matrix (Fin 2) (Fin 2) ℂ).det / (g 1 0 * z + g 1 1) ^ 2) ^ 2 =
        (fourPoleQuadDiff w₂ μ₂).coeff affineChart z) :
    (fourPoleQuadDiff w₁ μ₁).pullback (mobiusDiffeomorph g) = fourPoleQuadDiff w₂ μ₂ :=
  pullback_mobiusDiffeomorph_eq_of_coeff (P₁ := fourPoleSet w₁) (P₂ := fourPoleSet w₂)
    (by simp) (by simp) (fun _ hp ↦ fourPoleQuadDiff_apply_eq_zero hp)
    (fun _ hp ↦ fourPoleQuadDiff_apply_eq_zero hp) hmap
    (fun p hp hgp ↦ hp (by simpa using hmap_inv _ hgp)) hcoeff

private theorem pullback_fourPole_of_gl {w₁ μ₁ w₂ μ₂ a b c d : ℂ} (hdet : a * d - b * c ≠ 0)
    (hmap : ∀ p ∈ fourPoleSet w₂, mkGL2 a b c d hdet • p ∈ fourPoleSet w₁)
    (hmap_inv : ∀ p ∈ fourPoleSet w₁, (mkGL2 a b c d hdet)⁻¹ • p ∈ fourPoleSet w₂)
    (hcoeff : ∀ z : ℂ, z ≠ 0 → z ≠ 1 → z ≠ w₂ → c * z + d ≠ 0 →
      (fourPoleQuadDiff w₁ μ₁).coeff affineChart ((a * z + b) / (c * z + d)) *
        ((a * d - b * c) / (c * z + d) ^ 2) ^ 2 = (fourPoleQuadDiff w₂ μ₂).coeff affineChart z) :
    (fourPoleQuadDiff w₁ μ₁).pullback (mobiusDiffeomorph (mkGL2 a b c d hdet)) =
      fourPoleQuadDiff w₂ μ₂ :=
  pullback_fourPoleQuadDiff_eq hmap hmap_inv fun z hz hden ↦ by
    have hdet_eq : ((mkGL2 a b c d hdet : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det =
        a * d - b * c := by rw [Matrix.det_fin_two]; rfl
    rw [hdet_eq]
    exact hcoeff z (fun h ↦ hz (by simp [h])) (fun h ↦ hz (by simp [h]))
      (fun h ↦ hz (by simp [h])) hden

private theorem mkGL2_inv_smul_eq_self {a b c d : ℂ} (htr : a + d = 0) (hdet : a * d - b * c ≠ 0)
    (x : OnePoint ℂ) : (mkGL2 a b c d hdet)⁻¹ • x = mkGL2 a b c d hdet • x := by
  have hd_eq : d = -a := eq_neg_of_add_eq_zero_right htr
  subst hd_eq
  let g := mkGL2 a b c (-a) hdet
  have hsq : g • (g • x) = x := by
    rw [← mul_smul]
    have hlam : a * a + b * c ≠ 0 := fun h ↦ hdet (by linear_combination -h)
    have hgg : (g * g : GL (Fin 2) ℂ) = Units.map (Matrix.scalar (Fin 2)).toMonoidHom
        (Units.mk0 (a * a + b * c) hlam) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [g, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply] <;> ring
    induction x using OnePoint.rec with
    | infty =>
      rw [OnePoint.smul_infty_eq_ite]
      have : (g * g : GL (Fin 2) ℂ) 1 0 = 0 := by rw [hgg]; simp
      simp [this]
    | coe z =>
      rw [OnePoint.smul_some_eq_ite]
      have h00 : (g * g : GL (Fin 2) ℂ) 0 0 = a * a + b * c := by rw [hgg]; simp
      have h01 : (g * g : GL (Fin 2) ℂ) 0 1 = 0 := by rw [hgg]; simp
      have h10 : (g * g : GL (Fin 2) ℂ) 1 0 = 0 := by rw [hgg]; simp
      have h11 : (g * g : GL (Fin 2) ℂ) 1 1 = a * a + b * c := by rw [hgg]; simp
      simp [h00, h01, h10, h11, hlam]
  rw [inv_smul_eq_iff]; exact hsq.symm

/-- Pullback of `fourPoleQuadDiff w μ` along `z ↦ 1 - z` equals
`fourPoleQuadDiff (1 - w) (2 - μ)`. -/
theorem pullback_one_sub_fourPoleQuadDiff (w μ : ℂ) :
    (fourPoleQuadDiff w μ).pullback (mobiusDiffeomorph (mkGL2 (-1) 1 0 1 (by norm_num))) =
      fourPoleQuadDiff (1 - w) (2 - μ) := by
  have hact_inf : mkGL2 (-1) 1 0 1 (by norm_num) • (∞ : OnePoint ℂ) = ∞ := by
    rw [OnePoint.smul_infty_eq_ite]; simp
  have hact_coe : ∀ z : ℂ, mkGL2 (-1) 1 0 1 (by norm_num) • (z : OnePoint ℂ) =
      ((1 - z : ℂ) : OnePoint ℂ) := by
    intro z; rw [OnePoint.smul_some_eq_ite]; simp; ring
  have hinv := mkGL2_inv_smul_eq_self (a := -1) (b := 1) (c := 0) (d := 1) (by ring) (by norm_num)
  refine pullback_fourPole_of_gl (by norm_num) ?_ ?_ fun z hz0 hz1 hzw _ ↦ ?_
  · intro p hp; rw [mem_fourPoleSet] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [hact_inf, hact_coe]
  · intro p hp; rw [hinv]; rw [mem_fourPoleSet] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [hact_inf, hact_coe]
  · have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    have h1zw : 1 - z ≠ w := fun h ↦ hzw (by linear_combination -h)
    have heq : ((-1 : ℂ) * z + 1) / (0 * z + 1) = 1 - z := by ring
    rw [heq, coeff_fourPoleQuadDiff_partialFrac w μ h1z
      (by intro h; apply hz0; linear_combination -h) h1zw,
      coeff_fourPoleQuadDiff_partialFrac (1 - w) (2 - μ) hz0 hz1 hzw,
      show (1 - z) - 1 = -z by ring, show (1 - z) - w = -(z - (1 - w)) by ring]
    field_simp [hz0, sub_ne_zero.mpr hz1, sub_ne_zero.mpr hzw, h1z, pi_ne_zero_C]; ring

/-- Pullback of `fourPoleQuadDiff w μ` (`w ≠ 0`) along `z ↦ z⁻¹` equals
`fourPoleQuadDiff w⁻¹ (μ / w)`. -/
theorem pullback_inv_fourPoleQuadDiff {w : ℂ} (hw : w ≠ 0) (μ : ℂ) :
    (fourPoleQuadDiff w μ).pullback (mobiusDiffeomorph (mkGL2 0 1 1 0 (by norm_num))) =
      fourPoleQuadDiff w⁻¹ (μ / w) := by
  have hact_inf : mkGL2 0 1 1 0 (by norm_num) • (∞ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    rw [OnePoint.smul_infty_eq_ite]; simp
  have hact_coe : ∀ z : ℂ, mkGL2 0 1 1 0 (by norm_num) • (z : OnePoint ℂ) =
      if z = 0 then ∞ else ((z⁻¹ : ℂ) : OnePoint ℂ) := by
    intro z; rw [OnePoint.smul_some_eq_ite]; simp
  have hinv := mkGL2_inv_smul_eq_self (a := 0) (b := 1) (c := 1) (d := 0) (by ring) (by norm_num)
  refine pullback_fourPole_of_gl (by norm_num) ?_ ?_ fun z hz0 hz1 hzw _ ↦ ?_
  · intro p hp; rw [mem_fourPoleSet] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [hact_inf, hact_coe, hw]
  · intro p hp; rw [hinv]; rw [mem_fourPoleSet] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [hact_inf, hact_coe, hw]
  · have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hzw' : z - w⁻¹ ≠ 0 := sub_ne_zero.mpr hzw
    have hzw2 : z * w - 1 ≠ 0 := fun h ↦ hzw' (by field_simp [hw]; linear_combination h)
    have hu1 : z⁻¹ - 1 = -(z - 1) / z := by field_simp [hz0]; ring
    have huw : z⁻¹ - w = -(z * w - 1) / z := by field_simp [hz0]; ring
    have hzw_eq : z - w⁻¹ = (z * w - 1) / w := by field_simp [hw]
    have heq : ((0 : ℂ) * z + 1) / (1 * z + 0) = z⁻¹ := by simp
    rw [heq, coeff_fourPoleQuadDiff_partialFrac w μ (inv_ne_zero hz0) (inv_ne_one.mpr hz1)
      (fun h ↦ hzw (by rw [← h, inv_inv])),
      coeff_fourPoleQuadDiff_partialFrac w⁻¹ (μ / w) hz0 hz1 hzw, hu1, huw, hzw_eq]
    field_simp [hw, hz0, hz1', hzw2, pi_ne_zero_C]; ring

/-- Klein four-group `V_4` invariance: for `w ∉ {0, 1}` and every `p ∈ fourPoleSet w`, there is
`k : GL (Fin 2) ℂ` preserving `fourPoleQuadDiff w μ` and sending `p` to `w`. -/
theorem exists_klein_gl_to_param {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) (μ : ℂ)
    {p : OnePoint ℂ} (hp : p ∈ fourPoleSet w) :
    ∃ k : GL (Fin 2) ℂ,
      (fourPoleQuadDiff w μ).pullback (mobiusDiffeomorph k) = fourPoleQuadDiff w μ ∧
      k • p = (w : OnePoint ℂ) := by
  have hw1' : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  rw [mem_fourPoleSet] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · have hd : (1 : ℂ) * (-1) - (-w) * 1 ≠ 0 := by
      rw [show (1 : ℂ) * (-1) - (-w) * 1 = w - 1 by ring]; exact hw1'
    have hinf : mkGL2 1 (-w) 1 (-1) hd • (∞ : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
      rw [OnePoint.smul_infty_eq_ite]; simp
    have hcoe : ∀ z : ℂ, mkGL2 1 (-w) 1 (-1) hd • (z : OnePoint ℂ) =
        if z - 1 = 0 then ∞ else (((z - w) / (z - 1) : ℂ) : OnePoint ℂ) := fun z ↦ by
      rw [OnePoint.smul_some_eq_ite]; simp [← sub_eq_add_neg]
    have hinv := mkGL2_inv_smul_eq_self (by ring) hd
    have hmap : ∀ q ∈ fourPoleSet w, mkGL2 1 (-w) 1 (-1) hd • q ∈ fourPoleSet w := fun q hq ↦ by
      rw [mem_fourPoleSet] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> simp [hcoe, hinf, hw1']
    refine ⟨mkGL2 1 (-w) 1 (-1) hd, pullback_fourPole_of_gl hd hmap (fun q hq ↦ by
      rw [hinv]; exact hmap q hq) fun z hz0 hz1 hzw _ ↦ ?_, by simp [hcoe]⟩
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hzw' : z - w ≠ 0 := sub_ne_zero.mpr hzw
    have hu : (1 * z + -w) / (1 * z + -1) = (z - w) / (z - 1) := by ring
    have hu0 : (z - w) / (z - 1) ≠ 0 := div_ne_zero hzw' hz1'
    have hu1_eq : (z - w) / (z - 1) - 1 = (1 - w) / (z - 1) := by field_simp [hz1']; ring
    have huw_eq : (z - w) / (z - 1) - w = z * (1 - w) / (z - 1) := by field_simp [hz1']; ring
    rw [hu, coeff_fourPoleQuadDiff_partialFrac w μ hu0
      (sub_ne_zero.mp (hu1_eq ▸ div_ne_zero h1w hz1'))
      (sub_ne_zero.mp (huw_eq ▸ div_ne_zero (mul_ne_zero hz0 h1w) hz1')),
      coeff_fourPoleQuadDiff_partialFrac w μ hz0 hz1 hzw, hu1_eq, huw_eq,
      show (1 : ℂ) * z + -1 = z - 1 by ring]
    field_simp [hz0, hz1', hzw', h1w, pi_ne_zero_C]; ring
  · have hd : (0 : ℂ) * 0 - w * 1 ≠ 0 := by simp [hw0]
    have hinf : mkGL2 0 w 1 0 hd • (∞ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
      rw [OnePoint.smul_infty_eq_ite]; simp
    have hcoe : ∀ z : ℂ, mkGL2 0 w 1 0 hd • (z : OnePoint ℂ) =
        if z = 0 then ∞ else ((w / z : ℂ) : OnePoint ℂ) := fun z ↦ by
      rw [OnePoint.smul_some_eq_ite]; simp
    have hinv := mkGL2_inv_smul_eq_self (by ring) hd
    have hmap : ∀ q ∈ fourPoleSet w, mkGL2 0 w 1 0 hd • q ∈ fourPoleSet w := fun q hq ↦ by
      rw [mem_fourPoleSet] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> simp [hcoe, hinf, hw0]
    refine ⟨mkGL2 0 w 1 0 hd, pullback_fourPole_of_gl hd hmap (fun q hq ↦ by
      rw [hinv]; exact hmap q hq) fun z hz0 hz1 hzw _ ↦ ?_, by simp [hcoe]⟩
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hzw' : z - w ≠ 0 := sub_ne_zero.mpr hzw
    have hu : (0 * z + w) / (1 * z + 0) = w / z := by simp
    have hu0 : w / z ≠ 0 := div_ne_zero hw0 hz0
    have hu1_eq : w / z - 1 = -(z - w) / z := by field_simp [hz0]; ring
    have huw_eq : w / z - w = -w * (z - 1) / z := by field_simp [hz0]; ring
    rw [hu, coeff_fourPoleQuadDiff_partialFrac w μ hu0
      (sub_ne_zero.mp (hu1_eq ▸ div_ne_zero (neg_ne_zero.mpr hzw') hz0))
      (sub_ne_zero.mp (huw_eq ▸ div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hw0) hz1') hz0)),
      coeff_fourPoleQuadDiff_partialFrac w μ hz0 hz1 hzw, hu1_eq, huw_eq,
      show (1 : ℂ) * z + 0 = z by ring]
    field_simp [hz0, hz1', hzw', hw0, pi_ne_zero_C]; ring
  · exact ⟨1, by rw [show (mobiusDiffeomorph (1 : GL (Fin 2) ℂ) : OnePoint ℂ → OnePoint ℂ) = id from
      funext fun x ↦ by simp, QuadraticDifferential.pullback_id], one_smul _ _⟩
  · have hd : w * (-w) - (-w) * 1 ≠ 0 := by
      rw [show w * (-w) - (-w) * 1 = w * (1 - w) by ring]; exact mul_ne_zero hw0 h1w
    have hinf : mkGL2 w (-w) 1 (-w) hd • (∞ : OnePoint ℂ) = (w : OnePoint ℂ) := by
      rw [OnePoint.smul_infty_eq_ite]; simp
    have hcoe : ∀ z : ℂ, mkGL2 w (-w) 1 (-w) hd • (z : OnePoint ℂ) =
        if z - w = 0 then ∞ else (((w * (z - 1)) / (z - w) : ℂ) : OnePoint ℂ) := fun z ↦ by
      rw [OnePoint.smul_some_eq_ite]; simp [← sub_eq_add_neg]; congr 2; ring
    have hinv := mkGL2_inv_smul_eq_self (by ring) hd
    have hmap : ∀ q ∈ fourPoleSet w, mkGL2 w (-w) 1 (-w) hd • q ∈ fourPoleSet w := fun q hq ↦ by
      rw [mem_fourPoleSet] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> simp [hcoe, hinf, hw0, h1w]
    refine ⟨mkGL2 w (-w) 1 (-w) hd, pullback_fourPole_of_gl hd hmap (fun q hq ↦ by
      rw [hinv]; exact hmap q hq) fun z hz0 hz1 hzw _ ↦ ?_, hinf⟩
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hzw' : z - w ≠ 0 := sub_ne_zero.mpr hzw
    have hu : (w * z + -w) / (1 * z + -w) = w * (z - 1) / (z - w) := by ring
    have hu0 : w * (z - 1) / (z - w) ≠ 0 := div_ne_zero (mul_ne_zero hw0 hz1') hzw'
    have hu1_eq : w * (z - 1) / (z - w) - 1 = z * (w - 1) / (z - w) := by field_simp [hzw']; ring
    have huw_eq : w * (z - 1) / (z - w) - w = w * (w - 1) / (z - w) := by field_simp [hzw']; ring
    rw [hu, coeff_fourPoleQuadDiff_partialFrac w μ hu0
      (sub_ne_zero.mp (hu1_eq ▸ div_ne_zero (mul_ne_zero hz0 hw1') hzw'))
      (sub_ne_zero.mp (huw_eq ▸ div_ne_zero (mul_ne_zero hw0 hw1') hzw')),
      coeff_fourPoleQuadDiff_partialFrac w μ hz0 hz1 hzw, hu1_eq, huw_eq,
      show (1 : ℂ) * z + -w = z - w by ring]
    field_simp [hz0, hz1', hzw', hw0, hw1', pi_ne_zero_C]; ring

private theorem zeroSet_fourPoleQuadDiff_eq {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) (μ : ℂ) :
    {x : OnePoint ℂ | (0 : WithTop ℤ) < (fourPoleQuadDiff w μ).order x} =
      ((↑) : ℂ → OnePoint ℂ) '' ((fourPoleNumerator w μ).roots.toFinset : Set ℂ) := by
  classical
  ext x; simp only [mem_ofPred_eq, mem_image, Finset.mem_coe, Multiset.mem_toFinset,
    Polynomial.mem_roots (monic_fourPoleNumerator w μ).ne_zero, Polynomial.IsRoot.def]
  constructor
  · intro hx
    have hnot : x ∉ fourPoleSet w := fun hm ↦ by
      rw [(isStrebelRingPole_fourPoleQuadDiff hw0 hw1 μ hm).2.2.1] at hx
      exact (by decide : ¬ ((0 : WithTop ℤ) < ((-2 : ℤ) : WithTop ℤ))) hx
    induction x using OnePoint.rec with
    | infty => exact (hnot (by simp)).elim
    | coe z =>
      rw [order_fourPoleQuadDiff_coe_of_notMem w μ hnot] at hx
      have hpos : 0 < (fourPoleNumerator w μ).rootMultiplicity z := by
        exact_mod_cast WithTop.coe_lt_coe.mp hx
      exact ⟨z, (Polynomial.rootMultiplicity_pos
        (monic_fourPoleNumerator w μ).ne_zero).mp hpos, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    have hnot : (z : OnePoint ℂ) ∉ fourPoleSet w := by
      rw [mem_fourPoleSet]; rintro (h | h | h | h)
      · have hz0 : z = 0 := OnePoint.coe_injective h
        exact hw0 (sq_eq_zero_iff.mp (by simpa [fourPoleNumerator, hz0] using hz))
      · have hz1 : z = 1 := OnePoint.coe_injective h
        exact hw1 (sub_eq_zero.mp (sq_eq_zero_iff.mp (by
          simpa [fourPoleNumerator, hz1] using hz))).symm
      · have hzw : z = w := OnePoint.coe_injective h
        rcases mul_eq_zero.mp (by simpa [fourPoleNumerator, hzw] using hz :
          w ^ 2 * (w - 1) ^ 2 = 0) with h' | h'
        · exact hw0 (sq_eq_zero_iff.mp h')
        · exact hw1 (sub_eq_zero.mp (sq_eq_zero_iff.mp h'))
      · exact OnePoint.coe_ne_infty z h
    rw [order_fourPoleQuadDiff_coe_of_notMem w μ hnot]
    exact WithTop.coe_lt_coe.mpr (Nat.cast_pos.mpr
      ((Polynomial.rootMultiplicity_pos (monic_fourPoleNumerator w μ).ne_zero).mpr hz))

/-- Zero-locus rigidity for fixed poles `w ∉ {0, 1}`: when `fourPoleNumerator w μ₁` is separable,
equality of the zero sets of `fourPoleQuadDiff w μ₁` and `fourPoleQuadDiff w μ₂` forces `μ₁ = μ₂`.
-/
theorem eq_of_zeroSet_fourPoleQuadDiff_eq {w μ₁ μ₂ : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1)
    (hsep : (fourPoleNumerator w μ₁).Separable)
    (hzero : {x : OnePoint ℂ | (0 : WithTop ℤ) < (fourPoleQuadDiff w μ₁).order x} =
      {x : OnePoint ℂ | (0 : WithTop ℤ) < (fourPoleQuadDiff w μ₂).order x}) : μ₁ = μ₂ := by
  classical
  rw [zeroSet_fourPoleQuadDiff_eq hw0 hw1 μ₁, zeroSet_fourPoleQuadDiff_eq hw0 hw1 μ₂] at hzero
  have hroots : (fourPoleNumerator w μ₁).roots.toFinset =
      (fourPoleNumerator w μ₂).roots.toFinset := by
    ext z; have := congrArg (fun S : Set (OnePoint ℂ) ↦ (z : OnePoint ℂ) ∈ S) hzero
    simpa [OnePoint.coe_injective.eq_iff] using this
  have hcard4 : (fourPoleNumerator w μ₁).roots.toFinset.card = 4 := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      ← (IsAlgClosed.splits (fourPoleNumerator w μ₁)).natDegree_eq_card_roots,
      natDegree_fourPoleNumerator]
  by_contra hne
  let D := fourPoleNumerator w μ₁ - fourPoleNumerator w μ₂
  have hD : D = C (μ₁ - μ₂) * X * (X - 1) * (X - C w) := by
    dsimp only [D]; rw [fourPoleNumerator, fourPoleNumerator]; simp only [map_sub]; ring
  have hDne : D ≠ 0 := hD ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero
    (C_ne_zero.mpr (sub_ne_zero.mpr hne)) X_ne_zero) (X_sub_C_ne_zero 1)) (X_sub_C_ne_zero w)
  have hDdeg : D.natDegree ≤ 3 := by rw [hD]; compute_degree!
  have hsub : (fourPoleNumerator w μ₁).roots.toFinset ⊆ D.roots.toFinset := fun z hz ↦ by
    have hz2 : z ∈ (fourPoleNumerator w μ₂).roots.toFinset := hroots ▸ hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (monic_fourPoleNumerator w _).ne_zero] at hz hz2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hDne, Polynomial.IsRoot.def]
    simp [D, Polynomial.IsRoot.def.mp hz, Polynomial.IsRoot.def.mp hz2]
  have hle := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' D))
  omega

private theorem mobiusDiffeomorph_eq_of_smul_three {g h : GL (Fin 2) ℂ}
    (h0 : g • ((0 : ℂ) : OnePoint ℂ) = h • ((0 : ℂ) : OnePoint ℂ))
    (h1 : g • ((1 : ℂ) : OnePoint ℂ) = h • ((1 : ℂ) : OnePoint ℂ))
    (hinf : g • (∞ : OnePoint ℂ) = h • (∞ : OnePoint ℂ)) :
    mobiusDiffeomorph g = mobiusDiffeomorph h := by
  let k := h⁻¹ * g
  have hk0 : k • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    simp [k, mul_smul, h0]
  have hk1 : k • ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
    simp [k, mul_smul, h1]
  have hkinf : k • (∞ : OnePoint ℂ) = ∞ := by simp [k, mul_smul, hinf]
  have hdet : k 0 0 * k 1 1 - k 0 1 * k 1 0 ≠ 0 := by
    have := Matrix.GeneralLinearGroup.det_ne_zero k; rwa [Matrix.det_fin_two] at this
  have hc0 : k 1 0 = 0 := by
    by_contra hc; rw [OnePoint.smul_infty_eq_ite, ite_eq_right hc] at hkinf
    exact OnePoint.coe_ne_infty _ hkinf
  have hd : k 1 1 ≠ 0 := fun hd0 ↦ hdet (by simp [hc0, hd0])
  have hb0 : k 0 1 = 0 := by
    rw [OnePoint.smul_some_eq_ite] at hk0; simpa [hc0, hd] using hk0
  have had : k 0 0 = k 1 1 := by
    rw [OnePoint.smul_some_eq_ite] at hk1
    have hdiv : k 0 0 / k 1 1 = 1 := by simpa [hc0, hb0, hd] using hk1
    exact (div_eq_one_iff_eq hd).mp hdiv
  have hkid : ∀ x : OnePoint ℂ, k • x = x := fun x ↦ by
    induction x using OnePoint.rec with
    | infty => exact hkinf
    | coe z => rw [OnePoint.smul_some_eq_ite]; simp [hc0, hb0, had, hd]
  refine Diffeomorph.ext fun x ↦ ?_
  simpa [k, mul_smul] using congrArg (h • ·) (hkid x)

/-- Complete six-branch $\mathfrak{S}_3$ cross-ratio orbit classification for `fourPoleQuadDiff`:
for `w₀, w ∉ {0, 1}`, `fourPoleQuadDiff w₀ μ₀` and `fourPoleQuadDiff w μ` are Möbius-equivalent
iff `(w, μ)` is one of the six anharmonic transforms of `(w₀, μ₀)`. -/
theorem isMobiusEquiv_fourPoleQuadDiff_iff {w₀ w μ₀ μ : ℂ}
    (hw₀0 : w₀ ≠ 0) (hw₀1 : w₀ ≠ 1) (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    (fourPoleQuadDiff w₀ μ₀).IsMobiusEquiv (fourPoleQuadDiff w μ) ↔
      (w = w₀ ∧ μ = μ₀) ∨ (w = 1 - w₀ ∧ μ = 2 - μ₀) ∨ (w = w₀⁻¹ ∧ μ = μ₀ / w₀) ∨
      (w = (1 - w₀)⁻¹ ∧ μ = (2 - μ₀) / (1 - w₀)) ∨ (w = 1 - w₀⁻¹ ∧ μ = 2 - μ₀ / w₀) ∨
      (w = w₀ / (w₀ - 1) ∧ μ = (2 * w₀ - μ₀) / (w₀ - 1)) := by
  have h1w₀ : 1 - w₀ ≠ 0 := sub_ne_zero.mpr hw₀1.symm
  have hw₀m1 : w₀ - 1 ≠ 0 := sub_ne_zero.mpr hw₀1
  have hinv_ne1 : 1 - w₀⁻¹ ≠ 0 := fun h0 ↦ hw₀1 (inv_eq_one.mp (sub_eq_zero.mp h0).symm)
  let s := mkGL2 (-1) 1 0 1 (by norm_num)
  let t := mkGL2 0 1 1 0 (by norm_num)
  have hs_pull : ∀ a b, (fourPoleQuadDiff a b).pullback (mobiusDiffeomorph s) =
      fourPoleQuadDiff (1 - a) (2 - b) := pullback_one_sub_fourPoleQuadDiff
  have ht_pull : ∀ {a}, a ≠ 0 → ∀ b, (fourPoleQuadDiff a b).pullback (mobiusDiffeomorph t) =
      fourPoleQuadDiff a⁻¹ (b / a) := fun ha b ↦ pullback_inv_fourPoleQuadDiff ha b
  have hs_act : s • ((0 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) ∧
      s • ((1 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) ∧ s • (∞ : OnePoint ℂ) = ∞ := by
    refine ⟨?_, ?_, ?_⟩ <;> [rw [OnePoint.smul_some_eq_ite]; rw [OnePoint.smul_some_eq_ite];
      rw [OnePoint.smul_infty_eq_ite]] <;> simp [s]
  have ht_act : t • ((0 : ℂ) : OnePoint ℂ) = ∞ ∧
      t • ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) ∧
      t • (∞ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    refine ⟨?_, ?_, ?_⟩ <;> [rw [OnePoint.smul_some_eq_ite]; rw [OnePoint.smul_some_eq_ite];
      rw [OnePoint.smul_infty_eq_ite]] <;> simp [t]
  have hmul_pull : ∀ (q : QuadraticDifferential (OnePoint ℂ)) (g₁ g₂ : GL (Fin 2) ℂ),
      q.pullback (mobiusDiffeomorph (g₁ * g₂)) =
        (q.pullback (mobiusDiffeomorph g₁)).pullback (mobiusDiffeomorph g₂) := fun q g₁ g₂ ↦ by
    rw [← QuadraticDifferential.pullback_comp q ((mobiusDiffeomorph g₂).contMDiff.mdifferentiable
      (by simp)) ((mobiusDiffeomorph g₁).contMDiff.mdifferentiable (by simp))]
    congr 1; funext x; simp
  constructor
  · rintro ⟨g, hg⟩
    have hgw_mem : g • (w : OnePoint ℂ) ∈ fourPoleSet w₀ := by
      by_contra hnot
      have h1 := (isStrebelRingPole_fourPoleQuadDiff hw0 hw1 μ (p := (w : OnePoint ℂ))
        (by simp)).2.2.1
      have h2 := (holomorphicAt_fourPoleQuadDiff_of_notMem w₀ μ₀ hnot).order_nonneg
      have hord : (fourPoleQuadDiff w μ).order (w : OnePoint ℂ) =
          (fourPoleQuadDiff w₀ μ₀).order (g • (w : OnePoint ℂ)) := by
        rw [hg, QuadraticDifferential.order_pullback (meromorphicAt_fourPoleQuadDiff w₀ μ₀ _)
          (Eventually.of_forall fun u ↦
            (mobiusDiffeomorph g).contMDiff.mdifferentiable (by simp) u)
          (QuadraticDifferential.not_eventuallyConst_diffeomorph _ _),
          QuadraticDifferential.localMultiplicity_diffeomorph]; simp
      rw [h1] at hord; rw [← hord] at h2
      exact (by decide : ¬ ((0 : WithTop ℤ) ≤ ((-2 : ℤ) : WithTop ℤ))) h2
    obtain ⟨k, hk_pull, hkw⟩ := exists_klein_gl_to_param hw₀0 hw₀1 μ₀ hgw_mem
    let h := k * g
    have hh_pull : fourPoleQuadDiff w μ =
        (fourPoleQuadDiff w₀ μ₀).pullback (mobiusDiffeomorph h) := by
      rw [hmul_pull, hk_pull, hg]
    have hhw : h • (w : OnePoint ℂ) = (w₀ : OnePoint ℂ) := by simp [h, mul_smul, hkw]
    have hmaps : ∀ p ∈ ({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞} : Set (OnePoint ℂ)),
        h • p ∈ ({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞} : Set (OnePoint ℂ)) := by
      intro p hp
      have hp4 : p ∈ fourPoleSet w := by rcases hp with rfl | rfl | rfl <;> simp
      have hhp4 : h • p ∈ fourPoleSet w₀ := by
        by_contra hnot
        have h1 := (isStrebelRingPole_fourPoleQuadDiff hw0 hw1 μ hp4).2.2.1
        have h2 := (holomorphicAt_fourPoleQuadDiff_of_notMem w₀ μ₀ hnot).order_nonneg
        have hord : (fourPoleQuadDiff w μ).order p = (fourPoleQuadDiff w₀ μ₀).order (h • p) := by
          rw [hh_pull, QuadraticDifferential.order_pullback (meromorphicAt_fourPoleQuadDiff w₀ μ₀ _)
            (Eventually.of_forall fun u ↦
              (mobiusDiffeomorph h).contMDiff.mdifferentiable (by simp) u)
            (QuadraticDifferential.not_eventuallyConst_diffeomorph _ _),
            QuadraticDifferential.localMultiplicity_diffeomorph]; simp
        rw [h1] at hord; rw [← hord] at h2
        exact (by decide : ¬ ((0 : WithTop ℤ) ≤ ((-2 : ℤ) : WithTop ℤ))) h2
      have hp_ne : p ≠ (w : OnePoint ℂ) := by
        rcases hp with rfl | rfl | rfl
        · exact fun heq ↦ hw0 (OnePoint.coe_injective heq).symm
        · exact fun heq ↦ hw1 (OnePoint.coe_injective heq).symm
        · exact OnePoint.infty_ne_coe w
      have hhp_ne : h • p ≠ (w₀ : OnePoint ℂ) := fun heq ↦
        hp_ne ((mobiusDiffeomorph h).injective (heq.trans hhw.symm))
      rw [mem_fourPoleSet] at hhp4
      rcases hhp4 with h0 | h1 | h' | hi
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact (hhp_ne h').elim
      · exact Or.inr (Or.inr hi)
    have h0 := hmaps _ (Or.inl rfl); have h1 := hmaps _ (Or.inr (Or.inl rfl))
    have hi := hmaps _ (Or.inr (Or.inr rfl))
    have hinj := (mobiusDiffeomorph h).injective
    have h01 : h • ((0 : ℂ) : OnePoint ℂ) ≠ h • ((1 : ℂ) : OnePoint ℂ) :=
      fun e ↦ zero_ne_one (OnePoint.coe_injective (hinj e))
    have h0i : h • ((0 : ℂ) : OnePoint ℂ) ≠ h • (∞ : OnePoint ℂ) :=
      fun e ↦ OnePoint.coe_ne_infty 0 (hinj e)
    have h1i : h • ((1 : ℂ) : OnePoint ℂ) ≠ h • (∞ : OnePoint ℂ) :=
      fun e ↦ OnePoint.coe_ne_infty 1 (hinj e)
    simp only [mem_insert_iff, mem_singleton_iff] at h0 h1 hi
    rcases h0 with h0_0 | h0_1 | h0_i <;> rcases h1 with h1_0 | h1_1 | h1_i <;>
      rcases hi with hi_0 | hi_1 | hi_i
    all_goals try first
      | exact (h01 (h0_0.trans h1_0.symm)).elim | exact (h01 (h0_1.trans h1_1.symm)).elim
      | exact (h01 (h0_i.trans h1_i.symm)).elim | exact (h0i (h0_0.trans hi_0.symm)).elim
      | exact (h0i (h0_1.trans hi_1.symm)).elim | exact (h0i (h0_i.trans hi_i.symm)).elim
      | exact (h1i (h1_0.trans hi_0.symm)).elim | exact (h1i (h1_1.trans hi_1.symm)).elim
      | exact (h1i (h1_i.trans hi_i.symm)).elim
    · have hm := mobiusDiffeomorph_eq_of_smul_three (g := h) (h := 1) (by simpa using h0_0)
        (by simpa using h1_1) (by simpa using hi_i)
      rw [hm, show (mobiusDiffeomorph (1 : GL (Fin 2) ℂ) : OnePoint ℂ → OnePoint ℂ) = id from
        funext fun x ↦ by simp, QuadraticDifferential.pullback_id] at hh_pull
      exact Or.inl ((fourPoleQuadDiff_eq_iff hw0 hw1 hw₀0 hw₀1).mp hh_pull)
    · have hm := mobiusDiffeomorph_eq_of_smul_three (g := h) (h := t * s * t)
        (by simp [mul_smul, hs_act, ht_act, h0_0]) (by simp [mul_smul, hs_act, ht_act, h1_i])
        (by simp [mul_smul, hs_act, ht_act, hi_1])
      rw [hm, hmul_pull, hmul_pull, ht_pull hw₀0, hs_pull, ht_pull hinv_ne1] at hh_pull
      rw [show (1 - w₀⁻¹)⁻¹ = w₀ / (w₀ - 1) by field_simp [hw₀0, hw₀m1, hinv_ne1],
        show (2 - μ₀ / w₀) / (1 - w₀⁻¹) = (2 * w₀ - μ₀) / (w₀ - 1) by
          field_simp [hw₀0, hw₀m1, hinv_ne1]] at hh_pull
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((fourPoleQuadDiff_eq_iff hw0 hw1
        (div_ne_zero hw₀0 hw₀m1) (fun e ↦ one_ne_zero (by
          have := (div_eq_one_iff_eq hw₀m1).mp e; linear_combination this))).mp hh_pull)))))
    · have hm := mobiusDiffeomorph_eq_of_smul_three (g := h) (h := s)
        (by simp [hs_act, h0_1]) (by simp [hs_act, h1_0]) (by simp [hs_act, hi_i])
      rw [hm, hs_pull] at hh_pull
      exact Or.inr (Or.inl ((fourPoleQuadDiff_eq_iff hw0 hw1 h1w₀
        (fun e ↦ hw₀0 (by linear_combination -e))).mp hh_pull))
    · have hm := mobiusDiffeomorph_eq_of_smul_three (g := h) (h := t * s)
        (by simp [mul_smul, hs_act, ht_act, h0_1]) (by simp [mul_smul, hs_act, ht_act, h1_i])
        (by simp [mul_smul, hs_act, ht_act, hi_0])
      rw [hm, hmul_pull, ht_pull hw₀0, hs_pull] at hh_pull
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((fourPoleQuadDiff_eq_iff hw0 hw1 hinv_ne1
        (fun e ↦ inv_ne_zero hw₀0 (by linear_combination -e))).mp hh_pull)))))
    · have hm := mobiusDiffeomorph_eq_of_smul_three (g := h) (h := s * t)
        (by simp [mul_smul, hs_act, ht_act, h0_i]) (by simp [mul_smul, hs_act, ht_act, h1_0])
        (by simp [mul_smul, hs_act, ht_act, hi_1])
      rw [hm, hmul_pull, hs_pull, ht_pull h1w₀] at hh_pull
      exact Or.inr (Or.inr (Or.inr (Or.inl ((fourPoleQuadDiff_eq_iff hw0 hw1 (inv_ne_zero h1w₀)
        (fun e ↦ hw₀0 (by have := inv_eq_one.mp e; linear_combination -this))).mp hh_pull))))
    · have hm := mobiusDiffeomorph_eq_of_smul_three (g := h) (h := t)
        (by simp [ht_act, h0_i]) (by simp [ht_act, h1_1]) (by simp [ht_act, hi_0])
      rw [hm, ht_pull hw₀0] at hh_pull
      exact Or.inr (Or.inr (Or.inl ((fourPoleQuadDiff_eq_iff hw0 hw1 (inv_ne_zero hw₀0)
        (inv_ne_one.mpr hw₀1)).mp hh_pull)))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact QuadraticDifferential.IsMobiusEquiv.refl _
    · exact ⟨s, (hs_pull w₀ μ₀).symm⟩
    · exact ⟨t, (ht_pull hw₀0 μ₀).symm⟩
    · exact ⟨s * t, by rw [hmul_pull, hs_pull, ht_pull h1w₀]⟩
    · exact ⟨t * s, by rw [hmul_pull, ht_pull hw₀0, hs_pull]⟩
    · refine ⟨t * s * t, ?_⟩
      rw [hmul_pull, hmul_pull, ht_pull hw₀0, hs_pull, ht_pull hinv_ne1]
      rw [show (1 - w₀⁻¹)⁻¹ = w₀ / (w₀ - 1) by field_simp [hw₀0, hw₀m1, hinv_ne1],
        show (2 - μ₀ / w₀) / (1 - w₀⁻¹) = (2 * w₀ - μ₀) / (w₀ - 1) by
          field_simp [hw₀0, hw₀m1, hinv_ne1]]

/-- Piecewise linear real accessory profile `μ_ℝ(x)` on `ℝ`. -/
def realStrebelMu (x : ℝ) : ℝ :=
  if x < 0 then 2 * x + 2 else if x ≤ 1 then 2 - 2 * x else 2 * x - 2

/-- Value of `realStrebelMu x` on `(-∞, 0)`. -/
@[simp, grind =] theorem realStrebelMu_of_neg {x : ℝ} (hx : x < 0) :
    realStrebelMu x = 2 * x + 2 := by rw [realStrebelMu, ite_eq_left hx]

/-- Value of `realStrebelMu x` on `[0, 1]`. -/
@[simp, grind =] theorem realStrebelMu_of_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    realStrebelMu x = 2 - 2 * x := by
  rw [realStrebelMu, ite_eq_right (not_lt.mpr hx0), ite_eq_left hx1]

/-- Value of `realStrebelMu x` on `(1, ∞)`. -/
@[simp, grind =] theorem realStrebelMu_of_gt_one {x : ℝ} (hx : 1 < x) :
    realStrebelMu x = 2 * x - 2 := by
  rw [realStrebelMu, ite_eq_right (by linarith), ite_eq_right (not_le.mpr hx)]

/-- Canonical $\mathfrak{S}_3$ cross-ratio folding map into `[1/2, 1)` (`1/2` on `{0, 1}`). -/
def realFourPoleFold (x : ℝ) : ℝ :=
  if x = 0 ∨ x = 1 then 1 / 2 else if x < -1 then x / (x - 1) else if x < 0 then (1 - x)⁻¹
  else if x < 1 / 2 then 1 - x else if x < 1 then x else if x ≤ 2 then x⁻¹ else 1 - x⁻¹

/-- `realFourPoleFold` maps all of `ℝ` into `[1/2, 1)`. -/
theorem realFourPoleFold_mem_Ico (x : ℝ) : realFourPoleFold x ∈ Ico (1 / 2) 1 := by
  rw [realFourPoleFold]; split_ifs with h01 hm1 h0 hhalf h1 h2
  · constructor <;> norm_num
  · have hxm1 : x - 1 < 0 := by linarith
    exact ⟨(le_div_iff_of_neg hxm1).mpr (by linarith), (div_lt_iff_of_neg hxm1).mpr (by linarith)⟩
  · exact ⟨(le_inv_comm₀ (by norm_num) (by linarith)).mpr (by linarith),
      inv_lt_one_of_one_lt₀ (by linarith)⟩
  · have : 0 < x := lt_of_le_of_ne (not_lt.mp h0) (Ne.symm (not_or.mp h01).1)
    constructor <;> linarith
  · exact ⟨not_lt.mp hhalf, h1⟩
  · have : 1 < x := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm (not_or.mp h01).2)
    exact ⟨(le_inv_comm₀ (by norm_num) (by linarith)).mpr (by linarith),
      inv_lt_one_of_one_lt₀ this⟩
  · have hx2 : 2 < x := not_le.mp h2
    have hinv_lt : x⁻¹ < 1 / 2 := (inv_lt_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
    have hinv_pos : 0 < x⁻¹ := inv_pos.mpr (by linarith)
    constructor <;> linarith

/-- Every real coaxial four-pole differential `fourPoleQuadDiff x (realStrebelMu x)` (`x ∉ {0, 1}`)
is Möbius-equivalent to `fourPoleQuadDiff (realFourPoleFold x) (2 - 2 * realFourPoleFold x)`. -/
theorem isMobiusEquiv_realFourPoleFold {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    (fourPoleQuadDiff (realFourPoleFold x : ℂ) (2 - 2 * (realFourPoleFold x : ℂ))).IsMobiusEquiv
      (fourPoleQuadDiff (x : ℂ) (realStrebelMu x : ℂ)) := by
  obtain ⟨hw0_lo, hw0_hi⟩ := realFourPoleFold_mem_Ico x
  have hw₀0 : (realFourPoleFold x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hw₀1 : (realFourPoleFold x : ℂ) ≠ 1 := mod_cast (ne_of_lt hw0_hi)
  have hxc0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
  have hxc1 : (x : ℂ) ≠ 1 := mod_cast hx1
  rw [isMobiusEquiv_fourPoleQuadDiff_iff hw₀0 hw₀1 hxc0 hxc1,
    realFourPoleFold, ite_eq_right (not_or.mpr ⟨hx0, hx1⟩)]
  split_ifs with hm1 h0 hhalf h1 h2
  · right; right; right; right; right; rw [realStrebelMu_of_neg (by linarith)]
    have hx_sub1 : (x : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hxc1
    have hden : ((x / (x - 1) : ℝ) : ℂ) - 1 ≠ 0 := by
      push_cast; intro h; field_simp [hx_sub1] at h; norm_num at h
    push_cast; constructor <;> (field_simp [hx_sub1, hden]; ring)
  · right; right; right; right; left; rw [realStrebelMu_of_neg h0]
    push_cast; constructor <;> (field_simp [sub_ne_zero.mpr hxc1.symm]; ring)
  · right; left; rw [realStrebelMu_of_Icc (not_lt.mp h0) (by linarith)]
    push_cast; constructor <;> ring
  · left; rw [realStrebelMu_of_Icc (not_lt.mp h0) h1.le]; push_cast; exact ⟨rfl, rfl⟩
  · right; right; left; rw [realStrebelMu_of_gt_one (lt_of_le_of_ne (not_lt.mp h1) hx1.symm)]
    push_cast; constructor <;> field_simp [hxc0]
  · right; right; right; left; rw [realStrebelMu_of_gt_one (by linarith [not_le.mp h2])]
    push_cast; constructor <;> (field_simp [hxc0]; ring)

private theorem im_eq_zero_and_eq_realStrebelMu_aux {w₀ : ℝ} (hw0_lo : 1 / 2 ≤ w₀)
    (hw0_hi : w₀ < 1) {w μ : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1)
    (heq : (fourPoleQuadDiff (w₀ : ℂ) (2 - 2 * (w₀ : ℂ))).IsMobiusEquiv (fourPoleQuadDiff w μ)) :
    w.im = 0 ∧ μ = (realStrebelMu w.re : ℂ) := by
  have hw₀0 : (w₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hw₀1 : (w₀ : ℂ) ≠ 1 := by exact_mod_cast (ne_of_lt hw0_hi)
  rw [isMobiusEquiv_fourPoleQuadDiff_iff hw₀0 hw₀1 hw0 hw1] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨Complex.ofReal_im w₀, ?_⟩
    rw [Complex.ofReal_re, realStrebelMu_of_Icc (by linarith) hw0_hi.le]; push_cast; ring
  · rw [← Complex.ofReal_one, ← Complex.ofReal_sub]; refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re, realStrebelMu_of_Icc (by linarith) (by linarith)]; push_cast; ring
  · rw [← Complex.ofReal_inv]; refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re, realStrebelMu_of_gt_one ((one_lt_inv₀ (by linarith)).mpr hw0_hi)]
    push_cast; field_simp [hw₀0]
  · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv]
    have h1w : (1 : ℂ) - (w₀ : ℂ) ≠ 0 := sub_ne_zero.mpr (mod_cast (ne_of_lt hw0_hi).symm)
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re, realStrebelMu_of_gt_one ((one_lt_inv₀ (by linarith)).mpr (by linarith))]
    push_cast; field_simp [h1w]
  · rw [← Complex.ofReal_one, ← Complex.ofReal_inv, ← Complex.ofReal_sub]
    have hgt1 : 1 < w₀⁻¹ := (one_lt_inv₀ (by linarith)).mpr hw0_hi
    refine ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re, realStrebelMu_of_neg (by linarith)]
                                    push_cast; field_simp [hw₀0]; ring⟩
  · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div]
    have hwm1 : (w₀ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (mod_cast (ne_of_lt hw0_hi))
    refine ⟨Complex.ofReal_im _, by
      rw [Complex.ofReal_re, realStrebelMu_of_neg (div_neg_of_pos_of_neg (by linarith)
        (by linarith))]; push_cast; field_simp [hwm1]; ring⟩

/-- Converse coaxial reality: if `fourPoleQuadDiff w μ` (`w ∉ {0, 1}`) is Möbius-equivalent to
`fourPoleQuadDiff w₀ (2 - 2 w₀)` for `w₀ ∈ [1/2, 1)`, then `w.im = 0`. -/
theorem im_eq_zero_of_isMobiusEquiv_fourPole {w₀ : ℝ} (hw0_lo : 1 / 2 ≤ w₀) (hw0_hi : w₀ < 1)
    {w μ : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1)
    (heq : (fourPoleQuadDiff (w₀ : ℂ) (2 - 2 * (w₀ : ℂ))).IsMobiusEquiv (fourPoleQuadDiff w μ)) :
    w.im = 0 := (im_eq_zero_and_eq_realStrebelMu_aux hw0_lo hw0_hi hw0 hw1 heq).1

/-- Converse coaxial accessory formula: if `fourPoleQuadDiff w μ` (`w ∉ {0, 1}`) is
Möbius-equivalent to `fourPoleQuadDiff w₀ (2 - 2 w₀)` for `w₀ ∈ [1/2, 1)`, then
`μ = realStrebelMu w.re`. -/
theorem eq_realStrebelMu_of_isMobiusEquiv_fourPole {w₀ : ℝ} (hw0_lo : 1 / 2 ≤ w₀) (hw0_hi : w₀ < 1)
    {w μ : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1)
    (heq : (fourPoleQuadDiff (w₀ : ℂ) (2 - 2 * (w₀ : ℂ))).IsMobiusEquiv (fourPoleQuadDiff w μ)) :
    μ = (realStrebelMu w.re : ℂ) :=
  (im_eq_zero_and_eq_realStrebelMu_aux hw0_lo hw0_hi hw0 hw1 heq).2

end TauCeti.RiemannSurface
