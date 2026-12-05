module

public import PaperLib.Geometry.DifferentialGeometry.SurfaceFourSpace.QuadraticPair

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gibson `GL(2, ℝ) × GL(2, ℝ)` Orbit Classification of Pairs of Binary Quadratic Forms

This module establishes C. G. Gibson's complete classification of pairs of real binary quadratic
forms under the natural `GL(2, ℝ) × GL(2, ℝ)` action (source tangent-plane congruence and target
normal-plane linear transformation):

1. **Canonical normal-form representatives**:
   - `hyperbolicNormal`: `(x², y²)` with `discriminant = 1 > 0` (`IsHyperbolic`).
   - `ellipticNormal`: `(x² - y², 2 x y)` with `discriminant = -4 < 0` (`IsElliptic`).
   - `parabolicNormal`: `(x², 2 x y)` with `discriminant = 0` and linearly independent
     (`IsParabolic`).
   - Four inflection normal forms (`IsInflection`): `inflectionEllipticNormal` `(x² + y², 0)`,
     `inflectionHyperbolicNormal` `(x² - y², 0)`, `inflectionParabolicNormal` `(x², 0)`, and
     `inflectionZeroNormal` `(0, 0)`.
2. **`GL(2, ℝ) × GL(2, ℝ)` orbit equivalence (`SameGibsonOrbit`)**: reflexivity, symmetry (via
   nonsingular matrix inverses), transitivity, and strict invariance of all four classification
   strata across orbits.
3. **Complete orbit reduction (`gibson_classification`)**: every `Q : QuadraticPair` lies in the
   `GL(2, ℝ) × GL(2, ℝ)` orbit of one of the seven canonical representatives matching its stratum.
4. **Pairwise orbit disjointness (`gibson_orbits_disjoint`)**: all 21 distinct pairs among the
   seven canonical normal forms lie in strictly disjoint `GL(2, ℝ) × GL(2, ℝ)` orbits.

## Main declarations

- `SurfaceFourSpace.QuadraticPair.hyperbolicNormal`,
  `SurfaceFourSpace.QuadraticPair.ellipticNormal`,
  `SurfaceFourSpace.QuadraticPair.parabolicNormal`,
  `SurfaceFourSpace.QuadraticPair.inflectionEllipticNormal`,
  `SurfaceFourSpace.QuadraticPair.inflectionHyperbolicNormal`,
  `SurfaceFourSpace.QuadraticPair.inflectionParabolicNormal`,
  `SurfaceFourSpace.QuadraticPair.inflectionZeroNormal`,
  `SurfaceFourSpace.QuadraticPair.classification_witnesses`.
- `SurfaceFourSpace.QuadraticPair.SameGibsonOrbit`,
  `SurfaceFourSpace.QuadraticPair.sameGibsonOrbit_refl`,
  `SurfaceFourSpace.QuadraticPair.sameGibsonOrbit_symm`,
  `SurfaceFourSpace.QuadraticPair.sameGibsonOrbit_trans`.
- `SurfaceFourSpace.QuadraticPair.sameGibsonOrbit_hyperbolicNormal_iff`,
  `SurfaceFourSpace.QuadraticPair.sameGibsonOrbit_ellipticNormal_iff`,
  `SurfaceFourSpace.QuadraticPair.sameGibsonOrbit_parabolicNormal_iff`,
  `SurfaceFourSpace.QuadraticPair.sameGibsonOrbit_inflection_iff`,
  `SurfaceFourSpace.QuadraticPair.gibson_classification`,
  `SurfaceFourSpace.QuadraticPair.gibson_orbits_disjoint`.
-/

@[expose] public section

namespace SurfaceFourSpace

open Matrix

namespace QuadraticPair

/-! ### Canonical orbit normal forms (Gibson's table) and separating witnesses -/

/-- Hyperbolic normal form `(x², y²)`. -/
def hyperbolicNormal : QuadraticPair := ⟨1, 0, 0, 0, 0, 1⟩

/-- Elliptic normal form `(x² - y², 2 x y)`. -/
def ellipticNormal : QuadraticPair := ⟨1, 0, -1, 0, 1, 0⟩

/-- Parabolic normal form `(x², 2 x y)`. -/
def parabolicNormal : QuadraticPair := ⟨1, 0, 0, 0, 1, 0⟩

/-- Elliptic inflection normal form `(x² + y², 0)`. -/
def inflectionEllipticNormal : QuadraticPair := ⟨1, 0, 1, 0, 0, 0⟩

/-- Hyperbolic inflection normal form `(x² - y², 0)`. -/
def inflectionHyperbolicNormal : QuadraticPair := ⟨1, 0, -1, 0, 0, 0⟩

/-- Parabolic inflection normal form `(x², 0)`. -/
def inflectionParabolicNormal : QuadraticPair := ⟨1, 0, 0, 0, 0, 0⟩

/-- Zero inflection normal form `(0, 0)`. -/
def inflectionZeroNormal : QuadraticPair := ⟨0, 0, 0, 0, 0, 0⟩

/-- Hyperbolic normal form evaluates to `(x², y²)`. -/
theorem hyperbolicNormal_eval (x y : ℝ) :
    hyperbolicNormal.eval₁ x y = x ^ 2 ∧ hyperbolicNormal.eval₂ x y = y ^ 2 := by
  simp [hyperbolicNormal, eval₁_def, eval₂_def]

/-- Hyperbolic normal form has `discriminant = 1 > 0`, satisfies `IsHyperbolic`, and has
asymptotic directions `(1, 0)` and `(0, 1)`. -/
theorem hyperbolicNormal_spec :
    hyperbolicNormal.discriminant = 1 ∧ hyperbolicNormal.IsHyperbolic ∧
      hyperbolicNormal.asymptoticForm 1 0 = 0 ∧ hyperbolicNormal.asymptoticForm 0 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [hyperbolicNormal, discriminant_def, isHyperbolic_iff, asymptoticForm_def]

/-- Elliptic normal form evaluates to `(x² - y², 2 x y)`. -/
theorem ellipticNormal_eval (x y : ℝ) :
    ellipticNormal.eval₁ x y = x ^ 2 - y ^ 2 ∧ ellipticNormal.eval₂ x y = 2 * x * y := by
  simp only [ellipticNormal, eval₁_def, eval₂_def]
  constructor <;> ring

/-- Elliptic normal form has `discriminant = -4 < 0`, satisfies `IsElliptic`, and admits no
nonzero real asymptotic directions. -/
theorem ellipticNormal_spec :
    ellipticNormal.discriminant = -4 ∧ ellipticNormal.IsElliptic ∧
      ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → ellipticNormal.asymptoticForm x y ≠ 0 := by
  have hdisc : ellipticNormal.discriminant = -4 := by
    simp [ellipticNormal, discriminant_def]
  have hE : ellipticNormal.IsElliptic := by
    rw [isElliptic_iff, hdisc]
    norm_num
  exact ⟨hdisc, hE, fun x y hv ↦ no_asymptotic_direction_of_isElliptic hE hv⟩

/-- Parabolic normal form evaluates to `(x², 2 x y)`. -/
theorem parabolicNormal_eval (x y : ℝ) :
    parabolicNormal.eval₁ x y = x ^ 2 ∧ parabolicNormal.eval₂ x y = 2 * x * y := by
  simp only [parabolicNormal, eval₁_def, eval₂_def]
  constructor <;> ring

/-- Parabolic normal form satisfies `IsParabolic`, with unique projective asymptotic direction
spanned by `(0, 1)`. -/
theorem parabolicNormal_spec :
    parabolicNormal.IsParabolic ∧ parabolicNormal.asymptoticForm 0 1 = 0 ∧
      ∀ x y : ℝ, parabolicNormal.asymptoticForm x y = 0 → x = 0 := by
  rw [isParabolic_iff, isLinearlyIndependent_iff]
  refine ⟨⟨?_, Or.inl ?_⟩, ?_, ?_⟩
  · simp [parabolicNormal, discriminant_def]
  · simp [parabolicNormal]
  · simp [parabolicNormal, asymptoticForm_def]
  · intro x y h
    simp only [parabolicNormal, asymptoticForm_def, mul_one, mul_zero, sub_zero, zero_mul,
      sub_self, add_zero, one_mul] at h
    exact sq_eq_zero_iff.mp h

/-- All four inflection normal forms `(x² + y², 0)`, `(x² - y², 0)`, `(x², 0)`, `(0, 0)`
satisfy `IsInflection`. -/
theorem inflectionNormals_isInflection :
    inflectionEllipticNormal.IsInflection ∧
      inflectionHyperbolicNormal.IsInflection ∧
      inflectionParabolicNormal.IsInflection ∧
      inflectionZeroNormal.IsInflection := by
  simp [isInflection_iff, inflectionEllipticNormal, inflectionHyperbolicNormal,
    inflectionParabolicNormal, inflectionZeroNormal]

/-- Nontrivial separating witnesses: every one of the four classification predicates is both
inhabited and non-universal on `QuadraticPair`. -/
theorem classification_witnesses :
    (∃ Q : QuadraticPair, Q.IsHyperbolic) ∧ (∃ Q : QuadraticPair, ¬ Q.IsHyperbolic) ∧
    (∃ Q : QuadraticPair, Q.IsElliptic) ∧ (∃ Q : QuadraticPair, ¬ Q.IsElliptic) ∧
    (∃ Q : QuadraticPair, Q.IsParabolic) ∧ (∃ Q : QuadraticPair, ¬ Q.IsParabolic) ∧
    (∃ Q : QuadraticPair, Q.IsInflection) ∧ (∃ Q : QuadraticPair, ¬ Q.IsInflection) :=
  ⟨⟨hyperbolicNormal, hyperbolicNormal_spec.2.1⟩,
    ⟨ellipticNormal, fun h ↦ not_isElliptic_of_isHyperbolic h ellipticNormal_spec.2.1⟩,
    ⟨ellipticNormal, ellipticNormal_spec.2.1⟩,
    ⟨hyperbolicNormal, not_isElliptic_of_isHyperbolic hyperbolicNormal_spec.2.1⟩,
    ⟨parabolicNormal, parabolicNormal_spec.1⟩,
    ⟨hyperbolicNormal, not_isParabolic_of_isHyperbolic hyperbolicNormal_spec.2.1⟩,
    ⟨inflectionEllipticNormal, inflectionNormals_isInflection.1⟩,
    ⟨hyperbolicNormal, not_isInflection_of_isHyperbolic hyperbolicNormal_spec.2.1⟩⟩

/-! ### `GL(2, ℝ) × GL(2, ℝ)` orbit equivalence (`SameGibsonOrbit`) -/

/-- Two quadratic pairs `Q` and `R` lie in the same `GL(2, ℝ) × GL(2, ℝ)` Gibson orbit if there
exist invertible `2 × 2` real matrices `A` and `B` (`A.det ≠ 0`, `B.det ≠ 0`) with
`Q.act A B = R`. -/
def SameGibsonOrbit (Q R : QuadraticPair) : Prop :=
  ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A.det ≠ 0 ∧ B.det ≠ 0 ∧ Q.act A B = R

/-- Defining formula for `QuadraticPair.SameGibsonOrbit`. -/
theorem sameGibsonOrbit_def (Q R : QuadraticPair) :
    Q.SameGibsonOrbit R =
      ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A.det ≠ 0 ∧ B.det ≠ 0 ∧ Q.act A B = R := rfl

/-- Defining equivalence for `QuadraticPair.SameGibsonOrbit`. -/
@[simp]
theorem sameGibsonOrbit_iff (Q R : QuadraticPair) :
    Q.SameGibsonOrbit R ↔
      ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A.det ≠ 0 ∧ B.det ≠ 0 ∧ Q.act A B = R := Iff.rfl

/-- `SameGibsonOrbit` is reflexive. -/
theorem sameGibsonOrbit_refl (Q : QuadraticPair) : Q.SameGibsonOrbit Q :=
  ⟨1, 1, by simp, by simp, Q.act_one_one⟩

/-- `SameGibsonOrbit` is symmetric. -/
theorem sameGibsonOrbit_symm {Q R : QuadraticPair} (h : Q.SameGibsonOrbit R) :
    R.SameGibsonOrbit Q := by
  rcases h with ⟨A, B, hA, hB, rfl⟩
  have hAi : A⁻¹.det ≠ 0 := by
    have h1 : A.det * A⁻¹.det = 1 := by
      rw [← Matrix.det_mul, Matrix.mul_nonsing_inv _ hA.isUnit, Matrix.det_one]
    exact right_ne_zero_of_mul_eq_one h1
  have hBi : B⁻¹.det ≠ 0 := by
    have h1 : B⁻¹.det * B.det = 1 := by
      rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ hB.isUnit, Matrix.det_one]
    exact left_ne_zero_of_mul_eq_one h1
  refine ⟨A⁻¹, B⁻¹, hAi, hBi, ?_⟩
  rw [act_act, Matrix.mul_nonsing_inv _ hA.isUnit, Matrix.nonsing_inv_mul _ hB.isUnit,
    act_one_one]

/-- `SameGibsonOrbit` is transitive. -/
theorem sameGibsonOrbit_trans {Q R S : QuadraticPair}
    (h₁ : Q.SameGibsonOrbit R) (h₂ : R.SameGibsonOrbit S) : Q.SameGibsonOrbit S := by
  rcases h₁ with ⟨A₁, B₁, hA₁, hB₁, rfl⟩
  rcases h₂ with ⟨A₂, B₂, hA₂, hB₂, rfl⟩
  refine ⟨A₁ * A₂, B₂ * B₁, ?_, ?_, (Q.act_act A₁ B₁ A₂ B₂).symm⟩
  · rw [Matrix.det_mul]; exact mul_ne_zero hA₁ hA₂
  · rw [Matrix.det_mul]; exact mul_ne_zero hB₂ hB₁

/-- Source congruence by an invertible matrix stays in the same Gibson orbit. -/
theorem sameGibsonOrbit_actSource {Q : QuadraticPair} {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.det ≠ 0) : Q.SameGibsonOrbit (Q.actSource A) :=
  ⟨A, 1, hA, by simp, by rw [act_def, actTarget_one]⟩

/-- Target linear transformation by an invertible matrix stays in the same Gibson orbit. -/
theorem sameGibsonOrbit_actTarget {Q : QuadraticPair} {B : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : B.det ≠ 0) : Q.SameGibsonOrbit (Q.actTarget B) :=
  ⟨1, B, by simp, hB, by rw [act_def, actSource_one]⟩

/-- `IsHyperbolic` is invariant across `SameGibsonOrbit`. -/
theorem isHyperbolic_iff_of_sameGibsonOrbit {Q R : QuadraticPair} (h : Q.SameGibsonOrbit R) :
    Q.IsHyperbolic ↔ R.IsHyperbolic := by
  rcases h with ⟨A, B, hA, hB, rfl⟩
  exact (isHyperbolic_act_iff hA hB).symm

/-- `IsElliptic` is invariant across `SameGibsonOrbit`. -/
theorem isElliptic_iff_of_sameGibsonOrbit {Q R : QuadraticPair} (h : Q.SameGibsonOrbit R) :
    Q.IsElliptic ↔ R.IsElliptic := by
  rcases h with ⟨A, B, hA, hB, rfl⟩
  exact (isElliptic_act_iff hA hB).symm

/-- `IsParabolic` is invariant across `SameGibsonOrbit`. -/
theorem isParabolic_iff_of_sameGibsonOrbit {Q R : QuadraticPair} (h : Q.SameGibsonOrbit R) :
    Q.IsParabolic ↔ R.IsParabolic := by
  rcases h with ⟨A, B, hA, hB, rfl⟩
  exact (isParabolic_act_iff hA hB).symm

/-- `IsInflection` is invariant across `SameGibsonOrbit`. -/
theorem isInflection_iff_of_sameGibsonOrbit {Q R : QuadraticPair} (h : Q.SameGibsonOrbit R) :
    Q.IsInflection ↔ R.IsInflection := by
  rcases h with ⟨A, B, hA, hB, rfl⟩
  exact (isInflection_act_iff hA hB).symm

/-! ### Orbit reduction to Gibson's seven canonical normal forms -/

private def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

@[simp] private lemma mat2_00 (a b c d : ℝ) : mat2 a b c d 0 0 = a := rfl

@[simp] private lemma mat2_01 (a b c d : ℝ) : mat2 a b c d 0 1 = b := rfl

@[simp] private lemma mat2_10 (a b c d : ℝ) : mat2 a b c d 1 0 = c := rfl

@[simp] private lemma mat2_11 (a b c d : ℝ) : mat2 a b c d 1 1 = d := rfl

private lemma mat2_det (a b c d : ℝ) : (mat2 a b c d).det = a * d - b * c := by
  rw [Matrix.det_fin_two]; rfl

private lemma mat2_mulVec_0 (a b c d x y : ℝ) :
    (mat2 a b c d *ᵥ ![x, y]) 0 = a * x + b * y := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma mat2_mulVec_1 (a b c d x y : ℝ) :
    (mat2 a b c d *ᵥ ![x, y]) 1 = c * x + d * y := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Every hyperbolic quadratic pair lies in the Gibson orbit of `hyperbolicNormal = (x², y²)`. -/
theorem sameGibsonOrbit_hyperbolicNormal_iff (Q : QuadraticPair) :
    Q.SameGibsonOrbit hyperbolicNormal ↔ Q.IsHyperbolic := by
  constructor
  · intro h
    exact (isHyperbolic_iff_of_sameGibsonOrbit h).mpr hyperbolicNormal_spec.2.1
  · intro hH
    obtain ⟨u₁, v₁, u₂, v₂, hdet, hr₁, hr₂⟩ := two_indep_asymptotic_of_isHyperbolic hH
    let A := mat2 u₁ u₂ v₁ v₂
    have hA : A.det ≠ 0 := by
      rw [mat2_det]; intro hz; apply hdet; linarith
    let Q' := Q.actSource A
    have horb₁ : Q.SameGibsonOrbit Q' := sameGibsonOrbit_actSource hA
    have hH' : Q'.IsHyperbolic := (isHyperbolic_iff_of_sameGibsonOrbit horb₁).mp hH
    have hj10 : Q'.a * Q'.m - Q'.b * Q'.l = 0 := by
      have h := Q.asymptoticForm_actSource A 1 0
      simp only [A, mat2_mulVec_0, mat2_mulVec_1, mul_one, mul_zero, add_zero, hr₁] at h
      simpa only [Q', asymptoticForm_def, one_pow, mul_one, zero_pow (by norm_num : 2 ≠ 0),
        mul_zero, add_zero] using h
    have hj01 : Q'.b * Q'.n - Q'.c * Q'.m = 0 := by
      have h := Q.asymptoticForm_actSource A 0 1
      simp only [A, mat2_mulVec_0, mat2_mulVec_1, mul_one, mul_zero, zero_add, hr₂] at h
      simpa only [Q', asymptoticForm_def, one_pow, mul_one, zero_pow (by norm_num : 2 ≠ 0),
        mul_zero, zero_add] using h
    set d := Q'.a * Q'.n - Q'.c * Q'.l
    have hd : d ≠ 0 := by
      rw [isHyperbolic_iff, discriminant_def, hj10, hj01] at hH'
      intro hd0
      change Q'.a * Q'.n - Q'.c * Q'.l = 0 at hd0
      rw [hd0] at hH'
      norm_num at hH'
    have hb0 : Q'.b = 0 := by
      have hid : Q'.b * d =
          Q'.a * (Q'.b * Q'.n - Q'.c * Q'.m) + Q'.c * (Q'.a * Q'.m - Q'.b * Q'.l) := by
        simp only [d]; ring
      rw [hj10, hj01, mul_zero, mul_zero, add_zero] at hid
      exact (mul_eq_zero.mp hid).resolve_right hd
    have hm0 : Q'.m = 0 := by
      have hid : Q'.m * d =
          Q'.n * (Q'.a * Q'.m - Q'.b * Q'.l) + Q'.l * (Q'.b * Q'.n - Q'.c * Q'.m) := by
        simp only [d]; ring
      rw [hj10, hj01, mul_zero, mul_zero, add_zero] at hid
      exact (mul_eq_zero.mp hid).resolve_right hd
    let B := mat2 (Q'.n / d) (-Q'.c / d) (-Q'.l / d) (Q'.a / d)
    have hB : B.det ≠ 0 := by
      rw [mat2_det]
      have hdetB : Q'.n / d * (Q'.a / d) - -Q'.c / d * (-Q'.l / d) = 1 / d := by
        field_simp [hd]
        simp only [d]; ring
      rw [hdetB]
      exact one_div_ne_zero hd
    refine sameGibsonOrbit_trans horb₁ ?_
    have htarget : Q'.actTarget B = hyperbolicNormal := by
      ext <;> simp only [B, hyperbolicNormal, actTarget_a, actTarget_b, actTarget_c,
        actTarget_l, actTarget_m, actTarget_n, mat2_00, mat2_01, mat2_10, mat2_11, hb0, hm0]
      · field_simp [hd]; simp only [d]; ring
      · ring
      · field_simp [hd]; ring
      · field_simp [hd]; ring
      · ring
      · field_simp [hd]; simp only [d]; ring
    rw [← htarget]
    exact sameGibsonOrbit_actTarget hB

/-- Every elliptic quadratic pair lies in the Gibson orbit of
`ellipticNormal = (x² - y², 2 x y)`. -/
theorem sameGibsonOrbit_ellipticNormal_iff (Q : QuadraticPair) :
    Q.SameGibsonOrbit ellipticNormal ↔ Q.IsElliptic := by
  constructor
  · intro h
    exact (isElliptic_iff_of_sameGibsonOrbit h).mpr ellipticNormal_spec.2.1
  · intro hE
    set p₁ := Q.a * Q.m - Q.b * Q.l
    set p₂ := Q.a * Q.n - Q.c * Q.l
    set p₃ := Q.b * Q.n - Q.c * Q.m
    have hdisc : p₂ ^ 2 - 4 * p₁ * p₃ < 0 := by
      simpa only [isElliptic_iff, discriminant_def, p₁, p₂, p₃] using hE
    have hp₁ : p₁ ≠ 0 := by
      intro hz
      rw [hz] at hdisc
      nlinarith [sq_nonneg p₂]
    have hpos : 0 < 4 * p₁ * p₃ - p₂ ^ 2 := by linarith
    set s := Real.sqrt (4 * p₁ * p₃ - p₂ ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
    have hs : s ≠ 0 := ne_of_gt hs_pos
    have hs_sq : s ^ 2 = 4 * p₁ * p₃ - p₂ ^ 2 := Real.sq_sqrt (le_of_lt hpos)
    let A := mat2 s (-p₂) 0 (2 * p₁)
    have hA : A.det ≠ 0 := by
      rw [mat2_det]
      have hdetA : s * (2 * p₁) - -p₂ * 0 = 2 * p₁ * s := by ring
      rw [hdetA]
      exact mul_ne_zero (mul_ne_zero two_ne_zero hp₁) hs
    let Q' := Q.actSource A
    have horb₁ : Q.SameGibsonOrbit Q' := sameGibsonOrbit_actSource hA
    set κ := 2 * p₁ ^ 2 * s ^ 3
    have hκ : κ ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hp₁)) (pow_ne_zero 3 hs)
    have hJ : ∀ u v : ℝ, Q'.asymptoticForm u v = κ * (u ^ 2 + v ^ 2) := by
      intro u v
      rw [asymptoticForm_actSource]
      simp only [A, mat2_det, mat2_mulVec_0, mat2_mulVec_1, asymptoticForm_def]
      change (s * (2 * p₁) - -p₂ * 0) *
          (p₁ * (s * u + -p₂ * v) ^ 2 + p₂ * (s * u + -p₂ * v) * (0 * u + 2 * p₁ * v) +
            p₃ * (0 * u + 2 * p₁ * v) ^ 2) = κ * (u ^ 2 + v ^ 2)
      calc
        (s * (2 * p₁) - -p₂ * 0) *
            (p₁ * (s * u + -p₂ * v) ^ 2 + p₂ * (s * u + -p₂ * v) * (0 * u + 2 * p₁ * v) +
              p₃ * (0 * u + 2 * p₁ * v) ^ 2) =
            2 * p₁ ^ 2 * s * (s ^ 2 * u ^ 2 + (4 * p₁ * p₃ - p₂ ^ 2) * v ^ 2) := by ring
        _ = 2 * p₁ ^ 2 * s * (s ^ 2 * u ^ 2 + s ^ 2 * v ^ 2) := by rw [← hs_sq]
        _ = κ * (u ^ 2 + v ^ 2) := by simp only [κ]; ring
    have hq₁ : Q'.a * Q'.m - Q'.b * Q'.l = κ := by
      have h := hJ 1 0
      simpa only [asymptoticForm_def, one_pow, mul_one, zero_pow (by norm_num : 2 ≠ 0),
        mul_zero, add_zero] using h
    have hq₃ : Q'.b * Q'.n - Q'.c * Q'.m = κ := by
      have h := hJ 0 1
      simpa only [asymptoticForm_def, one_pow, mul_one, zero_pow (by norm_num : 2 ≠ 0),
        mul_zero, zero_add] using h
    have hq₂ : Q'.a * Q'.n - Q'.c * Q'.l = 0 := by
      have h := hJ 1 1
      simp only [asymptoticForm_def, one_pow, mul_one, hq₁, hq₃] at h
      linarith
    let B := mat2 (Q'.m / κ) (-Q'.b / κ) (-Q'.l / κ) (Q'.a / κ)
    have hB : B.det ≠ 0 := by
      rw [mat2_det]
      have hdetB : Q'.m / κ * (Q'.a / κ) - -Q'.b / κ * (-Q'.l / κ) = 1 / κ := by
        field_simp [hκ]; linarith [hq₁]
      rw [hdetB]
      exact one_div_ne_zero hκ
    refine sameGibsonOrbit_trans horb₁ ?_
    have htarget : Q'.actTarget B = ellipticNormal := by
      ext <;> simp only [B, ellipticNormal, actTarget_a, actTarget_b, actTarget_c,
        actTarget_l, actTarget_m, actTarget_n, mat2_00, mat2_01, mat2_10, mat2_11]
      · field_simp [hκ]; linarith [hq₁]
      · field_simp [hκ]; ring
      · field_simp [hκ]; linarith [hq₃]
      · field_simp [hκ]; ring
      · field_simp [hκ]; linarith [hq₁]
      · field_simp [hκ]; linarith [hq₂]
    rw [← htarget]
    exact sameGibsonOrbit_actTarget hB

/-- Every parabolic quadratic pair lies in the Gibson orbit of `parabolicNormal = (x², 2 x y)`. -/
theorem sameGibsonOrbit_parabolicNormal_iff (Q : QuadraticPair) :
    Q.SameGibsonOrbit parabolicNormal ↔ Q.IsParabolic := by
  constructor
  · intro h
    exact (isParabolic_iff_of_sameGibsonOrbit h).mpr parabolicNormal_spec.1
  · intro hP
    obtain ⟨u₂, v₂, huv, hr, _⟩ := unique_projective_asymptotic_of_isParabolic hP
    let A := mat2 v₂ u₂ (-u₂) v₂
    have hA : A.det ≠ 0 := by
      rw [mat2_det]
      have hpos : 0 < v₂ * v₂ - u₂ * -u₂ := by
        rcases huv with hu | hv
        · nlinarith [sq_pos_of_ne_zero hu, sq_nonneg v₂]
        · nlinarith [sq_pos_of_ne_zero hv, sq_nonneg u₂]
      exact ne_of_gt hpos
    let Q' := Q.actSource A
    have horb₁ : Q.SameGibsonOrbit Q' := sameGibsonOrbit_actSource hA
    have hP' : Q'.IsParabolic := (isParabolic_iff_of_sameGibsonOrbit horb₁).mp hP
    have hj01 : Q'.b * Q'.n - Q'.c * Q'.m = 0 := by
      have h := Q.asymptoticForm_actSource A 0 1
      simp only [A, mat2_mulVec_0, mat2_mulVec_1, mul_one, mul_zero, zero_add, hr, mul_zero] at h
      simpa only [Q', asymptoticForm_def, one_pow, mul_one, zero_pow (by norm_num : 2 ≠ 0),
        mul_zero, zero_add] using h
    have hj2 : Q'.a * Q'.n - Q'.c * Q'.l = 0 := by
      have hd0 : Q'.discriminant = 0 := (isParabolic_iff Q').mp hP' |>.1
      rw [discriminant_def, hj01] at hd0
      have hsq : (Q'.a * Q'.n - Q'.c * Q'.l) ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hsq
    set d := Q'.a * Q'.m - Q'.b * Q'.l
    have hd : d ≠ 0 := by
      have hli := ((isParabolic_iff Q').mp hP').2
      rw [isLinearlyIndependent_iff, hj2, hj01] at hli
      rcases hli with h1 | h2 | h3
      · exact h1
      · exact absurd rfl h2
      · exact absurd rfl h3
    have hc0 : Q'.c = 0 := by
      have hid : Q'.c * d =
          Q'.b * (Q'.a * Q'.n - Q'.c * Q'.l) - Q'.a * (Q'.b * Q'.n - Q'.c * Q'.m) := by
        simp only [d]; ring
      rw [hj2, hj01, mul_zero, mul_zero, sub_self] at hid
      exact (mul_eq_zero.mp hid).resolve_right hd
    have hn0 : Q'.n = 0 := by
      have hid : Q'.n * d =
          Q'.m * (Q'.a * Q'.n - Q'.c * Q'.l) - Q'.l * (Q'.b * Q'.n - Q'.c * Q'.m) := by
        simp only [d]; ring
      rw [hj2, hj01, mul_zero, mul_zero, sub_self] at hid
      exact (mul_eq_zero.mp hid).resolve_right hd
    let B := mat2 (Q'.m / d) (-Q'.b / d) (-Q'.l / d) (Q'.a / d)
    have hB : B.det ≠ 0 := by
      rw [mat2_det]
      have hdetB : Q'.m / d * (Q'.a / d) - -Q'.b / d * (-Q'.l / d) = 1 / d := by
        field_simp [hd]; simp only [d]; ring
      rw [hdetB]
      exact one_div_ne_zero hd
    refine sameGibsonOrbit_trans horb₁ ?_
    have htarget : Q'.actTarget B = parabolicNormal := by
      ext <;> simp only [B, parabolicNormal, actTarget_a, actTarget_b, actTarget_c,
        actTarget_l, actTarget_m, actTarget_n, mat2_00, mat2_01, mat2_10, mat2_11, hc0, hn0]
      · field_simp [hd]; simp only [d]; ring
      · field_simp [hd]; ring
      · ring
      · field_simp [hd]; ring
      · field_simp [hd]; simp only [d]; ring
      · ring
    rw [← htarget]
    exact sameGibsonOrbit_actTarget hB

/-- Helper: reduce a single binary quadratic form `(a x² + 2 b x y + c y², 0)` with `a ≠ 0` to one
of the three nonzero inflection normal forms. -/
private lemma sameGibsonOrbit_singleForm_of_ne_zero {a b c : ℝ} (ha : a ≠ 0) :
    (QuadraticPair.mk a b c 0 0 0).SameGibsonOrbit inflectionEllipticNormal ∨
      (QuadraticPair.mk a b c 0 0 0).SameGibsonOrbit inflectionHyperbolicNormal ∨
      (QuadraticPair.mk a b c 0 0 0).SameGibsonOrbit inflectionParabolicNormal := by
  let P₁ : QuadraticPair := ⟨a, b, c, 0, 0, 0⟩
  let A₁ := mat2 1 (-b / a) 0 1
  have hA₁ : A₁.det ≠ 0 := by rw [mat2_det]; norm_num
  set r := (c - b ^ 2 / a) / a
  let B₁ := mat2 (1 / a) 0 0 1
  have hB₁ : B₁.det ≠ 0 := by rw [mat2_det, mul_one, mul_zero, sub_zero]; exact one_div_ne_zero ha
  have horb₁ : P₁.SameGibsonOrbit ⟨1, 0, r, 0, 0, 0⟩ := by
    have hstep : (P₁.actSource A₁).actTarget B₁ = ⟨1, 0, r, 0, 0, 0⟩ := by
      ext <;> simp only [P₁, A₁, B₁, r, actTarget_a, actTarget_b, actTarget_c, actTarget_l,
        actTarget_m, actTarget_n, actSource_a, actSource_b, actSource_c, actSource_l,
        actSource_m, actSource_n, mat2_00, mat2_01, mat2_10, mat2_11] <;>
        (field_simp [ha]; ring)
    rw [← hstep]
    exact sameGibsonOrbit_trans (sameGibsonOrbit_actSource hA₁) (sameGibsonOrbit_actTarget hB₁)
  rcases lt_trichotomy r 0 with hlt | hr0 | hgt
  · have hpos : 0 < -r := neg_pos.mpr hlt
    set s := Real.sqrt (-r)
    have hs : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    have hs_sq : s ^ 2 = -r := Real.sq_sqrt (le_of_lt hpos)
    let A₂ := mat2 1 0 0 (1 / s)
    have hA₂ : A₂.det ≠ 0 := by rw [mat2_det, one_mul, mul_zero, sub_zero]; exact one_div_ne_zero hs
    have hstep : (QuadraticPair.mk 1 0 r 0 0 0).actSource A₂ = inflectionHyperbolicNormal := by
      ext <;> simp only [A₂, inflectionHyperbolicNormal, actSource_a, actSource_b, actSource_c,
        actSource_l, actSource_m, actSource_n, mat2_00, mat2_01, mat2_10, mat2_11]
      · ring
      · ring
      · field_simp [hs]; linarith [hs_sq]
      · ring
      · ring
      · ring
    refine Or.inr (Or.inl (sameGibsonOrbit_trans horb₁ ?_))
    rw [← hstep]
    exact sameGibsonOrbit_actSource hA₂
  · rw [hr0] at horb₁
    exact Or.inr (Or.inr horb₁)
  · set s := Real.sqrt r
    have hs : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hgt)
    have hs_sq : s ^ 2 = r := Real.sq_sqrt (le_of_lt hgt)
    let A₂ := mat2 1 0 0 (1 / s)
    have hA₂ : A₂.det ≠ 0 := by rw [mat2_det, one_mul, mul_zero, sub_zero]; exact one_div_ne_zero hs
    have hstep : (QuadraticPair.mk 1 0 r 0 0 0).actSource A₂ = inflectionEllipticNormal := by
      ext <;> simp only [A₂, inflectionEllipticNormal, actSource_a, actSource_b, actSource_c,
        actSource_l, actSource_m, actSource_n, mat2_00, mat2_01, mat2_10, mat2_11]
      · ring
      · ring
      · field_simp [hs]; linarith [hs_sq]
      · ring
      · ring
      · ring
    refine Or.inl (sameGibsonOrbit_trans horb₁ ?_)
    rw [← hstep]
    exact sameGibsonOrbit_actSource hA₂

/-- Helper: reduce any `(a x² + 2 b x y + c y², 0)` to one of the four inflection normal forms. -/
private lemma sameGibsonOrbit_singleForm (a b c : ℝ) :
    (QuadraticPair.mk a b c 0 0 0).SameGibsonOrbit inflectionEllipticNormal ∨
      (QuadraticPair.mk a b c 0 0 0).SameGibsonOrbit inflectionHyperbolicNormal ∨
      (QuadraticPair.mk a b c 0 0 0).SameGibsonOrbit inflectionParabolicNormal ∨
      (QuadraticPair.mk a b c 0 0 0).SameGibsonOrbit inflectionZeroNormal := by
  by_cases ha : a ≠ 0
  · rcases sameGibsonOrbit_singleForm_of_ne_zero ha with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · push Not at ha
    subst ha
    by_cases hc : c ≠ 0
    · let A := mat2 0 1 1 0
      have hA : A.det ≠ 0 := by rw [mat2_det]; norm_num
      have hswap : (QuadraticPair.mk 0 b c 0 0 0).actSource A = ⟨c, b, 0, 0, 0, 0⟩ := by
        ext <;> simp only [A, actSource_a, actSource_b, actSource_c, actSource_l, actSource_m,
          actSource_n, mat2_00, mat2_01, mat2_10, mat2_11] <;> ring
      have horb : (QuadraticPair.mk 0 b c 0 0 0).SameGibsonOrbit ⟨c, b, 0, 0, 0, 0⟩ := by
        rw [← hswap]; exact sameGibsonOrbit_actSource hA
      rcases sameGibsonOrbit_singleForm_of_ne_zero hc with h | h | h
      · exact Or.inl (sameGibsonOrbit_trans horb h)
      · exact Or.inr (Or.inl (sameGibsonOrbit_trans horb h))
      · exact Or.inr (Or.inr (Or.inl (sameGibsonOrbit_trans horb h)))
    · push Not at hc
      subst hc
      by_cases hb : b ≠ 0
      · let A := mat2 1 1 1 (-1)
        have hA : A.det ≠ 0 := by rw [mat2_det]; norm_num
        let B := mat2 (1 / (2 * b)) 0 0 1
        have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb
        have hB : B.det ≠ 0 := by
          rw [mat2_det, mul_one, mul_zero, sub_zero]; exact one_div_ne_zero h2b
        have hstep : ((QuadraticPair.mk 0 b 0 0 0 0).actSource A).actTarget B =
            inflectionHyperbolicNormal := by
          ext <;> simp only [A, B, inflectionHyperbolicNormal, actTarget_a, actTarget_b,
            actTarget_c, actTarget_l, actTarget_m, actTarget_n, actSource_a, actSource_b,
            actSource_c, actSource_l, actSource_m, actSource_n,
            mat2_00, mat2_01, mat2_10, mat2_11] <;> (field_simp [hb]; ring)
        refine Or.inr (Or.inl ?_)
        rw [← hstep]
        exact sameGibsonOrbit_trans (sameGibsonOrbit_actSource hA) (sameGibsonOrbit_actTarget hB)
      · push Not at hb
        subst hb
        exact Or.inr (Or.inr (Or.inr (sameGibsonOrbit_refl inflectionZeroNormal)))

/-- Every inflection quadratic pair lies in the Gibson orbit of one of the four canonical
inflection normal forms `(x² + y², 0)`, `(x² - y², 0)`, `(x², 0)`, or `(0, 0)`. -/
theorem sameGibsonOrbit_inflection_iff (Q : QuadraticPair) :
    (Q.SameGibsonOrbit inflectionEllipticNormal ∨
        Q.SameGibsonOrbit inflectionHyperbolicNormal ∨
        Q.SameGibsonOrbit inflectionParabolicNormal ∨
        Q.SameGibsonOrbit inflectionZeroNormal) ↔
      Q.IsInflection := by
  constructor
  · rintro (h | h | h | h)
    · exact (isInflection_iff_of_sameGibsonOrbit h).mpr inflectionNormals_isInflection.1
    · exact (isInflection_iff_of_sameGibsonOrbit h).mpr inflectionNormals_isInflection.2.1
    · exact (isInflection_iff_of_sameGibsonOrbit h).mpr inflectionNormals_isInflection.2.2.1
    · exact (isInflection_iff_of_sameGibsonOrbit h).mpr inflectionNormals_isInflection.2.2.2
  · intro hI
    rcases (isInflection_iff Q).mp hI with ⟨h1, h2, h3⟩
    have hred : ∃ a' b' c' : ℝ, Q.SameGibsonOrbit ⟨a', b', c', 0, 0, 0⟩ := by
      by_cases ha : Q.a ≠ 0
      · set k := Q.l / Q.a
        let B := mat2 1 0 (-k) 1
        have hB : B.det ≠ 0 := by rw [mat2_det]; norm_num
        refine ⟨Q.a, Q.b, Q.c, ?_⟩
        have hstep : Q.actTarget B = ⟨Q.a, Q.b, Q.c, 0, 0, 0⟩ := by
          ext <;> simp only [B, k, actTarget_a, actTarget_b, actTarget_c, actTarget_l,
            actTarget_m, actTarget_n, mat2_00, mat2_01, mat2_10, mat2_11]
          · ring
          · ring
          · ring
          · field_simp [ha]; ring
          · field_simp [ha]; linarith [h1]
          · field_simp [ha]; linarith [h2]
        rw [← hstep]
        exact sameGibsonOrbit_actTarget hB
      · push Not at ha
        by_cases hb : Q.b ≠ 0
        · have hl0 : Q.l = 0 := by
            rw [ha, zero_mul, zero_sub, neg_eq_zero] at h1
            exact (mul_eq_zero.mp h1).resolve_left hb
          set k := Q.m / Q.b
          let B := mat2 1 0 (-k) 1
          have hB : B.det ≠ 0 := by rw [mat2_det]; norm_num
          refine ⟨0, Q.b, Q.c, ?_⟩
          have hstep : Q.actTarget B = ⟨0, Q.b, Q.c, 0, 0, 0⟩ := by
            ext <;> simp only [B, k, ha, hl0, actTarget_a, actTarget_b, actTarget_c, actTarget_l,
              actTarget_m, actTarget_n, mat2_00, mat2_01, mat2_10, mat2_11]
            · ring
            · ring
            · ring
            · ring
            · field_simp [hb]; ring
            · field_simp [hb]; linarith [h3]
          rw [← hstep]
          exact sameGibsonOrbit_actTarget hB
        · push Not at hb
          by_cases hc : Q.c ≠ 0
          · have hl0 : Q.l = 0 := by
              rw [ha, zero_mul, zero_sub, neg_eq_zero] at h2
              exact (mul_eq_zero.mp h2).resolve_left hc
            have hm0 : Q.m = 0 := by
              rw [hb, zero_mul, zero_sub, neg_eq_zero] at h3
              exact (mul_eq_zero.mp h3).resolve_left hc
            set k := Q.n / Q.c
            let B := mat2 1 0 (-k) 1
            have hB : B.det ≠ 0 := by rw [mat2_det]; norm_num
            refine ⟨0, 0, Q.c, ?_⟩
            have hstep : Q.actTarget B = ⟨0, 0, Q.c, 0, 0, 0⟩ := by
              ext <;> simp only [B, k, ha, hb, hl0, hm0, actTarget_a, actTarget_b, actTarget_c,
                actTarget_l, actTarget_m, actTarget_n, mat2_00, mat2_01, mat2_10, mat2_11]
              · ring
              · ring
              · ring
              · ring
              · ring
              · field_simp [hc]; ring
            rw [← hstep]
            exact sameGibsonOrbit_actTarget hB
          · push Not at hc
            let B := mat2 0 1 1 0
            have hB : B.det ≠ 0 := by rw [mat2_det]; norm_num
            refine ⟨Q.l, Q.m, Q.n, ?_⟩
            have hstep : Q.actTarget B = ⟨Q.l, Q.m, Q.n, 0, 0, 0⟩ := by
              ext <;> simp only [B, ha, hb, hc, actTarget_a, actTarget_b, actTarget_c,
                actTarget_l, actTarget_m, actTarget_n, mat2_00, mat2_01, mat2_10, mat2_11] <;> ring
            rw [← hstep]
            exact sameGibsonOrbit_actTarget hB
    obtain ⟨a', b', c', horb⟩ := hred
    rcases sameGibsonOrbit_singleForm a' b' c' with h | h | h | h
    · exact Or.inl (sameGibsonOrbit_trans horb h)
    · exact Or.inr (Or.inl (sameGibsonOrbit_trans horb h))
    · exact Or.inr (Or.inr (Or.inl (sameGibsonOrbit_trans horb h)))
    · exact Or.inr (Or.inr (Or.inr (sameGibsonOrbit_trans horb h)))

/-- **Gibson's `GL(2, ℝ) × GL(2, ℝ)` orbit classification theorem.**
Every quadratic pair `Q` reduces under `GL(2, ℝ) × GL(2, ℝ)` to the canonical normal form of its
stratum, and hence unconditionally belongs to at least one of the seven canonical Gibson orbits. -/
theorem gibson_classification (Q : QuadraticPair) :
    (Q.IsHyperbolic → Q.SameGibsonOrbit hyperbolicNormal) ∧
      (Q.IsElliptic → Q.SameGibsonOrbit ellipticNormal) ∧
      (Q.IsParabolic → Q.SameGibsonOrbit parabolicNormal) ∧
      (Q.IsInflection →
        Q.SameGibsonOrbit inflectionEllipticNormal ∨
          Q.SameGibsonOrbit inflectionHyperbolicNormal ∨
          Q.SameGibsonOrbit inflectionParabolicNormal ∨
          Q.SameGibsonOrbit inflectionZeroNormal) ∧
      (Q.SameGibsonOrbit hyperbolicNormal ∨
        Q.SameGibsonOrbit ellipticNormal ∨
        Q.SameGibsonOrbit parabolicNormal ∨
        Q.SameGibsonOrbit inflectionEllipticNormal ∨
        Q.SameGibsonOrbit inflectionHyperbolicNormal ∨
        Q.SameGibsonOrbit inflectionParabolicNormal ∨
        Q.SameGibsonOrbit inflectionZeroNormal) := by
  have hh := (sameGibsonOrbit_hyperbolicNormal_iff Q).mpr
  have he := (sameGibsonOrbit_ellipticNormal_iff Q).mpr
  have hp := (sameGibsonOrbit_parabolicNormal_iff Q).mpr
  have hi := (sameGibsonOrbit_inflection_iff Q).mpr
  refine ⟨hh, he, hp, hi, ?_⟩
  rcases (classification_partition Q).1 with hH | hE | hP | hI
  · exact Or.inl (hh hH)
  · exact Or.inr (Or.inl (he hE))
  · exact Or.inr (Or.inr (Or.inl (hp hP)))
  · rcases hi hI with h1 | h2 | h3 | h4
    · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h4)))))

/-! ### Pairwise disjointness of all seven Gibson orbits -/

/-- Acting on `inflectionZeroNormal = (0, 0)` by any `(A, B)` fixes `inflectionZeroNormal`. -/
@[simp]
theorem act_inflectionZeroNormal (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    inflectionZeroNormal.act A B = inflectionZeroNormal := by
  ext <;> simp [act_def, inflectionZeroNormal]

/-- Helper: if `(x² + c y², 0)` and `(x² + c' y², 0)` lie in the same Gibson orbit, then `c'` is a
positive square multiple `(B₀₀ * det A)² * c` of `c`. -/
private lemma exists_sq_mul_of_sameGibsonOrbit_diagInflection {c c' : ℝ}
    (h : (QuadraticPair.mk 1 0 c 0 0 0).SameGibsonOrbit (QuadraticPair.mk 1 0 c' 0 0 0)) :
    ∃ k : ℝ, k ≠ 0 ∧ c' = k ^ 2 * c := by
  rcases h with ⟨A, B, hA, _, hact⟩
  have ha := congrArg QuadraticPair.a hact
  have hb := congrArg QuadraticPair.b hact
  have hc := congrArg QuadraticPair.c hact
  simp only [act_def, actTarget_a, actTarget_b, actTarget_c, actSource_a, actSource_b,
    actSource_c, actSource_l, actSource_m, actSource_n, one_mul, zero_mul, mul_zero,
    add_zero] at ha hb hc
  have hB00 : B 0 0 ≠ 0 := by
    intro hz; rw [hz, zero_mul] at ha; exact zero_ne_one ha
  refine ⟨B 0 0 * A.det, mul_ne_zero hB00 hA, ?_⟩
  rw [Matrix.det_fin_two]
  calc
    c' = 1 * c' - 0 ^ 2 := by ring
    _ = (B 0 0 * (A 0 0 ^ 2 + c * A 1 0 ^ 2)) * (B 0 0 * (A 0 1 ^ 2 + c * A 1 1 ^ 2)) -
          (B 0 0 * (A 0 0 * A 0 1 + c * A 1 0 * A 1 1)) ^ 2 := by rw [ha, hb, hc]
    _ = (B 0 0 * (A 0 0 * A 1 1 - A 0 1 * A 1 0)) ^ 2 * c := by ring

private lemma not_sameGibsonOrbit_inflectionZeroNormal_of_a_ne_zero {Q : QuadraticPair}
    (ha : Q.a ≠ 0) : ¬ Q.SameGibsonOrbit inflectionZeroNormal := by
  intro h
  rcases sameGibsonOrbit_symm h with ⟨A, B, _, _, hact⟩
  rw [act_inflectionZeroNormal] at hact
  exact ha (by simpa [inflectionZeroNormal] using (congrArg QuadraticPair.a hact).symm)

/-- **Pairwise disjointness of Gibson's seven canonical normal-form orbits.**
None of the 21 distinct pairs among `hyperbolicNormal`, `ellipticNormal`, `parabolicNormal`,
`inflectionEllipticNormal`, `inflectionHyperbolicNormal`, `inflectionParabolicNormal`, and
`inflectionZeroNormal` lie in the same `GL(2, ℝ) × GL(2, ℝ)` orbit. -/
theorem gibson_orbits_disjoint :
    ¬ hyperbolicNormal.SameGibsonOrbit ellipticNormal ∧
    ¬ hyperbolicNormal.SameGibsonOrbit parabolicNormal ∧
    ¬ hyperbolicNormal.SameGibsonOrbit inflectionEllipticNormal ∧
    ¬ hyperbolicNormal.SameGibsonOrbit inflectionHyperbolicNormal ∧
    ¬ hyperbolicNormal.SameGibsonOrbit inflectionParabolicNormal ∧
    ¬ hyperbolicNormal.SameGibsonOrbit inflectionZeroNormal ∧
    ¬ ellipticNormal.SameGibsonOrbit parabolicNormal ∧
    ¬ ellipticNormal.SameGibsonOrbit inflectionEllipticNormal ∧
    ¬ ellipticNormal.SameGibsonOrbit inflectionHyperbolicNormal ∧
    ¬ ellipticNormal.SameGibsonOrbit inflectionParabolicNormal ∧
    ¬ ellipticNormal.SameGibsonOrbit inflectionZeroNormal ∧
    ¬ parabolicNormal.SameGibsonOrbit inflectionEllipticNormal ∧
    ¬ parabolicNormal.SameGibsonOrbit inflectionHyperbolicNormal ∧
    ¬ parabolicNormal.SameGibsonOrbit inflectionParabolicNormal ∧
    ¬ parabolicNormal.SameGibsonOrbit inflectionZeroNormal ∧
    ¬ inflectionEllipticNormal.SameGibsonOrbit inflectionHyperbolicNormal ∧
    ¬ inflectionEllipticNormal.SameGibsonOrbit inflectionParabolicNormal ∧
    ¬ inflectionEllipticNormal.SameGibsonOrbit inflectionZeroNormal ∧
    ¬ inflectionHyperbolicNormal.SameGibsonOrbit inflectionParabolicNormal ∧
    ¬ inflectionHyperbolicNormal.SameGibsonOrbit inflectionZeroNormal ∧
    ¬ inflectionParabolicNormal.SameGibsonOrbit inflectionZeroNormal := by
  have hH := hyperbolicNormal_spec.2.1
  have hE := ellipticNormal_spec.2.1
  have hP := parabolicNormal_spec.1
  rcases inflectionNormals_isInflection with ⟨hIe, hIh, hIp, hIz⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h ↦ not_isElliptic_of_isHyperbolic hH
      ((isElliptic_iff_of_sameGibsonOrbit h).mpr hE)
  · exact fun h ↦ not_isParabolic_of_isHyperbolic hH
      ((isParabolic_iff_of_sameGibsonOrbit h).mpr hP)
  · exact fun h ↦ not_isInflection_of_isHyperbolic hH
      ((isInflection_iff_of_sameGibsonOrbit h).mpr hIe)
  · exact fun h ↦ not_isInflection_of_isHyperbolic hH
      ((isInflection_iff_of_sameGibsonOrbit h).mpr hIh)
  · exact fun h ↦ not_isInflection_of_isHyperbolic hH
      ((isInflection_iff_of_sameGibsonOrbit h).mpr hIp)
  · exact fun h ↦ not_isInflection_of_isHyperbolic hH
      ((isInflection_iff_of_sameGibsonOrbit h).mpr hIz)
  · exact fun h ↦ not_isParabolic_of_isElliptic hE
      ((isParabolic_iff_of_sameGibsonOrbit h).mpr hP)
  · exact fun h ↦ not_isInflection_of_isElliptic hE
      ((isInflection_iff_of_sameGibsonOrbit h).mpr hIe)
  · exact fun h ↦ not_isInflection_of_isElliptic hE
      ((isInflection_iff_of_sameGibsonOrbit h).mpr hIh)
  · exact fun h ↦ not_isInflection_of_isElliptic hE
      ((isInflection_iff_of_sameGibsonOrbit h).mpr hIp)
  · exact fun h ↦ not_isInflection_of_isElliptic hE
      ((isInflection_iff_of_sameGibsonOrbit h).mpr hIz)
  · exact fun h ↦ not_isInflection_of_isParabolic hP
      ((isInflection_iff_of_sameGibsonOrbit h).mpr hIe)
  · exact fun h ↦ not_isInflection_of_isParabolic hP
      ((isInflection_iff_of_sameGibsonOrbit h).mpr hIh)
  · exact fun h ↦ not_isInflection_of_isParabolic hP
      ((isInflection_iff_of_sameGibsonOrbit h).mpr hIp)
  · exact fun h ↦ not_isInflection_of_isParabolic hP
      ((isInflection_iff_of_sameGibsonOrbit h).mpr hIz)
  · intro h
    obtain ⟨k, hk, heq⟩ := exists_sq_mul_of_sameGibsonOrbit_diagInflection h
    nlinarith [sq_pos_of_ne_zero hk]
  · intro h
    obtain ⟨k, hk, heq⟩ := exists_sq_mul_of_sameGibsonOrbit_diagInflection h
    nlinarith [sq_pos_of_ne_zero hk]
  · exact not_sameGibsonOrbit_inflectionZeroNormal_of_a_ne_zero one_ne_zero
  · intro h
    obtain ⟨k, hk, heq⟩ := exists_sq_mul_of_sameGibsonOrbit_diagInflection h
    nlinarith [sq_pos_of_ne_zero hk]
  · exact not_sameGibsonOrbit_inflectionZeroNormal_of_a_ne_zero one_ne_zero
  · exact not_sameGibsonOrbit_inflectionZeroNormal_of_a_ne_zero one_ne_zero

/-- Nontrivial positive and negative witnesses for `SameGibsonOrbit`: distinct quadratic pairs in
the same orbit (`(2xy, x² - y²)` and `ellipticNormal = (x² - y², 2xy)`) and quadratic pairs in
disjoint orbits (`hyperbolicNormal` and `ellipticNormal`). -/
theorem sameGibsonOrbit_witnesses :
    (∃ Q R : QuadraticPair, Q ≠ R ∧ Q.SameGibsonOrbit R) ∧
      (∃ Q R : QuadraticPair, ¬ Q.SameGibsonOrbit R) := by
  refine ⟨⟨⟨0, 1, 0, 1, 0, -1⟩, ellipticNormal, ?_, ?_⟩,
    ⟨hyperbolicNormal, ellipticNormal, gibson_orbits_disjoint.1⟩⟩
  · intro h
    have ha := congrArg QuadraticPair.a h
    simp [ellipticNormal] at ha
  · rw [sameGibsonOrbit_ellipticNormal_iff, isElliptic_iff, discriminant_def]
    norm_num

end QuadraticPair

end SurfaceFourSpace
