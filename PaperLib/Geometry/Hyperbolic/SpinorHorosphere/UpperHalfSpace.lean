module

public import PaperLib.Geometry.Hyperbolic.QuaternionicHalfSpace
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.SpecialUnitary

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Normed.Field.Instances

/-!
# Hyperbolic Upper Half-Space Boundary, Spin Cover `SU(2) → SO(3)`, and Iwasawa Decomposition

Foundational geometry of three-dimensional hyperbolic upper half-space
`Metric.PoincareHalfSpace ℂ`:

1. **Conformal boundary action**: fractional-linear action `moebiusBoundary` of `SL(2, ℂ)` on
   the Riemann sphere `OnePoint ℂ`, group-action laws, projective spinor ratio formula, and
   preservation of the real boundary `ℝ ∪ {∞}` under `SL(2, ℝ)`.
2. **Spin double cover `SU(2) →* SO(3)` and tangent differential**: explicit homomorphism
   `su2ToSO3 : Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix.specialOrthogonalGroup (Fin 3) ℝ`
   realized via quaternionic conjugation on `ℝ ⊕ ℝ i ⊕ ℝ j ⊂ ℍ[ℝ]`, kernel `{±1}`, surjectivity
   onto `SO(3)`, diagonal/orthogonal rotation subgroups `su2Diag` and `su2Rot`, and exact Fréchet
   derivative agreement with the `SU(2)` stabilizer action at `quatOrigin`.
3. **Iwasawa decomposition**: unique factorization `g = borelSL2 (g • quatOrigin) * su2Factor g`
   on `SL(2, ℂ)`, conjugation bridge to `su2Automorphy`, and left-multiplicative cocycle formula.

## Main declarations

- `HyperbolicGeometry.UpperHalfSpace.moebiusBoundary`,
  `HyperbolicGeometry.UpperHalfSpace.moebiusBoundary_mul`,
  `HyperbolicGeometry.UpperHalfSpace.moebiusBoundary_spinor_ratio`,
  `HyperbolicGeometry.UpperHalfSpace.moebiusBoundary_map_real`
- `HyperbolicGeometry.UpperHalfSpace.toQuatTangent`,
  `HyperbolicGeometry.UpperHalfSpace.ofQuatTangent`,
  `HyperbolicGeometry.UpperHalfSpace.su2ToQuat`,
  `HyperbolicGeometry.UpperHalfSpace.su2ToSO3`,
  `HyperbolicGeometry.UpperHalfSpace.su2ToSO3_eq_one_iff`,
  `HyperbolicGeometry.UpperHalfSpace.su2ToSO3_surjective`,
  `HyperbolicGeometry.UpperHalfSpace.su2Diag`,
  `HyperbolicGeometry.UpperHalfSpace.su2Rot`,
  `HyperbolicGeometry.UpperHalfSpace.rotSL2`,
  `HyperbolicGeometry.UpperHalfSpace.su2ToSO3_apply_two_two_eq_one_iff`,
  `HyperbolicGeometry.UpperHalfSpace.poincareChart`,
  `HyperbolicGeometry.UpperHalfSpace.poincareOfChart`,
  `HyperbolicGeometry.UpperHalfSpace.su2TangentCLM`,
  `HyperbolicGeometry.UpperHalfSpace.hasFDerivAt_su2_quatOrigin`
- `HyperbolicGeometry.UpperHalfSpace.su2Factor`,
  `HyperbolicGeometry.UpperHalfSpace.borelSL2_mul_su2Factor`,
  `HyperbolicGeometry.UpperHalfSpace.iwasawa_unique`,
  `HyperbolicGeometry.UpperHalfSpace.su2Factor_eq_conj_su2Automorphy`,
  `HyperbolicGeometry.UpperHalfSpace.su2Factor_mul`
-/

public section

open scoped ComplexConjugate Matrix MatrixGroups Quaternion
open Metric Metric.PoincareHalfSpace OnePoint

namespace HyperbolicGeometry.UpperHalfSpace

/-! ### Conformal boundary `OnePoint ℂ` and fractional-linear action of `SL(2, ℂ)` -/

/-- Fractional-linear Möbius action of `g ∈ SL(2, ℂ)` on the conformal boundary
`OnePoint ℂ` of hyperbolic three-space. -/
noncomputable def moebiusBoundary (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (z : OnePoint ℂ) : OnePoint ℂ :=
  OnePoint.rec
    (if g 1 0 = 0 then ∞ else ((g 0 0 / g 1 0 : ℂ) : OnePoint ℂ))
    (fun w ↦ if g 1 0 * w + g 1 1 = 0 then ∞
      else (((g 0 0 * w + g 0 1) / (g 1 0 * w + g 1 1) : ℂ) : OnePoint ℂ))
    z

/-- Definitional evaluation of `moebiusBoundary` at `∞`. -/
@[simp, grind =] theorem moebiusBoundary_infty (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    moebiusBoundary g ∞ = if g 1 0 = 0 then ∞ else ((g 0 0 / g 1 0 : ℂ) : OnePoint ℂ) :=
  (rfl)

/-- Definitional evaluation of `moebiusBoundary` at a finite complex point `w : ℂ`. -/
@[simp, grind =] theorem moebiusBoundary_coe (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (w : ℂ) :
    moebiusBoundary g (w : OnePoint ℂ) =
      if g 1 0 * w + g 1 1 = 0 then ∞
      else (((g 0 0 * w + g 0 1) / (g 1 0 * w + g 1 1) : ℂ) : OnePoint ℂ) :=
  (rfl)

private lemma sl2_det_entries (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe
  rwa [Matrix.det_fin_two] at h

/-- The identity matrix acts trivially on `OnePoint ℂ`. -/
@[simp, grind =] theorem moebiusBoundary_one (z : OnePoint ℂ) : moebiusBoundary 1 z = z := by
  induction z using OnePoint.rec with
  | infty => simp
  | coe w => simp

/-- Negating `g ∈ SL(2, ℂ)` induces the same boundary transformation on `OnePoint ℂ`. -/
@[simp, grind =] theorem moebiusBoundary_neg (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (z : OnePoint ℂ) : moebiusBoundary (-g) z = moebiusBoundary g z := by
  induction z using OnePoint.rec with
  | infty =>
    simp only [moebiusBoundary_infty, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply,
      neg_eq_zero]
    split_ifs <;> simp [neg_div_neg_eq]
  | coe w =>
    simp only [moebiusBoundary_coe, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, neg_mul]
    by_cases h : g 1 0 * w + g 1 1 = 0
    · have h' : -(g 1 0 * w) + -g 1 1 = 0 := by linear_combination -h
      simp [h, h']
    · have h' : -(g 1 0 * w) + -g 1 1 ≠ 0 := fun h0 ↦ h (by linear_combination -h0)
      simp only [h, h', ↓reduceIte]
      congr 1
      rw [show -(g 0 0 * w) + -g 0 1 = -(g 0 0 * w + g 0 1) by ring,
        show -(g 1 0 * w) + -g 1 1 = -(g 1 0 * w + g 1 1) by ring, neg_div_neg_eq]

/-- Multiplication law for the Möbius boundary action of `SL(2, ℂ)` on `OnePoint ℂ`. -/
theorem moebiusBoundary_mul (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (z : OnePoint ℂ) :
    moebiusBoundary (g₁ * g₂) z = moebiusBoundary g₁ (moebiusBoundary g₂ z) := by
  have hdet₂ := sl2_det_entries g₂
  have hmul : ∀ i j, (g₁ * g₂) i j = g₁ i 0 * g₂ 0 j + g₁ i 1 * g₂ 1 j := fun i j ↦ by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  induction z using OnePoint.rec with
  | infty =>
    simp only [moebiusBoundary_infty, hmul]
    by_cases hc₂ : g₂ 1 0 = 0
    · have had₂ : g₂ 0 0 * g₂ 1 1 = 1 := by simpa [hc₂] using hdet₂
      have ha₂ : g₂ 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one had₂
      simp only [hc₂, mul_zero, add_zero, ↓reduceIte, moebiusBoundary_infty]
      by_cases hc₁ : g₁ 1 0 = 0
      · simp [hc₁]
      · simp only [hc₁, ↓reduceIte, mul_ne_zero hc₁ ha₂]
        congr 1; field_simp [hc₁, ha₂]
    · simp only [hc₂, ↓reduceIte, moebiusBoundary_coe]
      by_cases hden : g₁ 1 0 * (g₂ 0 0 / g₂ 1 0) + g₁ 1 1 = 0
      · have hzero : g₁ 1 0 * g₂ 0 0 + g₁ 1 1 * g₂ 1 0 = 0 := by
          have h := congrArg (· * g₂ 1 0) hden
          rw [add_mul, mul_assoc, div_mul_cancel₀ _ hc₂, zero_mul] at h
          exact h
        simp [hden, hzero]
      · have hne : g₁ 1 0 * g₂ 0 0 + g₁ 1 1 * g₂ 1 0 ≠ 0 := by
          intro hzero
          apply hden
          calc g₁ 1 0 * (g₂ 0 0 / g₂ 1 0) + g₁ 1 1
              = (g₁ 1 0 * g₂ 0 0 + g₁ 1 1 * g₂ 1 0) / g₂ 1 0 := by field_simp [hc₂]
            _ = 0 := by rw [hzero, zero_div]
        simp only [hden, ↓reduceIte, hne]
        congr 1; field_simp [hc₂]
  | coe w =>
    simp only [moebiusBoundary_coe, hmul]
    by_cases hden₂ : g₂ 1 0 * w + g₂ 1 1 = 0
    · have hnum₂ : g₂ 0 0 * w + g₂ 0 1 ≠ 0 := by
        intro hnum
        have h1 : (g₂ 0 0 * w + g₂ 0 1) * g₂ 1 0 - (g₂ 1 0 * w + g₂ 1 1) * g₂ 0 0 = -1 := by
          linear_combination -hdet₂
        rw [hnum, hden₂] at h1
        norm_num at h1
      have hden12 : (g₁ 1 0 * g₂ 0 0 + g₁ 1 1 * g₂ 1 0) * w +
          (g₁ 1 0 * g₂ 0 1 + g₁ 1 1 * g₂ 1 1) = g₁ 1 0 * (g₂ 0 0 * w + g₂ 0 1) := by
        linear_combination g₁ 1 1 * hden₂
      have hnum12 : (g₁ 0 0 * g₂ 0 0 + g₁ 0 1 * g₂ 1 0) * w +
          (g₁ 0 0 * g₂ 0 1 + g₁ 0 1 * g₂ 1 1) = g₁ 0 0 * (g₂ 0 0 * w + g₂ 0 1) := by
        linear_combination g₁ 0 1 * hden₂
      simp only [hden₂, ↓reduceIte, moebiusBoundary_infty, hden12, hnum12]
      by_cases hc₁ : g₁ 1 0 = 0
      · simp [hc₁]
      · simp only [hc₁, ↓reduceIte, mul_ne_zero hc₁ hnum₂]
        congr 1; field_simp [hc₁, hnum₂]
    · simp only [hden₂, ↓reduceIte]
      have hden_id : (g₁ 1 0 * g₂ 0 0 + g₁ 1 1 * g₂ 1 0) * w +
          (g₁ 1 0 * g₂ 0 1 + g₁ 1 1 * g₂ 1 1) =
          g₁ 1 0 * (g₂ 0 0 * w + g₂ 0 1) + g₁ 1 1 * (g₂ 1 0 * w + g₂ 1 1) := by ring
      have hnum_id : (g₁ 0 0 * g₂ 0 0 + g₁ 0 1 * g₂ 1 0) * w +
          (g₁ 0 0 * g₂ 0 1 + g₁ 0 1 * g₂ 1 1) =
          g₁ 0 0 * (g₂ 0 0 * w + g₂ 0 1) + g₁ 0 1 * (g₂ 1 0 * w + g₂ 1 1) := by ring
      rw [hden_id, hnum_id]
      by_cases hden₁ : g₁ 1 0 * ((g₂ 0 0 * w + g₂ 0 1) / (g₂ 1 0 * w + g₂ 1 1)) + g₁ 1 1 = 0
      · have hzero : g₁ 1 0 * (g₂ 0 0 * w + g₂ 0 1) + g₁ 1 1 * (g₂ 1 0 * w + g₂ 1 1) = 0 := by
          have h := congrArg (· * (g₂ 1 0 * w + g₂ 1 1)) hden₁
          rw [add_mul, mul_assoc, div_mul_cancel₀ _ hden₂, zero_mul] at h
          exact h
        simp [hden₁, hzero]
      · set u : ℂ := g₂ 1 0 * w + g₂ 1 1
        set v : ℂ := g₂ 0 0 * w + g₂ 0 1
        have hu : u ≠ 0 := hden₂
        have hne : g₁ 1 0 * v + g₁ 1 1 * u ≠ 0 := by
          intro hzero
          apply hden₁
          calc g₁ 1 0 * (v / u) + g₁ 1 1
              = (g₁ 1 0 * v + g₁ 1 1 * u) / u := by field_simp [hu]
            _ = 0 := by rw [hzero, zero_div]
        simp only [hne, ↓reduceIte, moebiusBoundary_coe, hden₁]
        congr 1
        field_simp [hu, hne]

/-- Left-inverse cancellation for `moebiusBoundary`. -/
@[simp] theorem moebiusBoundary_inv_apply (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (z : OnePoint ℂ) : moebiusBoundary g⁻¹ (moebiusBoundary g z) = z := by
  rw [← moebiusBoundary_mul, inv_mul_cancel, moebiusBoundary_one]

/-- Right-inverse cancellation for `moebiusBoundary`. -/
@[simp] theorem moebiusBoundary_apply_inv (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (z : OnePoint ℂ) : moebiusBoundary g (moebiusBoundary g⁻¹ z) = z := by
  rw [← moebiusBoundary_mul, mul_inv_cancel, moebiusBoundary_one]

/-- Each `g ∈ SL(2, ℂ)` acts injectively on `OnePoint ℂ`. -/
theorem moebiusBoundary_injective (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    Function.Injective (moebiusBoundary g) := fun x y h ↦ by
  simpa using congrArg (moebiusBoundary g⁻¹) h

/-- Equivalence criterion `moebiusBoundary g x = y ↔ x = moebiusBoundary g⁻¹ y`. -/
theorem moebiusBoundary_eq_iff (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (x y : OnePoint ℂ) :
    moebiusBoundary g x = y ↔ x = moebiusBoundary g⁻¹ y :=
  ⟨fun h ↦ h ▸ (moebiusBoundary_inv_apply g x).symm,
    fun h ↦ h ▸ moebiusBoundary_apply_inv g y⟩

/-- Explicit projective formula for `moebiusBoundary g` on a ratio `ξ / η` (`(ξ, η) ≠ 0`). -/
theorem moebiusBoundary_spinor_ratio (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) {ξ η : ℂ}
    (hη : ξ ≠ 0 ∨ η ≠ 0) :
    moebiusBoundary g (if η = 0 then ∞ else ((ξ / η : ℂ) : OnePoint ℂ)) =
      if g 1 0 * ξ + g 1 1 * η = 0 then ∞
      else (((g 0 0 * ξ + g 0 1 * η) / (g 1 0 * ξ + g 1 1 * η) : ℂ) : OnePoint ℂ) := by
  rcases eq_or_ne η 0 with rfl | hη0
  · have hξ : ξ ≠ 0 := hη.resolve_right (not_not.mpr rfl)
    simp only [↓reduceIte, moebiusBoundary_infty, mul_zero, add_zero]
    by_cases hc : g 1 0 = 0
    · simp [hc]
    · simp only [hc, ↓reduceIte, mul_ne_zero hc hξ]
      congr 1; field_simp [hc, hξ]
  · simp only [hη0, ↓reduceIte, moebiusBoundary_coe]
    have heq : g 1 0 * (ξ / η) + g 1 1 = (g 1 0 * ξ + g 1 1 * η) / η := by
      field_simp [hη0]
    simp only [heq, div_eq_zero_iff, hη0, or_false]
    split_ifs with hden
    · rfl
    · congr 1; field_simp [hη0]

/-- Real matrices `g ∈ SL(2, ℝ)` preserve the real boundary `ℝ ∪ {∞} ⊂ OnePoint ℂ`. -/
theorem moebiusBoundary_map_real (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : OnePoint ℂ)
    (hz : z = ∞ ∨ ∃ x : ℝ, z = ((x : ℂ) : OnePoint ℂ)) :
    moebiusBoundary (Matrix.SpecialLinearGroup.map (algebraMap ℝ ℂ) g) z = ∞ ∨
      ∃ y : ℝ, moebiusBoundary (Matrix.SpecialLinearGroup.map (algebraMap ℝ ℂ) g) z =
        ((y : ℂ) : OnePoint ℂ) := by
  set gc := Matrix.SpecialLinearGroup.map (algebraMap ℝ ℂ) g
  have hgc : ∀ i j, gc i j = (g i j : ℂ) := fun i j ↦ rfl
  rcases hz with rfl | ⟨x, rfl⟩
  · simp only [moebiusBoundary_infty, hgc]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr ⟨g 0 0 / g 1 0, by simp⟩
  · simp only [moebiusBoundary_coe, hgc]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr ⟨(g 0 0 * x + g 0 1) / (g 1 0 * x + g 1 1), by simp⟩

/-! ### Tangent identifications, quaternionic spin cover `SU(2) →* SO(3)`, and Fréchet deriv -/

/-- Identification of `EuclideanSpace ℝ (Fin 3)` (tangent model of `PoincareHalfSpace ℂ`) with
the quaternionic subspace `ℝ ⊕ ℝ i ⊕ ℝ j ⊂ ℍ[ℝ]`. -/
def toQuatTangent (v : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] :=
  ⟨v 0, v 1, v 2, 0⟩

/-- Definitional formula for `toQuatTangent`. -/
theorem toQuatTangent_def (v : EuclideanSpace ℝ (Fin 3)) :
    toQuatTangent v = ⟨v 0, v 1, v 2, 0⟩ := (rfl)

@[simp, grind =] theorem toQuatTangent_re (v : EuclideanSpace ℝ (Fin 3)) :
    (toQuatTangent v).re = v 0 := (rfl)

@[simp, grind =] theorem toQuatTangent_imI (v : EuclideanSpace ℝ (Fin 3)) :
    (toQuatTangent v).imI = v 1 := (rfl)

@[simp, grind =] theorem toQuatTangent_imJ (v : EuclideanSpace ℝ (Fin 3)) :
    (toQuatTangent v).imJ = v 2 := (rfl)

@[simp, grind =] theorem toQuatTangent_imK (v : EuclideanSpace ℝ (Fin 3)) :
    (toQuatTangent v).imK = 0 := (rfl)

/-- Injectivity of `toQuatTangent : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]`. -/
theorem toQuatTangent_injective : Function.Injective toQuatTangent := by
  intro v w h
  ext i
  fin_cases i
  · exact congrArg QuaternionAlgebra.re h
  · exact congrArg QuaternionAlgebra.imI h
  · exact congrArg QuaternionAlgebra.imJ h

/-- Projection back from `ℍ[ℝ]` to `EuclideanSpace ℝ (Fin 3)` extracting `(re, imI, imJ)`. -/
def ofQuatTangent (q : ℍ[ℝ]) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![q.re, q.imI, q.imJ]

/-- Definitional formula for `ofQuatTangent`. -/
theorem ofQuatTangent_def (q : ℍ[ℝ]) :
    ofQuatTangent q = WithLp.toLp 2 ![q.re, q.imI, q.imJ] := (rfl)

@[simp, grind =] theorem ofQuatTangent_apply_zero (q : ℍ[ℝ]) : ofQuatTangent q 0 = q.re := (rfl)

@[simp, grind =] theorem ofQuatTangent_apply_one (q : ℍ[ℝ]) : ofQuatTangent q 1 = q.imI := (rfl)

@[simp, grind =] theorem ofQuatTangent_apply_two (q : ℍ[ℝ]) : ofQuatTangent q 2 = q.imJ := (rfl)

@[simp, grind =] theorem ofQuatTangent_toQuatTangent (v : EuclideanSpace ℝ (Fin 3)) :
    ofQuatTangent (toQuatTangent v) = v := by
  ext i; fin_cases i <;> rfl

/-- `toQuatTangent` preserves squared Euclidean norms (`normSq`). -/
@[simp, grind =] theorem normSq_toQuatTangent (v : EuclideanSpace ℝ (Fin 3)) :
    Quaternion.normSq (toQuatTangent v) = ‖v‖ ^ 2 := by
  rw [Quaternion.normSq_def', EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq]

/-- Underlying `3 × 3` rotation matrix induced by `q ∈ ℍ[ℝ]` on `ℝ ⊕ ℝ i ⊕ ℝ j` via
`w ↦ q * w * k * star q * (-k)`. -/
def quatToSO3Matrix (q : ℍ[ℝ]) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![
    ![q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 + q.imK ^ 2,
      -2 * q.re * q.imI - 2 * q.imJ * q.imK,
      -2 * q.re * q.imJ + 2 * q.imI * q.imK],
    ![2 * q.re * q.imI - 2 * q.imJ * q.imK,
      q.re ^ 2 - q.imI ^ 2 + q.imJ ^ 2 - q.imK ^ 2,
      -2 * q.re * q.imK - 2 * q.imI * q.imJ],
    ![2 * q.re * q.imJ + 2 * q.imI * q.imK,
      2 * q.re * q.imK - 2 * q.imI * q.imJ,
      q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2]]

/-- Definitional formula for `quatToSO3Matrix`. -/
theorem quatToSO3Matrix_def (q : ℍ[ℝ]) :
    quatToSO3Matrix q = Matrix.of ![
      ![q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 + q.imK ^ 2,
        -2 * q.re * q.imI - 2 * q.imJ * q.imK,
        -2 * q.re * q.imJ + 2 * q.imI * q.imK],
      ![2 * q.re * q.imI - 2 * q.imJ * q.imK,
        q.re ^ 2 - q.imI ^ 2 + q.imJ ^ 2 - q.imK ^ 2,
        -2 * q.re * q.imK - 2 * q.imI * q.imJ],
      ![2 * q.re * q.imJ + 2 * q.imI * q.imK,
        2 * q.re * q.imK - 2 * q.imI * q.imJ,
        q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2]] := (rfl)

private lemma quatToSO3Matrix_mulVec_toQuatTangent (q : ℍ[ℝ]) (v : EuclideanSpace ℝ (Fin 3)) :
    let k : ℍ[ℝ] := ⟨0, 0, 0, 1⟩
    toQuatTangent (WithLp.toLp 2 (Matrix.mulVec (quatToSO3Matrix q) v.ofLp)) =
      q * toQuatTangent v * k * star q * (-k) := by
  intro k
  ext <;> simp [k, quatToSO3Matrix, dotProduct, Fin.sum_univ_three, Fin.isValue] <;> ring

private lemma quatToSO3Matrix_one : quatToSO3Matrix 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatToSO3Matrix, Fin.isValue]

private lemma quatToSO3Matrix_star (q : ℍ[ℝ]) :
    quatToSO3Matrix (star q) = Matrix.transpose (quatToSO3Matrix q) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatToSO3Matrix, Fin.isValue]

private lemma quatToSO3Matrix_mul (q₁ q₂ : ℍ[ℝ]) :
    quatToSO3Matrix (q₁ * q₂) = quatToSO3Matrix q₁ * quatToSO3Matrix q₂ := by
  have hk2 : (-(⟨0, 0, 0, 1⟩ : ℍ[ℝ])) * ⟨0, 0, 0, 1⟩ = 1 := by ext <;> simp
  have hcancel : ∀ x : ℍ[ℝ], (-(⟨0, 0, 0, 1⟩ : ℍ[ℝ])) * (⟨0, 0, 0, 1⟩ * x) = x := fun x ↦ by
    rw [← mul_assoc, hk2, one_mul]
  apply Matrix.mulVec_injective
  ext v i
  change Matrix.mulVec (quatToSO3Matrix (q₁ * q₂)) v i =
    Matrix.mulVec (quatToSO3Matrix q₁ * quatToSO3Matrix q₂) v i
  suffices hvec : WithLp.toLp 2 (Matrix.mulVec (quatToSO3Matrix (q₁ * q₂)) v) =
      WithLp.toLp 2 (Matrix.mulVec (quatToSO3Matrix q₁ * quatToSO3Matrix q₂) v) from
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) hvec
  apply toQuatTangent_injective
  rw [← Matrix.mulVec_mulVec]
  let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 v
  have hw₁ := quatToSO3Matrix_mulVec_toQuatTangent (q₁ * q₂) w
  have hw₂ := quatToSO3Matrix_mulVec_toQuatTangent q₂ w
  have hw₃ := quatToSO3Matrix_mulVec_toQuatTangent q₁
    (WithLp.toLp 2 (Matrix.mulVec (quatToSO3Matrix q₂) w.ofLp))
  dsimp only at hw₁ hw₂ hw₃
  change toQuatTangent (WithLp.toLp 2 (Matrix.mulVec (quatToSO3Matrix (q₁ * q₂)) w.ofLp)) =
    toQuatTangent (WithLp.toLp 2
      (Matrix.mulVec (quatToSO3Matrix q₁) (Matrix.mulVec (quatToSO3Matrix q₂) w.ofLp)))
  rw [hw₁, hw₃, hw₂]
  simp only [star_mul, mul_assoc, hcancel]

private lemma quatToSO3Matrix_mem_SO3 {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) :
    quatToSO3Matrix q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hns : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
    simpa [Quaternion.normSq_def', sq] using hq
  have hmul_star : q * star q = 1 := by
    ext <;> simp <;> nlinarith [hns]
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [← quatToSO3Matrix_star, ← quatToSO3Matrix_mul, hmul_star, quatToSO3Matrix_one]
  · simp only [Matrix.det_fin_three, quatToSO3Matrix, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    calc _ = (q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) ^ 3 := by ring
      _ = 1 := by rw [hns, one_pow]

/-- Unit quaternion attached to `g ∈ SU(2)` via `Quaternion.unitaryEquivSpecialUnitaryGroup`. -/
noncomputable def su2ToQuat (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) : unitary ℍ[ℝ] :=
  Quaternion.unitaryEquivSpecialUnitaryGroup.symm g

/-- Definitional formula for `su2ToQuat`. -/
theorem su2ToQuat_def (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    su2ToQuat g = Quaternion.unitaryEquivSpecialUnitaryGroup.symm g := (rfl)

@[simp, grind =] theorem su2ToQuat_one : su2ToQuat 1 = 1 :=
  map_one Quaternion.unitaryEquivSpecialUnitaryGroup.symm

@[simp, grind =] theorem su2ToQuat_mul (g₁ g₂ : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    su2ToQuat (g₁ * g₂) = su2ToQuat g₁ * su2ToQuat g₂ :=
  map_mul Quaternion.unitaryEquivSpecialUnitaryGroup.symm g₁ g₂

/-- `Quaternion.toComplexMatrix` sends `(su2ToQuat g : ℍ[ℝ])` back to the matrix of `g`. -/
theorem toComplexMatrix_su2ToQuat (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    Quaternion.toComplexMatrix (su2ToQuat g : ℍ[ℝ]) = (g : Matrix (Fin 2) (Fin 2) ℂ) :=
  Quaternion.coe_unitaryEquivSpecialUnitaryGroup_symm_apply g

@[simp, grind =] theorem re_su2ToQuat (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (su2ToQuat g : ℍ[ℝ]).re = ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re)
    (toComplexMatrix_su2ToQuat g)
  simpa [Quaternion.toComplexMatrix_apply] using h

@[simp, grind =] theorem imI_su2ToQuat (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (su2ToQuat g : ℍ[ℝ]).imI = ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).im)
    (toComplexMatrix_su2ToQuat g)
  simpa [Quaternion.toComplexMatrix_apply] using h

@[simp, grind =] theorem imJ_su2ToQuat (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (su2ToQuat g : ℍ[ℝ]).imJ = ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 1).re)
    (toComplexMatrix_su2ToQuat g)
  simpa [Quaternion.toComplexMatrix_apply] using h

@[simp, grind =] theorem imK_su2ToQuat (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (su2ToQuat g : ℍ[ℝ]).imK = ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1).im := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 1).im)
    (toComplexMatrix_su2ToQuat g)
  simpa [Quaternion.toComplexMatrix_apply] using h

private lemma su2_entry_one_one (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = star ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) :=
  (Quaternion.mem_range_toComplexMatrix_iff.mp ⟨(su2ToQuat g : ℍ[ℝ]),
    toComplexMatrix_su2ToQuat g⟩).1

private lemma su2_entry_one_zero (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -star ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) :=
  (Quaternion.mem_range_toComplexMatrix_iff.mp ⟨(su2ToQuat g : ℍ[ℝ]),
    toComplexMatrix_su2ToQuat g⟩).2

/-- Spin double-cover homomorphism `SU(2) →* SO(3)` realized by quaternionic conjugation on
`ℝ ⊕ ℝ i ⊕ ℝ j ⊂ ℍ[ℝ]`. -/
noncomputable def su2ToSO3 :
    Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix.specialOrthogonalGroup (Fin 3) ℝ where
  toFun g := ⟨quatToSO3Matrix (su2ToQuat g : ℍ[ℝ]),
    quatToSO3Matrix_mem_SO3 ((Quaternion.mem_unitary_iff_normSq_eq_one _).mp (su2ToQuat g).2)⟩
  map_one' := Subtype.ext <| by simp [quatToSO3Matrix_one]
  map_mul' g₁ g₂ := Subtype.ext <| by simp [quatToSO3Matrix_mul]

/-- Underlying `3 × 3` orthogonal matrix of `su2ToSO3 g`. -/
@[simp, grind =] theorem coe_su2ToSO3 (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (su2ToSO3 g : Matrix (Fin 3) (Fin 3) ℝ) = quatToSO3Matrix (su2ToQuat g : ℍ[ℝ]) := (rfl)

/-- Kernel of `su2ToSO3 : SU(2) →* SO(3)`: an element maps to `1` iff its matrix is `1` or
`-1`. -/
theorem su2ToSO3_eq_one_iff (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    su2ToSO3 g = 1 ↔
      (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨ (g : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  constructor
  · intro h
    let q : ℍ[ℝ] := (su2ToQuat g : ℍ[ℝ])
    have hns : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
      simpa [q, Quaternion.normSq_def', sq] using
        (Quaternion.mem_unitary_iff_normSq_eq_one _).mp (su2ToQuat g).2
    have hM : quatToSO3Matrix q = 1 := congrArg Subtype.val h
    have h00 : q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 + q.imK ^ 2 = 1 := by
      simpa [quatToSO3Matrix] using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) hM
    have h11 : q.re ^ 2 - q.imI ^ 2 + q.imJ ^ 2 - q.imK ^ 2 = 1 := by
      simpa [quatToSO3Matrix] using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 1) hM
    have h22 : q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2 = 1 := by
      simpa [quatToSO3Matrix] using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 2 2) hM
    have hre2 : q.re ^ 2 = 1 := by linarith
    have him : q.imI = 0 ∧ q.imJ = 0 ∧ q.imK = 0 :=
      ⟨by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK],
       by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK],
       by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]⟩
    rcases sq_eq_one_iff.mp hre2 with hre | hre
    · left; rw [← toComplexMatrix_su2ToQuat g]
      change Quaternion.toComplexMatrix q = 1
      rw [show q = 1 by ext <;> simp [hre, him.1, him.2.1, him.2.2], map_one]
    · right; rw [← toComplexMatrix_su2ToQuat g]
      change Quaternion.toComplexMatrix q = -1
      rw [show q = -1 by ext <;> simp [hre, him.1, him.2.1, him.2.2], map_neg, map_one]
  · rintro (hg | hg)
    · have : g = 1 := Subtype.ext hg
      rw [this, map_one]
    · apply Subtype.ext; rw [coe_su2ToSO3]
      have hq : (su2ToQuat g : ℍ[ℝ]) = -1 := by
        apply Quaternion.toComplexMatrix_injective
        rw [toComplexMatrix_su2ToQuat, hg, map_neg, map_one]
      rw [hq]; ext i j; fin_cases i <;> fin_cases j <;> simp [quatToSO3Matrix, Fin.isValue]

private lemma so3_pos_trace_lift {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (htr : 0 < 1 + A 0 0 + A 1 1 + A 2 2) :
    ∃ q ∈ unitary ℍ[ℝ], quatToSO3Matrix q = A := by
  obtain ⟨hOrth, hdet⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp hA
  have hOrth' := hOrth
  rw [Matrix.mem_orthogonalGroup_iff] at hOrth
  rw [Matrix.mem_orthogonalGroup_iff'] at hOrth'
  have hadj : A.adjugate = Aᵀ := by
    calc A.adjugate = (Aᵀ * A) * A.adjugate := by rw [hOrth', one_mul]
      _ = Aᵀ * (A * A.adjugate) := Matrix.mul_assoc _ _ _
      _ = Aᵀ := by rw [Matrix.mul_adjugate, hdet, one_smul, mul_one]
  have hR1 : ∀ i : Fin 3, A i 0 ^ 2 + A i 1 ^ 2 + A i 2 ^ 2 = 1 := fun i ↦ by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using
      congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i i) hOrth
  have hC1 : ∀ j : Fin 3, A 0 j ^ 2 + A 1 j ^ 2 + A 2 j ^ 2 = 1 := fun j ↦ by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using
      congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M j j) hOrth'
  have hR0 : ∀ {i j : Fin 3}, i ≠ j → A i 0 * A j 0 + A i 1 * A j 1 + A i 2 * A j 2 = 0 :=
    fun {i j} hij ↦ by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply_ne hij] using
        congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i j) hOrth
  have hC0 : ∀ {i j : Fin 3}, i ≠ j → A 0 i * A 0 j + A 1 i * A 1 j + A 2 i * A 2 j = 0 :=
    fun {i j} hij ↦ by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply_ne hij] using
        congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i j) hOrth'
  have hJ (i j : Fin 3) : A.adjugate i j = A j i :=
    congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i j) hadj
  have hJ00 : A 1 1 * A 2 2 - A 1 2 * A 2 1 = A 0 0 := by
    simpa [Matrix.adjugate_fin_three] using hJ 0 0
  have hJ11 : A 0 0 * A 2 2 - A 0 2 * A 2 0 = A 1 1 := by
    simpa [Matrix.adjugate_fin_three] using hJ 1 1
  have hJ22 : A 0 0 * A 1 1 - A 0 1 * A 1 0 = A 2 2 := by
    simpa [Matrix.adjugate_fin_three] using hJ 2 2
  have hJ01 : -(A 0 1 * A 2 2) + A 0 2 * A 2 1 = A 1 0 := by
    simpa [Matrix.adjugate_fin_three] using hJ 0 1
  have hJ10 : -(A 1 0 * A 2 2) + A 1 2 * A 2 0 = A 0 1 := by
    simpa [Matrix.adjugate_fin_three] using hJ 1 0
  have hJ02 : A 0 1 * A 1 2 - A 0 2 * A 1 1 = A 2 0 := by
    simpa [Matrix.adjugate_fin_three] using hJ 0 2
  have hJ20 : A 1 0 * A 2 1 - A 1 1 * A 2 0 = A 0 2 := by
    simpa [Matrix.adjugate_fin_three] using hJ 2 0
  have hJ12 : -(A 0 0 * A 1 2) + A 0 2 * A 1 0 = A 2 1 := by
    simpa [Matrix.adjugate_fin_three] using hJ 1 2
  have hJ21 : -(A 0 0 * A 2 1) + A 0 1 * A 2 0 = A 1 2 := by
    simpa [Matrix.adjugate_fin_three] using hJ 2 1
  set s : ℝ := 1 + A 0 0 + A 1 1 + A 2 2
  let a : ℝ := Real.sqrt s / 2
  let b : ℝ := (A 1 0 - A 0 1) / (4 * a)
  let c : ℝ := (A 2 0 - A 0 2) / (4 * a)
  let d : ℝ := (A 2 1 - A 1 2) / (4 * a)
  have ha_pos : 0 < a := by positivity
  have ha_sq : 4 * a ^ 2 = s := by dsimp [a]; rw [div_pow, Real.sq_sqrt htr.le]; ring
  have hs4 : (4 * a) ^ 2 = 4 * s := by linear_combination 4 * ha_sq
  have hs4_ne : (4 * s) ≠ 0 := by positivity
  have ha4s : 4 * s * a ^ 2 = s ^ 2 := by linear_combination s * ha_sq
  have hb2 : 4 * s * b ^ 2 = (A 1 0 - A 0 1) ^ 2 := by
    dsimp [b]; rw [div_pow, hs4, mul_div_cancel₀ _ hs4_ne]
  have hc2 : 4 * s * c ^ 2 = (A 2 0 - A 0 2) ^ 2 := by
    dsimp [c]; rw [div_pow, hs4, mul_div_cancel₀ _ hs4_ne]
  have hd2 : 4 * s * d ^ 2 = (A 2 1 - A 1 2) ^ 2 := by
    dsimp [d]; rw [div_pow, hs4, mul_div_cancel₀ _ hs4_ne]
  have hnorm : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 := by
    apply mul_left_cancel₀ hs4_ne
    rw [mul_add, mul_add, mul_add, mul_one, ha4s, hb2, hc2, hd2]
    dsimp [s]; linear_combination hR1 0 + hR1 1 + hR1 2 + 2 * hJ00 + 2 * hJ11 + 2 * hJ22
  refine ⟨⟨a, b, c, d⟩, ?_, ?_⟩
  · rw [Quaternion.mem_unitary_iff_normSq_eq_one, Quaternion.normSq_def']; simpa [sq] using hnorm
  · have hdiag00 : a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2 = A 0 0 := by
      have had : 4 * s * (a ^ 2 + d ^ 2) = 2 * s * (1 + A 0 0) := by
        rw [mul_add, ha4s, hd2]; dsimp [s]; linear_combination hR1 1 + hR1 2 - hC1 0 + 2 * hJ00
      linarith [hnorm, mul_left_cancel₀ hs4_ne (by linear_combination had :
        4 * s * (a ^ 2 + d ^ 2) = 4 * s * ((1 + A 0 0) / 2))]
    have hdiag11 : a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2 = A 1 1 := by
      have hac : 4 * s * (a ^ 2 + c ^ 2) = 2 * s * (1 + A 1 1) := by
        rw [mul_add, ha4s, hc2]; dsimp [s]; linear_combination hR1 0 + hR1 2 - hC1 1 + 2 * hJ11
      linarith [hnorm, mul_left_cancel₀ hs4_ne (by linear_combination hac :
        4 * s * (a ^ 2 + c ^ 2) = 4 * s * ((1 + A 1 1) / 2))]
    have hdiag22 : a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2 = A 2 2 := by
      have hab : 4 * s * (a ^ 2 + b ^ 2) = 2 * s * (1 + A 2 2) := by
        rw [mul_add, ha4s, hb2]; dsimp [s]; linear_combination hR1 0 + hR1 1 - hC1 2 + 2 * hJ22
      linarith [hnorm, mul_left_cancel₀ hs4_ne (by linear_combination hab :
        4 * s * (a ^ 2 + b ^ 2) = 4 * s * ((1 + A 2 2) / 2))]
    have hcd : -2 * c * d = (A 1 0 + A 0 1) / 2 := by
      apply mul_left_cancel₀ hs4_ne
      have hprod : 4 * s * (c * d) = (A 2 0 - A 0 2) * (A 2 1 - A 1 2) := by
        dsimp [c, d]; rw [div_mul_div_comm, ← sq, hs4, mul_div_cancel₀ _ hs4_ne]
      have h01 : (0 : Fin 3) ≠ 1 := by decide
      dsimp [s] at *
      linear_combination -2 * hprod - 2 * (hC0 h01 + hR0 h01 - hJ01 - hJ10)
    have hbd : 2 * b * d = (A 2 0 + A 0 2) / 2 := by
      apply mul_left_cancel₀ hs4_ne
      have hprod : 4 * s * (b * d) = (A 1 0 - A 0 1) * (A 2 1 - A 1 2) := by
        dsimp [b, d]; rw [div_mul_div_comm, ← sq, hs4, mul_div_cancel₀ _ hs4_ne]
      have h02 : (0 : Fin 3) ≠ 2 := by decide
      dsimp [s] at *
      linear_combination 2 * hprod - 2 * (hC0 h02 + hR0 h02 - hJ02 - hJ20)
    have hbc : -2 * b * c = (A 2 1 + A 1 2) / 2 := by
      apply mul_left_cancel₀ hs4_ne
      have hprod : 4 * s * (b * c) = (A 1 0 - A 0 1) * (A 2 0 - A 0 2) := by
        dsimp [b, c]; rw [div_mul_div_comm, ← sq, hs4, mul_div_cancel₀ _ hs4_ne]
      have h12 : (1 : Fin 3) ≠ 2 := by decide
      dsimp [s] at *
      linear_combination -2 * hprod - 2 * (hC0 h12 + hR0 h12 - hJ12 - hJ21)
    have hab : 2 * a * b = (A 1 0 - A 0 1) / 2 := by dsimp [b]; field_simp [ha_pos.ne']; ring
    have hac : 2 * a * c = (A 2 0 - A 0 2) / 2 := by dsimp [c]; field_simp [ha_pos.ne']; ring
    have had : 2 * a * d = (A 2 1 - A 1 2) / 2 := by dsimp [d]; field_simp [ha_pos.ne']; ring
    ext i j; fin_cases i <;> fin_cases j <;> simp [quatToSO3Matrix, Fin.isValue] <;> linarith

/-- The spin double-cover homomorphism `su2ToSO3 : SU(2) →* SO(3)` is surjective. -/
theorem su2ToSO3_surjective : Function.Surjective su2ToSO3 := by
  intro A
  have lift_shift : ∀ (u : ℍ[ℝ]), Quaternion.normSq u = 1 →
      0 < 1 + (quatToSO3Matrix u * A.1) 0 0 + (quatToSO3Matrix u * A.1) 1 1 +
        (quatToSO3Matrix u * A.1) 2 2 →
      ∃ g : Matrix.specialUnitaryGroup (Fin 2) ℂ, su2ToSO3 g = A := by
    intro u hu htr
    have hBA : quatToSO3Matrix u * A.1 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      Submonoid.mul_mem _ (quatToSO3Matrix_mem_SO3 hu) A.2
    obtain ⟨q, hq, hqBA⟩ := so3_pos_trace_lift hBA htr
    let gu : unitary ℍ[ℝ] := ⟨u, (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr hu⟩
    have hmul_u : star (gu : ℍ[ℝ]) * gu = 1 := by simp [gu, Quaternion.star_mul_self, hu]
    refine ⟨Quaternion.unitaryEquivSpecialUnitaryGroup (star gu * ⟨q, hq⟩), Subtype.ext ?_⟩
    rw [coe_su2ToSO3, su2ToQuat_def, MulEquiv.symm_apply_apply]
    change quatToSO3Matrix (star u * q) = A.1
    rw [quatToSO3Matrix_mul, hqBA, ← Matrix.mul_assoc, ← quatToSO3Matrix_mul, hmul_u,
      quatToSO3Matrix_one, Matrix.one_mul]
  let u₁ : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let u₂ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  let u₃ : ℍ[ℝ] := ⟨0, 0, 0, 1⟩
  have hu₁ : Quaternion.normSq u₁ = 1 := by simp [u₁, Quaternion.normSq_def']
  have hu₂ : Quaternion.normSq u₂ = 1 := by simp [u₂, Quaternion.normSq_def']
  have hu₃ : Quaternion.normSq u₃ = 1 := by simp [u₃, Quaternion.normSq_def']
  have hsum : (1 + A.1 0 0 + A.1 1 1 + A.1 2 2) + (1 - A.1 0 0 - A.1 1 1 + A.1 2 2) +
      (1 - A.1 0 0 + A.1 1 1 - A.1 2 2) + (1 + A.1 0 0 - A.1 1 1 - A.1 2 2) = 4 := by ring
  rcases lt_or_ge 0 (1 + A.1 0 0 + A.1 1 1 + A.1 2 2) with h0 | h0
  · obtain ⟨q, hq, hqA⟩ := so3_pos_trace_lift A.2 h0
    refine ⟨Quaternion.unitaryEquivSpecialUnitaryGroup ⟨q, hq⟩, Subtype.ext ?_⟩
    rw [coe_su2ToSO3, su2ToQuat_def, MulEquiv.symm_apply_apply]; exact hqA
  · by_cases h1 : 0 < 1 - A.1 0 0 - A.1 1 1 + A.1 2 2
    · exact lift_shift u₁ hu₁ <| by
        simp [u₁, quatToSO3Matrix, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue]; linarith
    · by_cases h2 : 0 < 1 - A.1 0 0 + A.1 1 1 - A.1 2 2
      · exact lift_shift u₂ hu₂ <| by
          simp [u₂, quatToSO3Matrix, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue]; linarith
      · have h3 : 0 < 1 + A.1 0 0 - A.1 1 1 - A.1 2 2 := by linarith
        exact lift_shift u₃ hu₃ <| by
          simp [u₃, quatToSO3Matrix, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue]; linarith

/-! ### Diagonal circle subgroup `su2Diag` and real rotation subgroup `su2Rot` -/

/-- Diagonal circle embedding `u ↦ diag(u, star u) ∈ SU(2)`. -/
def su2Diag (u : Circle) : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.diagonal ![(u : ℂ), star (u : ℂ)], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.diagonal_mem_unitary, Pi.mem_unitary_iff]
    have hmul : (u : ℂ) * (starRingEnd ℂ) (u : ℂ) = 1 := by
      rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
    have hmul' : (starRingEnd ℂ) (u : ℂ) * (u : ℂ) = 1 := by rw [mul_comm, hmul]
    refine ⟨fun i ↦ ?_, by simp [hmul]⟩
    fin_cases i <;> simp [Unitary.mem_iff, hmul, hmul']⟩

/-- Explicit underlying diagonal matrix of `su2Diag u`. -/
theorem coe_su2Diag (u : Circle) :
    (su2Diag u : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![(u : ℂ), star (u : ℂ)] := (rfl)

@[simp, grind =] theorem su2Diag_apply_zero_zero (u : Circle) :
    (su2Diag u : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (u : ℂ) := (rfl)

@[simp, grind =] theorem su2Diag_apply_zero_one (u : Circle) :
    (su2Diag u : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := (rfl)

@[simp, grind =] theorem su2Diag_apply_one_zero (u : Circle) :
    (su2Diag u : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := (rfl)

@[simp, grind =] theorem su2Diag_apply_one_one (u : Circle) :
    (su2Diag u : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = star (u : ℂ) := (rfl)

@[simp, grind =] theorem su2Diag_one : su2Diag 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem su2Diag_mul (u v : Circle) :
    su2Diag (u * v) = su2Diag u * su2Diag v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Under `su2ToSO3`, `su2Diag u` fixes `e₂` and rotates the `(e₀, e₁)`-plane by `u ^ 2`. -/
theorem su2ToSO3_su2Diag (u : Circle) :
    (su2ToSO3 (su2Diag u) : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![((u : ℂ) ^ 2).re, -((u : ℂ) ^ 2).im, 0],
        ![((u : ℂ) ^ 2).im, ((u : ℂ) ^ 2).re, 0], ![0, 0, 1]] := by
  have hns : (u : ℂ).re * (u : ℂ).re + (u : ℂ).im * (u : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatToSO3Matrix, Fin.isValue, pow_two, Complex.mul_re, Complex.mul_im]
  · ring
  · ring
  · linear_combination hns

/-- Planar real rotation matrix `![![cos θ, -sin θ], ![sin θ, cos θ]] ∈ SU(2)`. -/
noncomputable def su2Rot (θ : ℝ) : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![(Real.cos θ : ℂ), -(Real.sin θ : ℂ)],
      ![(Real.sin θ : ℂ), (Real.cos θ : ℂ)]], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [-Complex.ofReal_cos, -Complex.ofReal_sin, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.star_apply, Fin.isValue, Complex.conj_ofReal] <;>
        norm_cast
      · linear_combination Real.cos_sq_add_sin_sq θ
      · ring
      · ring
      · linear_combination Real.cos_sq_add_sin_sq θ
    · simp only [Matrix.det_fin_two_of]
      norm_cast; linear_combination Real.cos_sq_add_sin_sq θ⟩

/-- Explicit underlying matrix of `su2Rot θ`. -/
theorem coe_su2Rot (θ : ℝ) :
    (su2Rot θ : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![(Real.cos θ : ℂ), -(Real.sin θ : ℂ)],
        ![(Real.sin θ : ℂ), (Real.cos θ : ℂ)]] := (rfl)

@[simp, grind =] theorem su2Rot_apply_zero_zero (θ : ℝ) :
    (su2Rot θ : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (Real.cos θ : ℂ) := (rfl)

@[simp, grind =] theorem su2Rot_apply_zero_one (θ : ℝ) :
    (su2Rot θ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = -(Real.sin θ : ℂ) := (rfl)

@[simp, grind =] theorem su2Rot_apply_one_zero (θ : ℝ) :
    (su2Rot θ : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = (Real.sin θ : ℂ) := (rfl)

@[simp, grind =] theorem su2Rot_apply_one_one (θ : ℝ) :
    (su2Rot θ : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = (Real.cos θ : ℂ) := (rfl)

@[simp, grind =] theorem su2Rot_zero : su2Rot 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem su2Rot_add (θ₁ θ₂ : ℝ) :
    su2Rot (θ₁ + θ₂) = su2Rot θ₁ * su2Rot θ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

@[simp, grind =] theorem su2Rot_neg (θ : ℝ) : su2Rot (-θ) = (su2Rot θ)⁻¹ := by
  apply mul_right_cancel (b := su2Rot θ)
  rw [← su2Rot_add, neg_add_cancel, su2Rot_zero, inv_mul_cancel]

/-- Real rotation `su2Rot θ` embedded into `SL(2, ℂ)`. -/
noncomputable def rotSL2 (θ : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  Matrix.specialUnitaryGroup.toSL (su2Rot θ)

theorem rotSL2_def (θ : ℝ) : rotSL2 θ = Matrix.specialUnitaryGroup.toSL (su2Rot θ) := (rfl)

@[simp, grind =] theorem coe_rotSL2 (θ : ℝ) :
    (rotSL2 θ : Matrix (Fin 2) (Fin 2) ℂ) = (su2Rot θ : Matrix (Fin 2) (Fin 2) ℂ) :=
  Matrix.specialUnitaryGroup.coe_toSL (su2Rot θ)

@[simp, grind =] theorem rotSL2_zero : rotSL2 0 = 1 := by simp [rotSL2]

@[simp, grind =] theorem rotSL2_add (θ₁ θ₂ : ℝ) :
    rotSL2 (θ₁ + θ₂) = rotSL2 θ₁ * rotSL2 θ₂ := by simp [rotSL2, map_mul]

@[simp, grind =] theorem rotSL2_neg (θ : ℝ) : rotSL2 (-θ) = (rotSL2 θ)⁻¹ := by
  simp [rotSL2, map_inv]

/-- Under `su2ToSO3`, `su2Rot θ` fixes `e₁` and rotates the `(e₀, e₂)`-plane by `2 * θ`. -/
theorem su2ToSO3_su2Rot (θ : ℝ) :
    (su2ToSO3 (su2Rot θ) : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![Real.cos (2 * θ), 0, Real.sin (2 * θ)],
        ![0, 1, 0], ![-Real.sin (2 * θ), 0, Real.cos (2 * θ)]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, quatToSO3Matrix, Fin.isValue,
      Real.cos_two_mul', Real.sin_two_mul] <;>
    ring

/-- An element `g ∈ SU(2)` fixes the vertical axis (equivalently `(su2ToSO3 g) 2 2 = 1`)
if and only if `g = su2Diag u` for some `u : Circle`. -/
theorem su2ToSO3_apply_two_two_eq_one_iff (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (su2ToSO3 g : Matrix (Fin 3) (Fin 3) ℝ) 2 2 = 1 ↔ ∃ u : Circle, g = su2Diag u := by
  constructor
  · intro h22
    let M : Matrix (Fin 2) (Fin 2) ℂ := g
    have hns : (M 0 0).re ^ 2 + (M 0 0).im ^ 2 + (M 0 1).re ^ 2 + (M 0 1).im ^ 2 = 1 := by
      simpa [M, Quaternion.normSq_def', sq] using
        (Quaternion.mem_unitary_iff_normSq_eq_one _).mp (su2ToQuat g).2
    have hmat : (M 0 0).re ^ 2 + (M 0 0).im ^ 2 - (M 0 1).re ^ 2 - (M 0 1).im ^ 2 = 1 := by
      simpa [M, quatToSO3Matrix, Fin.isValue] using h22
    have h01 : M 0 1 = 0 := Complex.ext
      (by simp; nlinarith [sq_nonneg (M 0 1).re, sq_nonneg (M 0 1).im])
      (by simp; nlinarith [sq_nonneg (M 0 1).re, sq_nonneg (M 0 1).im])
    have hu_mem : M 0 0 ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
        Complex.sq_norm, Complex.normSq_apply]
      nlinarith
    refine ⟨⟨M 0 0, hu_mem⟩, ?_⟩
    have h10 : M 1 0 = 0 := by simp [M, su2_entry_one_zero g, h01]
    have h11 : M 1 1 = star (M 0 0) := su2_entry_one_one g
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, h01, h10, h11] <;> rfl
  · rintro ⟨u, rfl⟩
    rw [su2ToSO3_su2Diag]; simp [Fin.isValue]

/-! ### Upper half-space chart and tangent Fréchet derivative at `quatOrigin` -/

/-- Real Euclidean coordinate chart `Metric.PoincareHalfSpace ℂ → EuclideanSpace ℝ (Fin 3)`
sending `(z, t)` to `![z.re, z.im, t]`. -/
def poincareChart (p : PoincareHalfSpace ℂ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![p.1.fst.re, p.1.fst.im, p.height]

theorem poincareChart_def (p : PoincareHalfSpace ℂ) :
    poincareChart p = WithLp.toLp 2 ![p.1.fst.re, p.1.fst.im, p.height] := (rfl)

@[simp, grind =] theorem poincareChart_apply_zero (p : PoincareHalfSpace ℂ) :
    poincareChart p 0 = p.1.fst.re := (rfl)

@[simp, grind =] theorem poincareChart_apply_one (p : PoincareHalfSpace ℂ) :
    poincareChart p 1 = p.1.fst.im := (rfl)

@[simp, grind =] theorem poincareChart_apply_two (p : PoincareHalfSpace ℂ) :
    poincareChart p 2 = p.height := (rfl)

@[simp, grind =] theorem poincareChart_quatOrigin :
    poincareChart quatOrigin = WithLp.toLp 2 ![0, 0, 1] := by
  ext i; fin_cases i <;> simp [poincareChart]

theorem poincareChart_injective : Function.Injective poincareChart := by
  intro p q h
  rw [ext_iff]
  refine ⟨Complex.ext ?_ ?_, ?_⟩
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h

/-- Inverse coordinate map from `{x : EuclideanSpace ℝ (Fin 3) | 0 < x 2}` to
`Metric.PoincareHalfSpace ℂ`. -/
def poincareOfChart (x : EuclideanSpace ℝ (Fin 3)) (hx : 0 < x 2) : PoincareHalfSpace ℂ :=
  ofSubtype ⟨WithLp.toLp 2 ((x 0 : ℂ) + Complex.I * x 1, x 2), hx⟩

/-- Definitional formula for `poincareOfChart`. -/
theorem poincareOfChart_def (x : EuclideanSpace ℝ (Fin 3)) (hx : 0 < x 2) :
    poincareOfChart x hx = ofSubtype ⟨WithLp.toLp 2 ((x 0 : ℂ) + Complex.I * x 1, x 2), hx⟩ :=
  (rfl)

@[simp, grind =] theorem poincareChart_poincareOfChart (x : EuclideanSpace ℝ (Fin 3))
    (hx : 0 < x 2) : poincareChart (poincareOfChart x hx) = x := by
  ext i; fin_cases i <;> simp [poincareChart, poincareOfChart]

@[simp, grind =] theorem poincareOfChart_poincareChart (p : PoincareHalfSpace ℂ) :
    poincareOfChart (poincareChart p) (by simpa using p.height_pos) = p :=
  poincareChart_injective (by simp)

/-- Continuous linear map on `EuclideanSpace ℝ (Fin 3)` induced by `su2ToSO3 g`. -/
noncomputable def su2TangentCLM (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦
      ∑ j : Fin 3, (su2ToSO3 g : Matrix (Fin 3) (Fin 3) ℝ) i j •
        EuclideanSpace.proj (𝕜 := ℝ) j)

/-- Definitional formula for `su2TangentCLM`. -/
theorem su2TangentCLM_def (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    su2TangentCLM g =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦
          ∑ j : Fin 3, (su2ToSO3 g : Matrix (Fin 3) (Fin 3) ℝ) i j •
            EuclideanSpace.proj (𝕜 := ℝ) j) := (rfl)

@[simp, grind =] theorem su2TangentCLM_apply (g : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    su2TangentCLM g v =
      WithLp.toLp 2 ((su2ToSO3 g : Matrix (Fin 3) (Fin 3) ℝ).mulVec v.ofLp) := by
  ext i; simp [su2TangentCLM, Matrix.mulVec, dotProduct]

private lemma hasFDerivAt_div_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c d : E → ℝ} {c' d' : E →L[ℝ] ℝ} {x₀ : E}
    (hc : HasFDerivAt c c' x₀) (hd : HasFDerivAt d d' x₀) (hd0 : d x₀ = 1) :
    HasFDerivAt (fun x ↦ c x / d x) (c' - c x₀ • d') x₀ := by
  have hinv : HasFDerivAt (fun x ↦ (d x)⁻¹) (-d') x₀ :=
    ((hasFDerivAt_inv' (𝕜 := ℝ) (by rw [hd0]; exact one_ne_zero)).comp x₀ hd).congr_fderiv
      (by ext v; simp [hd0])
  simp only [div_eq_mul_inv]
  exact (hc.fun_mul hinv).congr_fderiv (by ext v; simp [hd0]; ring)

private lemma affine_hasFDerivAt (c₀ c₁ k : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ c₀ * x 0 + c₁ * x 1 + k)
      (c₀ • EuclideanSpace.proj (𝕜 := ℝ) 0 + c₁ • EuclideanSpace.proj (𝕜 := ℝ) 1) x₀ := by
  have hp0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x₀ 0
  have hp1 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x₀ 1
  exact ((hp0.fun_const_smul c₀).fun_add (hp1.fun_const_smul c₁)).add_const k

private lemma hasFDerivAt_sq_at {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {f' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hf : HasFDerivAt f f' x₀) :
    HasFDerivAt (fun x ↦ (f x) ^ 2) ((2 * f x₀) • f') x₀ := by
  simpa [sq, two_mul, add_smul] using hf.fun_mul hf

/-- The differential of the `SU(2)` stabilizer action on `Metric.PoincareHalfSpace ℂ` at
`quatOrigin` agrees with `su2TangentCLM g`. -/
theorem hasFDerivAt_su2_quatOrigin (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        if hx : 0 < x 2 then
          poincareChart (Matrix.specialUnitaryGroup.toSL g • poincareOfChart x hx)
        else 0)
      (su2TangentCLM g) (poincareChart quatOrigin) := by
  let a : ℝ := (su2ToQuat g : ℍ[ℝ]).re
  let b : ℝ := (su2ToQuat g : ℍ[ℝ]).imI
  let c : ℝ := (su2ToQuat g : ℍ[ℝ]).imJ
  let d : ℝ := (su2ToQuat g : ℍ[ℝ]).imK
  let gSL := Matrix.specialUnitaryGroup.toSL g
  have hns : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 := by
    simpa [a, b, c, d, Quaternion.normSq_def', sq] using
      (Quaternion.mem_unitary_iff_normSq_eq_one _).mp (su2ToQuat g).2
  have hg_coe : (gSL : Matrix (Fin 2) (Fin 2) ℂ) = (g : Matrix (Fin 2) (Fin 2) ℂ) :=
    Matrix.specialUnitaryGroup.coe_toSL g
  have hg00 : gSL 0 0 = ⟨a, b⟩ := by
    rw [show gSL 0 0 = (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 from
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hg_coe]
    exact Complex.ext (re_su2ToQuat g).symm (imI_su2ToQuat g).symm
  have hg01 : gSL 0 1 = ⟨c, d⟩ := by
    rw [show gSL 0 1 = (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 from
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hg_coe]
    exact Complex.ext (imJ_su2ToQuat g).symm (imK_su2ToQuat g).symm
  have hg10 : gSL 1 0 = ⟨-c, d⟩ := by
    rw [show gSL 1 0 = (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 from
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) hg_coe]
    have h := su2_entry_one_zero g
    exact Complex.ext (by simpa [c] using congrArg Complex.re h)
      (by simpa [d] using congrArg Complex.im h)
  have hg11 : gSL 1 1 = ⟨a, -b⟩ := by
    rw [show gSL 1 1 = (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 from
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) hg_coe]
    have h := su2_entry_one_one g
    exact Complex.ext (by simpa [a] using congrArg Complex.re h)
      (by simpa [b] using congrArg Complex.im h)
  let p₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
  let x₀ : EuclideanSpace ℝ (Fin 3) := poincareChart quatOrigin
  have hx₀0 : x₀ 0 = 0 := by simp [x₀]
  have hx₀1 : x₀ 1 = 0 := by simp [x₀]
  have hx₀2 : x₀ 2 = 1 := by simp [x₀]
  let ur : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ a * x 0 + (-b) * x 1 + c
  let ui : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ b * x 0 + a * x 1 + d
  let wr : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (-c) * x 0 + (-d) * x 1 + a
  let wi : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ d * x 0 + (-c) * x 1 + (-b)
  let D : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x ↦ (wr x) ^ 2 + (wi x) ^ 2 + (c ^ 2 + d ^ 2) * (x 2) ^ 2
  let N₀ : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x ↦ ur x * wr x + ui x * wi x + (-a * c + b * d) * (x 2) ^ 2
  let N₁ : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x ↦ ui x * wr x - ur x * wi x + (-a * d - b * c) * (x 2) ^ 2
  let N₂ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ x 2
  have hp2 : HasFDerivAt N₂ p₂ x₀ := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x₀ 2
  have hur := affine_hasFDerivAt a (-b) c x₀
  have hui := affine_hasFDerivAt b a d x₀
  have hwr := affine_hasFDerivAt (-c) (-d) a x₀
  have hwi := affine_hasFDerivAt d (-c) (-b) x₀
  have hx2sq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ (x 2) ^ 2) ((2 : ℝ) • p₂) x₀ := by
    convert hasFDerivAt_sq_at hp2 using 1; simp [N₂, hx₀2]
  have hD := ((hasFDerivAt_sq_at hwr).fun_add (hasFDerivAt_sq_at hwi)).fun_add
    (hx2sq.fun_const_smul (c ^ 2 + d ^ 2))
  have hD0 : D x₀ = 1 := by
    simp only [D, wr, wi, hx₀0, hx₀1, hx₀2, mul_zero, zero_add, one_pow, mul_one]; linarith [hns]
  have hN₀ := ((hur.fun_mul hwr).fun_add (hui.fun_mul hwi)).fun_add
    (hx2sq.fun_const_smul (-a * c + b * d))
  have hN₁ := ((hui.fun_mul hwr).fun_sub (hur.fun_mul hwi)).fun_add
    (hx2sq.fun_const_smul (-a * d - b * c))
  have hq0 : HasFDerivAt (fun x ↦ N₀ x / D x)
      (∑ j : Fin 3, (su2ToSO3 g : Matrix (Fin 3) (Fin 3) ℝ) 0 j •
        EuclideanSpace.proj (𝕜 := ℝ) j) x₀ := by
    refine (hasFDerivAt_div_one hN₀ hD hD0).congr_fderiv ?_
    ext v
    simp [hx₀0, hx₀1, hx₀2, p₂, quatToSO3Matrix, Fin.sum_univ_three, Fin.isValue, a, b, c, d]
    ring
  have hq1 : HasFDerivAt (fun x ↦ N₁ x / D x)
      (∑ j : Fin 3, (su2ToSO3 g : Matrix (Fin 3) (Fin 3) ℝ) 1 j •
        EuclideanSpace.proj (𝕜 := ℝ) j) x₀ := by
    refine (hasFDerivAt_div_one hN₁ hD hD0).congr_fderiv ?_
    ext v
    simp [hx₀0, hx₀1, hx₀2, p₂, quatToSO3Matrix, Fin.sum_univ_three, Fin.isValue, a, b, c, d]
    ring
  have hq2 : HasFDerivAt (fun x ↦ N₂ x / D x)
      (∑ j : Fin 3, (su2ToSO3 g : Matrix (Fin 3) (Fin 3) ℝ) 2 j •
        EuclideanSpace.proj (𝕜 := ℝ) j) x₀ := by
    refine (hasFDerivAt_div_one hp2 hD hD0).congr_fderiv ?_
    have hns' : ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re ^ 2 +
        ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im ^ 2 +
        ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re ^ 2 +
        ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1).im ^ 2 = 1 := by
      simpa [a, b, c, d] using hns
    ext v
    simp [N₂, hx₀2, hx₀0, hx₀1, p₂, quatToSO3Matrix, Fin.sum_univ_three, Fin.isValue, a, b, c, d]
    linear_combination -(v 2) * hns'
  have hpi : HasFDerivAt (fun x i ↦ ![N₀ x / D x, N₁ x / D x, N₂ x / D x] i)
      (ContinuousLinearMap.pi fun i : Fin 3 ↦
        ∑ j : Fin 3, (su2ToSO3 g : Matrix (Fin 3) (Fin 3) ℝ) i j •
          EuclideanSpace.proj (𝕜 := ℝ) j) x₀ :=
    hasFDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact hq0
      · exact hq1
      · exact hq2
  have hrat : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![N₀ x / D x, N₁ x / D x, N₂ x / D x])
      (su2TangentCLM g) x₀ := by
    refine ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x₀
      hpi).congr_fderiv ?_
    ext v i
    simp [su2TangentCLM]
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 3) | 0 < x 2} :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2)
  have hev : (fun x : EuclideanSpace ℝ (Fin 3) ↦
        if hx : 0 < x 2 then poincareChart (gSL • poincareOfChart x hx) else 0) =ᶠ[nhds x₀]
      fun x : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![N₀ x / D x, N₁ x / D x, N₂ x / D x] := by
    refine Filter.Eventually.mono (hopen.mem_nhds (by simp [x₀] : (0 : ℝ) < x₀ 2)) fun x hx ↦ ?_
    simp only [hx, ↓reduceDIte]
    have hD_eq : ‖gSL 1 0 * (poincareOfChart x hx).1.fst + gSL 1 1‖ ^ 2 +
        ‖gSL 1 0‖ ^ 2 * (poincareOfChart x hx).height ^ 2 = D x := by
      simp [poincareOfChart, hg10, hg11, Complex.sq_norm, Complex.normSq_apply, D, wr, wi]
      ring
    ext i
    fin_cases i
    · rw [show (poincareChart (gSL • poincareOfChart x hx)).ofLp ⟨0, by decide⟩ =
          (gSL • poincareOfChart x hx).1.fst.re from rfl, smul_fst, hD_eq, Complex.div_ofReal_re]
      simp [← Complex.ofReal_pow, poincareOfChart, hg00, hg01, hg10, hg11, N₀, ur, ui, wr, wi]
      ring
    · rw [show (poincareChart (gSL • poincareOfChart x hx)).ofLp ⟨1, by decide⟩ =
          (gSL • poincareOfChart x hx).1.fst.im from rfl, smul_fst, hD_eq, Complex.div_ofReal_im]
      simp [← Complex.ofReal_pow, poincareOfChart, hg00, hg01, hg10, hg11, N₁, ur, ui, wr, wi]
      ring
    · rw [show (poincareChart (gSL • poincareOfChart x hx)).ofLp ⟨2, by decide⟩ =
          (gSL • poincareOfChart x hx).height from rfl, smul_height, hD_eq]
      simp [poincareOfChart, N₂]
  exact hrat.congr_of_eventuallyEq hev

/-! ### Iwasawa decomposition `g = borelSL2 (g • quatOrigin) * su2Factor g` on `SL(2, ℂ)` -/

private lemma borelSL2_inv_mul_mem_su2 (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (((borelSL2 (g • quatOrigin))⁻¹ * g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [← smul_quatOrigin_eq_iff, mul_smul, inv_smul_eq_iff, borelSL2_smul_quatOrigin]

/-- Unitary `SU(2)` factor in the Iwasawa decomposition `g = borelSL2 (g • quatOrigin) * k`. -/
noncomputable def su2Factor (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨(((borelSL2 (g • quatOrigin))⁻¹ * g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ), borelSL2_inv_mul_mem_su2 g⟩

/-- Image of `su2Factor g` inside `SL(2, ℂ)`. -/
@[simp, grind =] theorem toSL_su2Factor (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    Matrix.specialUnitaryGroup.toSL (su2Factor g) = (borelSL2 (g • quatOrigin))⁻¹ * g :=
  Subtype.ext (Matrix.specialUnitaryGroup.coe_toSL (su2Factor g))

/-- Explicit Iwasawa factorization `borelSL2 (g • quatOrigin) * toSL (su2Factor g) = g`. -/
@[grind =] theorem borelSL2_mul_su2Factor (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    borelSL2 (g • quatOrigin) * Matrix.specialUnitaryGroup.toSL (su2Factor g) = g := by
  rw [toSL_su2Factor, mul_inv_cancel_left]

/-- Uniqueness of the Iwasawa decomposition `g = borelSL2 p * toSL k`. -/
theorem iwasawa_unique {g : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    {p : PoincareHalfSpace ℂ} {k : Matrix.specialUnitaryGroup (Fin 2) ℂ}
    (hg : g = borelSL2 p * Matrix.specialUnitaryGroup.toSL k) :
    p = g • quatOrigin ∧ k = su2Factor g := by
  have hk : Matrix.specialUnitaryGroup.toSL k • quatOrigin = quatOrigin :=
    smul_quatOrigin_eq_iff.mpr (by rw [Matrix.specialUnitaryGroup.coe_toSL]; exact k.2)
  have hp : p = g • quatOrigin := by rw [hg, mul_smul, hk, borelSL2_smul_quatOrigin]
  refine ⟨hp, Matrix.specialUnitaryGroup.toSL_injective ?_⟩
  rw [toSL_su2Factor, ← hp]
  exact eq_inv_mul_of_mul_eq hg.symm

@[simp, grind =] theorem borelSL2_quatOrigin : borelSL2 quatOrigin = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem su2Factor_one : su2Factor 1 = 1 :=
  Matrix.specialUnitaryGroup.toSL_injective <| by simp

@[simp, grind =] theorem su2Factor_borelSL2 (p : PoincareHalfSpace ℂ) :
    su2Factor (borelSL2 p) = 1 :=
  Matrix.specialUnitaryGroup.toSL_injective <| by simp

@[simp, grind =] theorem su2Factor_toSL (k : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    su2Factor (Matrix.specialUnitaryGroup.toSL k) = k :=
  (iwasawa_unique (p := quatOrigin) (k := k) (by simp)).2.symm

@[simp, grind =] theorem su2Factor_neg (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (su2Factor (-g) : Matrix (Fin 2) (Fin 2) ℂ) = -(su2Factor g : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [← Matrix.specialUnitaryGroup.coe_toSL, ← Matrix.specialUnitaryGroup.coe_toSL,
    toSL_su2Factor, toSL_su2Factor, neg_smul, mul_neg, Matrix.SpecialLinearGroup.coe_neg]

/-- Conjugating element `kUnit` mapped into `SU(2)`: `![![0, I], ![I, 0]]`. -/
noncomputable def su2KUnit : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  Quaternion.unitaryEquivSpecialUnitaryGroup
    ⟨⟨0, 0, 0, 1⟩, by
      rw [Quaternion.mem_unitary_iff_normSq_eq_one, Quaternion.normSq_def']
      norm_num⟩

theorem coe_su2KUnit :
    (su2KUnit : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of ![![0, Complex.I], ![Complex.I, 0]] := by
  rw [su2KUnit, Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply,
    Quaternion.toComplexMatrix_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem su2Automorphy_borelSL2_quatOrigin (p : PoincareHalfSpace ℂ) :
    su2Automorphy (borelSL2 p) quatOrigin = 1 := by
  apply Subtype.ext
  rw [coe_su2Automorphy_eq_matrixOf]
  simp only [borelSL2_apply_one_zero, borelSL2_apply_one_one, quatOrigin_fst, quatOrigin_height,
    mul_zero, zero_add, norm_zero, zero_pow two_ne_zero, zero_mul, add_zero, star_zero, neg_zero]
  have hpos : 0 < Real.sqrt p.height := Real.sqrt_pos.mpr p.height_pos
  have hnorm : ‖(1 / (Real.sqrt p.height : ℂ))‖ = (Real.sqrt p.height)⁻¹ := by
    simp [Complex.norm_real, Real.norm_of_nonneg hpos.le]
  rw [hnorm, Real.sqrt_sq (by positivity), inv_inv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.conj_ofReal, hpos.ne']

/-- Relation between the Iwasawa `SU(2)` factor and the quaternionic `SU(2)` cocycle at
`quatOrigin`: `su2Factor g = su2KUnit * su2Automorphy g quatOrigin * su2KUnit⁻¹`. -/
theorem su2Factor_eq_conj_su2Automorphy (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    su2Factor g = su2KUnit * su2Automorphy g quatOrigin * su2KUnit⁻¹ := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.det_coe; rwa [Matrix.det_fin_two] at h
  let R : ℝ := Real.sqrt (‖g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2)
  have hR_pos : 0 < R := by
    simpa [R, normSq_quatAutomorphy] using
      Real.sqrt_pos.mpr (normSq_quatAutomorphy_pos g quatOrigin)
  have hR_real : R ^ 2 = Complex.normSq (g 1 1) + Complex.normSq (g 1 0) := by
    rw [Real.sq_sqrt (by positivity), Complex.sq_norm, Complex.sq_norm]
  have hR_sq : (R : ℂ) ^ 2 = g 1 1 * star (g 1 1) + g 1 0 * star (g 1 0) := by
    rw [← Complex.ofReal_pow, hR_real, Complex.ofReal_add, Complex.star_def,
      Complex.mul_conj, Complex.mul_conj]
  have hp_h : Real.sqrt (g • quatOrigin).height = R⁻¹ := by
    rw [smul_height, quatOrigin_fst, quatOrigin_height, mul_zero, zero_add, one_pow, mul_one,
      Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
  have hp_z : (g • quatOrigin).1.fst =
      (g 0 1 * star (g 1 1) + g 0 0 * star (g 1 0)) / ((R : ℂ) ^ 2) := by
    simp only [smul_fst, quatOrigin_fst, quatOrigin_height, mul_zero, zero_add, one_pow, mul_one,
      Complex.ofReal_one]
    rw [Complex.sq_norm, Complex.sq_norm, ← hR_real, Complex.ofReal_pow]
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  have hK : (Matrix.specialUnitaryGroup.toSL
        (su2KUnit * su2Automorphy g quatOrigin * su2KUnit⁻¹) :
      Matrix (Fin 2) (Fin 2) ℂ) =
      (R : ℂ)⁻¹ • Matrix.of ![![star (g 1 1), -star (g 1 0)], ![g 1 0, g 1 1]] := by
    rw [map_mul, map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.specialUnitaryGroup.coe_toSL, Matrix.specialUnitaryGroup.coe_toSL,
      coe_su2KUnit, Matrix.adjugate_fin_two, coe_su2Automorphy_eq_matrixOf]
    simp only [quatOrigin_fst, quatOrigin_height, mul_zero, zero_add, one_pow, mul_one]
    ext a b; fin_cases a <;> fin_cases b <;>
      (simp [R, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul,
        Complex.ofReal_inv]; ring_nf; rw [Complex.I_sq]; ring)
  refine (iwasawa_unique (g := g) (p := g • quatOrigin)
    (k := su2KUnit * su2Automorphy g quatOrigin * su2KUnit⁻¹) ?_).2.symm
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, coe_borelSL2, hK, hp_h, hp_z]
  simp only [Complex.star_def] at hR_sq ⊢
  fin_cases i <;> fin_cases j <;>
    simp [Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_inv] <;>
    field_simp [hRc]
  · linear_combination g 0 0 * hR_sq + starRingEnd ℂ (g 1 1) * hdet
  · linear_combination g 0 1 * hR_sq - starRingEnd ℂ (g 1 0) * hdet

/-- Automorphy-factor characterization of `su2Factor (g * borelSL2 p)`:
`su2Factor (g * borelSL2 p) = su2KUnit * su2Automorphy g p * su2KUnit⁻¹`. -/
theorem su2Factor_mul_borelSL2 (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (p : PoincareHalfSpace ℂ) :
    su2Factor (g * borelSL2 p) = su2KUnit * su2Automorphy g p * su2KUnit⁻¹ := by
  rw [su2Factor_eq_conj_su2Automorphy, su2Automorphy_mul, borelSL2_smul_quatOrigin,
    su2Automorphy_borelSL2_quatOrigin, mul_one]

/-- Left-multiplicative cocycle law for the Iwasawa `SU(2)` factor:
`su2Factor (g₁ * g₂) = su2Factor (g₁ * borelSL2 (g₂ • quatOrigin)) * su2Factor g₂`. -/
theorem su2Factor_mul (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    su2Factor (g₁ * g₂) = su2Factor (g₁ * borelSL2 (g₂ • quatOrigin)) * su2Factor g₂ := by
  refine (iwasawa_unique (g := g₁ * g₂) (p := (g₁ * g₂) • quatOrigin)
    (k := su2Factor (g₁ * borelSL2 (g₂ • quatOrigin)) * su2Factor g₂) ?_).2.symm
  have hp : (g₁ * borelSL2 (g₂ • quatOrigin)) • quatOrigin = (g₁ * g₂) • quatOrigin := by
    rw [mul_smul, mul_smul, borelSL2_smul_quatOrigin]
  calc g₁ * g₂ = g₁ * (borelSL2 (g₂ • quatOrigin) *
        Matrix.specialUnitaryGroup.toSL (su2Factor g₂)) := by rw [borelSL2_mul_su2Factor]
    _ = (g₁ * borelSL2 (g₂ • quatOrigin)) * Matrix.specialUnitaryGroup.toSL (su2Factor g₂) := by
        rw [mul_assoc]
    _ = (borelSL2 ((g₁ * borelSL2 (g₂ • quatOrigin)) • quatOrigin) *
          Matrix.specialUnitaryGroup.toSL (su2Factor (g₁ * borelSL2 (g₂ • quatOrigin)))) *
          Matrix.specialUnitaryGroup.toSL (su2Factor g₂) := by rw [borelSL2_mul_su2Factor]
    _ = borelSL2 ((g₁ * g₂) • quatOrigin) * Matrix.specialUnitaryGroup.toSL
          (su2Factor (g₁ * borelSL2 (g₂ • quatOrigin)) * su2Factor g₂) := by
        rw [hp, mul_assoc, map_mul]

/-- Right `SU(2)` equivariance of the Iwasawa `SU(2)` factor:
`su2Factor (g * toSL k) = su2Factor g * k`. -/
theorem su2Factor_mul_toSL (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (k : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    su2Factor (g * Matrix.specialUnitaryGroup.toSL k) = su2Factor g * k := by
  refine (iwasawa_unique (g := g * Matrix.specialUnitaryGroup.toSL k) (p := g • quatOrigin)
    (k := su2Factor g * k) ?_).2.symm
  rw [map_mul, ← mul_assoc, borelSL2_mul_su2Factor]

end HyperbolicGeometry.UpperHalfSpace

end
