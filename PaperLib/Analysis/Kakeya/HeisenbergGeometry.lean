module

public import PaperLib.Analysis.Kakeya.BasicExt

import PaperLib.Geometry.Convex.OrthogonalGroup
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Complex Kakeya Heisenberg Hypersurface Geometry, Tube Family, and Rado Determinant Bound

This module develops the geometric and multilinear prerequisites for the three-dimensional complex
Heisenberg counterexample to the convex-Wolff Kakeya bound:
1. the quadratic hypersurface $H \subset \mathbb{C}^3$ with its transitive $U(2, 1)$ symmetry and
   $S^1$-pencil of complex lines through every point;
2. the Heisenberg hypersurface $S \subset \mathbb{C}^3$ ruled by complex lines, the associated
   $\delta^{-4}$-family of unit-length complex $\delta$-tubes in $\mathbb{C}^3$, its $O(\delta)$
   union volume, and its $\Omega(\delta^{-1})$ typical multiplicity;
3. the coefficient maps $A_0, A_1, A_2 : \mathbb{R}^4 \to \mathbb{R}^4$ and a uniform positive
   lower bound on $\max_k |\det [A_{k_i}^\top U e_i]|$ over $O(4)$ via Rado's linear transversal
   theorem.

## Main declarations

- **Quadratic hypersurface $H$ and $U(2, 1)$ symmetry**:
  `MeasureTheory.heisenbergSphereH`, `MeasureTheory.heisenbergSphereH_def`,
  `MeasureTheory.mem_heisenbergSphereH_iff`, `MeasureTheory.heisenbergLineThroughOne`,
  `MeasureTheory.heisenbergLineThroughOne_mem_heisenbergSphereH`,
  `MeasureTheory.IsPreservingHermitianTwoOne`, `MeasureTheory.isPreservingHermitianTwoOne_def`,
  `MeasureTheory.isPreservingHermitianTwoOne_iff`, `MeasureTheory.IsPreservingHermitianTwoOne.id`,
  `MeasureTheory.IsPreservingHermitianTwoOne.comp`,
  `MeasureTheory.IsPreservingHermitianTwoOne.symm`,
  `MeasureTheory.IsPreservingHermitianTwoOne.heisenbergSphereH_mapsTo`,
  `MeasureTheory.exists_isPreservingHermitianTwoOne_apply_one_zero_zero`,
  `MeasureTheory.exists_complexLine_subset_heisenbergSphereH_through`.
- **Heisenberg hypersurface $S$ and $\delta^{-4}$-tube family**:
  `MeasureTheory.heisenbergHypersurfaceS`, `MeasureTheory.heisenbergHypersurfaceS_def`,
  `MeasureTheory.mem_heisenbergHypersurfaceS_iff`, `MeasureTheory.heisenbergComplexLine`,
  `MeasureTheory.heisenbergComplexLine_mem_heisenbergHypersurfaceS`,
  `MeasureTheory.heisenbergTube`, `MeasureTheory.heisenbergTubeFamily`,
  `MeasureTheory.volume_real_unionTubeSet_heisenbergTubeFamily_le`,
  `MeasureTheory.heisenberg_typicalMultiplicity_ge`.
- **Uniform $O(4)$ determinant bound**:
  `MeasureTheory.heisenbergCoeffMap`, `MeasureTheory.heisenbergMatrix`,
  `MeasureTheory.heisenbergRowMap`, `MeasureTheory.exists_uniform_det_heisenbergCoeffMap`.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Quadratic hypersurface `H ⊂ ℂ³` and `U(2, 1)` symmetry -/

section HermitianTwoOne

/-- The quadratic hypersurface
`H = {z ∈ ℂ³ | ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 - ‖z 2‖ ^ 2 = 1}`. -/
def heisenbergSphereH : Set (EuclideanSpace ℂ (Fin 3)) :=
  {z | ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 - ‖z 2‖ ^ 2 = 1}

lemma heisenbergSphereH_def :
    heisenbergSphereH = {z : EuclideanSpace ℂ (Fin 3) | ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 - ‖z 2‖ ^ 2 = 1} :=
  rfl

@[simp, grind =]
lemma mem_heisenbergSphereH_iff {z : EuclideanSpace ℂ (Fin 3)} :
    z ∈ heisenbergSphereH ↔ ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 - ‖z 2‖ ^ 2 = 1 := Iff.rfl

/-- Complex affine line `w ↦ (1, w, α * w)` through `(1, 0, 0)` parameterized by `α : ℂ`. -/
noncomputable def heisenbergLineThroughOne (α w : ℂ) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![1, w, α * w]

lemma heisenbergLineThroughOne_def (α w : ℂ) :
    heisenbergLineThroughOne α w = WithLp.toLp 2 ![1, w, α * w] := rfl

@[simp] lemma heisenbergLineThroughOne_apply (α w : ℂ) (i : Fin 3) :
    heisenbergLineThroughOne α w i = ![1, w, α * w] i := rfl

/-- When `‖α‖ = 1`, the complex line `w ↦ (1, w, α * w)` lies completely inside
`MeasureTheory.heisenbergSphereH`. -/
theorem heisenbergLineThroughOne_mem_heisenbergSphereH {α : ℂ} (hα : ‖α‖ = 1) (w : ℂ) :
    heisenbergLineThroughOne α w ∈ heisenbergSphereH := by
  rw [mem_heisenbergSphereH_iff]
  simp only [heisenbergLineThroughOne_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, norm_one, one_pow, norm_mul, hα, one_mul]; ring

/-- Predicate asserting that a `ℂ`-linear automorphism of `EuclideanSpace ℂ (Fin 3)` preserves the
Hermitian signature `(2, 1)` quadratic form `‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 - ‖z 2‖ ^ 2`. -/
def IsPreservingHermitianTwoOne (L : EuclideanSpace ℂ (Fin 3) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) :
    Prop :=
  ∀ z : EuclideanSpace ℂ (Fin 3),
    ‖L z 0‖ ^ 2 + ‖L z 1‖ ^ 2 - ‖L z 2‖ ^ 2 = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 - ‖z 2‖ ^ 2

lemma isPreservingHermitianTwoOne_def
    (L : EuclideanSpace ℂ (Fin 3) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) :
    IsPreservingHermitianTwoOne L = ∀ z : EuclideanSpace ℂ (Fin 3),
      ‖L z 0‖ ^ 2 + ‖L z 1‖ ^ 2 - ‖L z 2‖ ^ 2 = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 - ‖z 2‖ ^ 2 := rfl

@[simp, grind =]
lemma isPreservingHermitianTwoOne_iff
    {L : EuclideanSpace ℂ (Fin 3) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 3)} :
    IsPreservingHermitianTwoOne L ↔ ∀ z : EuclideanSpace ℂ (Fin 3),
      ‖L z 0‖ ^ 2 + ‖L z 1‖ ^ 2 - ‖L z 2‖ ^ 2 = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 - ‖z 2‖ ^ 2 := Iff.rfl

namespace IsPreservingHermitianTwoOne

/-- The identity equivalence preserves the Hermitian `(2, 1)` form. -/
lemma id : IsPreservingHermitianTwoOne (LinearEquiv.refl ℂ (EuclideanSpace ℂ (Fin 3))) :=
  fun _ ↦ rfl

/-- Composition of Hermitian `(2, 1)`-preserving equivalences preserves the form. -/
lemma comp {L₁ L₂ : EuclideanSpace ℂ (Fin 3) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 3)}
    (hL₁ : IsPreservingHermitianTwoOne L₁) (hL₂ : IsPreservingHermitianTwoOne L₂) :
    IsPreservingHermitianTwoOne (L₁.trans L₂) := fun z ↦ by
  simp only [LinearEquiv.trans_apply]; exact (hL₂ (L₁ z)).trans (hL₁ z)

/-- The inverse of a Hermitian `(2, 1)`-preserving equivalence preserves the form. -/
lemma symm {L : EuclideanSpace ℂ (Fin 3) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 3)}
    (hL : IsPreservingHermitianTwoOne L) : IsPreservingHermitianTwoOne L.symm := fun z ↦ by
  have h := hL (L.symm z); rw [L.apply_symm_apply] at h; exact h.symm

/-- Every `U(2, 1)` linear equivalence maps `MeasureTheory.heisenbergSphereH` into itself. -/
lemma heisenbergSphereH_mapsTo {L : EuclideanSpace ℂ (Fin 3) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 3)}
    (hL : IsPreservingHermitianTwoOne L) : Set.MapsTo L heisenbergSphereH heisenbergSphereH :=
  fun z hz ↦ by rw [mem_heisenbergSphereH_iff] at hz ⊢; rw [hL z, hz]

end IsPreservingHermitianTwoOne

private lemma complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private noncomputable def u21Boost (r s : ℝ) (hrs : r ^ 2 - s ^ 2 = 1) :
    EuclideanSpace ℂ (Fin 3) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 3) where
  toFun z := WithLp.toLp 2
    fun | 0 => (r : ℂ) * z 0 + (s : ℂ) * z 2 | 1 => z 1 | 2 => (s : ℂ) * z 0 + (r : ℂ) * z 2
  invFun z := WithLp.toLp 2
    fun | 0 => (r : ℂ) * z 0 - (s : ℂ) * z 2 | 1 => z 1 | 2 => -(s : ℂ) * z 0 + (r : ℂ) * z 2
  map_add' _ _ := by ext i; fin_cases i <;> dsimp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> dsimp <;> ring
  left_inv z := by
    have hcs : (r : ℂ) ^ 2 - (s : ℂ) ^ 2 = 1 := by exact_mod_cast hrs
    ext i; fin_cases i <;> dsimp
    · linear_combination (z 0) * hcs
    · linear_combination (z 2) * hcs
  right_inv z := by
    have hcs : (r : ℂ) ^ 2 - (s : ℂ) ^ 2 = 1 := by exact_mod_cast hrs
    ext i; fin_cases i <;> dsimp
    · linear_combination (z 0) * hcs
    · linear_combination (z 2) * hcs

private lemma u21Boost_isPreserving {r s : ℝ} (hrs : r ^ 2 - s ^ 2 = 1) :
    IsPreservingHermitianTwoOne (u21Boost r s hrs) := fun z ↦ by
  change ‖(r : ℂ) * z 0 + (s : ℂ) * z 2‖ ^ 2 + ‖z 1‖ ^ 2 -
      ‖(s : ℂ) * z 0 + (r : ℂ) * z 2‖ ^ 2 = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 - ‖z 2‖ ^ 2
  simp only [complex_norm_sq_eq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  have hdiff : (r * (z 0).re + s * (z 2).re) ^ 2 + (r * (z 0).im + s * (z 2).im) ^ 2 -
      ((s * (z 0).re + r * (z 2).re) ^ 2 + (s * (z 0).im + r * (z 2).im) ^ 2) =
      (r ^ 2 - s ^ 2) * ((z 0).re ^ 2 + (z 0).im ^ 2 - ((z 2).re ^ 2 + (z 2).im ^ 2)) := by ring
  rw [add_sub_right_comm, hdiff, hrs, one_mul]; ring

private noncomputable def u21UnitaryRotate (a b ζ : ℂ) (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1)
    (hζ : ‖ζ‖ = 1) : EuclideanSpace ℂ (Fin 3) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 3) where
  toFun z := WithLp.toLp 2
    fun | 0 => a * z 0 - star b * z 1 | 1 => b * z 0 + star a * z 1 | 2 => ζ * z 2
  invFun z := WithLp.toLp 2
    fun | 0 => star a * z 0 + star b * z 1 | 1 => -b * z 0 + a * z 1 | 2 => star ζ * z 2
  map_add' _ _ := by ext i; fin_cases i <;> dsimp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> dsimp <;> ring
  left_inv z := by
    have hab' : a * starRingEnd ℂ a + b * starRingEnd ℂ b = 1 := by
      rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_add, hab, Complex.ofReal_one]
    have hζ' : starRingEnd ℂ ζ * ζ = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ, one_pow, Complex.ofReal_one]
    ext i; fin_cases i <;> dsimp
    · linear_combination (z 0) * hab'
    · linear_combination (z 1) * hab'
    · rw [← mul_assoc, hζ', one_mul]
  right_inv z := by
    have hab' : a * starRingEnd ℂ a + b * starRingEnd ℂ b = 1 := by
      rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_add, hab, Complex.ofReal_one]
    have hζ' : ζ * starRingEnd ℂ ζ = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ, one_pow, Complex.ofReal_one]
    ext i; fin_cases i <;> dsimp
    · linear_combination (z 0) * hab'
    · linear_combination (z 1) * hab'
    · rw [← mul_assoc, hζ', one_mul]

private lemma u21UnitaryRotate_isPreserving {a b ζ : ℂ} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1)
    (hζ : ‖ζ‖ = 1) : IsPreservingHermitianTwoOne (u21UnitaryRotate a b ζ hab hζ) := fun z ↦ by
  change ‖a * z 0 - star b * z 1‖ ^ 2 + ‖b * z 0 + star a * z 1‖ ^ 2 - ‖ζ * z 2‖ ^ 2 =
    ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 - ‖z 2‖ ^ 2
  rw [show ‖ζ * z 2‖ ^ 2 = ‖z 2‖ ^ 2 by rw [norm_mul, hζ, one_mul]]
  simp only [complex_norm_sq_eq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  have hid : (a.re * (z 0).re - a.im * (z 0).im - (b.re * (z 1).re - -b.im * (z 1).im)) ^ 2 +
      (a.re * (z 0).im + a.im * (z 0).re - (b.re * (z 1).im + -b.im * (z 1).re)) ^ 2 +
      ((b.re * (z 0).re - b.im * (z 0).im + (a.re * (z 1).re - -a.im * (z 1).im)) ^ 2 +
      (b.re * (z 0).im + b.im * (z 0).re + (a.re * (z 1).im + -a.im * (z 1).re)) ^ 2) =
      (a.re ^ 2 + a.im ^ 2 + (b.re ^ 2 + b.im ^ 2)) *
        ((z 0).re ^ 2 + (z 0).im ^ 2 + ((z 1).re ^ 2 + (z 1).im ^ 2)) := by ring
  rw [hid, show a.re ^ 2 + a.im ^ 2 + (b.re ^ 2 + b.im ^ 2) = 1 from by
    simpa only [complex_norm_sq_eq] using hab, one_mul]

/-- Transitivity of `U(2, 1)` on `MeasureTheory.heisenbergSphereH`: every point `z ∈ H` is the
image of `(1, 0, 0)` under an explicit Hermitian `(2, 1)`-preserving linear equivalence. -/
theorem exists_isPreservingHermitianTwoOne_apply_one_zero_zero
    {z : EuclideanSpace ℂ (Fin 3)} (hz : z ∈ heisenbergSphereH) :
    ∃ L : EuclideanSpace ℂ (Fin 3) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 3),
      IsPreservingHermitianTwoOne L ∧ L (WithLp.toLp 2 ![1, 0, 0]) = z := by
  rw [mem_heisenbergSphereH_iff] at hz
  set s : ℝ := ‖z 2‖; set r : ℝ := √(‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)
  have hr2 : r ^ 2 = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith [sq_nonneg s])
  have hrs : r ^ 2 - s ^ 2 = 1 := by linarith
  set a : ℂ := z 0 / (r : ℂ); set b : ℂ := z 1 / (r : ℂ)
  have hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    simp only [a, b, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_pow]
    rw [← add_div, ← hr2, div_self (pow_ne_zero 2 hr_pos.ne')]
  let ζ : ℂ := if z 2 = 0 then 1 else z 2 / (s : ℂ)
  have hζ : ‖ζ‖ = 1 := by
    by_cases h0 : z 2 = 0
    · simp [ζ, h0]
    · simp only [ζ, h0, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), s]; exact div_self (norm_ne_zero_iff.mpr h0)
  let L := (u21Boost r s hrs).trans (u21UnitaryRotate a b ζ hab hζ)
  refine ⟨L, (u21Boost_isPreserving hrs).comp (u21UnitaryRotate_isPreserving hab hζ), ?_⟩
  ext i; fin_cases i
  · dsimp [L, u21Boost, u21UnitaryRotate, a]; simp only [mul_one, mul_zero, add_zero, sub_zero]
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')
  · dsimp [L, u21Boost, u21UnitaryRotate, b]; simp only [mul_one, mul_zero, add_zero]
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')
  · dsimp [L, u21Boost, u21UnitaryRotate, ζ]; simp only [mul_one, mul_zero, add_zero]
    by_cases h0 : z 2 = 0
    · simp [h0, s]
    · simp only [h0, ↓reduceIte, s]
      exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0))

/-- Every point `z ∈ MeasureTheory.heisenbergSphereH` carries an `S^1`-family of distinct complex
affine lines contained completely inside `MeasureTheory.heisenbergSphereH` and meeting pairwise
only at `z`. -/
theorem exists_complexLine_subset_heisenbergSphereH_through
    {z : EuclideanSpace ℂ (Fin 3)} (hz : z ∈ heisenbergSphereH) :
    ∃ f : ℂ → ℂ → EuclideanSpace ℂ (Fin 3),
      (∀ α : ℂ, ‖α‖ = 1 → ∀ w : ℂ, f α w ∈ heisenbergSphereH) ∧
      (∀ α : ℂ, f α 0 = z) ∧
      (∀ α : ℂ, ∃ v : EuclideanSpace ℂ (Fin 3), v ≠ 0 ∧ ∀ w : ℂ, f α w = z + w • v) ∧
      (∀ α₁ α₂ : ℂ, α₁ ≠ α₂ → ∀ w₁ w₂ : ℂ, f α₁ w₁ = f α₂ w₂ → w₁ = 0 ∧ w₂ = 0) := by
  obtain ⟨L, hL, hL0⟩ := exists_isPreservingHermitianTwoOne_apply_one_zero_zero hz
  refine ⟨fun α w ↦ L (heisenbergLineThroughOne α w),
    fun α hα w ↦ hL.heisenbergSphereH_mapsTo (heisenbergLineThroughOne_mem_heisenbergSphereH hα w),
    fun α ↦ by
      have h0 : heisenbergLineThroughOne α 0 = WithLp.toLp 2 ![1, 0, 0] := by
        ext i; fin_cases i <;> simp
      dsimp only; rw [h0, hL0],
    fun α ↦ ⟨L (WithLp.toLp 2 ![0, 1, α]), fun h0 ↦ by
      have hc := congrFun (congrArg WithLp.ofLp (L.injective (h0.trans (map_zero L).symm))) 1
      simp at hc, fun w ↦ by
      have hdecomp : heisenbergLineThroughOne α w =
          WithLp.toLp 2 ![1, 0, 0] + w • WithLp.toLp 2 ![0, 1, α] := by
        ext i; fin_cases i <;> simp [smul_eq_mul, mul_comm]
      dsimp only; rw [hdecomp, map_add, map_smul, hL0]⟩,
    fun α₁ α₂ hne w₁ w₂ heq ↦ ?_⟩
  have hlin := L.injective heq
  have hc1 := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 1) hlin
  have hc2 := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 2) hlin
  simp only [heisenbergLineThroughOne_apply, Matrix.cons_val_one, Matrix.cons_val] at hc1 hc2
  subst hc1
  have hw := (mul_eq_zero.mp (by linear_combination hc2 : (α₁ - α₂) * w₁ = 0)).resolve_left
    (sub_ne_zero.mpr hne)
  exact ⟨hw, hw⟩

end HermitianTwoOne

/-! ### 2. Heisenberg hypersurface `S ⊂ ℂ³` and `δ⁻⁴`-tube family -/

section HeisenbergHypersurface

/-- The Heisenberg hypersurface `S = {z ∈ ℂ³ | (z 2).im = (z 0 * star (z 1)).im}`. -/
def heisenbergHypersurfaceS : Set (EuclideanSpace ℂ (Fin 3)) :=
  {z | (z 2).im = (z 0 * star (z 1)).im}

lemma heisenbergHypersurfaceS_def :
    heisenbergHypersurfaceS =
      {z : EuclideanSpace ℂ (Fin 3) | (z 2).im = (z 0 * star (z 1)).im} := rfl

@[simp, grind =]
lemma mem_heisenbergHypersurfaceS_iff {z : EuclideanSpace ℂ (Fin 3)} :
    z ∈ heisenbergHypersurfaceS ↔ (z 2).im = (z 0 * star (z 1)).im := Iff.rfl

/-- Complex affine line `w ↦ (w, r * w + (β₁ + I * β₂), (β₁ - I * β₂) * w + s)` lying on
`MeasureTheory.heisenbergHypersurfaceS`. -/
noncomputable def heisenbergComplexLine (r β₁ β₂ s : ℝ) (w : ℂ) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![w, (r : ℂ) * w + ((β₁ : ℂ) + Complex.I * (β₂ : ℂ)),
    ((β₁ : ℂ) - Complex.I * (β₂ : ℂ)) * w + (s : ℂ)]

lemma heisenbergComplexLine_def (r β₁ β₂ s : ℝ) (w : ℂ) :
    heisenbergComplexLine r β₁ β₂ s w =
      WithLp.toLp 2 ![w, (r : ℂ) * w + ((β₁ : ℂ) + Complex.I * (β₂ : ℂ)),
        ((β₁ : ℂ) - Complex.I * (β₂ : ℂ)) * w + (s : ℂ)] := rfl

@[simp] lemma heisenbergComplexLine_apply (r β₁ β₂ s : ℝ) (w : ℂ) (i : Fin 3) :
    heisenbergComplexLine r β₁ β₂ s w i =
      ![w, (r : ℂ) * w + ((β₁ : ℂ) + Complex.I * (β₂ : ℂ)),
        ((β₁ : ℂ) - Complex.I * (β₂ : ℂ)) * w + (s : ℂ)] i := rfl

/-- Every point on `MeasureTheory.heisenbergComplexLine` belongs to
`MeasureTheory.heisenbergHypersurfaceS`. -/
theorem heisenbergComplexLine_mem_heisenbergHypersurfaceS (r β₁ β₂ s : ℝ) (w : ℂ) :
    heisenbergComplexLine r β₁ β₂ s w ∈ heisenbergHypersurfaceS := by
  rw [mem_heisenbergHypersurfaceS_iff]
  simp only [heisenbergComplexLine_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Complex.add_im, Complex.ofReal_im, add_zero, Complex.star_def, map_add,
    map_mul, Complex.conj_ofReal, Complex.conj_I]
  have hreal : (w * ((r : ℂ) * starRingEnd ℂ w)).im = 0 := by
    rw [← mul_assoc, mul_comm w (r : ℂ), mul_assoc, Complex.mul_conj,
      ← Complex.ofReal_mul, Complex.ofReal_im]
  rw [mul_add, Complex.add_im, hreal, zero_add, mul_comm w _]; ring_nf

private lemma rawDir_norm_sq (r β₁ β₂ : ℝ) :
    ‖WithLp.toLp 2 ![(1 : ℂ), (r : ℂ), (β₁ : ℂ) - Complex.I * (β₂ : ℂ)]‖ ^ 2 =
      1 + r ^ 2 + β₁ ^ 2 + β₂ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    complex_norm_sq_eq, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.mul_im]
  ring

private lemma one_le_norm_rawDir (r β₁ β₂ : ℝ) :
    1 ≤ ‖WithLp.toLp 2 ![(1 : ℂ), (r : ℂ), (β₁ : ℂ) - Complex.I * (β₂ : ℂ)]‖ := by
  have hsq : 1 ≤ ‖WithLp.toLp 2 ![(1 : ℂ), (r : ℂ), (β₁ : ℂ) - Complex.I * (β₂ : ℂ)]‖ ^ 2 := by
    rw [rawDir_norm_sq]; linarith [sq_nonneg r, sq_nonneg β₁, sq_nonneg β₂]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℂ), (r : ℂ), (β₁ : ℂ) - Complex.I * (β₂ : ℂ)])]

/-- Unit-length complex `δ`-tube around `MeasureTheory.heisenbergComplexLine r β₁ β₂ s` centered
at `(0, β₁ + I * β₂, s)` along the normalized direction `(1, r, β₁ - I * β₂)`. -/
noncomputable def heisenbergTube (δ r β₁ β₂ s : ℝ) (hδ : 0 < δ) : ComplexTube 3 where
  center := WithLp.toLp 2 ![0, (β₁ : ℂ) + Complex.I * (β₂ : ℂ), (s : ℂ)]
  dir := (‖WithLp.toLp 2 ![(1 : ℂ), (r : ℂ), (β₁ : ℂ) - Complex.I * (β₂ : ℂ)]‖⁻¹ : ℝ) •
    WithLp.toLp 2 ![(1 : ℂ), (r : ℂ), (β₁ : ℂ) - Complex.I * (β₂ : ℂ)]
  radius := δ
  length := 1
  norm_dir := by
    have hpos : 0 < ‖WithLp.toLp 2 ![(1 : ℂ), (r : ℂ), (β₁ : ℂ) - Complex.I * (β₂ : ℂ)]‖ :=
      lt_of_lt_of_le one_pos (one_le_norm_rawDir r β₁ β₂)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  radius_pos := hδ
  length_pos := one_pos

@[simp] lemma heisenbergTube_center (δ r β₁ β₂ s : ℝ) (hδ : 0 < δ) :
    (heisenbergTube δ r β₁ β₂ s hδ).center =
      WithLp.toLp 2 ![0, (β₁ : ℂ) + Complex.I * (β₂ : ℂ), (s : ℂ)] := rfl

@[simp] lemma heisenbergTube_radius (δ r β₁ β₂ s : ℝ) (hδ : 0 < δ) :
    (heisenbergTube δ r β₁ β₂ s hδ).radius = δ := rfl

@[simp] lemma heisenbergTube_length (δ r β₁ β₂ s : ℝ) (hδ : 0 < δ) :
    (heisenbergTube δ r β₁ β₂ s hδ).length = 1 := rfl

/-- Formula for the normalized direction vector of `MeasureTheory.heisenbergTube`. -/
lemma heisenbergTube_dir_eq (δ r β₁ β₂ s : ℝ) (hδ : 0 < δ) :
    (heisenbergTube δ r β₁ β₂ s hδ).dir =
      (‖WithLp.toLp 2 ![(1 : ℂ), (r : ℂ), (β₁ : ℂ) - Complex.I * (β₂ : ℂ)]‖⁻¹ : ℝ) •
        WithLp.toLp 2 ![(1 : ℂ), (r : ℂ), (β₁ : ℂ) - Complex.I * (β₂ : ℂ)] := rfl

private lemma heisenbergComplexLine_eq_center_add (r β₁ β₂ s : ℝ) (w : ℂ) :
    heisenbergComplexLine r β₁ β₂ s w =
      WithLp.toLp 2 ![0, (β₁ : ℂ) + Complex.I * (β₂ : ℂ), (s : ℂ)] +
        w • WithLp.toLp 2 ![(1 : ℂ), (r : ℂ), (β₁ : ℂ) - Complex.I * (β₂ : ℂ)] := by
  ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring

/-- Points on `MeasureTheory.heisenbergComplexLine` with `‖w‖ ≤ 1 / 4` lie in
`MeasureTheory.heisenbergTube`. -/
lemma heisenbergComplexLine_mem_heisenbergTube {δ r β₁ β₂ s : ℝ} (hδ : 0 < δ)
    (hr : r ∈ Set.Icc (0 : ℝ) (1 / 4)) (hβ₁ : β₁ ∈ Set.Icc (0 : ℝ) (1 / 4))
    (hβ₂ : β₂ ∈ Set.Icc (0 : ℝ) (1 / 4)) {w : ℂ} (hw : ‖w‖ ≤ 1 / 4) :
    heisenbergComplexLine r β₁ β₂ s w ∈ (heisenbergTube δ r β₁ β₂ s hδ).toSet := by
  rw [ComplexTube.mem_toSet_iff, heisenbergTube_center, heisenbergTube_radius,
    heisenbergTube_length, heisenbergComplexLine_eq_center_add, add_sub_cancel_left]
  set v : EuclideanSpace ℂ (Fin 3) :=
    WithLp.toLp 2 ![(1 : ℂ), (r : ℂ), (β₁ : ℂ) - Complex.I * (β₂ : ℂ)]
  have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le one_pos (one_le_norm_rawDir r β₁ β₂)
  have hv_le : ‖v‖ ≤ 2 := by
    have hsq : ‖v‖ ^ 2 ≤ 4 := by
      rw [show ‖v‖ ^ 2 = 1 + r ^ 2 + β₁ ^ 2 + β₂ ^ 2 from rawDir_norm_sq r β₁ β₂]
      nlinarith [hr.1, hr.2, hβ₁.1, hβ₁.2, hβ₂.1, hβ₂.2]
    nlinarith [norm_nonneg v]
  have hdir : (heisenbergTube δ r β₁ β₂ s hδ).dir = (‖v‖⁻¹ : ℝ) • v :=
    heisenbergTube_dir_eq δ r β₁ β₂ s hδ
  have hinner : ⟪(heisenbergTube δ r β₁ β₂ s hδ).dir, w • v⟫_ℂ = (‖v‖ : ℂ) * w := by
    have hne : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
    have hvv : ⟪v, v⟫_ℂ = (‖v‖ : ℂ) * (‖v‖ : ℂ) := by
      simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, sq]
    rw [hdir, ← algebraMap_smul ℂ ‖v‖⁻¹, Complex.coe_algebraMap, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, hvv, Complex.ofReal_inv, mul_comm w, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ hne, one_mul, mul_comm]
  have hsmul : ((‖v‖ : ℂ) * w) • (heisenbergTube δ r β₁ β₂ s hδ).dir = w • v := by
    rw [hdir, ← algebraMap_smul ℂ ‖v‖⁻¹, Complex.coe_algebraMap, smul_smul, Complex.ofReal_inv,
      mul_assoc, mul_comm w, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hv_pos.ne'),
      one_mul]
  rw [hinner, hsmul, sub_self, norm_zero, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hv_pos.le]
  exact ⟨hδ.le, by nlinarith [norm_nonneg w]⟩

/-- Injectivity of the Heisenberg tube grid parameterization on
`(Fin 4 → Fin (⌊1 / (4 * δ)⌋₊ + 1))`. -/
lemma heisenbergTube_grid_injective (δ : ℝ) (hδ : 0 < δ) :
    Function.Injective fun k : Fin 4 → Fin (⌊1 / (4 * δ)⌋₊ + 1) ↦
      heisenbergTube δ ((k 0 : ℝ) * δ) ((k 1 : ℝ) * δ)
        ((k 2 : ℝ) * δ) ((k 3 : ℝ) * δ) hδ := by
  intro k k' heq
  have hc1 := congrArg (fun T : ComplexTube 3 ↦ T.center 1) heq
  have hc2 := congrArg (fun T : ComplexTube 3 ↦ T.center 2) heq
  simp only [heisenbergTube_center, PiLp.toLp_apply, Matrix.cons_val_one,
    Matrix.cons_val] at hc1 hc2
  have h1 : k 1 = k' 1 := Fin.ext <| Nat.cast_injective <|
    mul_right_cancel₀ hδ.ne' (by simpa using congrArg Complex.re hc1)
  have h2 : k 2 = k' 2 := Fin.ext <| Nat.cast_injective <|
    mul_right_cancel₀ hδ.ne' (by simpa using congrArg Complex.im hc1)
  have h3 : k 3 = k' 3 := Fin.ext <| Nat.cast_injective <|
    mul_right_cancel₀ hδ.ne' (by simpa using congrArg Complex.re hc2)
  have hd0 := congrArg (fun T : ComplexTube 3 ↦ (T.dir 0).re) heq
  have hd1 := congrArg (fun T : ComplexTube 3 ↦ (T.dir 1).re) heq
  simp only [heisenbergTube_dir_eq, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_one, mul_zero,
    sub_zero] at hd0 hd1
  have hnorm_ne : ‖WithLp.toLp 2 ![(1 : ℂ), ((k 0 : ℝ) * δ : ℂ),
      ((k 1 : ℝ) * δ : ℂ) - Complex.I * ((k 2 : ℝ) * δ : ℂ)]‖⁻¹ ≠ 0 := by
    simp only [← Complex.ofReal_mul]
    exact inv_ne_zero (lt_of_lt_of_le one_pos
      (one_le_norm_rawDir ((k 0 : ℝ) * δ) ((k 1 : ℝ) * δ) ((k 2 : ℝ) * δ))).ne'
  rw [← hd0] at hd1; simp only [← Complex.ofReal_mul] at hd1 hnorm_ne
  have h0 : k 0 = k' 0 :=
    Fin.ext (Nat.cast_injective (mul_right_cancel₀ hδ.ne' (mul_left_cancel₀ hnorm_ne hd1)))
  funext i; fin_cases i <;> assumption

/-- The `δ⁻⁴`-parameter Heisenberg family of unit-length complex `δ`-tubes in `ℂ³` over grid
parameters `(r, β₁, β₂, s) ∈ (δ ℤ)⁴ ∩ [0, 1 / 4]⁴`. -/
noncomputable def heisenbergTubeFamily (δ : ℝ) (hδ : 0 < δ) : Finset (ComplexTube 3) :=
  Finset.univ.map ⟨fun k : Fin 4 → Fin (⌊1 / (4 * δ)⌋₊ + 1) ↦
    heisenbergTube δ ((k 0 : ℝ) * δ) ((k 1 : ℝ) * δ) ((k 2 : ℝ) * δ) ((k 3 : ℝ) * δ) hδ,
    heisenbergTube_grid_injective δ hδ⟩

private lemma grid_coord_mem_Icc {δ : ℝ} (hδ : 0 < δ) (j : Fin (⌊1 / (4 * δ)⌋₊ + 1)) :
    (j : ℝ) * δ ∈ Set.Icc (0 : ℝ) (1 / 4) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hδ.le, ?_⟩
  have hj : (j : ℝ) ≤ ⌊1 / (4 * δ)⌋₊ := Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)
  have hle : (⌊1 / (4 * δ)⌋₊ : ℝ) ≤ 1 / (4 * δ) := Nat.floor_le (by positivity)
  calc (j : ℝ) * δ ≤ (1 / (4 * δ)) * δ := mul_le_mul_of_nonneg_right (hj.trans hle) hδ.le
    _ = 1 / 4 := by field_simp [hδ.ne']

lemma mem_heisenbergTubeFamily_iff {δ : ℝ} {hδ : 0 < δ} {T : ComplexTube 3} :
    T ∈ heisenbergTubeFamily δ hδ ↔
      ∃ k : Fin 4 → Fin (⌊1 / (4 * δ)⌋₊ + 1),
        heisenbergTube δ ((k 0 : ℝ) * δ) ((k 1 : ℝ) * δ) ((k 2 : ℝ) * δ)
          ((k 3 : ℝ) * δ) hδ = T := by simp [heisenbergTubeFamily]

lemma card_heisenbergTubeFamily (δ : ℝ) (hδ : 0 < δ) :
    (heisenbergTubeFamily δ hδ).card = (⌊1 / (4 * δ)⌋₊ + 1) ^ 4 := by simp [heisenbergTubeFamily]

lemma heisenbergTubeFamily_nonempty (δ : ℝ) (hδ : 0 < δ) :
    (heisenbergTubeFamily δ hδ).Nonempty := by
  rw [← Finset.card_pos, card_heisenbergTubeFamily]; positivity

lemma heisenbergTubeFamily_radius_length {δ : ℝ} {hδ : 0 < δ} {T : ComplexTube 3}
    (hT : T ∈ heisenbergTubeFamily δ hδ) : T.radius = δ ∧ T.length = 1 := by
  obtain ⟨k, rfl⟩ := mem_heisenbergTubeFamily_iff.mp hT
  exact ⟨heisenbergTube_radius _ _ _ _ _ _, heisenbergTube_length _ _ _ _ _ _⟩

/-- Every point `z` in the union of `MeasureTheory.heisenbergTubeFamily δ hδ` (`0 < δ ≤ 1`) lies
in `Metric.closedBall 0 2` and within vertical `4 * δ`-distance of
`MeasureTheory.heisenbergHypersurfaceS`. -/
theorem unionTubeSet_heisenbergTubeFamily_subset {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {z : EuclideanSpace ℂ (Fin 3)}
    (hz : z ∈ unionTubeSet (heisenbergTubeFamily δ hδ) ComplexTube.toSet) :
    z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin 3)) 2 ∧
      |(z 2).im - (z 0 * star (z 1)).im| ≤ 4 * δ := by
  rw [mem_unionTubeSet_iff] at hz; obtain ⟨T, hT, hzT⟩ := hz
  obtain ⟨k, rfl⟩ := mem_heisenbergTubeFamily_iff.mp hT
  set r := (k 0 : ℝ) * δ; set β₁ := (k 1 : ℝ) * δ; set β₂ := (k 2 : ℝ) * δ; set s := (k 3 : ℝ) * δ
  have hβ₁ := grid_coord_mem_Icc hδ (k 1); have hβ₂ := grid_coord_mem_Icc hδ (k 2)
  have hs := grid_coord_mem_Icc hδ (k 3); set T₀ := heisenbergTube δ r β₁ β₂ s hδ
  have hc_norm : ‖T₀.center‖ ≤ 1 / 2 := by
    have hsq : ‖T₀.center‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [T₀, heisenbergTube_center, Fin.sum_univ_three, PiLp.toLp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, complex_norm_sq_eq,
        Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im]
      nlinarith [hβ₁.1, hβ₁.2, hβ₂.1, hβ₂.2, hs.1, hs.2]
    nlinarith [norm_nonneg T₀.center]
  have hz_ball := T₀.toSet_subset_closedBall hzT
  rw [Metric.mem_closedBall, dist_eq_norm, heisenbergTube_radius, heisenbergTube_length] at hz_ball
  have hz_norm : ‖z‖ ≤ 2 := by
    have hsqrt : √(δ ^ 2 + (1 / 2 : ℝ) ^ 2) ≤ 3 / 2 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    calc ‖z‖ = ‖(z - T₀.center) + T₀.center‖ := by abel_nf
      _ ≤ ‖z - T₀.center‖ + ‖T₀.center‖ := norm_add_le _ _
      _ ≤ 3 / 2 + 1 / 2 := add_le_add (hz_ball.trans hsqrt) hc_norm
      _ = 2 := by norm_num
  have hz1_norm : ‖z 1‖ ≤ 2 := (PiLp.norm_apply_le z 1).trans hz_norm
  rw [ComplexTube.mem_toSet_iff, heisenbergTube_radius, heisenbergTube_length] at hzT
  set α : ℂ := ⟪T₀.dir, z - T₀.center⟫_ℂ
  set v : EuclideanSpace ℂ (Fin 3) :=
    WithLp.toLp 2 ![(1 : ℂ), (r : ℂ), (β₁ : ℂ) - Complex.I * (β₂ : ℂ)]
  have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le one_pos (one_le_norm_rawDir r β₁ β₂)
  set w₀ : ℂ := α / (‖v‖ : ℂ); set z' := heisenbergComplexLine r β₁ β₂ s w₀
  have hz'_eq : z' = T₀.center + α • T₀.dir := by
    change heisenbergComplexLine r β₁ β₂ s w₀ = _
    rw [heisenbergComplexLine_eq_center_add, heisenbergTube_center, heisenbergTube_dir_eq,
      ← algebraMap_smul ℂ ‖v‖⁻¹, Complex.coe_algebraMap, smul_smul, Complex.ofReal_inv]
    dsimp only [w₀]; rw [div_eq_mul_inv, mul_comm α]
  have hη_norm : ‖z - z'‖ ≤ δ := by rw [hz'_eq, sub_add_eq_sub_sub]; exact hzT.1
  have hz'0_norm : ‖z' 0‖ ≤ 1 / 2 := by
    have hw₀ : ‖w₀‖ ≤ 1 / 2 := by
      have hα : ‖α‖ ≤ 1 / 2 := hzT.2
      dsimp only [w₀]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hv_pos.le]
      exact (div_le_iff₀ hv_pos).mpr (by nlinarith [one_le_norm_rawDir r β₁ β₂, norm_nonneg α])
    simpa [z'] using hw₀
  have hz'_mem := mem_heisenbergHypersurfaceS_iff.mp
    (heisenbergComplexLine_mem_heisenbergHypersurfaceS r β₁ β₂ s w₀)
  have hdiff_id : (z 2).im - (z 0 * star (z 1)).im =
      (z 2 - z' 2).im - ((z 0 - z' 0) * star (z 1) + z' 0 * star (z 1 - z' 1)).im := by
    have hmul : z 0 * star (z 1) - z' 0 * star (z' 1) =
        (z 0 - z' 0) * star (z 1) + z' 0 * star (z 1 - z' 1) := by
      simp only [Complex.star_def, map_sub]; ring
    have him2 : (z 0 * star (z 1)).im - (z' 0 * star (z' 1)).im =
        ((z 0 - z' 0) * star (z 1) + z' 0 * star (z 1 - z' 1)).im := by rw [← Complex.sub_im, hmul]
    linarith [show (z 2).im - (z' 2).im = (z 2 - z' 2).im from (Complex.sub_im _ _).symm, hz'_mem]
  have hη0 : ‖z 0 - z' 0‖ ≤ δ := (PiLp.norm_apply_le (z - z') 0).trans hη_norm
  have hη1 : ‖z 1 - z' 1‖ ≤ δ := (PiLp.norm_apply_le (z - z') 1).trans hη_norm
  have hη2 : ‖z 2 - z' 2‖ ≤ δ := (PiLp.norm_apply_le (z - z') 2).trans hη_norm
  refine ⟨mem_closedBall_zero_iff.mpr hz_norm, ?_⟩
  rw [hdiff_id]
  calc |(z 2 - z' 2).im - ((z 0 - z' 0) * star (z 1) + z' 0 * star (z 1 - z' 1)).im|
      ≤ ‖z 2 - z' 2‖ + ‖(z 0 - z' 0) * star (z 1) + z' 0 * star (z 1 - z' 1)‖ :=
        (abs_sub _ _).trans (add_le_add (Complex.abs_im_le_norm _) (Complex.abs_im_le_norm _))
    _ ≤ ‖z 2 - z' 2‖ + (‖z 0 - z' 0‖ * ‖z 1‖ + ‖z' 0‖ * ‖z 1 - z' 1‖) := by
        gcongr; exact (norm_add_le _ _).trans_eq
          (by simp only [norm_mul, Complex.star_def, Complex.norm_conj])
    _ ≤ δ + (δ * 2 + (1 / 2) * δ) := by gcongr
    _ ≤ 4 * δ := by linarith

private lemma complexEuclideanEquivReal_three_apply (z : EuclideanSpace ℂ (Fin 3)) :
    complexEuclideanEquivReal 3 z 0 = (z 0).re ∧
    complexEuclideanEquivReal 3 z 1 = (z 0).im ∧
    complexEuclideanEquivReal 3 z 2 = (z 1).re ∧
    complexEuclideanEquivReal 3 z 3 = (z 1).im ∧
    complexEuclideanEquivReal 3 z 4 = (z 2).re ∧
    complexEuclideanEquivReal 3 z 5 = (z 2).im := by
  rw [complexEuclideanEquivReal_def]
  have h0 := TauCeti.complexEuclideanRealLinearIsometryEquiv_apply_re z 0
  have h1 := TauCeti.complexEuclideanRealLinearIsometryEquiv_apply_im z 0
  have h2 := TauCeti.complexEuclideanRealLinearIsometryEquiv_apply_re z 1
  have h3 := TauCeti.complexEuclideanRealLinearIsometryEquiv_apply_im z 1
  have h4 := TauCeti.complexEuclideanRealLinearIsometryEquiv_apply_re z 2
  have h5 := TauCeti.complexEuclideanRealLinearIsometryEquiv_apply_im z 2
  rw [show Fin.cast (Nat.mul_comm 3 2)
    (finProdFinEquiv ((0 : Fin 3), (0 : Fin 2))) = 0 from by decide] at h0
  rw [show Fin.cast (Nat.mul_comm 3 2)
    (finProdFinEquiv ((0 : Fin 3), (1 : Fin 2))) = 1 from by decide] at h1
  rw [show Fin.cast (Nat.mul_comm 3 2)
    (finProdFinEquiv ((1 : Fin 3), (0 : Fin 2))) = 2 from by decide] at h2
  rw [show Fin.cast (Nat.mul_comm 3 2)
    (finProdFinEquiv ((1 : Fin 3), (1 : Fin 2))) = 3 from by decide] at h3
  rw [show Fin.cast (Nat.mul_comm 3 2)
    (finProdFinEquiv ((2 : Fin 3), (0 : Fin 2))) = 4 from by decide] at h4
  rw [show Fin.cast (Nat.mul_comm 3 2)
    (finProdFinEquiv ((2 : Fin 3), (1 : Fin 2))) = 5 from by decide] at h5
  exact ⟨h0, h1, h2, h3, h4, h5⟩

/-- The union of the `δ⁻⁴`-family `MeasureTheory.heisenbergTubeFamily δ hδ` has `6`-dimensional real
Lebesgue volume `O(δ)` (explicitly `≤ 8192 * δ`). -/
theorem volume_real_unionTubeSet_heisenbergTubeFamily_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    volume.real (unionTubeSet (heisenbergTubeFamily δ hδ) ComplexTube.toSet) ≤ 8192 * δ := by
  let Ψ := ((complexEuclideanEquivReal 3).toHomeomorph.toMeasurableEquiv).trans
    (((MeasurableEquiv.toLp 2 (Fin 6 → ℝ)).symm).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 6 ↦ ℝ) 5))
  have hΨ_mp : MeasurePreserving Ψ :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 6 ↦ ℝ) 5).comp
      ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 6)).comp
        (measurePreserving_complexEuclideanEquivReal 3))
  let g : (Fin 5 → ℝ) → ℝ := fun y ↦ y 1 * y 2 - y 0 * y 3
  let B : Set (ℝ × (Fin 5 → ℝ)) :=
    {p | (∀ j : Fin 5, p.2 j ∈ Set.Icc (-2 : ℝ) 2) ∧ p.1 ∈ Set.Icc (g p.2 - 4 * δ) (g p.2 + 4 * δ)}
  have hB_meas : MeasurableSet B := by
    have hg : Continuous g := by fun_prop
    have h1 : MeasurableSet {p : ℝ × (Fin 5 → ℝ) | ∀ j : Fin 5, p.2 j ∈ Set.Icc (-2 : ℝ) 2} := by
      rw [show {p : ℝ × (Fin 5 → ℝ) | ∀ j : Fin 5, p.2 j ∈ Set.Icc (-2 : ℝ) 2} =
          ⋂ j : Fin 5, ((fun p : ℝ × (Fin 5 → ℝ) ↦ p.2 j) ⁻¹' Set.Icc (-2 : ℝ) 2) by ext; simp]
      exact MeasurableSet.iInter fun j ↦
        measurableSet_Icc.preimage ((continuous_apply j).comp continuous_snd).measurable
    have h2 : MeasurableSet {p : ℝ × (Fin 5 → ℝ) | |p.1 - g p.2| ≤ 4 * δ} :=
      (isClosed_le (continuous_fst.sub (hg.comp continuous_snd)).abs continuous_const).measurableSet
    rw [show B = {p | ∀ j : Fin 5, p.2 j ∈ Set.Icc (-2 : ℝ) 2} ∩
        {p | |p.1 - g p.2| ≤ 4 * δ} by
      ext ⟨t, y⟩; simp only [B, Set.mem_inter_iff, Set.mem_ofPred_eq, abs_le, Set.mem_Icc]
      exact ⟨fun ⟨a, b⟩ ↦ ⟨a, by linarith, by linarith⟩,
        fun ⟨a, b⟩ ↦ ⟨a, by linarith, by linarith⟩⟩]
    exact h1.inter h2
  have hsub : unionTubeSet (heisenbergTubeFamily δ hδ) ComplexTube.toSet ⊆ Ψ ⁻¹' B := by
    intro z hz; obtain ⟨hz_ball, hz_slab⟩ := unionTubeSet_heisenbergTubeFamily_subset hδ hδ1 hz
    have hnorm_phi : ‖complexEuclideanEquivReal 3 z‖ ≤ 2 := by simpa using hz_ball
    obtain ⟨h0, h1, h2, h3, _, h5⟩ := complexEuclideanEquivReal_three_apply z
    have hΨ_snd (j : Fin 5) : (Ψ z).2 j = (complexEuclideanEquivReal 3 z).ofLp j.castSucc := by
      change Fin.removeNth 5 (complexEuclideanEquivReal 3 z).ofLp j = _
      rw [Fin.removeNth_apply]; have hlt : j.castSucc < 5 := j.isLt; simp [Fin.succAbove, hlt]
    have him_prod : (z 0 * star (z 1)).im = g (Ψ z).2 := by
      simp only [g, hΨ_snd, Fin.castSucc_zero, Fin.castSucc_one,
        show (2 : Fin 5).castSucc = 2 from rfl, show (3 : Fin 5).castSucc = 3 from rfl,
        h0, h1, h2, h3, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [hΨ_snd j, Set.mem_Icc, ← abs_le]
      exact (PiLp.norm_apply_le (complexEuclideanEquivReal 3 z) j.castSucc).trans hnorm_phi
    · rw [show (Ψ z).1 = (z 2).im from h5, ← him_prod, Set.mem_Icc]
      rw [abs_le] at hz_slab; exact ⟨by linarith, by linarith⟩
  have hvol_B : volume B ≤ ENNReal.ofReal (8192 * δ) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hB_meas]
    have hslice (y : Fin 5 → ℝ) :
        volume {t : ℝ | (t, y) ∈ B} ≤ Set.indicator
          (Set.univ.pi fun _ : Fin 5 ↦ Set.Icc (-2 : ℝ) 2) (fun _ ↦ ENNReal.ofReal (8 * δ)) y := by
      by_cases hy : y ∈ Set.univ.pi fun _ : Fin 5 ↦ Set.Icc (-2 : ℝ) 2
      · rw [Set.indicator_of_mem hy]
        have hy' : ∀ j : Fin 5, y j ∈ Set.Icc (-2 : ℝ) 2 := fun j ↦ hy j (Set.mem_univ j)
        rw [show {t : ℝ | (t, y) ∈ B} = Set.Icc (g y - 4 * δ) (g y + 4 * δ) by
          ext t; simp only [B, Set.mem_ofPred_eq]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hy', h⟩⟩,
          Real.volume_Icc]
        exact le_of_eq (congrArg ENNReal.ofReal (by ring))
      · rw [Set.indicator_of_notMem hy, show {t : ℝ | (t, y) ∈ B} = ∅ by
          ext t; simp only [B, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          exact fun h _ ↦ absurd (fun j _ ↦ h j) hy, measure_empty]
    calc ∫⁻ y : Fin 5 → ℝ, volume {t : ℝ | (t, y) ∈ B}
        ≤ ∫⁻ y : Fin 5 → ℝ, Set.indicator (Set.univ.pi fun _ : Fin 5 ↦ Set.Icc (-2 : ℝ) 2)
            (fun _ ↦ ENNReal.ofReal (8 * δ)) y := lintegral_mono hslice
      _ = ENNReal.ofReal (8 * δ) * volume (Set.univ.pi fun _ : Fin 5 ↦ Set.Icc (-2 : ℝ) 2) := by
          rw [lintegral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc),
            lintegral_const, Measure.restrict_apply_univ]
      _ = ENNReal.ofReal (8192 * δ) := by
          rw [volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.volume_Icc,
            show (2 : ℝ) - -2 = 4 by norm_num, ← ENNReal.ofReal_pow (by norm_num),
            ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  rw [Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans
    ((hΨ_mp.measure_preimage hB_meas.nullMeasurableSet).symm ▸ hvol_B))).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Typical multiplicity lower bound `μ_typ ≥ c₀ * δ⁻¹` for
`MeasureTheory.heisenbergTubeFamily δ hδ` when `0 < δ ≤ 1 / 16`. -/
theorem heisenberg_typicalMultiplicity_ge :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (δ : ℝ) (hδ : 0 < δ), δ ≤ 1 / 16 →
      c₀ * δ⁻¹ ≤ typicalMultiplicity (heisenbergTubeFamily δ hδ) ComplexTube.toSet := by
  let v₄ : ℝ := volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
  have hv₄_pos : 0 < v₄ :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne'
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1).measure_lt_top.ne
  refine ⟨Real.pi * v₄ / (4 * 256 * 8192), by positivity, fun δ hδ hδ16 ↦ ?_⟩
  let 𝕋 := heisenbergTubeFamily δ hδ
  have hsum : ∑ T ∈ 𝕋, volume.real T.toSet = (𝕋.card : ℝ) * (Real.pi / 4 * δ ^ 4 * v₄) := by
    have hterm : ∀ T ∈ 𝕋, volume.real T.toSet = Real.pi / 4 * δ ^ 4 * v₄ := fun T hT ↦ by
      obtain ⟨hr, hl⟩ := heisenbergTubeFamily_radius_length hT
      rw [T.volume_real_toSet, hr, hl]; dsimp only [v₄]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcard : (1 / (256 : ℝ)) * δ ^ (-4 : ℝ) ≤ (𝕋.card : ℝ) := by
    have hfloor : 1 / (4 * δ) < ((⌊1 / (4 * δ)⌋₊ + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_floor_add_one (1 / (4 * δ))
    rw [card_heisenbergTubeFamily, Nat.cast_pow]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hfloor.le 4)
    rw [div_pow, one_pow, mul_pow, show (4 : ℝ) ^ (4 : ℕ) = 256 by norm_num,
      show δ ^ (-4 : ℝ) = (δ ^ (4 : ℕ))⁻¹ by rw [Real.rpow_neg hδ.le]; norm_cast]; ring_nf; rfl
  have hnum : Real.pi * v₄ / (4 * 256) ≤ ∑ T ∈ 𝕋, volume.real T.toSet := by
    rw [hsum]
    have hmul := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ Real.pi / 4 * δ ^ 4 * v₄)
    have hid : (1 / (256 : ℝ)) * δ ^ (-4 : ℝ) * (Real.pi / 4 * δ ^ 4 * v₄) =
        Real.pi * v₄ / (4 * 256) := by
      rw [show δ ^ (-4 : ℝ) = (δ ^ (4 : ℕ))⁻¹ by rw [Real.rpow_neg hδ.le]; norm_cast]
      field_simp [hδ.ne']
    linarith [hmul]
  have hunion_pos : 0 < volume.real (unionTubeSet 𝕋 ComplexTube.toSet) := by
    obtain ⟨T₀, hT₀⟩ := heisenbergTubeFamily_nonempty δ hδ
    exact ENNReal.toReal_pos (lt_of_lt_of_le T₀.volume_toSet_pos
      (measure_mono (subset_unionTubeSet hT₀))).ne'
      ((measure_biUnion_finset_le 𝕋 ComplexTube.toSet).trans_lt
        (ENNReal.sum_lt_top.mpr fun T _ ↦ T.volume_toSet_lt_top)).ne
  rw [typicalMultiplicity_def, le_div_iff₀ hunion_pos]
  calc Real.pi * v₄ / (4 * 256 * 8192) * δ⁻¹ * volume.real (unionTubeSet 𝕋 ComplexTube.toSet)
      ≤ Real.pi * v₄ / (4 * 256 * 8192) * δ⁻¹ * (8192 * δ) := by
        gcongr; exact volume_real_unionTubeSet_heisenbergTubeFamily_le hδ (hδ16.trans (by norm_num))
    _ = Real.pi * v₄ / (4 * 256) := by field_simp [hδ.ne']
    _ ≤ ∑ T ∈ 𝕋, volume.real T.toSet := hnum

end HeisenbergHypersurface

/-! ### 3. Rado transversal and uniform `O(4)` determinant lower bound -/

section RadoDeterminant

/-- The three `4 × 4` coefficient maps `A₀, A₁, A₂ : ℝ⁴ →ₗ[ℝ] ℝ⁴` governing the `(z₁, z₂)`
block of `MeasureTheory.heisenbergComplexLine` as a function of `(r, β₁, β₂, s)`:
`A₀(r, β₁, β₂, s) = (β₁, β₂, s, 0)`, `A₁(r, β₁, β₂, s) = (r, 0, β₁, -β₂)`, and
`A₂(r, β₁, β₂, s) = (0, r, β₂, β₁)`. -/
noncomputable def heisenbergCoeffMap (k : Fin 3) :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  match k with
  | 0 => { toFun := fun x ↦ WithLp.toLp 2 ![x 1, x 2, x 3, 0]
           map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
           map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [smul_eq_mul] }
  | 1 => { toFun := fun x ↦ WithLp.toLp 2 ![x 0, 0, x 1, -x 2]
           map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [add_comm]
           map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [smul_eq_mul] }
  | 2 => { toFun := fun x ↦ WithLp.toLp 2 ![0, x 0, x 2, x 1]
           map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
           map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [smul_eq_mul] }

lemma heisenbergCoeffMap_zero (x : EuclideanSpace ℝ (Fin 4)) :
    heisenbergCoeffMap 0 x = WithLp.toLp 2 ![x 1, x 2, x 3, 0] := rfl

lemma heisenbergCoeffMap_one (x : EuclideanSpace ℝ (Fin 4)) :
    heisenbergCoeffMap 1 x = WithLp.toLp 2 ![x 0, 0, x 1, -x 2] := rfl

lemma heisenbergCoeffMap_two (x : EuclideanSpace ℝ (Fin 4)) :
    heisenbergCoeffMap 2 x = WithLp.toLp 2 ![0, x 0, x 2, x 1] := rfl

/-- Each Heisenberg coefficient map `MeasureTheory.heisenbergCoeffMap k` is `1`-Lipschitz. -/
lemma heisenbergCoeffMap_norm_le (k : Fin 3) (x : EuclideanSpace ℝ (Fin 4)) :
    ‖heisenbergCoeffMap k x‖ ≤ ‖x‖ := by
  have hsq : ‖heisenbergCoeffMap k x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    fin_cases k <;> dsimp
    · rw [heisenbergCoeffMap_zero, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_four]; linarith [sq_nonneg (x 0)]
    · rw [heisenbergCoeffMap_one, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_four]; linarith [sq_nonneg (x 3)]
    · rw [heisenbergCoeffMap_two, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_four]; linarith [sq_nonneg (x 3)]
  nlinarith [norm_nonneg (heisenbergCoeffMap k x), norm_nonneg x]

private lemma rado_transversal_aux {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (v : Fin 4 → Fin 3 → E) :
    ∀ (N : ℕ) (T : Fin 4 → Finset (Fin 3)),
      (∑ i, (T i).card = N) → (∀ i, (T i).Nonempty) →
      (∀ S : Finset (Fin 4), S.card ≤
        Module.finrank ℝ ↥(⨆ i ∈ S, Submodule.span ℝ (v i '' (T i : Set (Fin 3))))) →
      ∃ k : Fin 4 → Fin 3, LinearIndependent ℝ (fun i ↦ v i (k i)) := by
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro T hN hne hRado
    let V (U : Fin 4 → Finset (Fin 3)) (S : Finset (Fin 4)) : Submodule ℝ E :=
      ⨆ i ∈ S, Submodule.span ℝ (v i '' (U i : Set (Fin 3)))
    by_cases hsing : ∀ i : Fin 4, (T i).card ≤ 1
    · have hchoose : ∀ i : Fin 4, ∃ k, T i = {k} := fun i ↦ by
        rcases Finset.card_le_one_iff_subset_singleton.mp (hsing i) with ⟨k, hk⟩
        obtain ⟨k₀, hk₀⟩ := hne i
        have hkeq : k₀ = k := Finset.mem_singleton.mp (hk hk₀); subst hkeq
        exact ⟨k₀, Finset.Subset.antisymm hk (Finset.singleton_subset_iff.mpr hk₀)⟩
      choose k hk using hchoose; refine ⟨k, linearIndependent_iff_card_le_finrank_span.mpr ?_⟩
      have hsup : V T Finset.univ = Submodule.span ℝ (Set.range fun i : Fin 4 ↦ v i (k i)) := by
        refine le_antisymm (iSup₂_le fun i _ ↦ ?_) (Submodule.span_le.mpr ?_)
        · rw [hk i, Finset.coe_singleton, Set.image_singleton]
          exact Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨i, rfl⟩)
        · rintro _ ⟨i, rfl⟩
          exact SetLike.mem_coe.mpr (le_biSup (fun j ↦ Submodule.span ℝ (v j '' ↑(T j)))
            (Finset.mem_univ i) (Submodule.subset_span (by rw [hk i]; simp)))
      have h4 := hRado Finset.univ
      change (Finset.univ : Finset (Fin 4)).card ≤ Module.finrank ℝ ↥(V T Finset.univ) at h4
      rw [hsup] at h4; simpa [Set.finrank] using h4
    · push Not at hsing; obtain ⟨i₀, hi₀⟩ := hsing
      obtain ⟨k₁, hk₁, k₂, hk₂, hk12⟩ := Finset.one_lt_card.mp hi₀
      let T₁ := Function.update T i₀ ((T i₀).erase k₁)
      let T₂ := Function.update T i₀ ((T i₀).erase k₂)
      have hne_del : ∀ {U : Fin 4 → Finset (Fin 3)} {a b : Fin 3},
          a ∈ T i₀ → b ∈ T i₀ → b ≠ a → U = Function.update T i₀ ((T i₀).erase b) →
          (∀ i, (U i).Nonempty) ∧ ∑ i, (U i).card < N := by
        intro U a b ha hb hab rfl
        refine ⟨fun i ↦ ?_, ?_⟩
        · by_cases hi : i = i₀
          · subst hi; simp only [Function.update_self]
            exact ⟨a, Finset.mem_erase.mpr ⟨hab.symm, ha⟩⟩
          · simp [hi, hne i]
        · rw [← hN]; refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
          · by_cases hi : i = i₀
            · subst hi; simp [Finset.card_erase_le]
            · simp [hi]
          · simp only [Function.update_self]; exact Finset.card_erase_lt_of_mem hb
      obtain ⟨hne₁, hlt₁⟩ := hne_del hk₂ hk₁ hk12 rfl
      obtain ⟨hne₂, hlt₂⟩ := hne_del hk₁ hk₂ hk12.symm rfl
      by_cases hR₁ : ∀ S : Finset (Fin 4), S.card ≤ Module.finrank ℝ ↥(V T₁ S)
      · exact ih _ hlt₁ T₁ rfl hne₁ hR₁
      · by_cases hR₂ : ∀ S : Finset (Fin 4), S.card ≤ Module.finrank ℝ ↥(V T₂ S)
        · exact ih _ hlt₂ T₂ rfl hne₂ hR₂
        · push Not at hR₁ hR₂; obtain ⟨S₁', hS₁'⟩ := hR₁; obtain ⟨S₂', hS₂'⟩ := hR₂
          have hmem_i₀ : ∀ {U : Fin 4 → Finset (Fin 3)} {S' : Finset (Fin 4)},
              (∀ i ≠ i₀, U i = T i) → Module.finrank ℝ ↥(V U S') < S'.card →
              i₀ ∈ S' := by
            intro U S' hU hS; by_contra hnot
            have heq : V U S' = V T S' := iSup_congr fun i ↦ iSup_congr fun hi ↦ by
              rw [hU i (fun h ↦ hnot (h ▸ hi))]
            linarith [hRado S', heq ▸ hS]
          have hi₀_mem₁ := hmem_i₀ (fun i hi ↦ by simp [T₁, hi]) hS₁'
          have hi₀_mem₂ := hmem_i₀ (fun i hi ↦ by simp [T₂, hi]) hS₂'
          let S₁ := S₁'.erase i₀; let S₂ := S₂'.erase i₀
          let W₁ := V T₁ S₁'; let W₂ := V T₂ S₂'
          have hc₁ := (Finset.card_erase_add_one hi₀_mem₁).symm
          have hc₂ := (Finset.card_erase_add_one hi₀_mem₂).symm
          have hW₁_le : Module.finrank ℝ ↥W₁ ≤ S₁.card := by
            rw [hc₁] at hS₁'; exact Nat.lt_succ_iff.mp hS₁'
          have hW₂_le : Module.finrank ℝ ↥W₂ ≤ S₂.card := by
            rw [hc₂] at hS₂'; exact Nat.lt_succ_iff.mp hS₂'
          have hsup_ge : (S₁ ∪ S₂).card + 1 ≤ Module.finrank ℝ ↥(W₁ ⊔ W₂) := by
            have hle : V T (insert i₀ (S₁ ∪ S₂)) ≤ W₁ ⊔ W₂ := iSup₂_le fun i hi ↦ by
              rcases Finset.mem_insert.mp hi with rfl | hmem
              · have hunion :
                    (T i : Set (Fin 3)) = (T₁ i : Set (Fin 3)) ∪ (T₂ i : Set (Fin 3)) := by
                  ext k; simp only [T₁, T₂, Function.update_self, Finset.coe_erase, Set.mem_union,
                    Set.mem_sdiff, Set.mem_singleton_iff]
                  exact ⟨fun hk ↦ if h : k = k₁ then Or.inr ⟨hk, h ▸ hk12⟩ else Or.inl ⟨hk, h⟩,
                    fun h ↦ h.elim And.left And.left⟩
                rw [hunion, Set.image_union, Submodule.span_union]
                exact sup_le
                  (le_sup_of_le_left
                    (le_biSup (fun j ↦ Submodule.span ℝ (v j '' ↑(T₁ j))) hi₀_mem₁))
                  (le_sup_of_le_right
                    (le_biSup (fun j ↦ Submodule.span ℝ (v j '' ↑(T₂ j))) hi₀_mem₂))
              · rcases Finset.mem_union.mp hmem with h1 | h2
                · rw [show T i = T₁ i by simp [T₁, (Finset.mem_erase.mp h1).1]]
                  exact le_sup_of_le_left (le_biSup (fun j ↦ Submodule.span ℝ (v j '' ↑(T₁ j)))
                    (Finset.erase_subset _ _ h1))
                · rw [show T i = T₂ i by simp [T₂, (Finset.mem_erase.mp h2).1]]
                  exact le_sup_of_le_right (le_biSup (fun j ↦ Submodule.span ℝ (v j '' ↑(T₂ j)))
                    (Finset.erase_subset _ _ h2))
            calc (S₁ ∪ S₂).card + 1 = (insert i₀ (S₁ ∪ S₂)).card :=
                  (Finset.card_insert_of_notMem (by simp [S₁, S₂])).symm
              _ ≤ Module.finrank ℝ ↥(V T (insert i₀ (S₁ ∪ S₂))) := hRado _
              _ ≤ Module.finrank ℝ ↥(W₁ ⊔ W₂) := Submodule.finrank_mono hle
          have hinf_ge : (S₁ ∩ S₂).card ≤ Module.finrank ℝ ↥(W₁ ⊓ W₂) := by
            have hle : V T (S₁ ∩ S₂) ≤ W₁ ⊓ W₂ := le_inf
              (iSup₂_le fun i hi ↦ by
                have h1 := (Finset.mem_inter.mp hi).1
                rw [show T i = T₁ i by simp [T₁, (Finset.mem_erase.mp h1).1]]
                exact le_biSup (fun j ↦ Submodule.span ℝ (v j '' ↑(T₁ j)))
                  (Finset.erase_subset _ _ h1))
              (iSup₂_le fun i hi ↦ by
                have h2 := (Finset.mem_inter.mp hi).2
                rw [show T i = T₂ i by simp [T₂, (Finset.mem_erase.mp h2).1]]
                exact le_biSup (fun j ↦ Submodule.span ℝ (v j '' ↑(T₂ j)))
                  (Finset.erase_subset _ _ h2))
            exact (hRado (S₁ ∩ S₂)).trans (Submodule.finrank_mono hle)
          have hsubmod := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
          have hcard_un := Finset.card_union_add_card_inter S₁ S₂
          omega

private lemma heisenbergCoeffMap_rado_condition
    (b : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))) (S : Finset (Fin 4)) :
    S.card ≤ Module.finrank ℝ ↥(⨆ i ∈ S, Submodule.span ℝ
      (Set.range fun k : Fin 3 ↦ (heisenbergCoeffMap k).adjoint (b i))) := by
  let V (i : Fin 4) := Submodule.span ℝ
    (Set.range fun k : Fin 3 ↦ (heisenbergCoeffMap k).adjoint (b i))
  change S.card ≤ Module.finrank ℝ ↥(⨆ i ∈ S, V i)
  have hinner_zero {W : Submodule ℝ (EuclideanSpace ℝ (Fin 4))} {x : EuclideanSpace ℝ (Fin 4)}
      (hx : x ∈ Wᗮ) {i : Fin 4} (hVi : V i ≤ W) (k : Fin 3) :
      ⟪heisenbergCoeffMap k x, b i⟫_ℝ = 0 := by
    rw [← LinearMap.adjoint_inner_right]
    exact Submodule.inner_left_of_mem_orthogonal (hVi (Submodule.subset_span ⟨k, rfl⟩)) hx
  have hV_dim (i : Fin 4) : 2 ≤ Module.finrank ℝ ↥(V i) := by
    let φ : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      { toFun := fun x ↦ WithLp.toLp 2 ![⟪heisenbergCoeffMap 0 x, b i⟫_ℝ,
          ⟪heisenbergCoeffMap 1 x, b i⟫_ℝ, ⟪heisenbergCoeffMap 2 x, b i⟫_ℝ]
        map_add' := fun x y ↦ by ext k; fin_cases k <;> simp [map_add, inner_add_left]
        map_smul' := fun c x ↦ by
          ext k; fin_cases k <;> simp [map_smul, real_inner_smul_left, smul_eq_mul] }
    have horth_le : (V i)ᗮ ≤ LinearMap.ker φ := fun x hx ↦ LinearMap.mem_ker.mpr <| by
      ext k; fin_cases k <;> exact hinner_zero hx le_rfl _
    suffices h : 2 ≤ Module.finrank ℝ ↥(LinearMap.range φ) by
      have h1 := LinearMap.finrank_range_add_finrank_ker φ
      have h2 := Submodule.finrank_add_finrank_orthogonal (V i)
      have h3 := Submodule.finrank_mono horth_le
      rw [finrank_euclideanSpace_fin] at h1 h2; omega
    let e := EuclideanSpace.basisFun (Fin 4) ℝ
    have h2d : ∀ {p q : EuclideanSpace ℝ (Fin 3)}, p ∈ LinearMap.range φ → q ∈ LinearMap.range φ →
        (p 0 * q 1 - p 1 * q 0 ≠ 0 ∨ p 1 * q 2 - p 2 * q 1 ≠ 0 ∨ p 0 * q 2 - p 2 * q 0 ≠ 0) →
        2 ≤ Module.finrank ℝ ↥(LinearMap.range φ) := by
      intro p q hp hq hdet
      have hli : LinearIndependent ℝ ![p, q] := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have hpair (a b : Fin 3) (hab : p a * q b - p b * q a ≠ 0) : ∀ j, c j = 0 := by
          have ha := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v a) hc
          have hb := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v b) hc
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
            PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at ha hb
          have hc0 : (p a * q b - p b * q a) * c 0 = 0 := by linear_combination q b * ha - q a * hb
          have hc1 : (p a * q b - p b * q a) * c 1 = 0 := by linear_combination -p b * ha + p a * hb
          intro j; fin_cases j
          · exact (mul_eq_zero.mp hc0).resolve_left hab
          · exact (mul_eq_zero.mp hc1).resolve_left hab
        rcases hdet with h | h | h
        · exact hpair 0 1 h
        · exact hpair 1 2 h
        · exact hpair 0 2 h
      have hsub : Submodule.span ℝ (Set.range ![p, q]) ≤ LinearMap.range φ :=
        Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; fin_cases j <;> assumption)
      simpa [finrank_span_eq_card hli] using Submodule.finrank_mono hsub
    have he1 : φ (e 1) = WithLp.toLp 2 ![b i 0, b i 2, b i 3] := by
      ext k; fin_cases k <;> simp [φ, heisenbergCoeffMap_zero, heisenbergCoeffMap_one,
        heisenbergCoeffMap_two, PiLp.inner_apply, Fin.sum_univ_four, e,
        EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    have he2 : φ (e 2) = WithLp.toLp 2 ![b i 1, -b i 3, b i 2] := by
      ext k; fin_cases k <;> simp [φ, heisenbergCoeffMap_zero, heisenbergCoeffMap_one,
        heisenbergCoeffMap_two, PiLp.inner_apply, Fin.sum_univ_four, e,
        EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    have he0 : φ (e 0) = WithLp.toLp 2 ![0, b i 0, b i 1] := by
      ext k; fin_cases k <;> simp [φ, heisenbergCoeffMap_zero, heisenbergCoeffMap_one,
        heisenbergCoeffMap_two, PiLp.inner_apply, Fin.sum_univ_four, e,
        EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    by_cases h23 : b i 2 ≠ 0 ∨ b i 3 ≠ 0
    · refine h2d ⟨e 1, rfl⟩ ⟨e 2, rfl⟩ (Or.inr (Or.inl ?_))
      rw [he1, he2]; simp only [Matrix.cons_val_one, Matrix.cons_val]
      intro h0
      exact h23.elim (fun h ↦ h (by nlinarith [sq_nonneg (b i 2), sq_nonneg (b i 3)]))
        (fun h ↦ h (by nlinarith [sq_nonneg (b i 2), sq_nonneg (b i 3)]))
    · push Not at h23
      have hsq : b i 0 ^ 2 + b i 1 ^ 2 = 1 := by
        have hn : ‖b i‖ ^ 2 = 1 := by rw [b.orthonormal.1 i, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at hn
        simpa [h23.1, h23.2, Real.norm_eq_abs] using hn
      by_cases hb0 : b i 0 = 0
      · have hb1 : b i 1 ≠ 0 := fun h1 ↦ by simp [hb0, h1] at hsq
        refine h2d ⟨e 0, rfl⟩ ⟨e 2, rfl⟩ (Or.inr (Or.inr ?_))
        rw [he0, he2]; simp [hb0, h23.1, h23.2, hb1]
      · refine h2d ⟨e 0, rfl⟩ ⟨e 1, rfl⟩ (Or.inl ?_)
        rw [he0, he1]; simp [h23.1, hb0]
  have hS_le : S.card ≤ 4 := (Finset.card_le_univ S).trans_eq (Fintype.card_fin 4)
  rcases Nat.lt_or_eq_of_le hS_le with hlt | h4
  · interval_cases hcard : S.card
    · exact Nat.zero_le _
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard; subst hi
      exact le_trans (by norm_num)
        ((hV_dim i).trans (Submodule.finrank_mono (le_biSup V (Finset.mem_singleton_self i))))
    · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      exact (hV_dim i).trans (Submodule.finrank_mono (le_biSup V hi))
    · by_contra hlt3; push Not at hlt3
      let W : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) := ⨆ i ∈ S, V i
      have hW_dim : Module.finrank ℝ ↥W ≤ 2 := Nat.lt_succ_iff.mp hlt3
      have hW_orth : 2 ≤ Module.finrank ℝ ↥Wᗮ := by
        have hsum := Submodule.finrank_add_finrank_orthogonal W
        rw [finrank_euclideanSpace_fin] at hsum; omega
      let proj3 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 3).toLinearMap
      let H₀ := LinearMap.ker proj3
      have hH₀_dim : 3 ≤ Module.finrank ℝ ↥H₀ := by
        have hker := LinearMap.finrank_range_add_finrank_ker proj3
        change Module.finrank ℝ ↥(LinearMap.range proj3) + Module.finrank ℝ ↥H₀ = _ at hker
        rw [finrank_euclideanSpace_fin] at hker
        have hrange : Module.finrank ℝ ↥(LinearMap.range proj3) ≤ 1 := by
          simpa using Submodule.finrank_le (LinearMap.range proj3)
        omega
      have hinter_pos : 0 < Module.finrank ℝ ↥(Wᗮ ⊓ H₀) := by
        have hsubmod := Submodule.finrank_sup_add_finrank_inf_eq Wᗮ H₀
        have hsup : Module.finrank ℝ ↥(Wᗮ ⊔ H₀) ≤ 4 := by
          simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (Wᗮ ⊔ H₀)
        omega
      obtain ⟨x, ⟨hxW, hxH₀⟩, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (fun hbot ↦ by rw [hbot, finrank_bot] at hinter_pos; omega : Wᗮ ⊓ H₀ ≠ ⊥)
      have hx3 : x 3 = 0 := LinearMap.mem_ker.mp hxH₀
      obtain ⟨m, hm⟩ : ∃ m : Fin 4, m ∉ S := by
        by_contra hall; push Not at hall
        rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ, Fintype.card_fin] at hcard; omega
      have hS_other : ∀ i : Fin 4, i ≠ m → i ∈ S := fun i him ↦ by
        by_contra hiS
        have hle := Finset.card_le_card (fun j hj ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ j,
          fun hj' ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj'
            rcases hj' with rfl | rfl <;> contradiction⟩ : S ⊆ Finset.univ \ {i, m})
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_pair him] at hle; omega
      have hA_col (k : Fin 3) : ∃ t : ℝ, heisenbergCoeffMap k x = t • b m := by
        refine ⟨⟪b m, heisenbergCoeffMap k x⟫_ℝ, (b.sum_repr' _).symm.trans ?_⟩
        refine Finset.sum_eq_single m (fun i _ him ↦ ?_) (fun hm' ↦ absurd (Finset.mem_univ m) hm')
        rw [real_inner_comm, hinner_zero hxW (le_biSup V (hS_other i him)) k, zero_smul]
      obtain ⟨c₁, hc₁⟩ := hA_col 1; obtain ⟨c₂, hc₂⟩ := hA_col 2
      by_cases hr0 : x 0 = 0
      · have h12 : x 1 ≠ 0 ∨ x 2 ≠ 0 := by
          by_contra h00; push Not at h00; apply hx0
          ext l; fin_cases l <;> simp [hr0, h00.1, h00.2, hx3]
        have horth12 : ⟪heisenbergCoeffMap 1 x, heisenbergCoeffMap 2 x⟫_ℝ = 0 := by
          rw [heisenbergCoeffMap_one, heisenbergCoeffMap_two, PiLp.inner_apply, Fin.sum_univ_four]
          simp [hr0]; ring
        rw [hc₁, hc₂, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
          b.orthonormal.1 m, one_pow, mul_one] at horth12
        rcases mul_eq_zero.mp horth12 with rfl | rfl
        · rw [zero_smul] at hc₁
          have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 2) hc₁
          have h2 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 3) hc₁
          simp only [heisenbergCoeffMap_one, PiLp.toLp_apply, Matrix.cons_val,
            PiLp.zero_apply] at h1 h2
          exact h12.elim (fun h ↦ h h1) (fun h ↦ h (neg_eq_zero.mp h2))
        · rw [zero_smul] at hc₂
          have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 3) hc₂
          have h2 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 2) hc₂
          simp only [heisenbergCoeffMap_two, PiLp.toLp_apply, Matrix.cons_val,
            PiLp.zero_apply] at h1 h2
          exact h12.elim (fun h ↦ h h1) (fun h ↦ h h2)
      · have h0_1 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0) hc₁
        have h0_2 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0) hc₂
        simp only [heisenbergCoeffMap_one, heisenbergCoeffMap_two, PiLp.toLp_apply,
          Matrix.cons_val_zero, PiLp.smul_apply, smul_eq_mul] at h0_1 h0_2
        have hbm0 : b m 0 ≠ 0 := fun h0 ↦ by simp only [h0, mul_zero] at h0_1; exact hr0 h0_1
        rw [(mul_eq_zero.mp h0_2.symm).resolve_right hbm0, zero_smul] at hc₂
        have h1_2 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 1) hc₂
        simp only [heisenbergCoeffMap_two, PiLp.toLp_apply, Matrix.cons_val_one,
          PiLp.zero_apply] at h1_2
        exact hr0 h1_2
  · have huniv : S = Finset.univ := Finset.eq_univ_of_card S (by simp [h4]); subst huniv
    by_contra hlt4; push Not at hlt4
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) := ⨆ i ∈ (Finset.univ : Finset (Fin 4)), V i
    have hW_orth_ne_bot : Wᗮ ≠ ⊥ := fun hbot ↦ by
      have hsum := Submodule.finrank_add_finrank_orthogonal W
      change Module.finrank ℝ ↥W < 4 at hlt4
      rw [hbot, finrank_bot, add_zero, finrank_euclideanSpace_fin] at hsum; omega
    obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_orth_ne_bot
    have hA0 (k : Fin 3) : heisenbergCoeffMap k x = 0 := ext_inner_right ℝ fun y ↦ by
      rw [inner_zero_left, ← b.sum_repr' y, inner_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [real_inner_smul_right, hinner_zero hxW (le_biSup V (Finset.mem_univ i)) k, mul_zero]
    have h0 := hA0 0; have h1 := hA0 1
    have c1 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0) h0
    have c2 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 1) h0
    have c3 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 2) h0
    have c0 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0) h1
    simp only [heisenbergCoeffMap_zero, heisenbergCoeffMap_one, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.zero_apply] at c0 c1 c2 c3
    apply hx0; ext i; fin_cases i <;> assumption

/-- `4 × 4` matrix with rows `(A_{k i})ᵀ (U eᵢ)` for `k : Fin 4 → Fin 3` and `U ∈ O(4)`. -/
noncomputable def heisenbergMatrix (k : Fin 4 → Fin 3)
    (U : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    ⟪heisenbergCoeffMap (k i) (EuclideanSpace.basisFun (Fin 4) ℝ j),
      U (EuclideanSpace.basisFun (Fin 4) ℝ i)⟫_ℝ

/-- Linear map on `ℝ⁴` whose `i`-th coordinate is `⟪A_{k i} x, U eᵢ⟫`. -/
noncomputable def heisenbergRowMap (k : Fin 4 → Fin 3)
    (U : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  Matrix.toLin (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (heisenbergMatrix k U)

lemma heisenbergRowMap_apply (k : Fin 4 → Fin 3)
    (U : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    heisenbergRowMap k U x i =
      ⟪heisenbergCoeffMap (k i) x, U (EuclideanSpace.basisFun (Fin 4) ℝ i)⟫_ℝ := by
  have hx : x = ∑ j : Fin 4, x j • EuclideanSpace.basisFun (Fin 4) ℝ j :=
    ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr' x).symm.trans (Finset.sum_congr rfl fun j _ ↦ by
      rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]; simp)
  rw [heisenbergRowMap, Matrix.toLin_apply]
  change (∑ j : Fin 4, Matrix.mulVec (heisenbergMatrix k U)
      (⇑((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.repr x)) j •
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j).ofLp i = _
  rw [WithLp.ofLp_sum]
  simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.mulVec, dotProduct,
    heisenbergMatrix, Matrix.of_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]
  conv_rhs =>
    rw [hx, map_sum, sum_inner]
    simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_smul, real_inner_smul_left, mul_comm]

lemma heisenbergRowMap_det (k : Fin 4 → Fin 3)
    (U : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    LinearMap.det (heisenbergRowMap k U) = (heisenbergMatrix k U).det := by
  rw [heisenbergRowMap, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
    LinearMap.toMatrix_toLin]

/-- Uniform `O(4)` determinant lower bound: there exists an absolute constant `c₀ > 0` such that
every orthogonal transformation `U ∈ O(4)` admits a choice `k : Fin 4 → Fin 3` making
`|det [A_{k i}ᵀ (U eᵢ)]| ≥ c₀`. -/
theorem exists_uniform_det_heisenbergCoeffMap :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ U : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
        ∃ k : Fin 4 → Fin 3, c₀ ≤ |LinearMap.det (heisenbergRowMap k U)| := by
  classical
  open scoped Convex in
  let obj (U : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty fun k : Fin 4 → Fin 3 ↦ |(heisenbergMatrix k U).det|
  have hcont : Continuous obj := Continuous.finset_sup'_apply Finset.univ_nonempty fun k _ ↦
    Continuous.abs (Continuous.matrix_det (continuous_matrix fun i _ ↦ continuous_const.inner
      (Convex.continuous_linearIsometryEquiv_apply_prod.comp
        (continuous_id.prodMk continuous_const))))
  have hpos (U : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) : 0 < obj U := by
    let b := (EuclideanSpace.basisFun (Fin 4) ℝ).map U
    have hT_init : ∀ S : Finset (Fin 4), S.card ≤ Module.finrank ℝ ↥(⨆ i ∈ S, Submodule.span ℝ
        ((fun k ↦ (heisenbergCoeffMap k).adjoint (b i)) ''
          ↑(Finset.univ : Finset (Fin 3)))) := fun S ↦
      (heisenbergCoeffMap_rado_condition b S).trans_eq
        (congrArg (fun M : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) ↦ Module.finrank ℝ ↥M)
          (iSup_congr fun _ ↦ iSup_congr fun _ ↦ congrArg (Submodule.span ℝ) (by
            rw [Finset.coe_univ, Set.image_univ])))
    obtain ⟨k, hk⟩ := rado_transversal_aux (fun i k ↦ (heisenbergCoeffMap k).adjoint (b i))
      (∑ _ : Fin 4, (Finset.univ : Finset (Fin 3)).card) (fun _ ↦ Finset.univ) rfl
      (fun _ ↦ Finset.univ_nonempty) hT_init
    have hspan : Submodule.span ℝ
        (Set.range fun i : Fin 4 ↦ (heisenbergCoeffMap (k i)).adjoint (b i)) = ⊤ :=
      hk.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
    have hinj : Function.Injective (heisenbergRowMap k U) :=
      (injective_iff_map_eq_zero _).mpr fun x hx ↦ by
        have horth_basis (i : Fin 4) : ⟪x, (heisenbergCoeffMap (k i)).adjoint (b i)⟫_ℝ = 0 := by
          rw [LinearMap.adjoint_inner_right]
          have hb : b i = U (EuclideanSpace.basisFun (Fin 4) ℝ i) := rfl
          rw [hb, ← heisenbergRowMap_apply k U x i, hx, PiLp.zero_apply]
        have horth_all : ∀ y ∈ Submodule.span ℝ
            (Set.range fun i : Fin 4 ↦ (heisenbergCoeffMap (k i)).adjoint (b i)),
            ⟪x, y⟫_ℝ = 0 := fun y hy ↦ by
          induction hy using Submodule.span_induction with
          | mem _ hz => rcases hz with ⟨i, rfl⟩; exact horth_basis i
          | zero => rw [inner_zero_right]
          | add _ _ _ _ hu hv => rw [inner_add_right, hu, hv, add_zero]
          | smul _ _ _ hu => rw [inner_smul_right, hu, mul_zero]
        exact inner_self_eq_zero.mp (horth_all x (hspan.symm ▸ Submodule.mem_top))
    have hdet_ne : (heisenbergMatrix k U).det ≠ 0 := by
      rw [← heisenbergRowMap_det]
      exact (LinearEquiv.isUnit_det'
        (LinearEquiv.ofBijective (heisenbergRowMap k U)
          ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩)).ne_zero
    exact lt_of_lt_of_le (abs_pos.mpr hdet_ne)
      (Finset.le_sup' (fun k' ↦ |(heisenbergMatrix k' U).det|) (Finset.mem_univ k))
  obtain ⟨U₀, _, hmin⟩ := isCompact_univ.exists_isMinOn ⟨1, Set.mem_univ _⟩ hcont.continuousOn
  refine ⟨obj U₀, hpos U₀, fun U ↦ ?_⟩
  obtain ⟨k, _, hk_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun k ↦ |(heisenbergMatrix k U).det|)
  exact ⟨k, by rw [heisenbergRowMap_det, ← hk_eq]; exact hmin (Set.mem_univ U)⟩

end RadoDeterminant

end MeasureTheory
