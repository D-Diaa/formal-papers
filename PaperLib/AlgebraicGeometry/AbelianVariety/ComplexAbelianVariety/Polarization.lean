/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexAbelianVariety.Basic
public import PaperLib.AlgebraicGeometry.EllipticCurve.SpecialAut
public import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
public import TauCeti.Geometry.Hodge.WeightOne.RiemannForm

import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Module.ZLattice.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.NormalForms
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

import all PaperLib.Geometry.Complex.KahlerRicci.Models

/-!
# Hermitian Polarizations, Riemann Forms, Dual Lattices, and Polarized Automorphisms

Theory of Hermitian metrics, Appell–Humbert / Riemann-form polarizations, dual lattices, principal
polarizations, symplectic `ℤ`-bases, polarized automorphism groups, transport of polarizations, and
Gaussian product witnesses for complex tori `AddAction.orbitRel.Quotient Γ V` (`V / Γ`).

## Main definitions

* `PaperLib.AlgebraicGeometry.IsHermitianMetric`, `PaperLib.AlgebraicGeometry.ofSesqForm`,
  `PaperLib.AlgebraicGeometry.hermitianImForm`, `PaperLib.AlgebraicGeometry.hermitianOfAltForm`:
  Hermitian metrics, sesquilinear bridge, and alternating imaginary-part reconstruction.
* `PaperLib.AlgebraicGeometry.IsHermitianPolarization`,
  `PaperLib.AlgebraicGeometry.hermitianImIntForm`,
  `PaperLib.AlgebraicGeometry.latticeRealificationEquiv`,
  `PaperLib.AlgebraicGeometry.latticeAlmostComplexStructure`,
  `PaperLib.AlgebraicGeometry.hermitianOfRiemannForm`: polarizations and Riemann forms.
* `PaperLib.AlgebraicGeometry.polarizationDualLattice`,
  `PaperLib.AlgebraicGeometry.polarizationDualLatticeEquivDual`,
  `PaperLib.AlgebraicGeometry.IsPrincipalPolarization`: dual and principal lattices.
* `PaperLib.AlgebraicGeometry.polarizedAutSubgroup`,
  `PaperLib.AlgebraicGeometry.PolarizedTorusAut`, `PaperLib.AlgebraicGeometry.transportHermitian`:
  polarized automorphisms and transport.
* `PaperLib.AlgebraicGeometry.gaussianHermitian`,
  `PaperLib.AlgebraicGeometry.complexStdHermitian`,
  `PaperLib.AlgebraicGeometry.polarizedTorusAutGaussianEquivShortCurveAut`: Gaussian polarizations.

## Main results

* `PaperLib.AlgebraicGeometry.isHermitianMetric_ofSesqForm`,
  `PaperLib.AlgebraicGeometry.hermitian_eq_of_hermitianImForm`,
  `PaperLib.AlgebraicGeometry.isHermitianPolarization_iff_isRiemannForm`: Riemann-form bridge.
* `PaperLib.AlgebraicGeometry.isPrincipalPolarization_iff_polarizationDualLattice_eq`,
  `PaperLib.AlgebraicGeometry.exists_symplectic_basis_of_isPrincipalPolarization`: self-duality
  and symplectic `ℤ`-bases with matrix `[0, I; -I, 0]` and determinant `1`.
* `PaperLib.AlgebraicGeometry.finite_polarizedAutSubgroup`,
  `PaperLib.AlgebraicGeometry.isHermitianPolarization_transport`,
  `PaperLib.AlgebraicGeometry.isPrincipalPolarization_transport`: finiteness and transport.
* `PaperLib.AlgebraicGeometry.isPrincipalPolarization_gaussianHermitian`,
  `PaperLib.AlgebraicGeometry.natCard_polarizedTorusAut_gaussianPi_one`,
  `PaperLib.AlgebraicGeometry.natCard_polarizedTorusAut_gaussianLattice`: Gaussian witnesses.

## References

* Ch. Birkenhake and H. Lange, *Complex Abelian Varieties*, 2nd ed., Springer, 2004, Ch. 2
  (§§2.1, 2.4), Ch. 3 (§3.1), and Ch. 5 (§5.1).
* D. Mumford, *Abelian Varieties*, Oxford Univ. Press, 1970, Ch. I, §3.
-/

public section

open Function Set
open scoped ComplexOrder TensorProduct

namespace PaperLib.AlgebraicGeometry

noncomputable section

/-! ### Part 1: Hermitian metrics, sesquilinear bridge, and alternating imaginary forms -/

section HermitianMetric

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A sesquilinear form `H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ` (`ℂ`-linear in the first argument, antilinear in
the second) is a **Hermitian metric** if `star (H y x) = H x y` and `0 < (H x x).re` off `0`. -/
def IsHermitianMetric (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) : Prop :=
  (∀ x y : V, star (H y x) = H x y) ∧ ∀ x : V, x ≠ 0 → 0 < (H x x).re

theorem isHermitianMetric_def (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) :
    IsHermitianMetric H =
      ((∀ x y : V, star (H y x) = H x y) ∧ ∀ x : V, x ≠ 0 → 0 < (H x x).re) := by rfl
@[grind =] theorem isHermitianMetric_iff {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} :
    IsHermitianMetric H ↔
      (∀ x y : V, star (H y x) = H x y) ∧ ∀ x : V, x ≠ 0 → 0 < (H x x).re := by rfl

/-- Conjugate symmetry `star (H y x) = H x y` of a Hermitian metric. -/
theorem IsHermitianMetric.conj_symm {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hH : IsHermitianMetric H)
    (x y : V) : star (H y x) = H x y := hH.1 x y

/-- Diagonal values of a Hermitian metric have vanishing imaginary part. -/
theorem IsHermitianMetric.self_im_eq_zero {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hH : IsHermitianMetric H)
    (x : V) : (H x x).im = 0 := by
  have h := congrArg Complex.im (hH.conj_symm x x)
  simp only [Complex.star_def, Complex.conj_im] at h; linarith

/-- Every diagonal value `H x x` of a Hermitian metric equals its real part coerced to `ℂ`. -/
theorem IsHermitianMetric.self_eq_ofReal_re {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hH : IsHermitianMetric H)
    (x : V) : H x x = ((H x x).re : ℂ) := Complex.ext rfl (by simp [hH.self_im_eq_zero x])

/-- Strict positivity `0 < (H x x).re` of a Hermitian metric on nonzero vectors. -/
theorem IsHermitianMetric.self_re_pos {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hH : IsHermitianMetric H)
    {x : V} (hx : x ≠ 0) : 0 < (H x x).re := hH.2 x hx

/-- Nonnegativity `0 ≤ (H x x).re` of a Hermitian metric on all vectors. -/
theorem IsHermitianMetric.self_re_nonneg {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hH : IsHermitianMetric H)
    (x : V) : 0 ≤ (H x x).re := by
  rcases eq_or_ne x 0 with rfl | hx; · simp
  exact (hH.self_re_pos hx).le

@[simp] theorem IsHermitianMetric.self_re_eq_zero_iff {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
    (hH : IsHermitianMetric H) {x : V} : (H x x).re = 0 ↔ x = 0 :=
  ⟨fun h ↦ by_contra fun hx ↦ (hH.self_re_pos hx).ne' h, fun h ↦ by simp [h]⟩
@[simp] theorem IsHermitianMetric.self_eq_zero_iff {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
    (hH : IsHermitianMetric H) {x : V} : H x x = 0 ↔ x = 0 :=
  ⟨fun h ↦ hH.self_re_eq_zero_iff.mp (by simp [h]), fun h ↦ by simp [h]⟩

/-- Every Hermitian metric is nondegenerate in both arguments (`LinearMap.Nondegenerate`). -/
theorem IsHermitianMetric.nondegenerate {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hH : IsHermitianMetric H) :
    H.Nondegenerate :=
  ⟨fun x hx ↦ hH.self_eq_zero_iff.mp (hx x), fun y hy ↦ hH.self_eq_zero_iff.mp (hy y)⟩

/-- Convert `H₀ : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ` to `V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ` via `ofSesqForm H₀ x y = H₀ y x`. -/
def ofSesqForm (H₀ : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ := H₀.flip
theorem ofSesqForm_def (H₀ : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : ofSesqForm H₀ = H₀.flip := by rfl
@[simp, grind =] theorem ofSesqForm_apply (H₀ : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (x y : V) :
    ofSesqForm H₀ x y = H₀ y x := by rfl

/-- Convert `H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ` to `V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ` via `toSesqForm H x y = H y x`. -/
def toSesqForm (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ := H.flip
theorem toSesqForm_def (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) : toSesqForm H = H.flip := by rfl
@[simp, grind =] theorem toSesqForm_apply (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (x y : V) :
    toSesqForm H x y = H y x := by rfl
@[simp] theorem toSesqForm_ofSesqForm (H₀ : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) :
    toSesqForm (ofSesqForm H₀) = H₀ := by rfl
@[simp] theorem ofSesqForm_toSesqForm (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) :
    ofSesqForm (toSesqForm H) = H := by rfl

/-- A positive-semidefinite conjugate-first sesquilinear form `H₀` with `H₀ x x ≠ 0` off `0`
induces a Hermitian metric `ofSesqForm H₀`. -/
theorem isHermitianMetric_ofSesqForm {H₀ : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
    (hpos : H₀.IsPosSemidef) (hdef : ∀ x : V, x ≠ 0 → H₀ x x ≠ 0) :
    IsHermitianMetric (ofSesqForm H₀) := by
  refine ⟨fun x y ↦ hpos.isSymm.eq x y, fun x hx ↦ ?_⟩
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp (hpos.isNonneg.nonneg x)
  exact lt_of_le_of_ne hre fun h0 ↦ hdef x hx (Complex.ext h0.symm him.symm)

/-- Equivalence between `IsHermitianMetric (ofSesqForm H₀)` and positive definiteness of `H₀`. -/
theorem isHermitianMetric_ofSesqForm_iff {H₀ : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} :
    IsHermitianMetric (ofSesqForm H₀) ↔ H₀.IsPosSemidef ∧ ∀ x : V, x ≠ 0 → H₀ x x ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hpos, hdef⟩ ↦ isHermitianMetric_ofSesqForm hpos hdef⟩
  exact ⟨⟨⟨fun x y ↦ by simpa only [Complex.star_def, ofSesqForm_apply] using h.conj_symm x y⟩,
    ⟨fun x ↦ Complex.nonneg_iff.mpr ⟨h.self_re_nonneg x, (h.self_im_eq_zero x).symm⟩⟩⟩,
    fun _ hx ↦ mt h.self_eq_zero_iff.mp hx⟩

/-- The `ℝ`-bilinear imaginary-part form `E(x, y) = (H x y).im` of `H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ`. -/
def hermitianImForm (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) : LinearMap.BilinForm ℝ V where
  toFun x :=
    { toFun := fun y ↦ (H x y).im
      map_add' := fun _ _ ↦ by simp [map_add]
      map_smul' := fun r y ↦ by rw [← Complex.coe_smul, LinearMap.map_smulₛₗ]; simp }
  map_add' _ _ := by ext; simp
  map_smul' r x := by
    ext y; change (H ((r : ℂ) • x) y).im = r * (H x y).im
    rw [H.map_smul]; change ((r : ℂ) * H x y).im = r * (H x y).im; simp

theorem hermitianImForm_def (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (x y : V) :
    hermitianImForm H x y = (H x y).im := by rfl
@[simp, grind =] theorem hermitianImForm_apply (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (x y : V) :
    hermitianImForm H x y = (H x y).im := by rfl

/-- If `H` is conjugate-symmetric, then `hermitianImForm H` is alternating. -/
theorem isAlt_hermitianImForm_of_conj_symm {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
    (hconj : ∀ x y : V, star (H y x) = H x y) : (hermitianImForm H).IsAlt := fun x ↦ by
  have h := congrArg Complex.im (hconj x x)
  simp only [Complex.star_def, Complex.conj_im] at h; change (H x x).im = 0; linarith

/-- For a Hermitian metric `H`, `hermitianImForm H` is alternating. -/
theorem IsHermitianMetric.isAlt_hermitianImForm {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
    (hH : IsHermitianMetric H) : (hermitianImForm H).IsAlt :=
  isAlt_hermitianImForm_of_conj_symm hH.conj_symm

/-- Any sesquilinear form `H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ` is invariant under simultaneous `Complex.I`
scaling: `H (Complex.I • x) (Complex.I • y) = H x y`. -/
theorem apply_I_smul_I_smul (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (x y : V) :
    H (Complex.I • x) (Complex.I • y) = H x y := by
  rw [H.map_smul Complex.I x]; change Complex.I * H x (Complex.I • y) = H x y
  rw [LinearMap.map_smulₛₗ, starRingEnd_apply, smul_eq_mul, Complex.star_def, Complex.conj_I]
  linear_combination -(H x y) * Complex.I_sq

/-- `hermitianImForm H` is invariant under simultaneous multiplication by `Complex.I`. -/
theorem hermitianImForm_smul_I (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (x y : V) :
    hermitianImForm H (Complex.I • x) (Complex.I • y) = hermitianImForm H x y := by simp

/-- Evaluating `hermitianImForm H` at `(Complex.I • x, y)` recovers `(H x y).re`. -/
theorem hermitianImForm_I_smul_left (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (x y : V) :
    hermitianImForm H (Complex.I • x) y = (H x y).re := by
  rw [hermitianImForm_apply, H.map_smul Complex.I x]; change (Complex.I * H x y).im = _; simp

/-- Evaluating `hermitianImForm H` at `(Complex.I • x, x)` recovers `(H x x).re`. -/
theorem hermitianImForm_I_smul_self_eq_re (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (x : V) :
    hermitianImForm H (Complex.I • x) x = (H x x).re := hermitianImForm_I_smul_left H x x

/-- **Recovery of `H` from `hermitianImForm H`**:
`H x y = E(i • x, y) + i * E(x, y)` for `E = hermitianImForm H`. -/
theorem hermitian_eq_of_hermitianImForm (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (x y : V) :
    H x y = (hermitianImForm H (Complex.I • x) y : ℂ) +
      Complex.I * (hermitianImForm H x y : ℂ) := by
  rw [hermitianImForm_I_smul_left, hermitianImForm_apply, mul_comm Complex.I, Complex.re_add_im]

/-- A sesquilinear form `H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ` is uniquely determined by `hermitianImForm H`. -/
theorem hermitianImForm_injective :
    Injective (hermitianImForm : (V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) → LinearMap.BilinForm ℝ V) :=
  fun H₁ H₂ h ↦ by
    ext x y; rw [hermitian_eq_of_hermitianImForm H₁, hermitian_eq_of_hermitianImForm H₂, h]

/-- For a Hermitian metric `H`, the `ℝ`-bilinear form `hermitianImForm H` is nondegenerate. -/
theorem IsHermitianMetric.nondegenerate_hermitianImForm {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
    (hH : IsHermitianMetric H) : (hermitianImForm H).Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    hH.isAlt_hermitianImForm.isRefl).mpr fun x hx ↦ ?_
  have h0 : hermitianImForm H x (-(Complex.I • x)) = 0 := hx (-(Complex.I • x))
  rw [map_neg, ← hH.isAlt_hermitianImForm.neg_eq (Complex.I • x) x, neg_neg,
    hermitianImForm_I_smul_self_eq_re] at h0
  exact hH.self_re_eq_zero_iff.mp h0

private lemma smul_re_im_decomp (c : ℂ) (v : V) : c • v = c.re • v + c.im • (Complex.I • v) := by
  rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]

/-- Reconstruct `H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ` (`H(x, y) = E(i • x, y) + i E(x, y)`) from any
`Complex.I`-invariant real bilinear form `E : LinearMap.BilinForm ℝ V`. -/
def hermitianOfAltForm (E : LinearMap.BilinForm ℝ V)
    (hinv : ∀ x y : V, E (Complex.I • x) (Complex.I • y) = E x y) : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ where
  toFun x :=
    { toFun := fun y ↦ (E (Complex.I • x) y : ℂ) + Complex.I * (E x y : ℂ)
      map_add' := fun _ _ ↦ by simp only [map_add, Complex.ofReal_add]; ring
      map_smul' := fun c y ↦ by
        have hskew : E x (Complex.I • y) = -E (Complex.I • x) y := by
          have h1 := hinv (Complex.I • x) y
          rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, LinearMap.neg_apply] at h1
          linarith
        rw [smul_re_im_decomp c y]
        simp only [map_add, map_smul, smul_eq_mul, hinv x y, hskew, starRingEnd_apply]
        exact Complex.ext (by simp) (by simp) }
  map_add' _ _ := by
    ext; simp only [smul_add, map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Complex.ofReal_add]; ring
  map_smul' c x := by
    ext y
    have hIc : Complex.I • (c • x) = (-c.im) • x + c.re • (Complex.I • x) := by
      rw [smul_re_im_decomp c x, smul_add, ← Complex.coe_smul c.re, smul_comm Complex.I (c.re : ℂ),
        Complex.coe_smul, ← Complex.coe_smul c.im, smul_comm Complex.I (c.im : ℂ), Complex.coe_smul,
        smul_smul Complex.I Complex.I x, Complex.I_mul_I, neg_one_smul, smul_neg, ← neg_smul,
        add_comm]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hIc, smul_re_im_decomp c x]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Complex.ext (by simp; ring) (by simp)

theorem hermitianOfAltForm_def (E : LinearMap.BilinForm ℝ V)
    (hinv : ∀ x y : V, E (Complex.I • x) (Complex.I • y) = E x y) (x y : V) :
    hermitianOfAltForm E hinv x y = (E (Complex.I • x) y : ℂ) + Complex.I * (E x y : ℂ) := by rfl
@[simp, grind =] theorem hermitianOfAltForm_apply (E : LinearMap.BilinForm ℝ V)
    (hinv : ∀ x y : V, E (Complex.I • x) (Complex.I • y) = E x y) (x y : V) :
    hermitianOfAltForm E hinv x y = (E (Complex.I • x) y : ℂ) + Complex.I * (E x y : ℂ) := by rfl
@[simp] theorem hermitianImForm_hermitianOfAltForm (E : LinearMap.BilinForm ℝ V)
    (hinv : ∀ x y : V, E (Complex.I • x) (Complex.I • y) = E x y) :
    hermitianImForm (hermitianOfAltForm E hinv) = E := by ext; simp
@[simp] theorem hermitianOfAltForm_hermitianImForm (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) :
    hermitianOfAltForm (hermitianImForm H) (hermitianImForm_smul_I H) = H :=
  hermitianImForm_injective (hermitianImForm_hermitianOfAltForm _ _)

/-- If `E` is alternating, `Complex.I`-invariant, and satisfies `0 < E (Complex.I • x) x` off `0`,
then `hermitianOfAltForm E hinv` is a Hermitian metric. -/
theorem isHermitianMetric_hermitianOfAltForm {E : LinearMap.BilinForm ℝ V}
    (hAlt : E.IsAlt) (hinv : ∀ x y : V, E (Complex.I • x) (Complex.I • y) = E x y)
    (hpos : ∀ x : V, x ≠ 0 → 0 < E (Complex.I • x) x) :
    IsHermitianMetric (hermitianOfAltForm E hinv) := by
  refine ⟨fun x y ↦ ?_, fun x hx ↦ by simpa using hpos x hx⟩
  have h1 : E (Complex.I • y) x = E (Complex.I • x) y := by
    have h := hinv (Complex.I • x) y
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, LinearMap.neg_apply] at h
    linarith [hAlt.neg_eq (Complex.I • y) x, h]
  simp only [hermitianOfAltForm_apply, Complex.star_def, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I, h1, (hAlt.neg_eq x y).symm]; push_cast; ring

/-- **Unique Hermitian metric reconstruction**: any alternating `Complex.I`-invariant real bilinear
form `E` with `0 < E (Complex.I • x) x` off `0` is `hermitianImForm H` for a unique Hermitian
metric `H`. -/
theorem existsUnique_hermitianMetric_of_altForm {E : LinearMap.BilinForm ℝ V}
    (hAlt : E.IsAlt) (hinv : ∀ x y : V, E (Complex.I • x) (Complex.I • y) = E x y)
    (hpos : ∀ x : V, x ≠ 0 → 0 < E (Complex.I • x) x) :
    ∃! H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ, IsHermitianMetric H ∧ hermitianImForm H = E :=
  ⟨hermitianOfAltForm E hinv, ⟨isHermitianMetric_hermitianOfAltForm hAlt hinv hpos,
    hermitianImForm_hermitianOfAltForm E hinv⟩, fun _ ⟨_, hH'⟩ ↦
    hermitianImForm_injective (hH'.trans (hermitianImForm_hermitianOfAltForm E hinv).symm)⟩

end HermitianMetric

/-! ### Part 2: Polarizations, Riemann-form bridge, dual lattices, and principal polarizations -/

section PolarizationDefs

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- `H` is a **Hermitian polarization** on `(V, Γ)` when `H` is a Hermitian metric and `(H x y).im`
is integer-valued on `Γ × Γ`. -/
def IsHermitianPolarization (Γ : Submodule ℤ V) (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) : Prop :=
  IsHermitianMetric H ∧ ∀ x ∈ Γ, ∀ y ∈ Γ, ∃ m : ℤ, (H x y).im = m

theorem isHermitianPolarization_def (Γ : Submodule ℤ V) (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) :
    IsHermitianPolarization Γ H =
      (IsHermitianMetric H ∧ ∀ x ∈ Γ, ∀ y ∈ Γ, ∃ m : ℤ, (H x y).im = m) := by rfl
@[grind =] theorem isHermitianPolarization_iff {Γ : Submodule ℤ V}
    {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} :
    IsHermitianPolarization Γ H ↔
      IsHermitianMetric H ∧ ∀ x ∈ Γ, ∀ y ∈ Γ, ∃ m : ℤ, (H x y).im = m := by rfl

/-- Underlying `IsHermitianMetric` of a Hermitian polarization. -/
theorem IsHermitianPolarization.isHermitianMetric {Γ : Submodule ℤ V} {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
    (h : IsHermitianPolarization Γ H) : IsHermitianMetric H := h.1

/-- Integrality of `(H x y).im` on `Γ × Γ` for a Hermitian polarization. -/
theorem IsHermitianPolarization.exists_int_im {Γ : Submodule ℤ V} {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
    (h : IsHermitianPolarization Γ H) {x y : V} (hx : x ∈ Γ) (hy : y ∈ Γ) :
    ∃ m : ℤ, (H x y).im = m := h.2 x hx y hy

/-- The integral alternating bilinear form on `Γ` induced by `(H x y).im`. -/
def hermitianImIntForm (Γ : Submodule ℤ V) (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
    (h : IsHermitianPolarization Γ H) : LinearMap.BilinForm ℤ Γ :=
  let f (x y : Γ) : ℤ := (h.2 x.1 x.2 y.1 y.2).choose
  have hf (x y : Γ) : (f x y : ℝ) = hermitianImForm H x.1 y.1 :=
    (h.2 x.1 x.2 y.1 y.2).choose_spec.symm
  { toFun := fun x ↦
      { toFun := f x
        map_add' := fun y₁ y₂ ↦ Int.cast_injective (α := ℝ) (by
          push_cast; rw [hf, hf, hf]; exact map_add (hermitianImForm H x.1) y₁.1 y₂.1)
        map_smul' := fun k y ↦ Int.cast_injective (α := ℝ) (by
          simp only [RingHom.id_apply, smul_eq_mul, Int.cast_mul, hf]
          rw [Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℝ]
          exact map_smul (hermitianImForm H x.1) (k : ℝ) y.1) }
    map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ Int.cast_injective (α := ℝ) (by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Int.cast_add, hf]
      simp [Submodule.coe_add, map_add])
    map_smul' := fun k x ↦ LinearMap.ext fun y ↦ Int.cast_injective (α := ℝ) (by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
        smul_eq_mul, Int.cast_mul, hf]
      rw [Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℝ]
      exact congrArg (· y.1) (map_smul (hermitianImForm H) (k : ℝ) x.1)) }

@[simp, norm_cast] theorem cast_hermitianImIntForm_apply {Γ : Submodule ℤ V}
    {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (h : IsHermitianPolarization Γ H) (x y : Γ) :
    ((hermitianImIntForm Γ H h x y : ℤ) : ℝ) = (H x y).im :=
  (h.2 x.1 x.2 y.1 y.2).choose_spec.symm

/-- The integral form `hermitianImIntForm Γ H h` is alternating. -/
theorem isAlt_hermitianImIntForm {Γ : Submodule ℤ V} {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
    (h : IsHermitianPolarization Γ H) : (hermitianImIntForm Γ H h).IsAlt := fun x ↦
  Int.cast_injective (α := ℝ) <| by simp [h.isHermitianMetric.self_im_eq_zero x.1]

/-- The **polarization dual lattice** `{w ∈ V | ∀ γ ∈ Γ, ∃ m : ℤ, (H w γ).im = m}`. -/
def polarizationDualLattice (Γ : Submodule ℤ V) (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) : Submodule ℤ V :=
  (hermitianImForm H).dualSubmodule Γ

theorem polarizationDualLattice_def (Γ : Submodule ℤ V) (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) :
    polarizationDualLattice Γ H = (hermitianImForm H).dualSubmodule Γ := by rfl
@[grind =] theorem mem_polarizationDualLattice_iff {Γ : Submodule ℤ V}
    {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {w : V} :
    w ∈ polarizationDualLattice Γ H ↔ ∀ γ ∈ Γ, ∃ m : ℤ, (H w γ).im = m := by
  simp only [polarizationDualLattice_def, LinearMap.BilinForm.mem_dualSubmodule,
    Submodule.mem_one, hermitianImForm_apply, algebraMap_int_eq, eq_intCast, eq_comm]

/-- Under `IsHermitianPolarization Γ H`, `Γ ≤ polarizationDualLattice Γ H`. -/
theorem IsHermitianPolarization.le_polarizationDualLattice {Γ : Submodule ℤ V}
    {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (h : IsHermitianPolarization Γ H) :
    Γ ≤ polarizationDualLattice Γ H :=
  fun x hx ↦ mem_polarizationDualLattice_iff.mpr fun γ hγ ↦ h.2 x hx γ hγ

/-- `IsHermitianPolarization Γ H` iff `IsHermitianMetric H ∧ Γ ≤ polarizationDualLattice Γ H`. -/
theorem isHermitianPolarization_iff_le_polarizationDualLattice {Γ : Submodule ℤ V}
    {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} :
    IsHermitianPolarization Γ H ↔ IsHermitianMetric H ∧ Γ ≤ polarizationDualLattice Γ H :=
  ⟨fun h ↦ ⟨h.1, h.le_polarizationDualLattice⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ hx γ hγ ↦ mem_polarizationDualLattice_iff.mp (h₂ hx) γ hγ⟩⟩

/-- `H` is a **principal polarization** on `(V, Γ)` when `H` is a Hermitian polarization and
`x ↦ (y ↦ (H x y).im)` identifies `Γ` bijectively with `Module.Dual ℤ Γ`. -/
def IsPrincipalPolarization (Γ : Submodule ℤ V) (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) : Prop :=
  IsHermitianPolarization Γ H ∧ ∀ φ : Module.Dual ℤ Γ, ∃! x : Γ, ∀ y : Γ, (H x y).im = φ y

theorem isPrincipalPolarization_def (Γ : Submodule ℤ V) (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) :
    IsPrincipalPolarization Γ H =
      (IsHermitianPolarization Γ H ∧
        ∀ φ : Module.Dual ℤ Γ, ∃! x : Γ, ∀ y : Γ, (H x y).im = φ y) := by rfl
@[grind =] theorem isPrincipalPolarization_iff {Γ : Submodule ℤ V}
    {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} :
    IsPrincipalPolarization Γ H ↔
      IsHermitianPolarization Γ H ∧
        ∀ φ : Module.Dual ℤ Γ, ∃! x : Γ, ∀ y : Γ, (H x y).im = φ y := by rfl

/-- Underlying `IsHermitianPolarization` of a principal polarization. -/
theorem IsPrincipalPolarization.isHermitianPolarization {Γ : Submodule ℤ V}
    {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (h : IsPrincipalPolarization Γ H) :
    IsHermitianPolarization Γ H := h.1

/-- `IsPrincipalPolarization Γ H` iff `hermitianImIntForm Γ H h` is bijective (`Γ → Dual ℤ Γ`). -/
theorem isPrincipalPolarization_iff_bijective_hermitianImIntForm {Γ : Submodule ℤ V}
    {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} :
    IsPrincipalPolarization Γ H ↔
      ∃ h : IsHermitianPolarization Γ H, Bijective (hermitianImIntForm Γ H h) := by
  rw [isPrincipalPolarization_iff]
  refine ⟨fun ⟨h, hφ⟩ ↦ ⟨h, (bijective_iff_existsUnique _).mpr fun φ ↦ ?_⟩,
    fun ⟨h, hbij⟩ ↦ ⟨h, fun φ ↦ ?_⟩⟩
  · simpa only [LinearMap.ext_iff, ← Int.cast_inj (α := ℝ), cast_hermitianImIntForm_apply] using
      hφ φ
  · simpa only [LinearMap.ext_iff, ← Int.cast_inj (α := ℝ), cast_hermitianImIntForm_apply] using
      (bijective_iff_existsUnique _).mp hbij φ

end PolarizationDefs

/-! ### Part 2b: Bridge to `TauCeti.AlmostComplexStructure.IsRiemannForm` and dual-lattice theory -/

private lemma isAlt_baseChange_real {M : Type*} [AddCommGroup M] {E : LinearMap.BilinForm ℤ M}
    (hAlt : E.IsAlt) : (E.baseChange ℝ).IsAlt := by
  have hflip : ∀ u v : TauCeti.Hodge.Realification M, E.baseChange ℝ u v = -E.baseChange ℝ v u := by
    intro u; induction u using TensorProduct.inductionOn with
    | tmul r x =>
      intro v; induction v using TensorProduct.inductionOn with
      | tmul s y =>
        simp only [LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def, algebraMap_int_eq]
        rw [← hAlt.neg_eq x y, map_neg]; ring
      | add _ _ hv₁ hv₂ => rw [map_add, hv₁, hv₂, map_add, LinearMap.add_apply, neg_add]
    | add _ _ hu₁ hu₂ => intro v; rw [map_add, LinearMap.add_apply, hu₁ v, hu₂ v, map_add, neg_add]
  intro u; linarith [hflip u u]

section RiemannFormExplicit

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  (Γ : Submodule ℤ V) [DiscreteTopology Γ] [IsZLattice ℝ Γ]

/-- Canonical `ℝ`-linear equivalence `ℝ ⊗[ℤ] Γ ≃ₗ[ℝ] V` for a full lattice `Γ` in `V`. -/
def latticeRealificationEquiv : TauCeti.Hodge.Realification Γ ≃ₗ[ℝ] V :=
  (ZLattice.isBaseChange_subtype ℝ Γ).equiv

@[simp] theorem latticeRealificationEquiv_tmul (r : ℝ) (γ : Γ) :
    latticeRealificationEquiv Γ (r ⊗ₜ[ℤ] γ) = r • (γ : V) :=
  IsBaseChange.equiv_tmul (ZLattice.isBaseChange_subtype ℝ Γ) r γ
@[simp] theorem latticeRealificationEquiv_symm_coe (γ : Γ) :
    (latticeRealificationEquiv Γ).symm (γ : V) = 1 ⊗ₜ[ℤ] γ :=
  (latticeRealificationEquiv Γ).injective (by simp)

/-- Canonical almost complex structure on `TauCeti.Hodge.Realification Γ` (`ℝ ⊗[ℤ] Γ`) transported
from `Complex.I • ·` on `V`. -/
def latticeAlmostComplexStructure :
    TauCeti.AlmostComplexStructure (TauCeti.Hodge.Realification Γ) where
  toLinearMap := (latticeRealificationEquiv Γ).symm.conj
    ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ)
  square_neg := by
    rw [← LinearEquiv.conj_comp]
    have hsq : ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ).comp
        ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) = -LinearMap.id := by
      ext v; change Complex.I • (Complex.I • v) = -v; rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    rw [hsq, map_neg, LinearEquiv.conj_id]

theorem latticeAlmostComplexStructure_def :
    (latticeAlmostComplexStructure Γ).toLinearMap =
      (latticeRealificationEquiv Γ).symm.conj
        ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) := by rfl
@[simp] theorem latticeRealificationEquiv_latticeAlmostComplexStructure
    (x : TauCeti.Hodge.Realification Γ) :
    latticeRealificationEquiv Γ (latticeAlmostComplexStructure Γ x) =
      Complex.I • latticeRealificationEquiv Γ x :=
  (latticeRealificationEquiv Γ).apply_symm_apply _
@[simp] theorem latticeAlmostComplexStructure_symm_apply (v : V) :
    latticeAlmostComplexStructure Γ ((latticeRealificationEquiv Γ).symm v) =
      (latticeRealificationEquiv Γ).symm (Complex.I • v) :=
  (latticeRealificationEquiv Γ).injective (by simp)

private lemma baseChange_eq_compl_latticeRealificationEquiv
    {E : LinearMap.BilinForm ℤ Γ} {B : LinearMap.BilinForm ℝ V}
    (hEB : ∀ x y : Γ, B x y = E x y) :
    E.baseChange ℝ =
      B.compl₁₂ (latticeRealificationEquiv Γ).toLinearMap
        (latticeRealificationEquiv Γ).toLinearMap := by
  have hbc := TensorProduct.isBaseChange ℤ Γ ℝ
  refine hbc.algHom_ext _ _ fun x ↦ hbc.algHom_ext _ _ fun y ↦ ?_
  simp [LinearMap.BilinForm.baseChange_tmul, hEB x y]

/-- Reconstruct the Hermitian polarization `V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ` associated with a Riemann form
`E : LinearMap.BilinForm ℤ Γ` for `latticeAlmostComplexStructure Γ`. -/
def hermitianOfRiemannForm (E : LinearMap.BilinForm ℤ Γ)
    (hR : (latticeAlmostComplexStructure Γ).IsRiemannForm E) : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ :=
  hermitianOfAltForm
    ((E.baseChange ℝ).compl₁₂ (latticeRealificationEquiv Γ).symm.toLinearMap
      (latticeRealificationEquiv Γ).symm.toLinearMap) fun x y ↦ by
    change E.baseChange ℝ ((latticeRealificationEquiv Γ).symm (Complex.I • x))
      ((latticeRealificationEquiv Γ).symm (Complex.I • y)) = _
    rw [← latticeAlmostComplexStructure_symm_apply, ← latticeAlmostComplexStructure_symm_apply]
    exact hR.invariant _ _

@[simp] theorem hermitianOfRiemannForm_im_coe (E : LinearMap.BilinForm ℤ Γ)
    (hR : (latticeAlmostComplexStructure Γ).IsRiemannForm E) (x y : Γ) :
    (hermitianOfRiemannForm Γ E hR x y).im = E x y := by
  change hermitianImForm (hermitianOfRiemannForm Γ E hR) x y = E x y
  rw [hermitianOfRiemannForm, hermitianImForm_hermitianOfAltForm]
  simp [LinearMap.BilinForm.baseChange_tmul]

/-- `hermitianOfRiemannForm Γ E hR` is a Hermitian polarization on `(V, Γ)`. -/
theorem isHermitianPolarization_hermitianOfRiemannForm (E : LinearMap.BilinForm ℤ Γ)
    (hR : (latticeAlmostComplexStructure Γ).IsRiemannForm E) :
    IsHermitianPolarization Γ (hermitianOfRiemannForm Γ E hR) := by
  refine ⟨?_, fun x hx y hy ↦
    ⟨E ⟨x, hx⟩ ⟨y, hy⟩, hermitianOfRiemannForm_im_coe Γ E hR ⟨x, hx⟩ ⟨y, hy⟩⟩⟩
  rw [hermitianOfRiemannForm]
  refine isHermitianMetric_hermitianOfAltForm
    (fun v ↦ isAlt_baseChange_real hR.isAlt ((latticeRealificationEquiv Γ).symm v)) _ fun v hv ↦ ?_
  change 0 < E.baseChange ℝ ((latticeRealificationEquiv Γ).symm (Complex.I • v))
    ((latticeRealificationEquiv Γ).symm v)
  rw [← latticeAlmostComplexStructure_symm_apply]
  exact hR.positive _ ((latticeRealificationEquiv Γ).symm.map_ne_zero_iff.mpr hv)

/-- **Unique Hermitian polarization from a Riemann form**: every Riemann form `E` on `Γ` is the
imaginary part on `Γ × Γ` of a unique `H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ`, which is a polarization. -/
theorem existsUnique_hermitianPolarization_of_isRiemannForm (E : LinearMap.BilinForm ℤ Γ)
    (hR : (latticeAlmostComplexStructure Γ).IsRiemannForm E) :
    ∃! H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ,
      IsHermitianPolarization Γ H ∧ ∀ x y : Γ, (H x y).im = E x y := by
  refine ⟨hermitianOfRiemannForm Γ E hR, ⟨isHermitianPolarization_hermitianOfRiemannForm Γ E hR,
    hermitianOfRiemannForm_im_coe Γ E hR⟩, fun H' ⟨_, hH'⟩ ↦ hermitianImForm_injective ?_⟩
  exact LinearMap.ext_on IsZLattice.span_top fun x hx ↦ LinearMap.ext_on IsZLattice.span_top
    fun y hy ↦
      (hH' ⟨x, hx⟩ ⟨y, hy⟩).trans (hermitianOfRiemannForm_im_coe Γ E hR ⟨x, hx⟩ ⟨y, hy⟩).symm

end RiemannFormExplicit

section RiemannFormAndDualLatticeImplicit

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  {Γ : Submodule ℤ V} [DiscreteTopology Γ] [IsZLattice ℝ Γ]

/-- Every Hermitian polarization `H` on `(V, Γ)` induces a Riemann form `hermitianImIntForm Γ H h`
for `latticeAlmostComplexStructure Γ`. -/
theorem IsHermitianPolarization.isRiemannForm_hermitianImIntForm {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
    (h : IsHermitianPolarization Γ H) :
    (latticeAlmostComplexStructure Γ).IsRiemannForm (hermitianImIntForm Γ H h) := by
  have hbc := baseChange_eq_compl_latticeRealificationEquiv Γ (B := hermitianImForm H)
    fun x y ↦ (cast_hermitianImIntForm_apply h x y).symm
  refine ⟨isAlt_hermitianImIntForm h, fun x y ↦ by rw [hbc]; simp, fun x hx ↦ ?_⟩
  rw [hbc]; simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe,
    latticeRealificationEquiv_latticeAlmostComplexStructure, hermitianImForm_I_smul_self_eq_re]
  exact h.isHermitianMetric.self_re_pos ((latticeRealificationEquiv Γ).map_ne_zero_iff.mpr hx)

/-- **Equivalence between Hermitian polarizations and Riemann forms** (`Birkenhake–Lange`,
Theorem 2.1.6): `IsHermitianPolarization Γ H` iff `Im H` restricts on `Γ × Γ` to a Riemann form. -/
theorem isHermitianPolarization_iff_isRiemannForm (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) :
    IsHermitianPolarization Γ H ↔
      ∃ E : LinearMap.BilinForm ℤ Γ,
        (latticeAlmostComplexStructure Γ).IsRiemannForm E ∧ ∀ x y : Γ, (H x y).im = E x y := by
  refine ⟨fun h ↦ ⟨hermitianImIntForm Γ H h, h.isRiemannForm_hermitianImIntForm,
    fun x y ↦ (cast_hermitianImIntForm_apply h x y).symm⟩, fun ⟨E, hR, hHE⟩ ↦ ?_⟩
  have hEq : H = hermitianOfRiemannForm Γ E hR := hermitianImForm_injective <|
    LinearMap.ext_on IsZLattice.span_top fun x hx ↦ LinearMap.ext_on IsZLattice.span_top fun y hy ↦
      (hHE ⟨x, hx⟩ ⟨y, hy⟩).trans (hermitianOfRiemannForm_im_coe Γ E hR ⟨x, hx⟩ ⟨y, hy⟩).symm
  exact hEq ▸ isHermitianPolarization_hermitianOfRiemannForm Γ E hR

/-- For any Hermitian metric `H`, `polarizationDualLattice Γ H` has discrete topology. -/
theorem IsHermitianMetric.discreteTopology_polarizationDualLattice {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
    (hH : IsHermitianMetric H) : DiscreteTopology (polarizationDualLattice Γ H) := by
  classical
  obtain ⟨ι, _, _, b, rfl⟩ := ZLattice.exists_basis_span_eq ℝ Γ
  rw [polarizationDualLattice_def,
    LinearMap.BilinForm.dualSubmodule_span_of_basis (hermitianImForm H)
      hH.nondegenerate_hermitianImForm b]
  infer_instance

/-- For any Hermitian metric `H`, `polarizationDualLattice Γ H` is a full `ℤ`-lattice in `V`. -/
theorem IsHermitianMetric.isZLattice_polarizationDualLattice {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
    (hH : IsHermitianMetric H) :
    have : DiscreteTopology (polarizationDualLattice Γ H) :=
      hH.discreteTopology_polarizationDualLattice
    IsZLattice ℝ (polarizationDualLattice Γ H) := by
  have : DiscreteTopology (polarizationDualLattice Γ H) :=
    hH.discreteTopology_polarizationDualLattice
  refine ⟨?_⟩; classical
  obtain ⟨ι, _, _, b, rfl⟩ := ZLattice.exists_basis_span_eq ℝ Γ
  rw [polarizationDualLattice_def,
    LinearMap.BilinForm.dualSubmodule_span_of_basis (hermitianImForm H)
      hH.nondegenerate_hermitianImForm b]
  exact ZSpan.span_top _

/-- Canonical `ℤ`-linear equivalence `polarizationDualLattice Γ H ≃ₗ[ℤ] Module.Dual ℤ Γ`. -/
def polarizationDualLatticeEquivDual {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hH : IsHermitianMetric H) :
    polarizationDualLattice Γ H ≃ₗ[ℤ] Module.Dual ℤ Γ := by
  let B := hermitianImForm H
  have hB : B.Nondegenerate := hH.nondegenerate_hermitianImForm
  have hinj := B.dualSubmoduleToDual_injective hB Γ IsZLattice.span_top
  have hsurj : Surjective (B.dualSubmoduleToDual Γ) := by
    classical
    intro φ
    have : Module.Finite ℤ Γ := ZLattice.module_finite ℝ Γ
    have : Module.Free ℤ Γ := ZLattice.module_free ℝ Γ
    let b := Module.Free.chooseBasis ℤ Γ
    let bDual := B.dualBasis hB (b.ofZLatticeBasis ℝ Γ)
    let w : V := ∑ i, (φ (b i) : ℝ) • bDual i
    have hw_eval (y : Γ) : B w y = (φ y : ℝ) := by
      have hlin : (B w).restrictScalars ℤ ∘ₗ Γ.subtype = (Algebra.linearMap ℤ ℝ).comp φ := by
        refine b.ext fun j ↦ ?_
        have hbj : ((b j : Γ) : V) = b.ofZLatticeBasis ℝ Γ j := (b.ofZLatticeBasis_apply ℝ Γ j).symm
        simp only [w, LinearMap.comp_apply, LinearMap.coe_restrictScalars, Submodule.coe_subtype,
          Algebra.linearMap_apply, eq_intCast, map_sum, map_smul, LinearMap.sum_apply,
          LinearMap.smul_apply, smul_eq_mul]
        rw [hbj, Finset.sum_eq_single j]
        · rw [B.apply_dualBasis_left]; simp
        · intro i _ hij; rw [B.apply_dualBasis_left]; simp [hij.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      exact DFunLike.congr_fun hlin y
    have hw_mem : w ∈ B.dualSubmodule Γ :=
      B.mem_dualSubmodule.mpr fun γ hγ ↦ Submodule.mem_one.mpr ⟨φ ⟨γ, hγ⟩, (hw_eval ⟨γ, hγ⟩).symm⟩
    refine ⟨⟨w, hw_mem⟩, LinearMap.ext fun y ↦ Int.cast_injective (α := ℝ) ?_⟩
    simpa only [LinearMap.BilinForm.dualSubmoduleToDual_apply_apply, algebraMap_int_eq, eq_intCast,
      hw_eval y] using B.dualSubmodulePairing_spec ⟨w, hw_mem⟩ y
  exact LinearEquiv.ofBijective (B.dualSubmoduleToDual Γ) ⟨hinj, hsurj⟩

@[simp] theorem cast_polarizationDualLatticeEquivDual_apply {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
    (hH : IsHermitianMetric H) (w : polarizationDualLattice Γ H) (y : Γ) :
    ((polarizationDualLatticeEquivDual hH w y : ℤ) : ℝ) = (H w y).im := by
  rw [polarizationDualLatticeEquivDual]
  exact (hermitianImForm H).dualSubmodulePairing_spec w y

/-- **Self-duality characterization of principal polarizations** (`Birkenhake–Lange`, §2.4):
`IsPrincipalPolarization Γ H ↔ IsHermitianPolarization Γ H ∧ polarizationDualLattice Γ H = Γ`. -/
theorem isPrincipalPolarization_iff_polarizationDualLattice_eq {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} :
    IsPrincipalPolarization Γ H ↔
      IsHermitianPolarization Γ H ∧ polarizationDualLattice Γ H = Γ := by
  rw [isPrincipalPolarization_iff_bijective_hermitianImIntForm]
  refine ⟨fun ⟨h, hbij⟩ ↦ ⟨h, le_antisymm (fun w hw ↦ ?_) h.le_polarizationDualLattice⟩,
    fun ⟨h, heq⟩ ↦ ⟨h, ?_⟩⟩
  · obtain ⟨x, hx⟩ := hbij.2 (polarizationDualLatticeEquivDual h.isHermitianMetric ⟨w, hw⟩)
    have hdiff (y : Γ) : hermitianImForm H (w - x.1) y.1 = 0 := by
      have hxy := congrArg (fun φ : Module.Dual ℤ Γ ↦ (φ y : ℝ)) hx
      simp only [cast_hermitianImIntForm_apply,
        cast_polarizationDualLatticeEquivDual_apply (Γ := Γ)] at hxy
      simp [hermitianImForm_apply, hxy]
    have hlin : hermitianImForm H (w - x.1) = 0 :=
      LinearMap.ext_on IsZLattice.span_top fun y hy ↦ hdiff ⟨y, hy⟩
    have hzero : w - x.1 = 0 := h.isHermitianMetric.nondegenerate_hermitianImForm.1 (w - x.1)
      fun u ↦ DFunLike.congr_fun hlin u
    exact sub_eq_zero.mp hzero ▸ x.2
  · let eEquiv := (LinearEquiv.ofEq Γ (polarizationDualLattice Γ H) heq.symm).trans
      (polarizationDualLatticeEquivDual (Γ := Γ) h.isHermitianMetric)
    have hcomp : ⇑(hermitianImIntForm Γ H h) = ⇑eEquiv := by
      ext x y; apply Int.cast_injective (α := ℝ)
      rw [cast_hermitianImIntForm_apply, LinearEquiv.trans_apply,
        cast_polarizationDualLatticeEquivDual_apply (Γ := Γ)]; rfl
    exact hcomp ▸ eEquiv.bijective

end RiemannFormAndDualLatticeImplicit

/-! ### Part 2c: Symplectic `ℤ`-basis existence and unimodularity for principal polarizations -/

section SymplecticBasis

private def finTwoSumFinSumEquiv (m : ℕ) :
    Fin 2 ⊕ (Fin m ⊕ Fin m) ≃ Fin (m + 1) ⊕ Fin (m + 1) where
  toFun | .inl 0 => .inl 0 | .inl 1 => .inr 0 | .inr (.inl a) => .inl a.succ
        | .inr (.inr a) => .inr a.succ
  invFun | .inl x => Fin.cases (.inl 0) (fun a ↦ .inr (.inl a)) x
         | .inr x => Fin.cases (.inl 1) (fun a ↦ .inr (.inr a)) x
  left_inv | .inl i => by fin_cases i <;> rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl
  right_inv | .inl x => by cases x using Fin.cases <;> rfl
            | .inr x => by cases x using Fin.cases <;> rfl

private theorem det_fromBlocks_zero_one_neg_one_zero {R : Type*} [CommRing R] (m : ℕ) :
    (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) R)
      (1 : Matrix (Fin m) (Fin m) R) (-1) 0).det = 1 := by
  let I : Matrix (Fin m) (Fin m) R := 1; let O : Matrix (Fin m) (Fin m) R := 0
  have h1 : (Matrix.fromBlocks I (-I) O I).det = 1 := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  have hprod : Matrix.fromBlocks I (-I) O I * Matrix.fromBlocks O I (-I) O =
      Matrix.fromBlocks I I (-I) O := by rw [Matrix.fromBlocks_multiply]; simp [I, O]
  have h2 : (Matrix.fromBlocks I I (-I) O).det = 1 := by
    rw [Matrix.det_fromBlocks_one₁₁]; simp [I, O]
  have hdet := congrArg Matrix.det hprod
  rwa [Matrix.det_mul, h1, one_mul, h2] at hdet

private theorem exists_basis_toMatrix_eq_J_int_aux (n : ℕ) :
    ∀ (M : Type*) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M],
      Module.finrank ℤ M = n → ∀ (E : LinearMap.BilinForm ℤ M), E.IsAlt → Bijective E →
        ∃ (m : ℕ) (b : Module.Basis (Fin m ⊕ Fin m) ℤ M),
          LinearMap.BilinForm.toMatrix b E = Matrix.J (Fin m) ℤ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro M _ _ _ hn E hAlt hbij
    rcases subsingleton_or_nontrivial M with hM | hM
    · exact ⟨0, Module.Basis.empty M, Matrix.ext fun i ↦ isEmptyElim i⟩
    let b₀ := Module.Free.chooseBasis ℤ M
    have hι : Nonempty (Module.Free.ChooseBasisIndex ℤ M) := by
      by_contra! hEmpty; exact not_subsingleton M b₀.equivFun.toEquiv.subsingleton
    obtain ⟨i₀⟩ := hι; let e : M := b₀ i₀
    obtain ⟨f, hf⟩ := hbij.2 (b₀.coord i₀)
    have hfe : E f e = 1 := by
      rw [hf, Module.Basis.coord_apply, b₀.repr_self, Finsupp.single_eq_same]
    have hef : E e f = -1 := by rw [← hAlt.neg_eq, hfe]
    let Z : Submodule ℤ M := E.orthogonal (Submodule.span ℤ {e, f})
    have hZ_pair (z : Z) : E e z.1 = 0 ∧ E f z.1 = 0 :=
      ⟨LinearMap.BilinForm.mem_orthogonal_iff.mp z.2 e (Submodule.subset_span (by simp)),
        LinearMap.BilinForm.mem_orthogonal_iff.mp z.2 f (Submodule.subset_span (by simp))⟩
    let toM : ((Fin 2 → ℤ) × Z) →ₗ[ℤ] M :=
      { toFun := fun p ↦ p.1 0 • e + p.1 1 • f + p.2.1
        map_add' := fun p q ↦ by
          change (p.1 0 + q.1 0) • e + (p.1 1 + q.1 1) • f + (p.2.1 + q.2.1) = _
          simp only [add_smul]; abel
        map_smul' := fun k p ↦ by
          change (k * p.1 0) • e + (k * p.1 1) • f + k • p.2.1 =
            k • (p.1 0 • e + p.1 1 • f + p.2.1)
          simp only [mul_smul, smul_add] }
    let invM : M → (Fin 2 → ℤ) × Z := fun u ↦
      (![E f u, -E e u],
        ⟨u - E f u • e + E e u • f, hAlt.sub_smul_add_smul_mem_orthogonal_span_pair hfe u⟩)
    have hleft : LeftInverse invM toM := fun ⟨c, z⟩ ↦ by
      obtain ⟨hez, hfz⟩ := hZ_pair z
      have hfu : E f (c 0 • e + c 1 • f + z.1) = c 0 := by
        simp [map_add, map_smul, hfe, hAlt.self_eq_zero, hfz]
      have heu : E e (c 0 • e + c 1 • f + z.1) = -c 1 := by
        simp [map_add, map_smul, hef, hAlt.self_eq_zero, hez]
      refine Prod.ext (funext fun i ↦ ?_) (Subtype.ext ?_)
      · dsimp only [invM, toM]; fin_cases i; · exact hfu
        simp [heu]
      · change (c 0 • e + c 1 • f + z.1) - E f (c 0 • e + c 1 • f + z.1) • e +
          E e (c 0 • e + c 1 • f + z.1) • f = z.1
        rw [hfu, heu, neg_smul]; abel
    have hright : RightInverse invM toM := fun u ↦ by
      change E f u • e + (-E e u) • f + (u - E f u • e + E e u • f) = u; rw [neg_smul]; abel
    let Φ : ((Fin 2 → ℤ) × Z) ≃ₗ[ℤ] M := ⟨toM, invM, hleft, hright⟩
    have hdim : 2 + Module.finrank ℤ Z = n := by
      rw [← hn, ← Φ.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun]
    have hEZ_bij : Bijective (E.restrict Z) := by
      refine ⟨fun z₁ z₂ hz ↦ ?_, fun ψ ↦ ?_⟩
      · let d : Z := z₁ - z₂
        have hd0 : (E.restrict Z) d = 0 := by simp [d, map_sub, hz]
        obtain ⟨hez, hfz⟩ := hZ_pair d
        have hde : E d.1 e = 0 := by rw [← hAlt.neg_eq e, hez, neg_zero]
        have hdf : E d.1 f = 0 := by rw [← hAlt.neg_eq f, hfz, neg_zero]
        have hall : E d.1 = 0 := LinearMap.ext fun u ↦ by
          rw [← hright u]; change E d.1 (E f u • e + (-E e u) • f + (invM u).2.1) = 0
          have hw : E d.1 (invM u).2.1 = 0 := DFunLike.congr_fun hd0 (invM u).2
          rw [map_add, map_add, map_smul, map_smul, hde, hdf, hw, smul_zero, smul_zero,
            add_zero, add_zero]
        exact sub_eq_zero.mp (Subtype.ext (hbij.1 (hall.trans (map_zero E).symm)))
      · let πZ : M →ₗ[ℤ] Z := (LinearMap.snd ℤ (Fin 2 → ℤ) Z).comp Φ.symm.toLinearMap
        obtain ⟨x₀, hx₀⟩ := hbij.2 (ψ.comp πZ)
        have hπe : πZ e = 0 := by rw [show e = Φ (![1, 0], 0) by simp [Φ, toM]]; simp [πZ]
        have hπf : πZ f = 0 := by rw [show f = Φ (![0, 1], 0) by simp [Φ, toM]]; simp [πZ]
        have hx₀e : E e x₀ = 0 := by
          rw [← hAlt.neg_eq x₀ e, hx₀, LinearMap.comp_apply, hπe, map_zero, neg_zero]
        have hx₀f : E f x₀ = 0 := by
          rw [← hAlt.neg_eq x₀ f, hx₀, LinearMap.comp_apply, hπf, map_zero, neg_zero]
        have hx₀Z : x₀ ∈ Z := LinearMap.BilinForm.mem_orthogonal_iff.mpr fun u hu ↦
          Submodule.span_induction (p := fun w _ ↦ E w x₀ = 0)
            (fun w hw ↦ (mem_insert_iff.mp hw).elim (· ▸ hx₀e)
              fun hw₂ ↦ (mem_singleton_iff.mp hw₂) ▸ hx₀f)
            (by simp) (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ _ h₁ ↦ by simp [h₁]) hu
        refine ⟨⟨x₀, hx₀Z⟩, LinearMap.ext fun z ↦ ?_⟩
        have hπz : πZ z.1 = z := by
          conv_lhs => rw [show z.1 = Φ (0, z) by simp [Φ, toM]]
          simp [πZ]
        change E x₀ z.1 = ψ z; rw [hx₀, LinearMap.comp_apply, hπz]
    obtain ⟨m, c, hc⟩ := ih (Module.finrank ℤ Z) (by omega) Z rfl (E.restrict Z)
      (fun z ↦ hAlt z.1) hEZ_bij
    let b := (((Pi.basisFun ℤ (Fin 2)).prod c).map Φ).reindex (finTwoSumFinSumEquiv m)
    refine ⟨m + 1, b, Matrix.ext fun i j ↦ ?_⟩
    rw [LinearMap.BilinForm.toMatrix_apply]
    have hb_inl0 : b (.inl 0) = e := by simp [b, finTwoSumFinSumEquiv, Φ, toM]
    have hb_inr0 : b (.inr 0) = f := by simp [b, finTwoSumFinSumEquiv, Φ, toM]
    have hb_inl_s (a : Fin m) : b (.inl a.succ) = (c (.inl a) : M) := by
      simp [b, finTwoSumFinSumEquiv, Φ, toM]
    have hb_inr_s (a : Fin m) : b (.inr a.succ) = (c (.inr a) : M) := by
      simp [b, finTwoSumFinSumEquiv, Φ, toM]
    have hc_val (x y : Fin m ⊕ Fin m) : E (c x) (c y) = Matrix.J (Fin m) ℤ x y := by
      rw [← hc, LinearMap.BilinForm.toMatrix_apply]; rfl
    have hec (x : Fin m ⊕ Fin m) : E e (c x) = 0 := (hZ_pair (c x)).1
    have hfc (x : Fin m ⊕ Fin m) : E f (c x) = 0 := (hZ_pair (c x)).2
    have hce (x : Fin m ⊕ Fin m) : E (c x) e = 0 := by rw [← hAlt.neg_eq e, hec, neg_zero]
    have hcf (x : Fin m ⊕ Fin m) : E (c x) f = 0 := by rw [← hAlt.neg_eq f, hfc, neg_zero]
    rcases i with i | i <;> rcases j with j | j <;>
      cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [hb_inl0, hb_inr0, hb_inl_s, hb_inr_s, Matrix.J, Matrix.fromBlocks, hfe, hef,
        hAlt.self_eq_zero, hc_val, hec, hfc, hce, hcf, Matrix.one_apply, Fin.succ_inj,
        Fin.succ_ne_zero, fun a : Fin m ↦ (Fin.succ_ne_zero a).symm]

/-- **Symplectic `ℤ`-basis theorem for principal polarizations**: for `g = finrank ℂ V`, `Γ` admits
a `ℤ`-basis indexed by `Fin g ⊕ Fin g` in which `hermitianImIntForm Γ H h.isHermitianPolarization`
has block matrix `Matrix.fromBlocks 0 1 (-1) 0` and determinant `1`. -/
theorem exists_symplectic_basis_of_isPrincipalPolarization
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
    {Γ : Submodule ℤ V} [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (h : IsPrincipalPolarization Γ H) :
    ∃ b : Module.Basis (Fin (Module.finrank ℂ V) ⊕ Fin (Module.finrank ℂ V)) ℤ Γ,
      LinearMap.BilinForm.toMatrix b (hermitianImIntForm Γ H h.isHermitianPolarization) =
        Matrix.fromBlocks 0 1 (-1) 0 ∧
      (LinearMap.BilinForm.toMatrix b
        (hermitianImIntForm Γ H h.isHermitianPolarization)).det = 1 := by
  have : Module.Finite ℤ Γ := ZLattice.module_finite ℝ Γ
  have : Module.Free ℤ Γ := ZLattice.module_free ℝ Γ
  obtain ⟨_, hbij⟩ := isPrincipalPolarization_iff_bijective_hermitianImIntForm.mp h
  obtain ⟨m, b₀, hb₀⟩ := exists_basis_toMatrix_eq_J_int_aux (Module.finrank ℤ Γ) Γ rfl
    (hermitianImIntForm Γ H h.isHermitianPolarization)
    (isAlt_hermitianImIntForm h.isHermitianPolarization) hbij
  have hm : m = Module.finrank ℂ V := by
    have hrankR : Module.finrank ℝ V = Module.finrank ℤ Γ := by
      rw [Module.finrank_eq_card_basis (b₀.ofZLatticeBasis ℝ Γ), Module.finrank_eq_card_basis b₀]
    have hrankC : Module.finrank ℝ V = 2 * Module.finrank ℂ V := finrank_real_of_complex V
    have hcard : Module.finrank ℤ Γ = 2 * m := by
      rw [Module.finrank_eq_card_basis b₀, Fintype.card_sum, Fintype.card_fin, two_mul]
    omega
  subst hm
  let σ := Equiv.sumComm (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V))
  let b := b₀.reindex σ
  have hmat : LinearMap.BilinForm.toMatrix b (hermitianImIntForm Γ H h.isHermitianPolarization) =
      Matrix.fromBlocks 0 1 (-1) 0 := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, Module.Basis.reindex_apply, Module.Basis.reindex_apply]
    have hij := congrFun (congrFun hb₀ (σ.symm i)) (σ.symm j)
    rw [LinearMap.BilinForm.toMatrix_apply] at hij; rw [hij]
    rcases i with i | i <;> rcases j with j | j <;> simp [σ, Matrix.J, Matrix.fromBlocks]
  exact ⟨b, hmat, hmat.symm ▸ det_fromBlocks_zero_one_neg_one_zero (Module.finrank ℂ V)⟩

/-- In **every** `ℤ`-basis `c` of `Γ`, the Gram matrix of a principal polarization has determinant
`1`. -/
theorem IsPrincipalPolarization.det_toMatrix_hermitianImIntForm_eq_one
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
    {Γ : Submodule ℤ V} [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (h : IsPrincipalPolarization Γ H)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (c : Module.Basis ι ℤ Γ) :
    (LinearMap.BilinForm.toMatrix c
      (hermitianImIntForm Γ H h.isHermitianPolarization)).det = 1 := by
  let E := hermitianImIntForm Γ H h.isHermitianPolarization
  obtain ⟨b, _, hb_det⟩ := exists_symplectic_basis_of_isPrincipalPolarization h
  let e : ι ≃ Fin (Module.finrank ℂ V) ⊕ Fin (Module.finrank ℂ V) := c.indexEquiv b
  let b' : Module.Basis ι ℤ Γ := b.reindex e.symm
  have hb'_det : (LinearMap.BilinForm.toMatrix b' E).det = 1 := by
    have hsub : LinearMap.BilinForm.toMatrix b' E =
        (LinearMap.BilinForm.toMatrix b E).submatrix e e := by
      ext i j; simp [b', LinearMap.BilinForm.toMatrix_apply]
    rw [hsub, Matrix.det_submatrix_equiv_self, hb_det]
  obtain ⟨u, hu⟩ := b'.isUnit_det c; rw [Module.Basis.det_apply] at hu
  have hsq : ((b'.toMatrix c).det) ^ 2 = 1 := by
    rw [← hu, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one]
  have hdet := congrArg Matrix.det (LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b' c E)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hb'_det, mul_one, ← sq, hsq] at hdet
  exact hdet.symm

end SymplecticBasis

/-! ### Part 3: Polarized automorphisms and transport of polarizations -/

section PolarizedAutDefs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  (Γ : Submodule ℤ V) [DiscreteTopology Γ] [IsZLattice ℝ Γ]

/-- Subgroup of `ComplexTorusAut Γ` whose `ℂ`-linear lift `analyticRep Γ φ` preserves `H`. -/
def polarizedAutSubgroup (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) : Subgroup (ComplexTorusAut Γ) where
  carrier := {φ : ComplexTorusAut Γ |
    ∀ x y : V, H (analyticRep Γ (φ : ComplexTorusEnd Γ) x)
      (analyticRep Γ (φ : ComplexTorusEnd Γ) y) = H x y}
  one_mem' x y := by change H ((analyticRep Γ 1) x) ((analyticRep Γ 1) y) = H x y; rw [map_one]; rfl
  mul_mem' {φ ψ} hφ hψ x y := by
    change H ((analyticRep Γ (φ * ψ)) x) ((analyticRep Γ (φ * ψ)) y) = H x y
    rw [map_mul]; exact (hφ (analyticRep Γ ψ x) (analyticRep Γ ψ y)).trans (hψ x y)
  inv_mem' {φ} hφ x y := by
    have hcancel (z : V) : analyticRep Γ (φ : ComplexTorusEnd Γ)
        (analyticRep Γ ((φ⁻¹ : ComplexTorusAut Γ) : ComplexTorusEnd Γ) z) = z := by
      change (analyticRep Γ (φ : ComplexTorusEnd Γ) *
        analyticRep Γ ((φ⁻¹ : ComplexTorusAut Γ) : ComplexTorusEnd Γ)) z = z
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]; rfl
    have h := hφ (analyticRep Γ ((φ⁻¹ : ComplexTorusAut Γ) : ComplexTorusEnd Γ) x)
      (analyticRep Γ ((φ⁻¹ : ComplexTorusAut Γ) : ComplexTorusEnd Γ) y)
    rwa [hcancel x, hcancel y, eq_comm] at h

/-- Type abbreviation for the group of polarized automorphisms of `(V / Γ, H)`. -/
abbrev PolarizedTorusAut (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) := polarizedAutSubgroup Γ H

theorem polarizedAutSubgroup_def (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) :
    (polarizedAutSubgroup Γ H : Set (ComplexTorusAut Γ)) =
      {φ : ComplexTorusAut Γ |
        ∀ x y : V, H (analyticRep Γ (φ : ComplexTorusEnd Γ) x)
          (analyticRep Γ (φ : ComplexTorusEnd Γ) y) = H x y} := by rfl

end PolarizedAutDefs

section PolarizedAutLemmas

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  {Γ : Submodule ℤ V} [DiscreteTopology Γ] [IsZLattice ℝ Γ]

@[grind =] theorem mem_polarizedAutSubgroup_iff {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
    {φ : ComplexTorusAut Γ} :
    φ ∈ polarizedAutSubgroup Γ H ↔
      ∀ x y : V, H (analyticRep Γ (φ : ComplexTorusEnd Γ) x)
        (analyticRep Γ (φ : ComplexTorusEnd Γ) y) = H x y := by rfl

/-- `φ ∈ polarizedAutSubgroup Γ H` iff `rationalRep Γ φ` preserves `(H x y).im` on `Γ × Γ`. -/
theorem mem_polarizedAutSubgroup_iff_rationalRep {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
    {φ : ComplexTorusAut Γ} :
    φ ∈ polarizedAutSubgroup Γ H ↔
      ∀ x y : Γ, (H (rationalRep Γ φ x) (rationalRep Γ φ y)).im = (H x y).im := by
  refine ⟨fun hφ x y ↦ by
      rw [rationalRep_apply_coe, rationalRep_apply_coe, mem_polarizedAutSubgroup_iff.mp hφ x.1 y.1],
    fun hrat ↦ mem_polarizedAutSubgroup_iff.mpr ?_⟩
  let A : V →ₗ[ℂ] V := analyticRep Γ (φ : ComplexTorusEnd Γ)
  have him : (hermitianImForm H).compl₁₂ (A.restrictScalars ℝ) (A.restrictScalars ℝ) =
      hermitianImForm H :=
    LinearMap.ext_on IsZLattice.span_top fun x hx ↦
      LinearMap.ext_on IsZLattice.span_top fun y hy ↦ hrat ⟨x, hx⟩ ⟨y, hy⟩
  have him_pt (u v : V) : hermitianImForm H (A u) (A v) = hermitianImForm H u v :=
    DFunLike.congr_fun (DFunLike.congr_fun him u) v
  intro x y
  rw [hermitian_eq_of_hermitianImForm H (A x) (A y), hermitian_eq_of_hermitianImForm H x y,
    ← map_smul A Complex.I x, him_pt (Complex.I • x) y, him_pt x y]

private lemma continuous_sum_finset {X : Type*} [TopologicalSpace X] {ι : Type*} (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Finiteness of the polarized automorphism group** (`Birkenhake–Lange`, Proposition 5.1.8): for
any Hermitian metric `H` on `(V, Γ)`, `PolarizedTorusAut Γ H` is finite. -/
theorem finite_polarizedAutSubgroup {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hH : IsHermitianMetric H) :
    Finite (PolarizedTorusAut Γ H) := by
  classical
  have : Module.Finite ℤ Γ := ZLattice.module_finite ℝ Γ
  have : Module.Free ℤ Γ := ZLattice.module_free ℝ Γ
  let B := hermitianImForm H; let bR := Module.finBasis ℝ V
  let coord : V →ₗ[ℝ] Fin (Module.finrank ℝ V) → ℝ := bR.equivFun.toLinearMap
  have hexp (u w : V) : B u w = ∑ i, ∑ j, coord u i * (coord w j * B (bR i) (bR j)) := by
    conv_lhs => rw [← bR.sum_repr u]
    rw [map_sum, LinearMap.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [← bR.sum_repr w]
    simp only [coord, LinearMap.map_smul, LinearMap.smul_apply, map_sum, smul_eq_mul]; rfl
  let q : V → ℝ := fun v ↦ (H v v).re
  have hq_eq : q = fun v ↦ ∑ i, ∑ j, coord (Complex.I • v) i * (coord v j * B (bR i) (bR j)) := by
    ext v; exact (hermitianImForm_I_smul_self_eq_re H v).symm.trans (hexp (Complex.I • v) v)
  have hcont : Continuous coord := coord.continuous_of_finiteDimensional
  have hq_cont : Continuous q := by
    rw [hq_eq]
    refine continuous_sum_finset Finset.univ _ fun i _ ↦ continuous_sum_finset Finset.univ _
      fun j _ ↦ ((continuous_apply i).comp (hcont.comp (continuous_const_smul Complex.I))).mul
        (((continuous_apply j).comp hcont).mul continuous_const)
  have hq_smul (t : ℝ) (v : V) : q (t • v) = t ^ 2 * q v := by
    change (H (t • v) (t • v)).re = t ^ 2 * (H v v).re
    rw [← hermitianImForm_I_smul_self_eq_re, ← hermitianImForm_I_smul_self_eq_re,
      show Complex.I • (t • v) = t • (Complex.I • v) by
        rw [← Complex.coe_smul, smul_comm Complex.I (t : ℂ), Complex.coe_smul],
      (hermitianImForm H).map_smul t (Complex.I • v), LinearMap.smul_apply,
      (hermitianImForm H (Complex.I • v)).map_smul t v, smul_eq_mul, smul_eq_mul, sq, mul_assoc]
  have hfin_set (R : ℝ) : ({γ : Γ | q (γ : V) ≤ R}).Finite := by
    rcases lt_or_ge R 0 with hR | hR
    · exact Set.finite_empty.subset fun γ hγ ↦
        absurd (lt_of_le_of_lt hγ hR) (not_lt.mpr (hH.self_re_nonneg (γ : V)))
    · by_cases hnt : Nontrivial V
      · obtain ⟨v₀, hv₀, hmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn
          (NormedSpace.sphere_nonempty.mpr zero_le_one) hq_cont.continuousOn
        let c := q v₀
        have hc : 0 < c := hH.self_re_pos (ne_zero_of_mem_unit_sphere ⟨v₀, hv₀⟩)
        have hbound (v : V) : c * ‖v‖ ^ 2 ≤ q v := by
          rcases eq_or_ne v 0 with rfl | hv; · simp [q]
          have hm : c ≤ q (‖v‖⁻¹ • v) := hmin (by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)])
          rw [hq_smul, inv_pow] at hm
          exact (le_inv_mul_iff₀' (pow_pos (norm_pos_iff.mpr hv) 2)).mp hm
        have hclosed_Γ : IsClosed (Γ : Set V) :=
          @AddSubgroup.isClosed_of_discreteTopology _ _ _ _ _ Γ.toAddSubgroup ‹_›
        have hK_fin : (Metric.closedBall (0 : V) (R / c + 1) ∩ (Γ : Set V)).Finite :=
          ((isCompact_closedBall 0 _).inter_right hclosed_Γ).finite
            ((isDiscrete_iff_discreteTopology.mpr ‹DiscreteTopology Γ›).mono inter_subset_right)
        refine (hK_fin.preimage Subtype.coe_injective.injOn).subset fun γ hγ ↦
          ⟨mem_closedBall_zero_iff.mpr ?_, γ.2⟩
        have hsq : ‖(γ : V)‖ ^ 2 ≤ R / c := (le_div_iff₀' hc).mpr ((hbound (γ : V)).trans hγ)
        nlinarith [sq_nonneg (‖(γ : V)‖ - 1), norm_nonneg (γ : V), div_nonneg hR hc.le]
      · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
        have : Subsingleton Γ := Subtype.coe_injective.subsingleton
        exact Set.toFinite _
  let b := Module.Free.chooseBasis ℤ Γ
  let S := fun i ↦ {γ : Γ | q (γ : V) ≤ q (b i : V)}
  have : ∀ i, Finite (S i) := fun i ↦ (hfin_set _).to_subtype
  let ev : PolarizedTorusAut Γ H → ∀ i, S i := fun φ i ↦
    ⟨rationalRep Γ (φ.1 : ComplexTorusEnd Γ) (b i), by
      change (H (analyticRep Γ (φ.1 : ComplexTorusEnd Γ) (b i : V))
        (analyticRep Γ (φ.1 : ComplexTorusEnd Γ) (b i : V))).re ≤ _
      rw [mem_polarizedAutSubgroup_iff.mp φ.2]⟩
  exact Finite.of_injective ev fun φ ψ h ↦ Subtype.ext <| Units.ext <|
    rationalRep_injective Γ <| b.ext fun i ↦ congrArg Subtype.val (congrFun h i)

end PolarizedAutLemmas

section Transport

variable {V V' : Type*}

/-- Transport `H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ` along `e : V ≃ₗ[ℂ] V'` via
`transportHermitian e H x' y' = H (e.symm x') (e.symm y')`. -/
def transportHermitian [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (e : V ≃ₗ[ℂ] V') (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) : V' →ₗ[ℂ] V' →ₗ⋆[ℂ] ℂ where
  toFun x' := (H (e.symm x')).comp (e.symm.toLinearMap.restrictScalars ℂ)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem transportHermitian_def [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (e : V ≃ₗ[ℂ] V') (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (x' y' : V') :
    transportHermitian e H x' y' = H (e.symm x') (e.symm y') := by rfl
@[simp, grind =] theorem transportHermitian_apply [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] (e : V ≃ₗ[ℂ] V') (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (x' y' : V') :
    transportHermitian e H x' y' = H (e.symm x') (e.symm y') := by rfl
/-- Evaluating `transportHermitian e H` at `(e x, e y)` recovers `H x y`. -/
theorem transportHermitian_map_apply [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] (e : V ≃ₗ[ℂ] V') (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (x y : V) :
    transportHermitian e H (e x) (e y) = H x y := by simp
@[simp] theorem transportHermitian_refl [AddCommGroup V] [Module ℂ V] (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) :
    transportHermitian (LinearEquiv.refl ℂ V) H = H := by ext; simp
@[simp] theorem transportHermitian_trans {V'' : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] [AddCommGroup V''] [Module ℂ V'']
    (e₁ : V ≃ₗ[ℂ] V') (e₂ : V' ≃ₗ[ℂ] V'') (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) :
    transportHermitian (e₁.trans e₂) H = transportHermitian e₂ (transportHermitian e₁ H) := by
  ext; simp
@[simp] theorem isHermitianMetric_transportHermitian_iff [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] (e : V ≃ₗ[ℂ] V') (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) :
    IsHermitianMetric (transportHermitian e H) ↔ IsHermitianMetric H :=
  ⟨fun h ↦ ⟨fun x y ↦ by simpa using h.conj_symm (e x) (e y),
      fun _ hx ↦ by simpa using h.self_re_pos (e.map_ne_zero_iff.mpr hx)⟩,
    fun h ↦ ⟨fun x' y' ↦ h.conj_symm (e.symm x') (e.symm y'),
      fun _ hx' ↦ h.self_re_pos (e.symm.map_ne_zero_iff.mpr hx')⟩⟩

/-- Transport of `polarizationDualLattice` along `e : V ≃ₗ[ℂ] V'` carrying `Γ` onto `Γ'`. -/
theorem polarizationDualLattice_transport [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] {Γ : Submodule ℤ V} {Γ' : Submodule ℤ V'}
    (e : V ≃ₗ[ℂ] V') (he : Γ.map (e.toLinearMap.restrictScalars ℤ) = Γ')
    (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) :
    polarizationDualLattice Γ' (transportHermitian e H) =
      (polarizationDualLattice Γ H).map (e.toLinearMap.restrictScalars ℤ) := by
  subst he; ext w'
  simp only [mem_polarizationDualLattice_iff, Submodule.mem_map, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_coe, transportHermitian_apply]
  refine ⟨fun h ↦ ⟨e.symm w', fun γ hγ ↦ by simpa using h (e γ) ⟨γ, hγ, rfl⟩,
    e.apply_symm_apply w'⟩, ?_⟩
  rintro ⟨w, hw, rfl⟩ _ ⟨γ, hγ, rfl⟩; simpa using hw γ hγ

/-- **Transport of Hermitian polarizations** along `e : V ≃ₗ[ℂ] V'` mapping `Γ` onto `Γ'`. -/
theorem isHermitianPolarization_transport [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] {Γ : Submodule ℤ V} {Γ' : Submodule ℤ V'}
    (e : V ≃ₗ[ℂ] V') (he : Γ.map (e.toLinearMap.restrictScalars ℤ) = Γ')
    {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} :
    IsHermitianPolarization Γ' (transportHermitian e H) ↔ IsHermitianPolarization Γ H := by
  subst he
  rw [isHermitianPolarization_iff_le_polarizationDualLattice,
    isHermitianPolarization_iff_le_polarizationDualLattice,
    isHermitianMetric_transportHermitian_iff, polarizationDualLattice_transport e rfl H,
    Submodule.map_le_map_iff_of_injective (f := e.toLinearMap.restrictScalars ℤ) e.injective]

private lemma isPrincipalPolarization_of_transport {W W' : Type*}
    [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    {L : Submodule ℤ W} {L' : Submodule ℤ W'} (e : W ≃ₗ[ℂ] W')
    (he : L.map (e.toLinearMap.restrictScalars ℤ) = L') {H : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ}
    (h : IsPrincipalPolarization L H) : IsPrincipalPolarization L' (transportHermitian e H) := by
  let eL : L ≃ₗ[ℤ] L' := (e.restrictScalars ℤ).ofSubmodules L L' he
  have he_symm_coe (x' : L') : e.symm x'.1 = (eL.symm x' : W) :=
    e.injective ((e.apply_symm_apply x'.1).trans
      (congrArg Subtype.val (eL.apply_symm_apply x')).symm)
  refine ⟨(isHermitianPolarization_transport e he).mpr h.1, fun φ' ↦ ?_⟩
  obtain ⟨x, hx, huniq⟩ := h.2 (φ'.comp eL.toLinearMap)
  refine ⟨eL x, fun y' ↦ by simpa [he_symm_coe] using hx (eL.symm y'), fun x' hx' ↦ ?_⟩
  exact eL.symm.injective ((eL.symm_apply_apply x).symm ▸
    (huniq (eL.symm x') fun y ↦ by simpa [he_symm_coe] using hx' (eL y)))

/-- **Transport of principal polarizations** along `e : V ≃ₗ[ℂ] V'` mapping `Γ` onto `Γ'`. -/
theorem isPrincipalPolarization_transport [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] {Γ : Submodule ℤ V} {Γ' : Submodule ℤ V'}
    (e : V ≃ₗ[ℂ] V') (he : Γ.map (e.toLinearMap.restrictScalars ℤ) = Γ')
    {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} :
    IsPrincipalPolarization Γ' (transportHermitian e H) ↔ IsPrincipalPolarization Γ H :=
  ⟨fun h ↦ by
      simpa [← transportHermitian_trans] using isPrincipalPolarization_of_transport e.symm
        ((Submodule.map_symm_eq_iff (e.restrictScalars ℤ)).mpr he) h,
    isPrincipalPolarization_of_transport e he⟩

/-- Transport of Hermitian polarizations along `φ : ComplexTorusHom Γ Γ'` with bijective lift
mapping `Γ` onto `Γ'`. -/
theorem isHermitianPolarization_transport_of_complexTorusHom
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℂ V'] [LocallyCompactSpace V']
    {Γ : Submodule ℤ V} [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {Γ' : Submodule ℤ V'} [DiscreteTopology Γ']
    (φ : ComplexTorusHom Γ Γ') (hbij : Bijective φ.liftLinearMap)
    (hmap : Γ.map (φ.liftLinearMap.restrictScalars ℤ) = Γ') {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} :
    IsHermitianPolarization Γ' (transportHermitian (LinearEquiv.ofBijective φ.liftLinearMap hbij) H)
      ↔ IsHermitianPolarization Γ H :=
  isHermitianPolarization_transport (LinearEquiv.ofBijective φ.liftLinearMap hbij) hmap

/-- Transport of principal polarizations along `φ : ComplexTorusHom Γ Γ'` with bijective lift
mapping `Γ` onto `Γ'`. -/
theorem isPrincipalPolarization_transport_of_complexTorusHom
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℂ V'] [LocallyCompactSpace V']
    {Γ : Submodule ℤ V} [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {Γ' : Submodule ℤ V'} [DiscreteTopology Γ']
    (φ : ComplexTorusHom Γ Γ') (hbij : Bijective φ.liftLinearMap)
    (hmap : Γ.map (φ.liftLinearMap.restrictScalars ℤ) = Γ') {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} :
    IsPrincipalPolarization Γ' (transportHermitian (LinearEquiv.ofBijective φ.liftLinearMap hbij) H)
      ↔ IsPrincipalPolarization Γ H :=
  isPrincipalPolarization_transport (LinearEquiv.ofBijective φ.liftLinearMap hbij) hmap

private lemma map_conj_lattice_eq {W W' : Type*} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup W'] [Module ℂ W'] {L : Submodule ℤ W} {L' : Submodule ℤ W'}
    (e : W ≃ₗ[ℂ] W') (he : L.map (e.toLinearMap.restrictScalars ℤ) = L')
    {u : W ≃ₗ[ℂ] W} (hu : L.map (u.toLinearMap.restrictScalars ℤ) = L) :
    L'.map (((e.symm.trans u).trans e).toLinearMap.restrictScalars ℤ) = L' := by
  rw [← he]
  change (L.map (e.toLinearMap.restrictScalars ℤ)).map ((e.toLinearMap.restrictScalars ℤ).comp
    ((u.toLinearMap.restrictScalars ℤ).comp (e.symm.toLinearMap.restrictScalars ℤ))) = _
  rw [← Submodule.map_comp, LinearMap.comp_assoc, LinearMap.comp_assoc,
    show (e.symm.toLinearMap.restrictScalars ℤ).comp (e.toLinearMap.restrictScalars ℤ) =
      LinearMap.id by ext; simp, LinearMap.comp_id, Submodule.map_comp, hu]

/-- Group isomorphism `PolarizedTorusAut Γ H ≃* PolarizedTorusAut Γ' (transportHermitian e H)`
induced by `e : V ≃ₗ[ℂ] V'` with `Γ.map e = Γ'`. -/
def polarizedAutMulEquivOfLinearEquiv
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℝ V']
    {Γ : Submodule ℤ V} [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {Γ' : Submodule ℤ V'} [DiscreteTopology Γ'] [IsZLattice ℝ Γ']
    (e : V ≃ₗ[ℂ] V') (he : Γ.map (e.toLinearMap.restrictScalars ℤ) = Γ')
    (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) :
    PolarizedTorusAut Γ H ≃* PolarizedTorusAut Γ' (transportHermitian e H) := by
  let conjStab : {u : V ≃ₗ[ℂ] V // Γ.map (u.toLinearMap.restrictScalars ℤ) = Γ} ≃*
      {u' : V' ≃ₗ[ℂ] V' // Γ'.map (u'.toLinearMap.restrictScalars ℤ) = Γ'} :=
    { toFun := fun u ↦ ⟨(e.symm.trans u.1).trans e, map_conj_lattice_eq e he u.2⟩
      invFun := fun u' ↦ ⟨(e.trans u'.1).trans e.symm,
        map_conj_lattice_eq e.symm ((Submodule.map_symm_eq_iff (e.restrictScalars ℤ)).mpr he) u'.2⟩
      left_inv := fun _ ↦ Subtype.ext <| LinearEquiv.ext fun _ ↦ by simp
      right_inv := fun _ ↦ Subtype.ext <| LinearEquiv.ext fun _ ↦ by simp
      map_mul' := fun u₁ u₂ ↦ Subtype.ext <| LinearEquiv.ext fun x' ↦ by
        change e (u₁.1 (u₂.1 (e.symm x'))) = e (u₁.1 (e.symm (e (u₂.1 (e.symm x'))))); simp }
  let Φ : ComplexTorusAut Γ ≃* ComplexTorusAut Γ' :=
    (ComplexTorusAut.mulEquivLinearEquiv (Γ := Γ)).trans
      (conjStab.trans (ComplexTorusAut.mulEquivLinearEquiv (Γ := Γ')).symm)
  have hΦ_lift (φ : ComplexTorusAut Γ) (x' : V') :
      analyticRep Γ' (Φ φ : ComplexTorusEnd Γ') x' =
        e (analyticRep Γ (φ : ComplexTorusEnd Γ) (e.symm x')) :=
    congrArg (fun v : V' ≃ₗ[ℂ] V' ↦ v x')
      (congrArg Subtype.val ((ComplexTorusAut.mulEquivLinearEquiv (Γ := Γ')).apply_symm_apply
        (conjStab (ComplexTorusAut.mulEquivLinearEquiv φ))))
  refine (Φ.subgroupMap (polarizedAutSubgroup Γ H)).trans (MulEquiv.subgroupCongr ?_)
  ext φ'; obtain ⟨φ, rfl⟩ := Φ.surjective φ'
  simp only [Subgroup.mem_map, mem_polarizedAutSubgroup_iff]
  refine ⟨fun ⟨ψ, hψ, hψeq⟩ x' y' ↦ ?_, fun h ↦ ⟨φ, fun x y ↦ ?_, rfl⟩⟩
  · obtain rfl : ψ = φ := Φ.injective hψeq
    rw [hΦ_lift, hΦ_lift, transportHermitian_map_apply, transportHermitian_apply]; exact hψ _ _
  · have hxy := h (e x) (e y)
    change transportHermitian e H (analyticRep Γ' (Φ φ) (e x)) (analyticRep Γ' (Φ φ) (e y)) =
      transportHermitian e H (e x) (e y) at hxy
    rwa [hΦ_lift, hΦ_lift, e.symm_apply_apply, e.symm_apply_apply,
      transportHermitian_map_apply, transportHermitian_map_apply] at hxy

end Transport

/-! ### Part 4: Standard Gaussian polarizations, order-`4` automorphisms, and `j = 1728` curve -/

section GaussianWitnesses

open PaperLib.Geometry.Complex (gaussianLattice GaussianComplexTorus)

private lemma mem_gaussianLattice_iff_exists_gaussianInt (z : ℂ) :
    z ∈ gaussianLattice ↔ ∃ a : GaussianInt, (a : ℂ) = z := by
  have hdef : gaussianLattice = Submodule.span ℤ {(1 : ℂ), Complex.I} := rfl
  rw [hdef]
  refine ⟨fun hz ↦ Submodule.span_induction (p := fun w _ ↦ ∃ a : GaussianInt, (a : ℂ) = w)
      (fun w hw ↦ ?_) ⟨0, by simp⟩
      (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by simp [ha, hb]⟩)
      (fun k _ _ ⟨a, ha⟩ ↦ ⟨k • a, by simp [ha, zsmul_eq_mul]⟩) hz,
    fun ⟨a, ha⟩ ↦ ?_⟩
  · rcases hw with rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨⟨0, 1⟩, by simp [GaussianInt.toComplex_def]⟩
  · subst ha
    simpa [GaussianInt.toComplex_def, zsmul_eq_mul] using Submodule.add_mem _
      (Submodule.smul_mem _ a.re (Submodule.subset_span (Set.mem_insert 1 {Complex.I})))
      (Submodule.smul_mem _ a.im (Submodule.subset_span (Set.mem_insert_of_mem 1 rfl)))

/-- Standard Hermitian form `H(u, v) = ∑ i, u i * star (v i)` on `Fin n → ℂ`. -/
def gaussianHermitian (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) →ₗ⋆[ℂ] ℂ where
  toFun u :=
    { toFun := fun v ↦ ∑ i : Fin n, u i * star (v i)
      map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, star_mul', starRingEnd_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  map_add' _ _ := by ext; simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      LinearMap.smul_apply, Finset.mul_sum, mul_assoc]

theorem gaussianHermitian_def (n : ℕ) (u v : Fin n → ℂ) :
    gaussianHermitian n u v = ∑ i : Fin n, u i * star (v i) := by rfl
@[simp, grind =] theorem gaussianHermitian_apply (n : ℕ) (u v : Fin n → ℂ) :
    gaussianHermitian n u v = ∑ i : Fin n, u i * star (v i) := by rfl

/-- `gaussianHermitian n` is a Hermitian metric on `Fin n → ℂ` for every `n : ℕ`. -/
theorem isHermitianMetric_gaussianHermitian (n : ℕ) :
    IsHermitianMetric (gaussianHermitian n) := by
  refine ⟨fun u v ↦ by
      simp only [gaussianHermitian_apply, star_sum, star_mul', star_star, mul_comm],
    fun u hu ↦ ?_⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin n, u i ≠ 0 := Function.ne_iff.mp hu
  rw [gaussianHermitian_apply, Complex.re_sum]
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · simpa [Complex.mul_conj] using Complex.normSq_nonneg (u j)
  · simpa [Complex.mul_conj] using Complex.normSq_pos.mpr hi

/-- **Principal polarization of Gaussian product tori**: for **every** `n : ℕ`,
`gaussianHermitian n` is a principal polarization on `(Fin n → ℂ, gaussianPiLattice n)`. -/
theorem isPrincipalPolarization_gaussianHermitian (n : ℕ) :
    IsPrincipalPolarization (gaussianPiLattice n) (gaussianHermitian n) := by
  have hpol : IsHermitianPolarization (gaussianPiLattice n) (gaussianHermitian n) := by
    refine ⟨isHermitianMetric_gaussianHermitian n, fun u hu v hv ↦ ?_⟩
    choose au hau using fun i ↦
      (mem_gaussianLattice_iff_exists_gaussianInt (u i)).mp (mem_gaussianPiLattice_iff.mp hu i)
    choose av hav using fun i ↦
      (mem_gaussianLattice_iff_exists_gaussianInt (v i)).mp (mem_gaussianPiLattice_iff.mp hv i)
    refine ⟨∑ i : Fin n, ((au i).im * (av i).re - (au i).re * (av i).im), ?_⟩
    rw [gaussianHermitian_apply, Complex.im_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hau i, ← hav i]
    simp only [GaussianInt.toComplex_def, Complex.star_def, map_add, map_mul, map_intCast,
      Complex.conj_I, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im, Complex.neg_re,
      Complex.neg_im, Int.cast_sub, Int.cast_mul]; ring
  rw [isPrincipalPolarization_iff_polarizationDualLattice_eq]
  refine ⟨hpol, le_antisymm (fun w hw ↦ mem_gaussianPiLattice_iff.mpr fun i ↦ ?_)
    hpol.le_polarizationDualLattice⟩
  have hsingle {z : ℂ} (hz : z ∈ gaussianLattice) : Pi.single i z ∈ gaussianPiLattice n :=
    mem_gaussianPiLattice_iff.mpr fun j ↦ by
      by_cases hij : j = i; · subst hij; simpa using hz
      simp [hij]
  obtain ⟨m₁, hm₁⟩ := mem_polarizationDualLattice_iff.mp hw (Pi.single i 1)
    (hsingle ((mem_gaussianLattice_iff_exists_gaussianInt 1).mpr ⟨1, by simp⟩))
  obtain ⟨m₂, hm₂⟩ := mem_polarizationDualLattice_iff.mp hw (Pi.single i Complex.I)
    (hsingle ((mem_gaussianLattice_iff_exists_gaussianInt _).mpr
      ⟨⟨0, 1⟩, by simp [GaussianInt.toComplex_def]⟩))
  have hw_im : (w i).im = m₁ := by
    rw [gaussianHermitian_apply, Finset.sum_eq_single i] at hm₁
    · simpa using hm₁
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hw_re : (w i).re = (-m₂ : ℤ) := by
    rw [gaussianHermitian_apply, Finset.sum_eq_single i] at hm₂
    · simp only [Pi.single_eq_same, Complex.star_def, Complex.conj_I, mul_neg, Complex.neg_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one] at hm₂
      push_cast; linarith
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  exact (mem_gaussianLattice_iff_exists_gaussianInt (w i)).mpr
    ⟨⟨-m₂, m₁⟩, Complex.ext (by simp [GaussianInt.toComplex_def, hw_re])
      (by simp [GaussianInt.toComplex_def, hw_im])⟩

/-- Standard Hermitian form `H(u, v) = u * star v` on `ℂ`. -/
def complexStdHermitian : ℂ →ₗ[ℂ] ℂ →ₗ⋆[ℂ] ℂ :=
  transportHermitian (LinearEquiv.funUnique (Fin 1) ℂ ℂ) (gaussianHermitian 1)

theorem complexStdHermitian_def :
    complexStdHermitian =
      transportHermitian (LinearEquiv.funUnique (Fin 1) ℂ ℂ) (gaussianHermitian 1) := by rfl
@[simp, grind =] theorem complexStdHermitian_apply (u v : ℂ) :
    complexStdHermitian u v = u * star v := by simp [complexStdHermitian]

private lemma map_gaussianPiLattice_one_funUnique :
    (gaussianPiLattice 1).map
      ((LinearEquiv.funUnique (Fin 1) ℂ ℂ).toLinearMap.restrictScalars ℤ) =
      gaussianLattice := by
  ext z; simp only [Submodule.mem_map, mem_gaussianPiLattice_iff, Fin.forall_fin_one,
    LinearMap.coe_restrictScalars, LinearEquiv.coe_coe, LinearEquiv.funUnique_apply]
  exact ⟨fun ⟨_, hf, hfz⟩ ↦ hfz ▸ hf, fun hz ↦ ⟨fun _ ↦ z, hz, rfl⟩⟩

/-- `complexStdHermitian` is a principal polarization on `gaussianLattice`. -/
theorem isPrincipalPolarization_complexStdHermitian_gaussianLattice :
    IsPrincipalPolarization gaussianLattice complexStdHermitian :=
  (isPrincipalPolarization_transport (LinearEquiv.funUnique (Fin 1) ℂ ℂ)
    map_gaussianPiLattice_one_funUnique).mpr (isPrincipalPolarization_gaussianHermitian 1)

private lemma normSq_gaussianInt_unit (u : GaussianIntˣ) :
    ((u : GaussianInt) : ℂ) * star ((u : GaussianInt) : ℂ) = 1 := by
  have hnorm : u.1.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by decide) u.1).mpr u.isUnit
  have hsq : (u.1.re : ℂ) ^ 2 + (u.1.im : ℂ) ^ 2 = 1 := by
    have hn : u.1.norm = u.1.re ^ 2 + u.1.im ^ 2 := by simp [Zsqrtd.norm, sq]
    exact_mod_cast hn.symm.trans hnorm
  simp only [GaussianInt.toComplex_def, Complex.star_def, map_add, map_mul, map_intCast,
    Complex.conj_I]
  linear_combination hsq - (u.1.im : ℂ) ^ 2 * Complex.I_sq

/-- Every automorphism of `GaussianComplexTorus` preserves `complexStdHermitian`. -/
@[simp] theorem polarizedAutSubgroup_gaussianLattice_eq_top :
    polarizedAutSubgroup gaussianLattice complexStdHermitian = ⊤ := by
  rw [eq_top_iff]; intro φ _; rw [mem_polarizedAutSubgroup_iff]; intro x y
  let u : GaussianIntˣ := Units.map complexTorusEndGaussianEquiv.toMonoidHom φ
  have hlift (z : ℂ) : analyticRep gaussianLattice (φ : ComplexTorusEnd _) z =
      ((u : GaussianInt) : ℂ) * z := by
    have h1 : analyticRep gaussianLattice (φ : ComplexTorusEnd _) 1 =
        ((u : GaussianInt) : ℂ) := (complexTorusEndGaussianEquiv_apply (φ : ComplexTorusEnd _)).symm
    conv_lhs => rw [show z = z • (1 : ℂ) by simp]
    rw [map_smul, h1, smul_eq_mul, mul_comm]
  rw [hlift x, hlift y, complexStdHermitian_apply, complexStdHermitian_apply, star_mul']
  linear_combination (x * star y) * normSq_gaussianInt_unit u

/-- `PolarizedTorusAut gaussianLattice complexStdHermitian` has cardinality `4`. -/
theorem natCard_polarizedTorusAut_gaussianLattice :
    Nat.card (PolarizedTorusAut gaussianLattice complexStdHermitian) = 4 := by
  rw [PolarizedTorusAut, polarizedAutSubgroup_gaussianLattice_eq_top,
    Nat.card_congr Subgroup.topEquiv.toEquiv, natCard_complexTorusAutGaussian]

/-- `PolarizedTorusAut (gaussianPiLattice 1) (gaussianHermitian 1)` has cardinality `4`. -/
theorem natCard_polarizedTorusAut_gaussianPi_one :
    Nat.card (PolarizedTorusAut (gaussianPiLattice 1) (gaussianHermitian 1)) = 4 := by
  rw [Nat.card_congr (polarizedAutMulEquivOfLinearEquiv (LinearEquiv.funUnique (Fin 1) ℂ ℂ)
      map_gaussianPiLattice_one_funUnique (gaussianHermitian 1)).toEquiv,
    ← complexStdHermitian_def, natCard_polarizedTorusAut_gaussianLattice]

/-- **Higher-genus non-tautology witness**: for `n = 2`, the unipotent automorphism given by
`[[1, 1], [0, 1]] ∈ GL_2(ℤ[i])` does **not** preserve `gaussianHermitian 2`. -/
theorem polarizedAutSubgroup_gaussianPi_two_ne_top :
    polarizedAutSubgroup (gaussianPiLattice 2) (gaussianHermitian 2) ≠ ⊤ := by
  intro htop
  let U : Matrix (Fin 2) (Fin 2) GaussianInt :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = j then 1 else 0
  let Uinv : Matrix (Fin 2) (Fin 2) GaussianInt :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = j then 1 else 0
  let gGL : Matrix.GeneralLinearGroup (Fin 2) GaussianInt :=
    ⟨U, Uinv, Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide,
      Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide⟩
  let φ : ComplexTorusAut (gaussianPiLattice 2) :=
    Units.map (complexTorusEndGaussianPiEquiv 2).symm.toMonoidHom gGL
  have heq := mem_polarizedAutSubgroup_iff.mp (htop ▸ Subgroup.mem_top φ) ![0, 1] ![0, 1]
  have hmat : LinearMap.toMatrixAlgEquiv'
      (analyticRep (gaussianPiLattice 2) (φ : ComplexTorusEnd _)) =
      U.map GaussianInt.toComplex := by
    ext i j
    have hij := complexTorusEndGaussianPiEquiv_apply (φ : ComplexTorusEnd _) i j
    have hφ : complexTorusEndGaussianPiEquiv 2 (φ : ComplexTorusEnd _) = U :=
      (complexTorusEndGaussianPiEquiv 2).apply_symm_apply U
    rw [hφ] at hij; exact hij.symm
  have hAe₁ : analyticRep (gaussianPiLattice 2) (φ : ComplexTorusEnd _) ![0, 1] = ![1, 1] := by
    rw [LinearMap.toMatrixAlgEquiv'.injective (hmat.trans
      (LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' _).symm), Matrix.toLinAlgEquiv'_apply]
    ext i; fin_cases i <;> simp [U, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hAe₁, gaussianHermitian_apply, gaussianHermitian_apply, Fin.sum_univ_two,
    Fin.sum_univ_two] at heq
  norm_num at heq

/-! ### Part 4b: Period-lattice and `j = 1728` short Weierstrass curve bridge -/

/-- `UpperHalfPlane.I.periodPair.lattice` (`ℤ i + ℤ`) equals `gaussianLattice`. -/
theorem upperHalfPlane_I_periodPair_lattice_eq :
    UpperHalfPlane.I.periodPair.lattice = gaussianLattice := by
  have hdef : gaussianLattice = Submodule.span ℤ {(1 : ℂ), Complex.I} := rfl
  rw [hdef, PeriodPair.lattice, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂,
    UpperHalfPlane.coe_I, Set.pair_comm]

/-- `WeierstrassCurve.shortCurve (-1 : ℂ) 0` (`y² = x³ - x`) over `ℂ` is elliptic. -/
local instance instIsEllipticShortCurveNegOneZero :
    (WeierstrassCurve.shortCurve (-1 : ℂ) 0).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by rw [WeierstrassCurve.Δ_of_isShortNF]; norm_num)⟩

/-- Both `WeierstrassCurve.shortCurve (-1 : ℂ) 0` and `UpperHalfPlane.I.periodPair.weierstrassCurve`
have `j`-invariant `1728`. -/
theorem j_shortCurve_neg_one_zero_and_periodPair_I :
    (WeierstrassCurve.shortCurve (-1 : ℂ) 0).j = 1728 ∧
      UpperHalfPlane.I.periodPair.weierstrassCurve.j = 1728 :=
  ⟨(WeierstrassCurve.j_eq_1728_iff _).mpr (by rw [WeierstrassCurve.c₆_of_isShortNF]; norm_num),
    (UpperHalfPlane.weierstrassCurve_j_periodPair UpperHalfPlane.I).trans TauCeti.ModularForm.j_I⟩

/-- A rescaling of `UpperHalfPlane.I.periodPair` has Weierstrass curve
`WeierstrassCurve.shortCurve (-1 : ℂ) 0`, yielding an additive group isomorphism
`GaussianComplexTorus ≃+ (WeierstrassCurve.shortCurve (-1 : ℂ) 0).toAffine.Point`. -/
theorem exists_gaussianComplexTorus_addEquiv_shortCurve_neg_one_zero :
    (∃ u : ℂˣ, (u • UpperHalfPlane.I.periodPair).weierstrassCurve =
        WeierstrassCurve.shortCurve (-1 : ℂ) 0) ∧
      Nonempty (GaussianComplexTorus ≃+
        (WeierstrassCurve.shortCurve (-1 : ℂ) 0).toAffine.Point) := by
  have hj := j_shortCurve_neg_one_zero_and_periodPair_I.2.trans
    j_shortCurve_neg_one_zero_and_periodPair_I.1.symm
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq _ _ hj
  have : UpperHalfPlane.I.periodPair.weierstrassCurve.IsShortNF := ⟨by simp, by simp, by simp⟩
  have : (C • UpperHalfPlane.I.periodPair.weierstrassCurve).IsShortNF := by rw [hC]; infer_instance
  have h2 : IsRegular (2 : ℂ) := isRegular_iff_ne_zero.mpr two_ne_zero
  have h3 : IsRegular (3 : ℂ) := isRegular_iff_ne_zero.mpr three_ne_zero
  have hr := C.r_eq_zero_of_isShortNF UpperHalfPlane.I.periodPair.weierstrassCurve h2 h3
  have hs := C.s_eq_zero_of_isShortNF UpperHalfPlane.I.periodPair.weierstrassCurve h2
  have ht := C.t_eq_zero_of_isShortNF UpperHalfPlane.I.periodPair.weierstrassCurve h2
  have hCu : (C.u • UpperHalfPlane.I.periodPair).weierstrassCurve =
      WeierstrassCurve.shortCurve (-1 : ℂ) 0 := by
    rw [PeriodPair.weierstrassCurve_smul,
      show (⟨C.u, 0, 0, 0⟩ : WeierstrassCurve.VariableChange ℂ) = C from
        WeierstrassCurve.VariableChange.ext rfl hr.symm hs.symm ht.symm, hC]
  have horb : GaussianComplexTorus ≃+
      (ℂ ⧸ UpperHalfPlane.I.periodPair.lattice.toAddSubgroup) :=
    (gaussianLattice.orbitRelQuotientCongr UpperHalfPlane.I.periodPair.lattice
      (LinearEquiv.refl ℤ ℂ)
      (by simpa using upperHalfPlane_I_periodPair_lattice_eq.symm)).trans
      UpperHalfPlane.I.periodPair.lattice.orbitRelQuotientAddEquiv
  have hCinv : UpperHalfPlane.I.periodPair.weierstrassCurve =
      C⁻¹ • WeierstrassCurve.shortCurve (-1 : ℂ) 0 := by rw [← hC, inv_smul_smul]
  exact ⟨⟨C.u, hCu⟩, ⟨horb.trans (UpperHalfPlane.I.periodPair.weierstrassPointEquiv.trans
    ((AddEquiv.cast (M := fun W : WeierstrassCurve ℂ ↦ W.toAffine.Point) hCinv).trans
      (WeierstrassCurve.Affine.Point.addEquivVariableChange _ C⁻¹)))⟩⟩

private lemma toComplex_pow_four_eq_one_of_unit (u : GaussianIntˣ) :
    GaussianInt.toComplex u.1 ^ 4 = 1 := by
  have hnorm : u.1.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by decide) u.1).mpr u.isUnit
  have hsq : u.1.re ^ 2 + u.1.im ^ 2 = 1 := by
    have hn : u.1.norm = u.1.re ^ 2 + u.1.im ^ 2 := by simp [Zsqrtd.norm, sq]
    omega
  have hab : (u.1.re : ℂ) * (u.1.im : ℂ) = 0 := by
    rcases eq_or_ne u.1.re 0 with hr | hr; · simp [hr]
    have hp : 0 < u.1.re ^ 2 := sq_pos_of_ne_zero hr
    have him0 : u.1.im = 0 := by nlinarith [sq_nonneg u.1.im]
    simp [him0]
  have hsqC : (u.1.re : ℂ) ^ 2 + (u.1.im : ℂ) ^ 2 = 1 := by exact_mod_cast hsq
  rw [GaussianInt.toComplex_def]
  have h2 : ((u.1.re : ℂ) + (u.1.im : ℂ) * Complex.I) ^ 2 =
      (u.1.re : ℂ) ^ 2 - (u.1.im : ℂ) ^ 2 := by
    linear_combination (u.1.im : ℂ) ^ 2 * Complex.I_sq + 2 * Complex.I * hab
  rw [show ((u.1.re : ℂ) + (u.1.im : ℂ) * Complex.I) ^ 4 =
    (((u.1.re : ℂ) + (u.1.im : ℂ) * Complex.I) ^ 2) ^ 2 by ring, h2]
  linear_combination ((u.1.re : ℂ) ^ 2 + (u.1.im : ℂ) ^ 2 + 1) * hsqC -
    4 * (u.1.re : ℂ) * (u.1.im : ℂ) * hab

private def gaussianIntUnitsMulEquivRootsOfUnityFour : GaussianIntˣ ≃* rootsOfUnity 4 ℂ := by
  let ψ : GaussianIntˣ →* rootsOfUnity 4 ℂ :=
    { toFun := fun u ↦ ⟨Units.map GaussianInt.toComplex.toMonoidHom u,
        (mem_rootsOfUnity' 4 _).mpr (toComplex_pow_four_eq_one_of_unit u)⟩
      map_one' := Subtype.ext (Units.ext GaussianInt.toComplex.map_one)
      map_mul' := fun _ _ ↦ Subtype.ext (Units.ext (GaussianInt.toComplex_mul _ _)) }
  have hinj : Injective ψ := fun _ _ h ↦
    Units.ext (GaussianInt.toComplex_injective (congrArg (fun z : rootsOfUnity 4 ℂ ↦ (z.1 : ℂ)) h))
  have hcard1 : Nat.card GaussianIntˣ = 4 := by
    rw [← Nat.card_congr complexTorusAutGaussianEquiv.toEquiv, natCard_complexTorusAutGaussian]
  have hcard2 : Nat.card (rootsOfUnity 4 ℂ) = 4 := by
    rw [Nat.card_congr (WeierstrassCurve.rootsOfUnityFourZModFourEquiv
      two_ne_zero Complex.I_sq).toEquiv, Nat.card_eq_fintype_card]; decide
  have : Finite GaussianIntˣ := Nat.finite_of_card_ne_zero (by omega)
  have : Finite (rootsOfUnity 4 ℂ) := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype GaussianIntˣ := Fintype.ofFinite _
  have : Fintype (rootsOfUnity 4 ℂ) := Fintype.ofFinite _
  have hfintype : Fintype.card GaussianIntˣ = Fintype.card (rootsOfUnity 4 ℂ) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard1, hcard2]
  exact MulEquiv.ofBijective ψ ((Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hinj, hfintype⟩)

/-- Explicit group isomorphism identifying `PolarizedTorusAut gaussianLattice
complexStdHermitian` with `(WeierstrassCurve.shortCurve (-1 : ℂ) 0).autGroup` of order `4`. -/
def polarizedTorusAutGaussianEquivShortCurveAut :
    PolarizedTorusAut gaussianLattice complexStdHermitian ≃*
      (WeierstrassCurve.shortCurve (-1 : ℂ) 0).autGroup :=
  (MulEquiv.subgroupCongr polarizedAutSubgroup_gaussianLattice_eq_top).trans <|
    Subgroup.topEquiv.trans <|
      complexTorusAutGaussianEquiv.trans <|
        gaussianIntUnitsMulEquivRootsOfUnityFour.trans
          (WeierstrassCurve.autGroupShortCurveZeroRightMulEquiv
            two_ne_zero three_ne_zero (neg_ne_zero.mpr one_ne_zero)).symm

end GaussianWitnesses

end

end PaperLib.AlgebraicGeometry
