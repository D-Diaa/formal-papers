/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.HodgeStructure.SiegelSpace.Basic
public import TauCeti.Geometry.Manifold.Complex.MaximumPrinciple

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.Geometry.Manifold.Complex.SquaredDistance

/-!
# Linear Complex Structures, Symplectic Calibration, and Siegel Upper Half-Space

For a real vector space $V$, this module develops linear complex structures
$J \in \mathrm{End}_{\mathbb{R}}(V)$ with $J^2 = -\mathrm{id}_V$, the calibration condition
`SiegelGeometry.IsSymplecticCalibrated` requiring $g_J(u, v) = \Omega(u, Jv)$ to be symmetric and
positive definite for a bilinear form $\Omega$, the 2-out-of-3 uniqueness property, the explicit
embedding of the Siegel upper half-space `Matrix.SiegelUpperHalfSpace (Fin n)` into
symplectic-calibrated linear complex structures on $\mathbb{R}^n \times \mathbb{R}^n$, the Cayley
bounded-domain realization of the Siegel upper half-space, and the dimension obstruction for
compact complex manifolds immersing into a complex manifold sliced by bounded-domain Cauchy
submanifolds.

## Main declarations

- `SiegelGeometry.LinearComplexStructure`, `SiegelGeometry.LinearComplexStructure.apply_apply`,
  `SiegelGeometry.LinearComplexStructure.linearEquiv`,
  `SiegelGeometry.LinearComplexStructure.moduleComplex`:
  linear complex structures $J \colon V \to_{\mathbb{R}} V$ with $J^2 = -\mathrm{id}_V$ and the
  induced $\mathbb{C}$-module structure.
- `SiegelGeometry.IsSymplecticCalibrated`, `SiegelGeometry.isSymplecticCalibrated_iff`,
  `SiegelGeometry.IsSymplecticCalibrated.nondegenerate_bilin`,
  `SiegelGeometry.IsSymplecticCalibrated.eq_of_metric_eq`,
  `SiegelGeometry.exists_isSymplecticCalibrated`:
  symplectic calibration $g_J(u, v) = \Omega(u, Jv)$ symmetric and positive definite, implied
  nondegeneracy of $\Omega$, 2-out-of-3 uniqueness of $J$, and existence of a calibrating form on
  $\mathrm{Fin}\ m \to \mathbb{R}$.
- `SiegelGeometry.stdSymplecticForm`, `SiegelGeometry.complexStructureOfSiegel`,
  `SiegelGeometry.isSymplecticCalibrated_complexStructureOfSiegel`,
  `SiegelGeometry.complexStructureOfSiegel_injective`:
  standard symplectic form on $(\mathrm{Fin}\ n \to \mathbb{R}) \times
  (\mathrm{Fin}\ n \to \mathbb{R})$ and injective embedding of `Matrix.SiegelUpperHalfSpace (Fin n)`
  into calibrated complex structures via $\tau = X + iY \mapsto J_\tau$.
- `SiegelGeometry.siegelCayleyTransform`,
  `SiegelGeometry.isUnit_add_I_smul_one_of_isSiegelUpperHalf`,
  `SiegelGeometry.one_sub_conjTranspose_mul_siegelCayleyTransform_posDef`,
  `SiegelGeometry.norm_sq_siegelCayleyTransform_lt`,
  `SiegelGeometry.siegelCayleyTransform_injective`:
  Cayley transform $W = (\tau - i I)(\tau + i I)^{-1}$ mapping the Siegel upper half-space
  injectively into the bounded matrix ball
  $\{W \in \mathrm{Mat}_n(\mathbb{C}) \mid I - W^* W > 0\}$.
- `SiegelGeometry.subsingleton_of_compact_holomorphic_immersion_into_innerProduct`,
  `SiegelGeometry.finrank_le_of_compact_immersion_with_bounded_slice`:
  Levi maximum-principle obstructions bounding the complex dimension of compact complex manifolds
  immersing holomorphically into bounded complex domains or sliced complex manifolds.
-/

@[expose] public section

noncomputable section

open Filter Module Set Topology
open scoped ComplexConjugate ComplexOrder ContDiff Manifold Matrix

namespace SiegelGeometry

section LinearComplex

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A linear complex structure on a real vector space $V$ is an $\mathbb{R}$-linear endomorphism
$J \colon V \to_{\mathbb{R}} V$ satisfying $J^2 = -\mathrm{id}_V$. -/
@[ext]
structure LinearComplexStructure (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The underlying $\mathbb{R}$-linear endomorphism $J$. -/
  toLinearMap : V →ₗ[ℝ] V
  /-- Defining relation $J \circ J = -\mathrm{id}_V$. -/
  comp_self : toLinearMap ∘ₗ toLinearMap = -LinearMap.id

namespace LinearComplexStructure

@[simp]
theorem apply_apply (J : LinearComplexStructure V) (v : V) :
    J.toLinearMap (J.toLinearMap v) = -v :=
  LinearMap.congr_fun J.comp_self v

/-- The invertible linear automorphism $V \simeq_{\mathbb{R}} V$ given by $J$, with inverse $-J$. -/
def linearEquiv (J : LinearComplexStructure V) : V ≃ₗ[ℝ] V where
  toFun := J.toLinearMap
  invFun v := -J.toLinearMap v
  left_inv v := by simp
  right_inv v := by simp
  map_add' := J.toLinearMap.map_add
  map_smul' := J.toLinearMap.map_smul

/-- Induced $\mathbb{C}$-module structure on $V$ defined by $(a + bi) \cdot v = a v + b J(v)$. -/
@[instance_reducible]
def moduleComplex (J : LinearComplexStructure V) : Module ℂ V where
  smul z v := z.re • v + z.im • J.toLinearMap v
  one_smul v := by
    change (1 : ℂ).re • v + (1 : ℂ).im • J.toLinearMap v = v
    simp
  mul_smul z w v := by
    change (z * w).re • v + (z * w).im • J.toLinearMap v =
      z.re • (w.re • v + w.im • J.toLinearMap v) +
        z.im • J.toLinearMap (w.re • v + w.im • J.toLinearMap v)
    simp only [Complex.mul_re, Complex.mul_im, map_add, LinearMap.map_smul, apply_apply,
      sub_smul, add_smul, smul_add, smul_neg, smul_smul]
    module
  smul_zero z := by
    change z.re • (0 : V) + z.im • J.toLinearMap 0 = 0
    simp
  smul_add z u v := by
    change z.re • (u + v) + z.im • J.toLinearMap (u + v) =
      (z.re • u + z.im • J.toLinearMap u) + (z.re • v + z.im • J.toLinearMap v)
    simp only [map_add, smul_add]
    module
  add_smul z w v := by
    change (z + w).re • v + (z + w).im • J.toLinearMap v =
      (z.re • v + z.im • J.toLinearMap v) + (w.re • v + w.im • J.toLinearMap v)
    simp only [Complex.add_re, Complex.add_im, add_smul]
    module
  zero_smul v := by
    change (0 : ℂ).re • v + (0 : ℂ).im • J.toLinearMap v = 0
    simp

end LinearComplexStructure

/-- A linear complex structure $J$ is *calibrated* by an alternating bilinear form $\Omega$ if
$\Omega(v, v) = 0$ for all $v$ and $g_J(u, v) := \Omega(u, Jv)$ is symmetric and positive
definite. -/
def IsSymplecticCalibrated (Ω : LinearMap.BilinForm ℝ V) (J : LinearComplexStructure V) : Prop :=
  (∀ v, Ω v v = 0) ∧
    (∀ u v, Ω u (J.toLinearMap v) = Ω v (J.toLinearMap u)) ∧
    (∀ v, v ≠ 0 → 0 < Ω v (J.toLinearMap v))

/-- Unfolding characterization of `SiegelGeometry.IsSymplecticCalibrated`. -/
@[simp, grind =]
theorem isSymplecticCalibrated_iff {Ω : LinearMap.BilinForm ℝ V} {J : LinearComplexStructure V} :
    IsSymplecticCalibrated Ω J ↔
      (∀ v, Ω v v = 0) ∧
        (∀ u v, Ω u (J.toLinearMap v) = Ω v (J.toLinearMap u)) ∧
        (∀ v, v ≠ 0 → 0 < Ω v (J.toLinearMap v)) :=
  Iff.rfl

theorem IsSymplecticCalibrated.alt {Ω : LinearMap.BilinForm ℝ V} {J : LinearComplexStructure V}
    (h : IsSymplecticCalibrated Ω J) (v : V) : Ω v v = 0 :=
  h.1 v

theorem IsSymplecticCalibrated.symm {Ω : LinearMap.BilinForm ℝ V} {J : LinearComplexStructure V}
    (h : IsSymplecticCalibrated Ω J) (u v : V) :
    Ω u (J.toLinearMap v) = Ω v (J.toLinearMap u) :=
  h.2.1 u v

theorem IsSymplecticCalibrated.pos {Ω : LinearMap.BilinForm ℝ V} {J : LinearComplexStructure V}
    (h : IsSymplecticCalibrated Ω J) {v : V} (hv : v ≠ 0) :
    0 < Ω v (J.toLinearMap v) :=
  h.2.2 v hv

/-- Any alternating bilinear form calibrating a linear complex structure is non-degenerate. -/
theorem IsSymplecticCalibrated.nondegenerate_bilin {Ω : LinearMap.BilinForm ℝ V}
    {J : LinearComplexStructure V} (h : IsSymplecticCalibrated Ω J) :
    Ω.Nondegenerate := by
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · by_contra hv0
    have hpos := h.pos hv0
    have hz : Ω v (J.toLinearMap v) = 0 := by
      have := hv (J.toLinearMap v)
      simpa using this
    linarith
  · by_contra hv0
    have hpos := h.pos hv0
    have hskew : Ω (J.toLinearMap v) v = -Ω v (J.toLinearMap v) := by
      have h0 := h.alt (v + J.toLinearMap v)
      simp only [map_add, LinearMap.add_apply, h.alt v, h.alt (J.toLinearMap v)] at h0
      linarith
    have hz : Ω v (J.toLinearMap v) = 0 := by
      have := hv (J.toLinearMap v)
      linarith
    linarith

/-- **2-out-of-3 uniqueness**: if $J_1, J_2$ are both calibrated by $\Omega$ and induce the same
Riemannian metric $\Omega(\cdot, J_1 \cdot) = \Omega(\cdot, J_2 \cdot)$, then $J_1 = J_2$. -/
theorem IsSymplecticCalibrated.eq_of_metric_eq {Ω : LinearMap.BilinForm ℝ V}
    {J₁ J₂ : LinearComplexStructure V}
    (h₁ : IsSymplecticCalibrated Ω J₁) (_h₂ : IsSymplecticCalibrated Ω J₂)
    (hg : ∀ u v, Ω u (J₁.toLinearMap v) = Ω u (J₂.toLinearMap v)) :
    J₁ = J₂ := by
  ext v
  have hnd := h₁.nondegenerate_bilin
  refine sub_eq_zero.mp (hnd.2 (J₁.toLinearMap v - J₂.toLinearMap v) fun u ↦ ?_)
  rw [map_sub, hg u v, sub_self]

/-- Every linear complex structure on `Fin m → ℝ` admits a calibrating alternating bilinear form. -/
theorem exists_isSymplecticCalibrated (m : ℕ) (J : LinearComplexStructure (Fin m → ℝ)) :
    ∃ Ω : LinearMap.BilinForm ℝ (Fin m → ℝ),
      (∀ v, Ω v v = 0) ∧ IsSymplecticCalibrated Ω J := by
  let g : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ
      (fun u v ↦ (∑ i, u i * v i) + ∑ i, J.toLinearMap u i * J.toLinearMap v i)
      (fun u₁ u₂ v ↦ by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
        ring)
      (fun c u v ↦ by
        simp only [Pi.smul_apply, LinearMap.map_smul, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
        ring)
      (fun u v₁ v₂ ↦ by
        simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
        ring)
      (fun c u v ↦ by
        simp only [Pi.smul_apply, LinearMap.map_smul, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]
        ring)
  have hg_symm : ∀ u v, g u v = g v u := fun u v ↦ by
    simp only [g, LinearMap.mk₂_apply]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hg_J : ∀ u v, g (J.toLinearMap u) (J.toLinearMap v) = g u v := fun u v ↦ by
    simp only [g, LinearMap.mk₂_apply, LinearComplexStructure.apply_apply, Pi.neg_apply,
      neg_mul_neg]
    ring
  have hg_pos : ∀ v, v ≠ 0 → 0 < g v v := by
    intro v hv
    simp only [g, LinearMap.mk₂_apply]
    have h1 : 0 < ∑ i, v i * v i := by
      have hex : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i))
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    have h2 : 0 ≤ ∑ i, J.toLinearMap v i * J.toLinearMap v i :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    linarith
  let Ω : LinearMap.BilinForm ℝ (Fin m → ℝ) :=
    LinearMap.mk₂ ℝ
      (fun u v ↦ g (J.toLinearMap u) v)
      (fun u₁ u₂ v ↦ by simp [map_add])
      (fun c u v ↦ by simp)
      (fun u v₁ v₂ ↦ by simp [map_add])
      (fun c u v ↦ by simp)
  have halt : ∀ v, Ω v v = 0 := by
    intro v
    have h0 : Ω v v = g (J.toLinearMap v) v := rfl
    have h1 : Ω v v = g (J.toLinearMap v) v := rfl
    have h2 : g (J.toLinearMap v) v = g (J.toLinearMap (J.toLinearMap v)) (J.toLinearMap v) :=
      (hg_J _ _).symm
    rw [h2, LinearComplexStructure.apply_apply, map_neg, LinearMap.neg_apply, hg_symm] at h1
    linarith [h0]
  refine ⟨Ω, halt, halt, ?_, ?_⟩
  · intro u v
    have h1 : Ω u (J.toLinearMap v) = g (J.toLinearMap u) (J.toLinearMap v) := rfl
    have h2 : Ω v (J.toLinearMap u) = g (J.toLinearMap v) (J.toLinearMap u) := rfl
    rw [h1, h2, hg_symm]
  · intro v hv
    have h1 : Ω v (J.toLinearMap v) = g (J.toLinearMap v) (J.toLinearMap v) := rfl
    rw [h1, hg_J]
    exact hg_pos v hv

end LinearComplex

section SiegelEmbedding

/-- Standard symplectic form $\omega_{\mathrm{std}}((x_1, y_1), (x_2, y_2)) =
\sum_i (x_{1,i} y_{2,i} - y_{1,i} x_{2,i})$ on $(\mathrm{Fin}\ n \to \mathbb{R}) \times
(\mathrm{Fin}\ n \to \mathbb{R})$. -/
def stdSymplecticForm (n : ℕ) :
    LinearMap.BilinForm ℝ ((Fin n → ℝ) × (Fin n → ℝ)) :=
  LinearMap.mk₂ ℝ
    (fun p q ↦ ∑ i : Fin n, (p.1 i * q.2 i - p.2 i * q.1 i))
    (fun p₁ p₂ q ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring)
    (fun c p q ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring)
    (fun p q₁ q₂ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring)
    (fun c p q ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring)

@[simp, grind =]
theorem stdSymplecticForm_apply (n : ℕ) (p q : (Fin n → ℝ) × (Fin n → ℝ)) :
    stdSymplecticForm n p q = ∑ i : Fin n, (p.1 i * q.2 i - p.2 i * q.1 i) :=
  rfl

theorem stdSymplecticForm_self (n : ℕ) (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    stdSymplecticForm n p p = 0 := by
  simp only [stdSymplecticForm_apply, mul_comm (p.2 _) (p.1 _), sub_self, Finset.sum_const_zero]

private lemma posDef_real_of_siegel {n : ℕ} (τ : Matrix.SiegelUpperHalfSpace (Fin n)) :
    (τ.val.map Complex.im).PosDef :=
  τ.posDef_im

private lemma isUnit_im_of_siegel {n : ℕ} (τ : Matrix.SiegelUpperHalfSpace (Fin n)) :
    IsUnit (τ.val.map Complex.im) :=
  (posDef_real_of_siegel τ).isUnit

private lemma inv_im_posDef_of_siegel {n : ℕ} (τ : Matrix.SiegelUpperHalfSpace (Fin n)) :
    (τ.val.map Complex.im)⁻¹.PosDef := by
  have hY := posDef_real_of_siegel τ
  have hinv_symm : (τ.val.map Complex.im)⁻¹.IsSymm := hY.isHermitian.isSymm.inv
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hinv_symm, fun x hx ↦ ?_⟩
  let Y := τ.val.map Complex.im
  have hY_det : IsUnit Y.det := Y.isUnit_iff_isUnit_det.mp (isUnit_im_of_siegel τ)
  let y : Fin n → ℝ := Y⁻¹ *ᵥ x
  have hy_ne : y ≠ 0 := by
    intro hy
    apply hx
    calc
      x = 1 *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (Y * Y⁻¹) *ᵥ x := by rw [Matrix.mul_nonsing_inv Y hY_det]
      _ = Y *ᵥ y := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hy, Matrix.mulVec_zero]
  have hpos := hY.dotProduct_mulVec_pos hy_ne
  have hYy : Y *ᵥ y = x := by
    calc
      Y *ᵥ y = (Y * Y⁻¹) *ᵥ x := Matrix.mulVec_mulVec x Y Y⁻¹
      _ = 1 *ᵥ x := by rw [Matrix.mul_nonsing_inv Y hY_det]
      _ = x := Matrix.one_mulVec x
  have heq : x ⬝ᵥ (Y⁻¹ *ᵥ x) = y ⬝ᵥ (Y *ᵥ y) := by
    calc
      x ⬝ᵥ (Y⁻¹ *ᵥ x) = (Y *ᵥ y) ⬝ᵥ y := by
        congr 1
        exact hYy.symm
      _ = y ⬝ᵥ (Y *ᵥ y) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          hY.isHermitian.isSymm.eq]
  simpa [Y, heq] using hpos

/-- Linear complex structure $J_\tau$ on $(\mathrm{Fin}\ n \to \mathbb{R}) \times
(\mathrm{Fin}\ n \to \mathbb{R})$ associated to a Siegel period matrix $\tau = X + iY \in
\mathfrak{H}_n$:
$J_\tau(x, y) = (-Y^{-1} X x - Y^{-1} y,\; (Y + X Y^{-1} X) x + X Y^{-1} y)$. -/
def complexStructureOfSiegel {n : ℕ} (τ : Matrix.SiegelUpperHalfSpace (Fin n)) :
    LinearComplexStructure ((Fin n → ℝ) × (Fin n → ℝ)) where
  toLinearMap :=
    let X := τ.val.map Complex.re
    let Y := τ.val.map Complex.im
    { toFun := fun p ↦
        (-(Y⁻¹ * X) *ᵥ p.1 - Y⁻¹ *ᵥ p.2,
         (Y + X * Y⁻¹ * X) *ᵥ p.1 + (X * Y⁻¹) *ᵥ p.2)
      map_add' := fun p q ↦ by
        ext <;> simp [Matrix.mulVec_add] <;> module
      map_smul' := fun c p ↦ by
        ext <;> simp [Matrix.mulVec_smul]; ring }
  comp_self := by
    let X := τ.val.map Complex.re
    let Y := τ.val.map Complex.im
    have hY : IsUnit Y.det := Y.isUnit_iff_isUnit_det.mp (isUnit_im_of_siegel τ)
    have hYY : Y⁻¹ * Y = 1 := Matrix.nonsing_inv_mul Y hY
    have hYY' : Y * Y⁻¹ = 1 := Matrix.mul_nonsing_inv Y hY
    apply LinearMap.ext
    rintro ⟨x, y⟩
    apply Prod.ext
    · simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply,
        LinearMap.id_apply, Prod.fst_neg, Matrix.mulVec_sub, Matrix.mulVec_add,
        Matrix.mulVec_neg, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
      have h1 : (Y⁻¹ * X) * (Y⁻¹ * X) = Y⁻¹ * X * Y⁻¹ * X := by simp [Matrix.mul_assoc]
      have h2 : Y⁻¹ * (Y + X * Y⁻¹ * X) = 1 + Y⁻¹ * X * Y⁻¹ * X := by
        rw [Matrix.mul_add, hYY, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      have h3 : Y⁻¹ * (X * Y⁻¹) = Y⁻¹ * X * Y⁻¹ := by rw [Matrix.mul_assoc]
      dsimp only [X, Y] at h1 h2 h3
      rw [h1, h2, h3, Matrix.add_mulVec, Matrix.one_mulVec]
      ext i
      simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply]
      ring
    · simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply,
        LinearMap.id_apply, Prod.snd_neg, Matrix.mulVec_sub, Matrix.mulVec_add,
        Matrix.mulVec_neg, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
      have h1 : (Y + X * Y⁻¹ * X) * (Y⁻¹ * X) = X + X * Y⁻¹ * X * Y⁻¹ * X := by
        rw [Matrix.add_mul, ← Matrix.mul_assoc Y Y⁻¹ X, hYY', Matrix.one_mul]
        simp only [Matrix.mul_assoc]
      have h2 : (Y + X * Y⁻¹ * X) * Y⁻¹ = 1 + X * Y⁻¹ * X * Y⁻¹ := by
        rw [Matrix.add_mul, hYY']
      have h3 : X * Y⁻¹ * (Y + X * Y⁻¹ * X) = X + X * Y⁻¹ * X * Y⁻¹ * X := by
        rw [Matrix.mul_add, Matrix.mul_assoc X Y⁻¹ Y, hYY, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      have h4 : X * Y⁻¹ * (X * Y⁻¹) = X * Y⁻¹ * X * Y⁻¹ := by simp only [Matrix.mul_assoc]
      dsimp only [X, Y] at h1 h2 h3 h4
      rw [h1, h2, h3, h4, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
      ext i
      simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply]
      ring

private lemma stdSymplecticForm_complexStructureOfSiegel_eq {n : ℕ}
    (τ : Matrix.SiegelUpperHalfSpace (Fin n)) (p q : (Fin n → ℝ) × (Fin n → ℝ)) :
    let X := τ.val.map Complex.re
    let Y := τ.val.map Complex.im
    stdSymplecticForm n p ((complexStructureOfSiegel τ).toLinearMap q) =
      (X *ᵥ p.1 + p.2) ⬝ᵥ (Y⁻¹ *ᵥ (X *ᵥ q.1 + q.2)) + p.1 ⬝ᵥ (Y *ᵥ q.1) := by
  dsimp only [complexStructureOfSiegel, LinearMap.coe_mk, AddHom.coe_mk, stdSymplecticForm_apply]
  set X := τ.val.map Complex.re
  set Y := τ.val.map Complex.im
  have hX : Xᵀ = X := τ.isSymm.map Complex.re
  have h1 : p.1 ⬝ᵥ ((Y + X * Y⁻¹ * X) *ᵥ q.1 + (X * Y⁻¹) *ᵥ q.2) -
      p.2 ⬝ᵥ (-(Y⁻¹ * X) *ᵥ q.1 - Y⁻¹ *ᵥ q.2) =
      (X *ᵥ p.1 + p.2) ⬝ᵥ (Y⁻¹ *ᵥ (X *ᵥ q.1 + q.2)) + p.1 ⬝ᵥ (Y *ᵥ q.1) := by
    have ht1 : p.1 ⬝ᵥ ((X * Y⁻¹ * X) *ᵥ q.1) = (X *ᵥ p.1) ⬝ᵥ ((Y⁻¹ * X) *ᵥ q.1) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hX]
    have ht2 : p.1 ⬝ᵥ ((X * Y⁻¹) *ᵥ q.2) = (X *ᵥ p.1) ⬝ᵥ (Y⁻¹ *ᵥ q.2) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hX]
    simp only [Matrix.add_mulVec, Matrix.neg_mulVec, dotProduct_add, dotProduct_sub,
      dotProduct_neg, add_dotProduct] at ht1 ht2 ⊢
    rw [ht1, ht2]
    simp only [Matrix.mulVec_add, dotProduct_add, ← Matrix.mulVec_mulVec]
    ring
  simpa [dotProduct, Finset.sum_sub_distrib] using h1

/-- Every Siegel period matrix $\tau \in \mathfrak{H}_n$ defines a linear complex structure
$J_\tau$ calibrated by the standard symplectic form $\omega_{\mathrm{std}}$. -/
theorem isSymplecticCalibrated_complexStructureOfSiegel {n : ℕ}
    (τ : Matrix.SiegelUpperHalfSpace (Fin n)) :
    IsSymplecticCalibrated (stdSymplecticForm n) (complexStructureOfSiegel τ) := by
  set X := τ.val.map Complex.re
  set Y := τ.val.map Complex.im
  have hY_pos := posDef_real_of_siegel τ
  have hYinv_pos := inv_im_posDef_of_siegel τ
  have hY_symm : Yᵀ = Y := hY_pos.isHermitian.isSymm
  have hYinv_symm : (Y⁻¹)ᵀ = Y⁻¹ := hYinv_pos.isHermitian.isSymm
  refine ⟨stdSymplecticForm_self n, fun p q ↦ ?_, fun p hp ↦ ?_⟩
  · rw [stdSymplecticForm_complexStructureOfSiegel_eq,
      stdSymplecticForm_complexStructureOfSiegel_eq]
    have hsymm_mat : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (_ : Mᵀ = M) (a b : Fin n → ℝ),
        a ⬝ᵥ (M *ᵥ b) = b ⬝ᵥ (M *ᵥ a) := fun M hM a b ↦ by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM,
        dotProduct_comm]
    rw [hsymm_mat Y⁻¹ hYinv_symm, hsymm_mat Y hY_symm]
  · rw [stdSymplecticForm_complexStructureOfSiegel_eq]
    by_cases hp1 : p.1 = 0
    · have hp2 : p.2 ≠ 0 := fun h ↦ hp (Prod.ext hp1 h)
      have hxp : X *ᵥ p.1 + p.2 ≠ 0 := by simp [hp1, hp2]
      have hpos1 := hYinv_pos.dotProduct_mulVec_pos hxp
      simp only [star_trivial] at hpos1
      simpa [hp1] using hpos1
    · have h1 : 0 ≤ (X *ᵥ p.1 + p.2) ⬝ᵥ (Y⁻¹ *ᵥ (X *ᵥ p.1 + p.2)) := by
        by_cases hxp : X *ᵥ p.1 + p.2 = 0
        · simp [hxp]
        · have hp' := hYinv_pos.dotProduct_mulVec_pos hxp
          simp only [star_trivial] at hp'
          exact hp'.le
      have hpos2 := hY_pos.dotProduct_mulVec_pos hp1
      simp only [star_trivial] at hpos2
      linarith

/-- The assignment $\tau \mapsto J_\tau$ from $\mathfrak{H}_n$ to linear complex structures is
injective. -/
theorem complexStructureOfSiegel_injective {n : ℕ} :
    Function.Injective (complexStructureOfSiegel (n := n)) := by
  intro τ₁ τ₂ h
  set X₁ := τ₁.val.map Complex.re
  set Y₁ := τ₁.val.map Complex.im
  set X₂ := τ₂.val.map Complex.re
  set Y₂ := τ₂.val.map Complex.im
  have hY₁ : IsUnit Y₁.det := Y₁.isUnit_iff_isUnit_det.mp (isUnit_im_of_siegel τ₁)
  have hY₂ : IsUnit Y₂.det := Y₂.isUnit_iff_isUnit_det.mp (isUnit_im_of_siegel τ₂)
  have h0y : ∀ y : Fin n → ℝ,
      (complexStructureOfSiegel τ₁).toLinearMap (0, y) =
        (complexStructureOfSiegel τ₂).toLinearMap (0, y) := fun y ↦ by
    rw [h]
  have hYinv_eq : Y₁⁻¹ = Y₂⁻¹ := by
    ext i j
    have hy := congrArg Prod.fst (h0y (Pi.single j 1))
    simp only [complexStructureOfSiegel, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_zero,
      zero_sub, Matrix.mulVec_single, MulOpposite.op_one, one_smul] at hy
    exact neg_inj.mp (congrFun hy i)
  have hY_eq : Y₁ = Y₂ := by
    calc
      Y₁ = (Y₁⁻¹)⁻¹ := (Matrix.nonsing_inv_nonsing_inv Y₁ hY₁).symm
      _ = (Y₂⁻¹)⁻¹ := by rw [hYinv_eq]
      _ = Y₂ := Matrix.nonsing_inv_nonsing_inv Y₂ hY₂
  have hXY_eq : X₁ * Y₁⁻¹ = X₂ * Y₂⁻¹ := by
    ext i j
    have hy := congrArg Prod.snd (h0y (Pi.single j 1))
    simp only [complexStructureOfSiegel, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_zero,
      zero_add, Matrix.mulVec_single, MulOpposite.op_one, one_smul] at hy
    exact congrFun hy i
  have hX_eq : X₁ = X₂ := by
    calc
      X₁ = (X₁ * Y₁⁻¹) * Y₁ := by
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul Y₁ hY₁, Matrix.mul_one]
      _ = (X₂ * Y₂⁻¹) * Y₂ := by rw [hXY_eq, hY_eq]
      _ = X₂ := by
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul Y₂ hY₂, Matrix.mul_one]
  ext i j
  apply Complex.ext
  · exact congrFun (congrFun hX_eq i) j
  · exact congrFun (congrFun hY_eq i) j

end SiegelEmbedding

section CayleyBoundedDomain

/-- Invertibility of $\tau + i I_n$ for every $\tau \in \mathfrak{H}_n$. -/
theorem isUnit_add_I_smul_one_of_isSiegelUpperHalf {n : ℕ}
    {τ : Matrix (Fin n) (Fin n) ℂ} (hτ : τ.IsSiegelUpperHalf) :
    IsUnit (τ + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨z, hz0, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let x : Fin n → ℝ := fun i ↦ (z i).re
  let y : Fin n → ℝ := fun i ↦ (z i).im
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    apply hz0
    ext i
    apply Complex.ext
    · exact congrFun h.1 i
    · exact congrFun h.2 i
  let Y := τ.map Complex.im
  let X := τ.map Complex.re
  have hY_pos := hτ.posDef_im
  have hX_symm : Xᵀ = X := hτ.isSymm.map Complex.re
  have hsplit : star z ⬝ᵥ ((τ + Complex.I • 1) *ᵥ z) =
      star z ⬝ᵥ (τ *ᵥ z) + Complex.I * (star z ⬝ᵥ z) := by
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
  have him1 : (star z ⬝ᵥ (τ *ᵥ z)).im = x ⬝ᵥ (Y *ᵥ x) + y ⬝ᵥ (Y *ᵥ y) := by
    have hsum : (star z ⬝ᵥ (τ *ᵥ z)).im =
        ∑ i : Fin n, ∑ j : Fin n,
          ((x i * x j + y i * y j) * Y i j + (x i * y j - y i * x j) * X i j) := by
      simp only [dotProduct, Matrix.mulVec, Complex.im_sum, Finset.mul_sum,
        Complex.mul_im, Complex.mul_re, Pi.star_apply, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Matrix.map_apply, x, y, X, Y]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hskew : ∑ i : Fin n, ∑ j : Fin n, (x i * y j - y i * x j) * X i j = 0 := by
      have hswap : ∑ i : Fin n, ∑ j : Fin n, (x i * y j - y i * x j) * X i j =
          -(∑ i : Fin n, ∑ j : Fin n, (x i * y j - y i * x j) * X i j) := by
        conv_lhs => rw [Finset.sum_comm]
        simp only [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        have hXji : X i j = X j i := congrFun (congrFun hX_symm j) i
        rw [hXji]
        ring
      linarith
    rw [hsum]
    simp only [Finset.sum_add_distrib, hskew, add_zero]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, add_mul, Finset.sum_add_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have him2 : (Complex.I * (star z ⬝ᵥ z)).im = ∑ i : Fin n, (x i ^ 2 + y i ^ 2) := by
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
      dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, x, y, sq]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hpos : 0 < (star z ⬝ᵥ ((τ + Complex.I • 1) *ᵥ z)).im := by
    rw [hsplit, Complex.add_im, him1, him2]
    have h1 : 0 ≤ x ⬝ᵥ (Y *ᵥ x) := by
      by_cases hx : x = 0
      · simp [hx]
      · have hp := hY_pos.dotProduct_mulVec_pos hx
        simp only [star_trivial] at hp
        exact hp.le
    have h2 : 0 ≤ y ⬝ᵥ (Y *ᵥ y) := by
      by_cases hy : y = 0
      · simp [hy]
      · have hp := hY_pos.dotProduct_mulVec_pos hy
        simp only [star_trivial] at hp
        exact hp.le
    have h3 : 0 < ∑ i : Fin n, (x i ^ 2 + y i ^ 2) := by
      rcases hxy with hx | hy
      · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
        exact Finset.sum_pos' (fun i _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
          ⟨i₀, Finset.mem_univ i₀, add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hi₀) (sq_nonneg _)⟩
      · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
        exact Finset.sum_pos' (fun i _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
          ⟨i₀, Finset.mem_univ i₀, add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hi₀)⟩
    linarith
  rw [hz, dotProduct_zero, Complex.zero_im] at hpos
  exact lt_irrefl 0 hpos

/-- **Cayley Transform** $W = (\tau - i I_n)(\tau + i I_n)^{-1}$ mapping the Siegel upper
half-space $\mathfrak{H}_n$ into the bounded Siegel matrix ball. -/
def siegelCayleyTransform {n : ℕ} (τ : Matrix.SiegelUpperHalfSpace (Fin n)) :
    Matrix (Fin n) (Fin n) ℂ :=
  (τ.val - Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) *
    (τ.val + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹

/-- For $W = (\tau - i I_n)(\tau + i I_n)^{-1}$, the Hermitian matrix $I_n - W^* W$ is positive
definite. -/
theorem one_sub_conjTranspose_mul_siegelCayleyTransform_posDef {n : ℕ}
    (τ : Matrix.SiegelUpperHalfSpace (Fin n)) :
    (1 - (siegelCayleyTransform τ)ᴴ * siegelCayleyTransform τ).PosDef := by
  let A := τ.val + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)
  let B := τ.val - Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hτ_siegel : τ.val.IsSiegelUpperHalf :=
    Matrix.isSiegelUpperHalf_iff.mpr ⟨τ.isSymm, τ.posDef_im⟩
  have hA : IsUnit A.det :=
    A.isUnit_iff_isUnit_det.mp (isUnit_add_I_smul_one_of_isSiegelUpperHalf hτ_siegel)
  have hY := posDef_real_of_siegel τ
  have hDiff : Aᴴ * A - Bᴴ * B = (4 : ℂ) • (τ.val.map Complex.im).map Complex.ofReal := by
    have h1 : Aᴴ * A - Bᴴ * B = (2 * Complex.I) • (τ.valᴴ - τ.val) := by
      simp only [A, B, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_I,
        Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_sub]
      module
    rw [h1]
    ext i j
    have hτ_symm : τ.val j i = τ.val i j := congrFun (congrFun τ.isSymm i) j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
      smul_eq_mul, Complex.star_def, hτ_symm]
    apply Complex.ext <;> simp; ring
  have hid : 1 - (siegelCayleyTransform τ)ᴴ * siegelCayleyTransform τ =
      (A⁻¹)ᴴ * ((4 : ℂ) • (τ.val.map Complex.im).map Complex.ofReal) * A⁻¹ := by
    have hW : siegelCayleyTransform τ = B * A⁻¹ := rfl
    rw [hW, Matrix.conjTranspose_mul, ← hDiff]
    have h1 : (A⁻¹)ᴴ * (Aᴴ * A) * A⁻¹ = 1 := by
      calc
        (A⁻¹)ᴴ * (Aᴴ * A) * A⁻¹ = ((A⁻¹)ᴴ * Aᴴ) * (A * A⁻¹) := by simp [Matrix.mul_assoc]
        _ = (A * A⁻¹)ᴴ * (A * A⁻¹) := by rw [← Matrix.conjTranspose_mul]
        _ = 1 := by rw [Matrix.mul_nonsing_inv A hA, Matrix.conjTranspose_one, Matrix.one_mul]
    calc
      1 - (A⁻¹)ᴴ * Bᴴ * (B * A⁻¹) =
          (A⁻¹)ᴴ * (Aᴴ * A) * A⁻¹ - ((A⁻¹)ᴴ * (Bᴴ * B)) * A⁻¹ := by
        rw [h1]; simp [Matrix.mul_assoc]
      _ = ((A⁻¹)ᴴ * (Aᴴ * A) - (A⁻¹)ᴴ * (Bᴴ * B)) * A⁻¹ := by
        rw [Matrix.sub_mul]
      _ = (A⁻¹)ᴴ * (Aᴴ * A - Bᴴ * B) * A⁻¹ := by
        rw [← Matrix.mul_sub]
  rw [hid]
  have h4Y : ((4 : ℂ) • (τ.val.map Complex.im).map Complex.ofReal).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun z hz ↦ ?_⟩
    · ext i j
      have hYij : (τ.val j i).im = (τ.val i j).im :=
        congrArg Complex.im (congrFun (congrFun τ.isSymm i) j)
      simp [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.map_apply, hYij]
    · let x : Fin n → ℝ := fun i ↦ (z i).re
      let y : Fin n → ℝ := fun i ↦ (z i).im
      have hxy : x ≠ 0 ∨ y ≠ 0 := by
        by_contra h
        push Not at h
        apply hz
        ext i
        exact Complex.ext (congrFun h.1 i) (congrFun h.2 i)
      have hquad : star z ⬝ᵥ (((4 : ℂ) • (τ.val.map Complex.im).map Complex.ofReal) *ᵥ z) =
          ((4 * (x ⬝ᵥ ((τ.val.map Complex.im) *ᵥ x) +
            y ⬝ᵥ ((τ.val.map Complex.im) *ᵥ y)) : ℝ) : ℂ) := by
        have h4 : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
        have hre : (star z ⬝ᵥ (((4 : ℂ) • (τ.val.map Complex.im).map Complex.ofReal) *ᵥ z)).re =
            4 * (x ⬝ᵥ ((τ.val.map Complex.im) *ᵥ x) + y ⬝ᵥ ((τ.val.map Complex.im) *ᵥ y)) := by
          rw [h4]
          simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
            Complex.re_sum, Finset.mul_sum, mul_add, Complex.mul_re, Complex.mul_im,
            Pi.star_apply, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
            Complex.ofReal_im, x, y]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        have him :
            (star z ⬝ᵥ (((4 : ℂ) • (τ.val.map Complex.im).map Complex.ofReal) *ᵥ z)).im = 0 := by
          rw [h4]
          have hsum :
              (star z ⬝ᵥ ((((4 : ℝ) : ℂ) • (τ.val.map Complex.im).map Complex.ofReal) *ᵥ z)).im =
                ∑ i : Fin n, ∑ j : Fin n,
                  4 * ((z i).re * (z j).im - (z i).im * (z j).re) *
                    (τ.val.map Complex.im) i j := by
            simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
              Complex.im_sum, Finset.mul_sum, Complex.mul_im, Complex.mul_re, Pi.star_apply,
              Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
              Complex.ofReal_im]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hsum]
          have hswap :
              ∑ i : Fin n, ∑ j : Fin n,
                4 * ((z i).re * (z j).im - (z i).im * (z j).re) * (τ.val.map Complex.im) i j =
              -(∑ i : Fin n, ∑ j : Fin n,
                4 * ((z i).re * (z j).im - (z i).im * (z j).re) * (τ.val.map Complex.im) i j) := by
            conv_lhs => rw [Finset.sum_comm]
            simp only [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            have hYji : (τ.val.map Complex.im) i j = (τ.val.map Complex.im) j i :=
              congrFun (congrFun hY.isHermitian.isSymm j) i
            rw [hYji]
            ring
          linarith
        exact Complex.ext hre him
      rw [hquad]
      norm_cast
      have h1 : 0 ≤ x ⬝ᵥ ((τ.val.map Complex.im) *ᵥ x) := by
        by_cases hx : x = 0
        · simp [hx]
        · have hp := hY.dotProduct_mulVec_pos hx; simp only [star_trivial] at hp; exact hp.le
      have h2 : 0 ≤ y ⬝ᵥ ((τ.val.map Complex.im) *ᵥ y) := by
        by_cases hy : y = 0
        · simp [hy]
        · have hp := hY.dotProduct_mulVec_pos hy; simp only [star_trivial] at hp; exact hp.le
      rcases hxy with hx | hy
      · have hp := hY.dotProduct_mulVec_pos hx; simp only [star_trivial] at hp; linarith
      · have hp := hY.dotProduct_mulVec_pos hy; simp only [star_trivial] at hp; linarith
  have hAinv_det : IsUnit (A⁻¹).det := Matrix.isUnit_nonsing_inv_det_iff.mpr hA
  have hAinv_inj : Function.Injective (A⁻¹).mulVec := by
    intro u v huv
    rw [← sub_eq_zero]
    by_contra hne
    have hex : ∃ w ≠ 0, A⁻¹ *ᵥ w = 0 := ⟨u - v, hne, by rw [Matrix.mulVec_sub, huv, sub_self]⟩
    exact hAinv_det.ne_zero (Matrix.exists_mulVec_eq_zero_iff.mp hex)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [h4Y.isHermitian.eq]
  · have hz' : A⁻¹ *ᵥ z ≠ 0 := fun h ↦ hz (hAinv_inj (h.trans (Matrix.mulVec_zero _).symm))
    have hpos := h4Y.dotProduct_mulVec_pos hz'
    have heq : star z ⬝ᵥ
        (((A⁻¹)ᴴ * ((4 : ℂ) • (τ.val.map Complex.im).map Complex.ofReal) * A⁻¹) *ᵥ z) =
        star (A⁻¹ *ᵥ z) ⬝ᵥ
          (((4 : ℂ) • (τ.val.map Complex.im).map Complex.ofReal) *ᵥ (A⁻¹ *ᵥ z)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_conjTranspose, star_star, Matrix.mulVec_mulVec]
    rwa [heq]

/-- Every Cayley transform $W = \mathrm{Cay}(\tau)$ lies in the bounded Frobenius ball
$\sum_{i, j} \|W_{i, j}\|^2 < n$. -/
theorem norm_sq_siegelCayleyTransform_lt {n : ℕ} [NeZero n]
    (τ : Matrix.SiegelUpperHalfSpace (Fin n)) :
    ∑ i : Fin n, ∑ j : Fin n, ‖siegelCayleyTransform τ i j‖ ^ 2 < n := by
  have hpd := one_sub_conjTranspose_mul_siegelCayleyTransform_posDef τ
  have hdiag : ∀ j : Fin n,
      0 < ((1 - (siegelCayleyTransform τ)ᴴ * siegelCayleyTransform τ) j j).re := by
    intro j
    have hej : (Pi.single j (1 : ℂ) : Fin n → ℂ) ≠ 0 := by
      intro h
      have h0 := congrFun h j
      simp at h0
    have hpos := hpd.dotProduct_mulVec_pos hej
    have hre : 0 < (star (Pi.single j (1 : ℂ)) ⬝ᵥ
        ((1 - (siegelCayleyTransform τ)ᴴ * siegelCayleyTransform τ) *ᵥ Pi.single j (1 : ℂ))).re :=
      (Complex.pos_iff.mp hpos).1
    have hval : (star (Pi.single j (1 : ℂ)) ⬝ᵥ
        ((1 - (siegelCayleyTransform τ)ᴴ * siegelCayleyTransform τ) *ᵥ Pi.single j (1 : ℂ))) =
        (1 - (siegelCayleyTransform τ)ᴴ * siegelCayleyTransform τ) j j := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rwa [hval] at hre
  have hre : 0 < ∑ j : Fin n,
      ((1 - (siegelCayleyTransform τ)ᴴ * siegelCayleyTransform τ) j j).re :=
    Finset.sum_pos (fun j _ ↦ hdiag j) Finset.univ_nonempty
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.sub_re, Complex.one_re, Complex.re_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Complex.star_def] at hre
  have hsum_eq :
      ∑ j : Fin n, ∑ i : Fin n,
        (starRingEnd ℂ (siegelCayleyTransform τ i j) * siegelCayleyTransform τ i j).re =
      ∑ j : Fin n, ∑ i : Fin n, ‖siegelCayleyTransform τ i j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hsum_eq, Finset.sum_comm] at hre
  linarith

/-- The Cayley transform $\tau \mapsto (\tau - i I_n)(\tau + i I_n)^{-1}$ is injective on
$\mathfrak{H}_n$. -/
theorem siegelCayleyTransform_injective {n : ℕ} :
    Function.Injective (siegelCayleyTransform (n := n)) := by
  intro τ₁ τ₂ h
  let A₁ := τ₁.val + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)
  let B₁ := τ₁.val - Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)
  let A₂ := τ₂.val + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)
  let B₂ := τ₂.val - Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hτ₁ : τ₁.val.IsSiegelUpperHalf :=
    Matrix.isSiegelUpperHalf_iff.mpr ⟨τ₁.isSymm, τ₁.posDef_im⟩
  have hτ₂ : τ₂.val.IsSiegelUpperHalf :=
    Matrix.isSiegelUpperHalf_iff.mpr ⟨τ₂.isSymm, τ₂.posDef_im⟩
  have hA₁ : IsUnit A₁.det :=
    A₁.isUnit_iff_isUnit_det.mp (isUnit_add_I_smul_one_of_isSiegelUpperHalf hτ₁)
  have hA₂ : IsUnit A₂.det :=
    A₂.isUnit_iff_isUnit_det.mp (isUnit_add_I_smul_one_of_isSiegelUpperHalf hτ₂)
  have hcomm : A₁ * B₁ = B₁ * A₁ := by
    simp only [A₁, B₁, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    module
  have hrel : A₁⁻¹ * B₁ = B₂ * A₂⁻¹ := by
    have h1 : B₁ * A₁⁻¹ = A₁⁻¹ * B₁ := by
      calc
        B₁ * A₁⁻¹ = (A₁⁻¹ * A₁) * (B₁ * A₁⁻¹) := by
          rw [Matrix.nonsing_inv_mul A₁ hA₁, Matrix.one_mul]
        _ = A₁⁻¹ * ((A₁ * B₁) * A₁⁻¹) := by simp [Matrix.mul_assoc]
        _ = A₁⁻¹ * ((B₁ * A₁) * A₁⁻¹) := by rw [hcomm]
        _ = A₁⁻¹ * B₁ := by simp [Matrix.mul_assoc, Matrix.mul_nonsing_inv A₁ hA₁]
    exact h1.symm.trans h
  have hcross : B₁ * A₂ = A₁ * B₂ := by
    calc
      B₁ * A₂ = (A₁ * (A₁⁻¹ * B₁)) * A₂ := by
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv A₁ hA₁, Matrix.one_mul]
      _ = (A₁ * (B₂ * A₂⁻¹)) * A₂ := by rw [hrel]
      _ = A₁ * B₂ := by simp [Matrix.mul_assoc, Matrix.nonsing_inv_mul A₂ hA₂]
  have hdiff : (2 * Complex.I) • (τ₂.val - τ₁.val) = 0 := by
    have hsub : A₁ * B₂ - B₁ * A₂ = (2 * Complex.I) • (τ₂.val - τ₁.val) := by
      simp only [A₁, B₁, A₂, B₂, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_sub]
      module
    rw [← hsub, hcross, sub_self]
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hzero : τ₂.val - τ₁.val = 0 := (smul_eq_zero.mp hdiff).resolve_left h2I
  ext i j
  exact (sub_eq_zero.mp (congrFun (congrFun hzero i) j)).symm

end CayleyBoundedDomain

section CompactSubmanifoldObstruction

/-- **Levi maximum obstruction**: a nonempty compact complex manifold immersing holomorphically into
a complex inner product space `F` has zero complex dimension (`Subsingleton E`). -/
theorem subsingleton_of_compact_holomorphic_immersion_into_innerProduct
    {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [TopologicalSpace M] [ChartedSpace E M]
    [CompactSpace M] [Nonempty M]
    {i : M → F} (hi : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) 2 i)
    (hinj : ∀ x : M, Function.Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) i x)) :
    Subsingleton E := by
  by_contra hnt
  rw [not_subsingleton_iff_nontrivial] at hnt
  have hpos : ∀ x : M,
      TauCeti.IsManifoldStrictlyPlurisubharmonicAt E (fun y ↦ ‖i y - 0‖ ^ 2) x := by
    intro x
    rw [TauCeti.isManifoldStrictlyPlurisubharmonicAt_norm_sq_sub_comp_iff (hi x)]
    exact hinj x
  have hu : ∀ x : M, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 (fun y ↦ ‖i y - 0‖ ^ 2) x :=
    fun x ↦ TauCeti.contMDiffAt_norm_sq_sub_comp (hi x)
  refine TauCeti.not_forall_injective_mfderiv_of_re_leviForm_pos
    (I := 𝓘(ℂ, E)) (J := 𝓘(ℂ, E)) (f := fun y ↦ ‖i y - 0‖ ^ 2) (g := id)
    (fun x ↦ ?_) (fun x w hw ↦ ?_) contMDiff_id (fun x v w hvw ↦ by simpa using hvw)
  · simpa only [id_eq, extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp] using
      (hu x).contDiffAt_comp_chartAt_symm
  · simpa only [id_eq, TauCeti.manifoldLeviForm_def, extChartAt_coe, extChartAt_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
      Function.id_comp] using
      (TauCeti.isManifoldStrictlyPlurisubharmonicAt_iff.mp (hpos x) w hw)

/-- **Sliced complex submanifold dimension bound**: if a nonempty compact complex manifold `M`
(modelled on `E`) immerses holomorphically into a complex manifold `X` (modelled on `F` of finite
complex dimension `d`) that carries a real `C²` function `u` whose Levi form is positive definite
on a complex subspace of codimension at most `q` at every point of the image, then
`Module.finrank ℂ E ≤ q`. -/
theorem finrank_le_of_compact_immersion_with_bounded_slice
    {E F X M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace X] [ChartedSpace F X]
    [TopologicalSpace M] [ChartedSpace E M]
    [CompactSpace M] [Nonempty M]
    {q : ℕ} {u : X → ℝ} {i : M → X}
    (hpos : ∀ x : M, TauCeti.IsManifoldStronglyPseudoconvexAt F q u (i x))
    (hu : ∀ x : M, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) 2 u (i x))
    (hi : Manifold.IsImmersion 𝓘(ℂ, E) 𝓘(ℂ, F) 2 i) :
    Module.finrank ℂ E ≤ q :=
  TauCeti.finrank_le_of_isManifoldStronglyPseudoconvexAt hpos hu hi

end CompactSubmanifoldObstruction

end SiegelGeometry
