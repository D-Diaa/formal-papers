module

public import PaperLib.Geometry.Contact.ComplexAlmostContact
public import TauCeti.Geometry.Manifold.Riemannian.Coercive
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Affine Fubini–Study Kähler and Complex Contact Metric Geometry of `ℂP³`

This module constructs the affine Fubini–Study manifold `AffineFubiniStudy3` on the standard
inhomogeneous coordinate chart `ℂ × ℂ × ℂ` of `ℂP³`, normalized to constant holomorphic sectional
curvature `4`, together with its global smooth complex contact metric structure
`fubiniStudyComplexContact` induced by the quaternionic Hopf / twistor fibration `ℂP³ → ℍP¹`.

## Main declarations
- `TauCeti.Manifold.AffineFubiniStudy3`: the affine Fubini–Study manifold on `ℂ × ℂ × ℂ`, equipped
  with its smooth Riemannian metric `AffineFubiniStudy3.riemannianMetric`.
- `TauCeti.Manifold.AffineFubiniStudy3.r2`, `hinner`, `fsHerm`, `fsMetric`, `fsChristoffel`:
  inhomogeneous conformal factor `1 + |z|²`, standard Hermitian pairing on `ℂ³`, Fubini–Study
  Hermitian and Riemannian forms, and global Christoffel bilinear map.
- `TauCeti.Manifold.AffineFubiniStudy3.leviCivitaConnection_eq_fderiv_add`: exact formula for the
  Levi-Civita connection in global inhomogeneous coordinates.
- `TauCeti.Manifold.AffineFubiniStudy3.curvatureTensor_eq`,
  `holomorphic_sectionalCurvature_eq_four`, `ricciTensor_eq`, `scalarCurvature_eq`: Riemann
  curvature tensor, constant holomorphic sectional curvature `4`, Einstein equation `Ric = 8 g`,
  and scalar curvature `48`.
- `TauCeti.Manifold.fubiniStudyComplexContact`: the canonical global smooth complex contact metric
  structure on `AffineFubiniStudy3`, with `IsComplexContactMetric`, `IsIshiharaKonishiNormal`, and
  `IsKorkmazNormal` instances, exact `σ`, `∇U`, `∇V`, `∇J = 0`, `∇G`, `∇H`,
  `dσ(w₁, w₂) = 2 ⟪J w₁, w₂⟫`, `dσ(U, V) = -2`, vanishing Ishihara–Konishi tensors `S = 0` and
  `T = 0`, horizontal curvature `R(U, V) w = 2 • J w`, vertical curvature `⟪R(U, V) V, U⟫ = 4`,
  and horizontal non-flatness witnesses at the origin.
-/

public section

open Bundle CovariantDerivative VectorField
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

/-- The standard affine coordinate chart `ℂ × ℂ × ℂ` of three-dimensional complex projective space
`ℂP³`, carrying the Fubini–Study Riemannian metric of constant holomorphic sectional curvature `4`.
Defined as a type synonym so its Fubini–Study `RiemannianBundle` instance does not conflict with the
flat product inner product on `ℂ × ℂ × ℂ`. -/
def AffineFubiniStudy3 : Type := ℂ × ℂ × ℂ

namespace AffineFubiniStudy3

local notation "C3" => ℂ × ℂ × ℂ

/-- Coordinate equivalence between `AffineFubiniStudy3` and `ℂ × ℂ × ℂ`. -/
def toProd : AffineFubiniStudy3 ≃ C3 := Equiv.refl _

instance : TopologicalSpace AffineFubiniStudy3 := inferInstanceAs (TopologicalSpace C3)

instance : T2Space AffineFubiniStudy3 := inferInstanceAs (T2Space C3)

instance : ChartedSpace C3 AffineFubiniStudy3 := inferInstanceAs (ChartedSpace C3 C3)

instance : IsManifold 𝓘(ℝ, C3) ∞ AffineFubiniStudy3 :=
  inferInstanceAs (IsManifold 𝓘(ℝ, C3) ∞ C3)

instance : Zero AffineFubiniStudy3 := ⟨toProd.symm 0⟩

instance : Inhabited AffineFubiniStudy3 := ⟨0⟩

instance : Nontrivial AffineFubiniStudy3 := inferInstanceAs (Nontrivial C3)

@[simp, grind =] theorem toProd_zero : toProd 0 = 0 := by rfl

@[simp, grind =] theorem toProd_symm_zero : toProd.symm 0 = 0 := by rfl

/-- The Fubini–Study denominator `r2 z = 1 + |z₁|² + |z₂|² + |z₃|²`. -/
@[expose] def r2 (z : C3) : ℝ :=
  1 + Complex.normSq z.1 + Complex.normSq z.2.1 + Complex.normSq z.2.2

/-- Definitional unfolding of `r2`. -/
theorem r2_def (z : C3) :
    r2 z = 1 + Complex.normSq z.1 + Complex.normSq z.2.1 + Complex.normSq z.2.2 := rfl

@[simp, grind =] theorem r2_zero : r2 0 = 1 := by simp [r2_def]

/-- Lower bound `1 ≤ r2 z` on the Fubini–Study denominator. -/
theorem one_le_r2 (z : C3) : 1 ≤ r2 z := by
  rw [r2_def]
  linarith [Complex.normSq_nonneg z.1, Complex.normSq_nonneg z.2.1, Complex.normSq_nonneg z.2.2]

/-- Strict positivity `0 < r2 z` of the Fubini–Study denominator. -/
theorem r2_pos (z : C3) : 0 < r2 z := lt_of_lt_of_le zero_lt_one (one_le_r2 z)

/-- Nonvanishing `r2 z ≠ 0` of the Fubini–Study denominator. -/
theorem r2_ne_zero (z : C3) : r2 z ≠ 0 := (r2_pos z).ne'

private theorem r2_complex_ne_zero (z : C3) : (r2 z : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (r2_ne_zero z)

/-- Standard Hermitian pairing `hinner u v = u₁ v̄₁ + u₂ v̄₂ + u₃ v̄₃` on `ℂ × ℂ × ℂ`, `ℂ`-linear in
the first argument and conjugate-linear in the second. -/
@[expose] def hinner (u v : C3) : ℂ :=
  u.1 * starRingEnd ℂ v.1 + u.2.1 * starRingEnd ℂ v.2.1 + u.2.2 * starRingEnd ℂ v.2.2

/-- Definitional unfolding of `hinner`. -/
theorem hinner_def (u v : C3) :
    hinner u v =
      u.1 * starRingEnd ℂ v.1 + u.2.1 * starRingEnd ℂ v.2.1 + u.2.2 * starRingEnd ℂ v.2.2 := rfl

@[simp, grind =] theorem hinner_zero_left (v : C3) : hinner 0 v = 0 := by simp [hinner_def]

@[simp, grind =] theorem hinner_zero_right (u : C3) : hinner u 0 = 0 := by simp [hinner_def]

/-- Conjugate symmetry `conj (hinner u v) = hinner v u`. -/
theorem conj_hinner (u v : C3) : starRingEnd ℂ (hinner u v) = hinner v u := by
  simp only [hinner_def, map_add, map_mul, Complex.conj_conj]; ring

/-- Additivity of `hinner` in its first argument. -/
theorem hinner_add_left (u₁ u₂ v : C3) : hinner (u₁ + u₂) v = hinner u₁ v + hinner u₂ v := by
  simp only [hinner_def, Prod.fst_add, Prod.snd_add]; ring

/-- Additivity of `hinner` in its second argument. -/
theorem hinner_add_right (u v₁ v₂ : C3) : hinner u (v₁ + v₂) = hinner u v₁ + hinner u v₂ := by
  simp only [hinner_def, Prod.fst_add, Prod.snd_add, map_add]; ring

/-- `ℂ`-linearity of `hinner` in its first argument. -/
theorem hinner_smul_left (c : ℂ) (u v : C3) : hinner (c • u) v = c * hinner u v := by
  simp only [hinner_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- Conjugate `ℂ`-linearity of `hinner` in its second argument. -/
theorem hinner_smul_right (u : C3) (c : ℂ) (v : C3) :
    hinner u (c • v) = starRingEnd ℂ c * hinner u v := by
  simp only [hinner_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul]; ring

private theorem hinner_real_smul_right (u : C3) (c : ℝ) (v : C3) :
    hinner u (c • v) = (c : ℂ) * hinner u v := by
  change hinner u ((c : ℂ) • v) = (c : ℂ) * hinner u v
  rw [hinner_smul_right, Complex.conj_ofReal]

/-- Diagonal evaluation `hinner u u = |u₁|² + |u₂|² + |u₃|²`. -/
theorem hinner_self_eq_normSq (u : C3) :
    hinner u u = ((Complex.normSq u.1 + Complex.normSq u.2.1 + Complex.normSq u.2.2 : ℝ) : ℂ) := by
  simp only [hinner_def, Complex.mul_conj]; push_cast; rfl

private theorem r2_complex_eq (z : C3) :
    (r2 z : ℂ) = 1 + z.1 * starRingEnd ℂ z.1 + z.2.1 * starRingEnd ℂ z.2.1 +
      z.2.2 * starRingEnd ℂ z.2.2 := by
  have h : 1 + hinner z z = (r2 z : ℂ) := by rw [hinner_self_eq_normSq, r2_def]; push_cast; ring
  rw [← h, hinner_def]; ring

/-- Cauchy–Schwarz inequality `|hinner u v|² ≤ |u|² |v|²` on `ℂ³`. -/
theorem normSq_hinner_le (u v : C3) :
    Complex.normSq (hinner u v) ≤
      (Complex.normSq u.1 + Complex.normSq u.2.1 + Complex.normSq u.2.2) *
        (Complex.normSq v.1 + Complex.normSq v.2.1 + Complex.normSq v.2.2) := by
  let d12 : ℂ := u.1 * v.2.1 - u.2.1 * v.1
  let d13 : ℂ := u.1 * v.2.2 - u.2.2 * v.1
  let d23 : ℂ := u.2.1 * v.2.2 - u.2.2 * v.2.1
  have hlag :
      (Complex.normSq u.1 + Complex.normSq u.2.1 + Complex.normSq u.2.2) *
          (Complex.normSq v.1 + Complex.normSq v.2.1 + Complex.normSq v.2.2) -
        Complex.normSq (hinner u v) =
      Complex.normSq d12 + Complex.normSq d13 + Complex.normSq d23 := by
    simp only [hinner_def, d12, d13, d23, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    ring
  linarith [Complex.normSq_nonneg d12, Complex.normSq_nonneg d13, Complex.normSq_nonneg d23]

/-- The Hermitian Fubini–Study form `(r2 z)⁻¹ ⟨u, v⟩ - (r2 z)⁻² ⟨u, z⟩ ⟨z, v⟩`. -/
@[expose] def fsHerm (z u v : C3) : ℂ :=
  (r2 z : ℂ)⁻¹ * hinner u v - ((r2 z : ℂ) ^ 2)⁻¹ * hinner u z * hinner z v

/-- Definitional unfolding of `fsHerm`. -/
theorem fsHerm_def (z u v : C3) :
    fsHerm z u v = (r2 z : ℂ)⁻¹ * hinner u v - ((r2 z : ℂ) ^ 2)⁻¹ * hinner u z * hinner z v := rfl

@[simp, grind =] theorem fsHerm_zero_point (u v : C3) : fsHerm 0 u v = hinner u v := by
  simp [fsHerm_def]

/-- Hermitian conjugate symmetry `conj (fsHerm z u v) = fsHerm z v u`. -/
theorem conj_fsHerm (z u v : C3) : starRingEnd ℂ (fsHerm z u v) = fsHerm z v u := by
  simp only [fsHerm_def, map_sub, map_mul, map_inv₀, map_pow, Complex.conj_ofReal, conj_hinner]
  ring

private theorem fsHerm_add_left (z u₁ u₂ v : C3) :
    fsHerm z (u₁ + u₂) v = fsHerm z u₁ v + fsHerm z u₂ v := by
  simp only [fsHerm_def, hinner_add_left]; ring

private theorem fsHerm_add_right (z u v₁ v₂ : C3) :
    fsHerm z u (v₁ + v₂) = fsHerm z u v₁ + fsHerm z u v₂ := by
  simp only [fsHerm_def, hinner_add_right]; ring

private theorem fsHerm_smul_left (z : C3) (c : ℂ) (u v : C3) :
    fsHerm z (c • u) v = c * fsHerm z u v := by simp only [fsHerm_def, hinner_smul_left]; ring

private theorem fsHerm_smul_right (z u : C3) (c : ℂ) (v : C3) :
    fsHerm z u (c • v) = starRingEnd ℂ c * fsHerm z u v := by
  simp only [fsHerm_def, hinner_smul_right]; ring

private theorem fsHerm_neg_left (z u v : C3) : fsHerm z (-u) v = -fsHerm z u v := by
  simpa using fsHerm_smul_left z (-1) u v

private theorem fsHerm_neg_right (z u v : C3) : fsHerm z u (-v) = -fsHerm z u v := by
  simpa using fsHerm_smul_right z u (-1) v

/-- The real Fubini–Study Riemannian metric `fsMetric z u v = (fsHerm z u v).re`. -/
@[expose] def fsMetric (z u v : C3) : ℝ := (fsHerm z u v).re

/-- Definitional unfolding of `fsMetric`. -/
theorem fsMetric_def (z u v : C3) : fsMetric z u v = (fsHerm z u v).re := rfl

@[simp, grind =] theorem fsMetric_zero_point (u v : C3) : fsMetric 0 u v = (hinner u v).re := by
  simp [fsMetric_def]

/-- Symmetry `fsMetric z u v = fsMetric z v u` of the Fubini–Study metric. -/
theorem fsMetric_symm (z u v : C3) : fsMetric z u v = fsMetric z v u := by
  rw [fsMetric_def, ← conj_fsHerm z v u, Complex.conj_re, fsMetric_def]

/-- Explicit coercivity bound `fsMetric z u u ≥ (r2 z)⁻² (|u₁|² + |u₂|² + |u₃|²)`. -/
theorem fsMetric_self_ge (z u : C3) :
    (r2 z)⁻¹ ^ 2 * (Complex.normSq u.1 + Complex.normSq u.2.1 + Complex.normSq u.2.2) ≤
      fsMetric z u u := by
  have hr : 0 < r2 z := r2_pos z
  have hself : fsMetric z u u =
      (r2 z)⁻¹ * (Complex.normSq u.1 + Complex.normSq u.2.1 + Complex.normSq u.2.2) -
        ((r2 z) ^ 2)⁻¹ * Complex.normSq (hinner u z) := by
    rw [fsMetric_def, fsHerm_def, hinner_self_eq_normSq]
    have hhz : hinner u z * hinner z u = (Complex.normSq (hinner u z) : ℂ) := by
      rw [← conj_hinner u z, Complex.mul_conj]
    rw [mul_assoc (((r2 z : ℂ) ^ 2)⁻¹), hhz]; norm_cast
  rw [hself, inv_pow]
  have hcs := normSq_hinner_le u z
  have hr2 : Complex.normSq z.1 + Complex.normSq z.2.1 + Complex.normSq z.2.2 = r2 z - 1 := by
    rw [r2_def]; ring
  rw [hr2] at hcs
  have hmul := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (sq_nonneg (r2 z)))
  have hid : (r2 z)⁻¹ * (Complex.normSq u.1 + Complex.normSq u.2.1 + Complex.normSq u.2.2) -
      ((r2 z) ^ 2)⁻¹ * ((Complex.normSq u.1 + Complex.normSq u.2.1 + Complex.normSq u.2.2) *
        (r2 z - 1)) =
      ((r2 z) ^ 2)⁻¹ * (Complex.normSq u.1 + Complex.normSq u.2.1 + Complex.normSq u.2.2) := by
    field_simp [hr.ne']; ring
  linarith

/-! ### Smooth Fubini–Study Riemannian Metric -/

private def c1L : C3 →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)

private def c2L : C3 →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))

private def c3L : C3 →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))

private def reL : Fin 3 → C3 →L[ℝ] ℝ
  | 0 => Complex.reCLM.comp c1L
  | 1 => Complex.reCLM.comp c2L
  | 2 => Complex.reCLM.comp c3L

private def imL : Fin 3 → C3 →L[ℝ] ℝ
  | 0 => Complex.imCLM.comp c1L
  | 1 => Complex.imCLM.comp c2L
  | 2 => Complex.imCLM.comp c3L

private def euclidForm : C3 →L[ℝ] C3 →L[ℝ] ℝ :=
  (reL 0).smulRight (reL 0) + (imL 0).smulRight (imL 0) +
  (reL 1).smulRight (reL 1) + (imL 1).smulRight (imL 1) +
  (reL 2).smulRight (reL 2) + (imL 2).smulRight (imL 2)

private def projReL (z : C3) : C3 →L[ℝ] ℝ :=
  z.1.re • reL 0 + z.1.im • imL 0 + z.2.1.re • reL 1 + z.2.1.im • imL 1 +
    z.2.2.re • reL 2 + z.2.2.im • imL 2

private def projImL (z : C3) : C3 →L[ℝ] ℝ :=
  z.1.re • imL 0 - z.1.im • reL 0 + z.2.1.re • imL 1 - z.2.1.im • reL 1 +
    z.2.2.re • imL 2 - z.2.2.im • reL 2

private def fsForm (z : C3) : C3 →L[ℝ] C3 →L[ℝ] ℝ :=
  (r2 z)⁻¹ • euclidForm - ((r2 z) ^ 2)⁻¹ •
    ((projReL z).smulRight (projReL z) + (projImL z).smulRight (projImL z))

private theorem fsForm_apply (z u v : C3) : fsForm z u v = fsMetric z u v := by
  have heuc : euclidForm u v = (hinner u v).re := by
    simp only [euclidForm, reL, imL, c1L, c2L, c3L, hinner_def, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Complex.reCLM_apply,
      Complex.imCLM_apply, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]; ring
  have hpre (x : C3) : projReL z x = (hinner x z).re := by
    simp only [projReL, reL, imL, c1L, c2L, c3L, hinner_def, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, Complex.add_re, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]; ring
  have hpim (x : C3) : projImL z x = (hinner x z).im := by
    simp only [projImL, reL, imL, c1L, c2L, c3L, hinner_def, add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, Complex.add_im, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]; ring
  simp only [fsForm, sub_apply, smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    heuc, hpre, hpim, smul_eq_mul, fsMetric_def, fsHerm_def]
  rw [show hinner z v = starRingEnd ℂ (hinner v z) from (conj_hinner v z).symm,
    ← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_inv]
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]; ring

private theorem contDiff_r2 : ContDiff ℝ ∞ r2 := by
  have hnorm (f : C3 →L[ℝ] ℂ) : ContDiff ℝ ∞ fun z : C3 ↦ Complex.normSq (f z) := by
    have hre : ContDiff ℝ ∞ fun z : C3 ↦ (f z).re := (Complex.reCLM.comp f).contDiff
    have him : ContDiff ℝ ∞ fun z : C3 ↦ (f z).im := (Complex.imCLM.comp f).contDiff
    simpa only [Complex.normSq_apply] using (hre.mul hre).add (him.mul him)
  exact ((contDiff_const.add (hnorm c1L)).add (hnorm c2L)).add (hnorm c3L)

private theorem contDiff_fsForm : ContDiff ℝ ∞ fsForm := by
  have hre : ContDiff ℝ ∞ projReL :=
    ((((((reL 0).contDiff.smul_const _).add ((imL 0).contDiff.smul_const _)).add
      ((reL 1).contDiff.smul_const _)).add ((imL 1).contDiff.smul_const _)).add
      ((reL 2).contDiff.smul_const _)).add ((imL 2).contDiff.smul_const _)
  have him : ContDiff ℝ ∞ projImL :=
    ((((((reL 0).contDiff.smul_const _).sub ((imL 0).contDiff.smul_const _)).add
      ((reL 1).contDiff.smul_const _)).sub ((imL 1).contDiff.smul_const _)).add
      ((reL 2).contDiff.smul_const _)).sub ((imL 2).contDiff.smul_const _)
  have hr1 : ContDiff ℝ ∞ fun z : C3 ↦ (r2 z)⁻¹ := contDiff_r2.inv r2_ne_zero
  have hr2 : ContDiff ℝ ∞ fun z : C3 ↦ ((r2 z) ^ 2)⁻¹ :=
    (contDiff_r2.pow 2).inv fun z ↦ pow_ne_zero 2 (r2_ne_zero z)
  exact (hr1.smul_const euclidForm).sub (hr2.smul ((hre.smulRight hre).add (him.smulRight him)))

private theorem isCoercive_fsForm (z : C3) : IsCoercive (fsForm z) := by
  refine ⟨(r2 z)⁻¹ ^ 2, pow_pos (inv_pos.mpr (r2_pos z)) 2, fun u ↦ ?_⟩
  rw [fsForm_apply]
  have hbound (a b c : ℂ) :
      ‖a‖ ≤ √(Complex.normSq a + Complex.normSq b + Complex.normSq c) := by
    rw [← Real.sqrt_sq (norm_nonneg a), Complex.sq_norm]
    exact Real.sqrt_le_sqrt (by linarith [Complex.normSq_nonneg b, Complex.normSq_nonneg c])
  have hle : ‖u‖ ≤ √(Complex.normSq u.1 + Complex.normSq u.2.1 + Complex.normSq u.2.2) := by
    refine norm_prod_le_iff.2 ⟨hbound u.1 u.2.1 u.2.2, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
    · simpa [add_comm, add_left_comm] using hbound u.2.1 u.1 u.2.2
    · simpa [add_comm, add_left_comm] using hbound u.2.2 u.1 u.2.1
  have hu : ‖u‖ * ‖u‖ ≤ Complex.normSq u.1 + Complex.normSq u.2.1 + Complex.normSq u.2.2 :=
    (mul_self_le_mul_self (norm_nonneg u) hle).trans (Real.mul_self_sqrt (by
      linarith [Complex.normSq_nonneg u.1, Complex.normSq_nonneg u.2.1,
        Complex.normSq_nonneg u.2.2])).le
  calc (r2 z)⁻¹ ^ 2 * ‖u‖ * ‖u‖ = (r2 z)⁻¹ ^ 2 * (‖u‖ * ‖u‖) := by ring
    _ ≤ (r2 z)⁻¹ ^ 2 * (Complex.normSq u.1 + Complex.normSq u.2.1 + Complex.normSq u.2.2) :=
      mul_le_mul_of_nonneg_left hu (sq_nonneg _)
    _ ≤ fsMetric z u u := fsMetric_self_ge z u

/-- The smooth Fubini–Study Riemannian metric on `AffineFubiniStudy3`. -/
def riemannianMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, C3) ∞ C3
      (fun z : AffineFubiniStudy3 ↦ TangentSpace 𝓘(ℝ, C3) z) :=
  coerciveRiemannianMetric fsForm contDiff_fsForm
    (fun z u v ↦ by rw [fsForm_apply, fsForm_apply, fsMetric_symm]) isCoercive_fsForm

/-- The Fubini–Study `RiemannianBundle` instance on `AffineFubiniStudy3`. -/
instance : RiemannianBundle (fun z : AffineFubiniStudy3 ↦ TangentSpace 𝓘(ℝ, C3) z) :=
  ⟨riemannianMetric.toRiemannianMetric⟩

/-- Smoothness (`C^∞`) of the Fubini–Study metric bundle. -/
instance : IsContMDiffRiemannianBundle 𝓘(ℝ, C3) ∞ C3
    (fun z : AffineFubiniStudy3 ↦ TangentSpace 𝓘(ℝ, C3) z) :=
  Bundle.instIsContMDiffRiemannianBundle riemannianMetric

/-- Evaluation of the Fubini–Study inner product in global inhomogeneous coordinates. -/
@[simp]
theorem inner_def (z : AffineFubiniStudy3) (u v : TangentSpace 𝓘(ℝ, C3) z) :
    inner ℝ u v =
      fsMetric (toProd z) (tangentSpaceCastModel 𝓘(ℝ, C3) z u)
        (tangentSpaceCastModel 𝓘(ℝ, C3) z v) :=
  (coerciveRiemannianMetric_inner fsForm contDiff_fsForm _ _ (toProd z) u v).trans
    (fsForm_apply (toProd z) _ _)

/-! ### Global Christoffel Map and Levi-Civita Connection -/

/-- The global Fubini–Study Christoffel bilinear map
`Γ_z(u, v) = -(r2 z)⁻¹ (⟨u, z⟩ v + ⟨v, z⟩ u)`. -/
@[expose] def fsChristoffel (z u v : C3) : C3 :=
  -((r2 z : ℂ)⁻¹) • (hinner u z • v + hinner v z • u)

/-- Definitional unfolding of `fsChristoffel`. -/
theorem fsChristoffel_def (z u v : C3) :
    fsChristoffel z u v = -((r2 z : ℂ)⁻¹) • (hinner u z • v + hinner v z • u) := rfl

/-- Symmetry `fsChristoffel z u v = fsChristoffel z v u` of the Christoffel bilinear map. -/
theorem fsChristoffel_symm (z u v : C3) : fsChristoffel z u v = fsChristoffel z v u := by
  simp only [fsChristoffel_def, add_comm]

/-- `ℂ`-linearity of `fsChristoffel` in its first tangent argument. -/
theorem fsChristoffel_smul_left (z : C3) (c : ℂ) (u v : C3) :
    fsChristoffel z (c • u) v = c • fsChristoffel z u v := by
  simp only [fsChristoffel_def, hinner_smul_left, smul_add, smul_smul]; ring_nf

/-- `ℂ`-linearity of `fsChristoffel` in its second tangent argument. -/
theorem fsChristoffel_smul_right (z u : C3) (c : ℂ) (v : C3) :
    fsChristoffel z u (c • v) = c • fsChristoffel z u v := by
  rw [fsChristoffel_symm, fsChristoffel_smul_left, fsChristoffel_symm]

private theorem hasFDerivAt_hinner_left (v z : C3) :
    HasFDerivAt (fun q : C3 ↦ hinner q v)
      (starRingEnd ℂ v.1 • c1L + starRingEnd ℂ v.2.1 • c2L + starRingEnd ℂ v.2.2 • c3L) z := by
  have h (f : C3 →L[ℝ] ℂ) (c : ℂ) : HasFDerivAt (fun q : C3 ↦ f q * c) (c • f) z := by
    convert f.hasFDerivAt.mul_const c using 1
  exact ((h c1L _).add (h c2L _)).add (h c3L _)

private theorem hasFDerivAt_hinner_right (u z : C3) :
    HasFDerivAt (fun q : C3 ↦ hinner u q)
      (u.1 • (Complex.conjCLE.toContinuousLinearMap.comp c1L) +
        u.2.1 • (Complex.conjCLE.toContinuousLinearMap.comp c2L) +
        u.2.2 • (Complex.conjCLE.toContinuousLinearMap.comp c3L)) z :=
  (((Complex.conjCLE.toContinuousLinearMap.comp c1L).hasFDerivAt.const_mul u.1).add
    ((Complex.conjCLE.toContinuousLinearMap.comp c2L).hasFDerivAt.const_mul u.2.1)).add
    ((Complex.conjCLE.toContinuousLinearMap.comp c3L).hasFDerivAt.const_mul u.2.2)

private theorem fderiv_hinner_left_apply (v z w : C3) :
    fderiv ℝ (fun q : C3 ↦ hinner q v) z w = hinner w v := by
  rw [(hasFDerivAt_hinner_left v z).fderiv]
  simp only [add_apply, smul_apply, c1L, c2L, c3L, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply, smul_eq_mul, hinner_def]; ring

private theorem fderiv_hinner_right_apply (u z w : C3) :
    fderiv ℝ (fun q : C3 ↦ hinner u q) z w = hinner u w := by
  rw [(hasFDerivAt_hinner_right u z).fderiv]
  simp only [add_apply, smul_apply, c1L, c2L, c3L, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, hinner_def]; rfl

private theorem hasFDerivAt_mul_conj (f g : C3 →L[ℝ] ℂ) (z : C3) :
    HasFDerivAt (fun q : C3 ↦ f q * starRingEnd ℂ (g q))
      (starRingEnd ℂ (g z) • f + f z • (Complex.conjCLE.toContinuousLinearMap.comp g)) z := by
  refine (f.hasFDerivAt.mul
    (Complex.conjCLE.toContinuousLinearMap.comp g).hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  change f z * starRingEnd ℂ (g w) + starRingEnd ℂ (g z) * f w =
    starRingEnd ℂ (g z) * f w + f z * starRingEnd ℂ (g w); ring

private theorem hasFDerivAt_r2_complex (z : C3) :
    HasFDerivAt (fun q : C3 ↦ (r2 q : ℂ))
      ((starRingEnd ℂ z.1 • c1L + starRingEnd ℂ z.2.1 • c2L + starRingEnd ℂ z.2.2 • c3L) +
        (z.1 • (Complex.conjCLE.toContinuousLinearMap.comp c1L) +
          z.2.1 • (Complex.conjCLE.toContinuousLinearMap.comp c2L) +
          z.2.2 • (Complex.conjCLE.toContinuousLinearMap.comp c3L))) z := by
  have hsum := (((hasFDerivAt_const (1 : ℂ) z).add (hasFDerivAt_mul_conj c1L c1L z)).add
    (hasFDerivAt_mul_conj c2L c2L z)).add (hasFDerivAt_mul_conj c3L c3L z)
  have hfun : (fun q : C3 ↦ (r2 q : ℂ)) =
      (((fun _ : C3 ↦ (1 : ℂ)) + fun q ↦ c1L q * starRingEnd ℂ (c1L q)) +
        fun q ↦ c2L q * starRingEnd ℂ (c2L q)) + fun q ↦ c3L q * starRingEnd ℂ (c3L q) :=
    funext r2_complex_eq
  rw [hfun]
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [add_apply, smul_apply, zero_add, ContinuousLinearMap.comp_apply, c1L, c2L, c3L,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]; ring

private theorem fderiv_r2_complex_apply (z w : C3) :
    fderiv ℝ (fun q : C3 ↦ (r2 q : ℂ)) z w = hinner w z + hinner z w := by
  rw [(hasFDerivAt_r2_complex z).fderiv]
  simp only [add_apply, smul_apply, c1L, c2L, c3L, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, hinner_def]
  change starRingEnd ℂ z.1 * w.1 + starRingEnd ℂ z.2.1 * w.2.1 + starRingEnd ℂ z.2.2 * w.2.2 +
    (z.1 * starRingEnd ℂ w.1 + z.2.1 * starRingEnd ℂ w.2.1 + z.2.2 * starRingEnd ℂ w.2.2) = _; ring

private theorem hasFDerivAt_r2_inv_complex (z : C3) :
    HasFDerivAt (fun q : C3 ↦ (r2 q : ℂ)⁻¹)
      ((-(r2 z : ℂ) ^ 2)⁻¹ • fderiv ℝ (fun q : C3 ↦ (r2 q : ℂ)) z) z := by
  have hinv : HasDerivAt (fun t : ℂ ↦ t⁻¹) (-((r2 z : ℂ) ^ 2)⁻¹) (r2 z : ℂ) := by
    simpa [neg_div, one_div] using hasDerivAt_inv (r2_complex_ne_zero z)
  have hcomp := (hinv.hasFDerivAt.restrictScalars ℝ).comp z
    ((hasFDerivAt_r2_complex z).congr_fderiv (hasFDerivAt_r2_complex z).fderiv.symm)
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_apply, smul_eq_mul]; ring

private theorem fderiv_r2_inv_complex_apply (z w : C3) :
    fderiv ℝ (fun q : C3 ↦ (r2 q : ℂ)⁻¹) z w =
      -((r2 z : ℂ) ^ 2)⁻¹ * (hinner w z + hinner z w) := by
  rw [(hasFDerivAt_r2_inv_complex z).fderiv]
  simp only [smul_apply, fderiv_r2_complex_apply, smul_eq_mul]; ring

private theorem hasFDerivAt_r2_sq_inv_complex (z : C3) :
    HasFDerivAt (fun q : C3 ↦ ((r2 q : ℂ) ^ 2)⁻¹)
      ((-2 * ((r2 z : ℂ) ^ 3)⁻¹) • fderiv ℝ (fun q : C3 ↦ (r2 q : ℂ)) z) z := by
  have hr : (r2 z : ℂ) ≠ 0 := r2_complex_ne_zero z
  have h1 := hasFDerivAt_r2_inv_complex z
  have hfun : (fun q : C3 ↦ ((r2 q : ℂ) ^ 2)⁻¹) =
      (fun q : C3 ↦ (r2 q : ℂ)⁻¹) * fun q : C3 ↦ (r2 q : ℂ)⁻¹ := by
    funext q; simp only [Pi.mul_apply, sq, mul_inv]
  rw [hfun]
  refine (h1.mul h1).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [add_apply, smul_apply, smul_eq_mul]; field_simp [hr]; ring

private theorem fderiv_fsHerm_apply (z u v w : C3) :
    fderiv ℝ (fun q : C3 ↦ fsHerm q u v) z w =
      fsHerm z (fsChristoffel z w u) v + fsHerm z u (fsChristoffel z w v) := by
  have hr : (r2 z : ℂ) ≠ 0 := r2_complex_ne_zero z
  have h1 := (hasFDerivAt_r2_inv_complex z).differentiableAt.hasFDerivAt
  have h2 := (hasFDerivAt_r2_sq_inv_complex z).differentiableAt.hasFDerivAt
  have h3 := (hasFDerivAt_hinner_right u z).differentiableAt.hasFDerivAt
  have h4 := (hasFDerivAt_hinner_left v z).differentiableAt.hasFDerivAt
  have hr2_inv : fderiv ℝ (fun q : C3 ↦ ((r2 q : ℂ) ^ 2)⁻¹) z w =
      -2 * ((r2 z : ℂ) ^ 3)⁻¹ * (hinner w z + hinner z w) := by
    rw [(hasFDerivAt_r2_sq_inv_complex z).fderiv]
    simp only [smul_apply, fderiv_r2_complex_apply, smul_eq_mul]
  have hA : HasFDerivAt (fun q : C3 ↦ (r2 q : ℂ)⁻¹ * hinner u v)
      (hinner u v • fderiv ℝ (fun q : C3 ↦ (r2 q : ℂ)⁻¹) z) z :=
    (h1.mul_const (hinner u v)).congr_fderiv (ContinuousLinearMap.ext fun q ↦ by simp [smul_eq_mul])
  have hB : HasFDerivAt (fun q : C3 ↦ ((r2 q : ℂ) ^ 2)⁻¹ * hinner u q * hinner q v)
      (((((r2 z : ℂ) ^ 2)⁻¹ * hinner u z) • fderiv ℝ (fun q : C3 ↦ hinner q v) z) +
        (hinner z v • ((((r2 z : ℂ) ^ 2)⁻¹ • fderiv ℝ (fun q : C3 ↦ hinner u q) z) +
          (hinner u z • fderiv ℝ (fun q : C3 ↦ ((r2 q : ℂ) ^ 2)⁻¹) z)))) z :=
    (h2.mul h3).mul h4
  have hsub : HasFDerivAt (fun q : C3 ↦ fsHerm q u v) _ z := hA.sub hB
  rw [hsub.fderiv, fsChristoffel_def, fsChristoffel_def, fsHerm_smul_left, fsHerm_add_left,
    fsHerm_smul_left, fsHerm_smul_left, fsHerm_smul_right, fsHerm_add_right, fsHerm_smul_right,
    fsHerm_smul_right]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, fderiv_r2_inv_complex_apply, hr2_inv,
    fderiv_hinner_right_apply, fderiv_hinner_left_apply, map_neg, map_inv₀, Complex.conj_ofReal,
    conj_hinner, fsHerm_def]
  field_simp [hr]; ring

private theorem fderiv_fsForm_apply (z w u v : C3) :
    fderiv ℝ fsForm z w u v =
      fsMetric z (fsChristoffel z w u) v + fsMetric z u (fsChristoffel z w v) := by
  have hdiff : DifferentiableAt ℝ (fun q : C3 ↦ fsHerm q u v) z :=
    ((hasFDerivAt_r2_inv_complex z).differentiableAt.mul_const _).sub
      (((hasFDerivAt_r2_sq_inv_complex z).differentiableAt.mul
        (hasFDerivAt_hinner_right u z).differentiableAt).mul
        (hasFDerivAt_hinner_left v z).differentiableAt)
  have h1 : fderiv ℝ fsForm z w u v = fderiv ℝ (fun q : C3 ↦ fsForm q u v) z w :=
    (TauCeti.fderiv_clm_apply_const_apply₂ (contDiff_fsForm.differentiable (by simp) z) u v w).symm
  have h2 : (fun q : C3 ↦ fsForm q u v) = Complex.reCLM ∘ fun q : C3 ↦ fsHerm q u v :=
    funext fun q ↦ fsForm_apply q u v
  rw [h1, h2, fderiv_comp z Complex.reCLM.differentiableAt hdiff, Complex.reCLM.fderiv,
    ContinuousLinearMap.comp_apply, Complex.reCLM_apply, fderiv_fsHerm_apply, Complex.add_re,
    fsMetric_def, fsMetric_def]

/-- Exact formula for the Levi-Civita connection of `AffineFubiniStudy3` in global inhomogeneous
coordinates: `∇_u V = DV(u) + fsChristoffel z u (V z)`. -/
theorem leviCivitaConnection_eq_fderiv_add (z : AffineFubiniStudy3)
    (V : Π q : AffineFubiniStudy3, TangentSpace 𝓘(ℝ, C3) q)
    (hV : DifferentiableAt ℝ (fun q : C3 ↦ tangentSpaceCastModel 𝓘(ℝ, C3) (toProd.symm q)
      (V (toProd.symm q))) (toProd z)) (u : C3) :
    tangentSpaceCastModel 𝓘(ℝ, C3) z
        (leviCivitaConnection 𝓘(ℝ, C3) AffineFubiniStudy3 V z
          ((tangentSpaceCastModel 𝓘(ℝ, C3) z).symm u)) =
      fderiv ℝ (fun q : C3 ↦ tangentSpaceCastModel 𝓘(ℝ, C3) (toProd.symm q)
          (V (toProd.symm q))) (toProd z) u +
        fsChristoffel (toProd z) u (tangentSpaceCastModel 𝓘(ℝ, C3) z (V z)) := by
  let _ : RiemannianBundle (fun q : C3 ↦ TangentSpace 𝓘(ℝ, C3) q) :=
    inferInstanceAs (RiemannianBundle (fun q : AffineFubiniStudy3 ↦ TangentSpace 𝓘(ℝ, C3) q))
  have _ : IsContMDiffRiemannianBundle 𝓘(ℝ, C3) 1 C3 (fun q : C3 ↦ TangentSpace 𝓘(ℝ, C3) q) :=
    inferInstanceAs (IsContMDiffRiemannianBundle 𝓘(ℝ, C3) 1 C3
      (fun q : AffineFubiniStudy3 ↦ TangentSpace 𝓘(ℝ, C3) q))
  have hg (y : C3) (a b : TangentSpace 𝓘(ℝ, C3) y) : inner ℝ a b =
      fsForm y (tangentSpaceCastModel 𝓘(ℝ, C3) y a) (tangentSpaceCastModel 𝓘(ℝ, C3) y b) :=
    (inner_def y a b).trans (fsForm_apply _ _ _).symm
  refine TauCeti.Manifold.leviCivitaConnection_model_space_eq_fderiv_add
    (F := C3) (g := fsForm) (x := toProd z) (V := V) hg hV u _ fun w ↦ ?_
  let v : C3 := tangentSpaceCastModel 𝓘(ℝ, C3) z (V z)
  change 2 * fsForm (toProd z) (fsChristoffel (toProd z) u v) w =
    fderiv ℝ fsForm (toProd z) u v w + fderiv ℝ fsForm (toProd z) v w u -
      fderiv ℝ fsForm (toProd z) w u v
  rw [fsForm_apply, fderiv_fsForm_apply, fderiv_fsForm_apply, fderiv_fsForm_apply,
    fsChristoffel_symm (toProd z) v u, fsChristoffel_symm (toProd z) u w,
    fsChristoffel_symm (toProd z) v w, fsMetric_symm (toProd z) w (fsChristoffel (toProd z) u v),
    fsMetric_symm (toProd z) u (fsChristoffel (toProd z) w v),
    fsMetric_symm (toProd z) v (fsChristoffel (toProd z) w u)]
  ring

/-- The Levi-Civita derivative of a constant coordinate field `v` in direction `u` equals
`fsChristoffel z u v`. -/
@[simp]
theorem leviCivitaConnection_const_apply (z : AffineFubiniStudy3) (u v : C3) :
    tangentSpaceCastModel 𝓘(ℝ, C3) z
      (leviCivitaConnection 𝓘(ℝ, C3) AffineFubiniStudy3
        (fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, C3) q).symm v) z
        ((tangentSpaceCastModel 𝓘(ℝ, C3) z).symm u)) =
      fsChristoffel (toProd z) u v := by
  simpa only [ContinuousLinearEquiv.apply_symm_apply, fderiv_const_apply, zero_apply, zero_add]
    using leviCivitaConnection_eq_fderiv_add z
      (fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, C3) q).symm v) (differentiableAt_const v) u

/-! ### Riemann Curvature, Holomorphic Sectional Curvature, Ricci, and Scalar Curvature -/

private def constVec (v : C3) : Π q : AffineFubiniStudy3, TangentSpace 𝓘(ℝ, C3) q :=
  fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, C3) q).symm v

private theorem contMDiff_of_coord {f : C3 → C3} (hf : ContDiff ℝ ∞ f) :
    ContMDiff 𝓘(ℝ, C3) (𝓘(ℝ, C3).prod 𝓘(ℝ, C3)) ∞
      (fun q : AffineFubiniStudy3 ↦
        (⟨q, (tangentSpaceCastModel 𝓘(ℝ, C3) q).symm (f (toProd q))⟩ :
          TangentBundle 𝓘(ℝ, C3) AffineFubiniStudy3)) :=
  (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞) (V := f)).2 hf

private theorem contMDiff_constVec (v : C3) : ContMDiff 𝓘(ℝ, C3) (𝓘(ℝ, C3).prod 𝓘(ℝ, C3)) ∞
    (fun q : AffineFubiniStudy3 ↦
      (⟨q, constVec v q⟩ : TangentBundle 𝓘(ℝ, C3) AffineFubiniStudy3)) :=
  contMDiff_of_coord contDiff_const

private def fsJ (z : AffineFubiniStudy3) :
    TangentSpace 𝓘(ℝ, C3) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, C3) z where
  toFun w := (tangentSpaceCastModel 𝓘(ℝ, C3) z).symm
    (Complex.I • tangentSpaceCastModel 𝓘(ℝ, C3) z w)
  map_add' _ _ := by simp [smul_add]
  map_smul' c w := by
    simp only [map_smul, RingHom.id_apply]
    change (tangentSpaceCastModel 𝓘(ℝ, C3) z).symm (Complex.I • (c • _)) =
      c • (tangentSpaceCastModel 𝓘(ℝ, C3) z).symm (Complex.I • _)
    rw [← map_smul]
    exact congrArg (tangentSpaceCastModel 𝓘(ℝ, C3) z).symm
      (smul_comm Complex.I c (tangentSpaceCastModel 𝓘(ℝ, C3) z w))

private theorem fsJ_cast (z : AffineFubiniStudy3) (w : TangentSpace 𝓘(ℝ, C3) z) :
    tangentSpaceCastModel 𝓘(ℝ, C3) z (fsJ z w) =
      Complex.I • tangentSpaceCastModel 𝓘(ℝ, C3) z w :=
  ContinuousLinearEquiv.apply_symm_apply _ _

private theorem inner_fsJ_left_eq_im (z u v : C3) :
    fsMetric z (Complex.I • u) v = -(fsHerm z u v).im := by
  rw [fsMetric_def, fsHerm_smul_left, Complex.mul_re, Complex.I_re, Complex.I_im]; ring

private theorem complex_smul_eq_real_smul_add (c : ℂ) (u : C3) :
    c • u = c.re • u + c.im • (Complex.I • u) := by
  have hre : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
  conv_lhs => rw [hre]
  rw [add_smul, mul_smul]; rfl

private theorem fderiv_fsChristoffel_apply (z u v w : C3) :
    fderiv ℝ (fun q : C3 ↦ fsChristoffel q v w) z u =
      (((r2 z : ℂ) ^ 2)⁻¹ * (hinner u z + hinner z u)) • (hinner v z • w + hinner w z • v) -
        ((r2 z : ℂ)⁻¹) • (hinner v u • w + hinner w u • v) := by
  have h1 : HasFDerivAt (fun q : C3 ↦ -((r2 q : ℂ)⁻¹))
      (-(fderiv ℝ (fun q : C3 ↦ (r2 q : ℂ)⁻¹) z)) z :=
    (hasFDerivAt_r2_inv_complex z).differentiableAt.hasFDerivAt.neg
  have h2 : HasFDerivAt (fun q : C3 ↦ hinner v q • w + hinner w q • v)
      ((fderiv ℝ (fun q : C3 ↦ hinner v q) z).smulRight w +
        (fderiv ℝ (fun q : C3 ↦ hinner w q) z).smulRight v) z :=
    ((hasFDerivAt_hinner_right v z).differentiableAt.hasFDerivAt.smul_const w).add
      ((hasFDerivAt_hinner_right w z).differentiableAt.hasFDerivAt.smul_const v)
  have hsmul : HasFDerivAt (fun q : C3 ↦ fsChristoffel q v w) _ z := h1.smul h2
  rw [hsmul.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, neg_apply,
    fderiv_r2_inv_complex_apply, fderiv_hinner_right_apply]
  ext <;> simp <;> ring

private theorem curvature_model_formula (z u v w : C3) :
    fderiv ℝ (fun q : C3 ↦ fsChristoffel q v w) z u -
      fderiv ℝ (fun q : C3 ↦ fsChristoffel q u w) z v +
      fsChristoffel z u (fsChristoffel z v w) -
      fsChristoffel z v (fsChristoffel z u w) =
    fsMetric z v w • u - fsMetric z u w • v +
      fsMetric z (Complex.I • v) w • (Complex.I • u) -
      fsMetric z (Complex.I • u) w • (Complex.I • v) -
      (2 * fsMetric z (Complex.I • u) v) • (Complex.I • w) := by
  have hr : (r2 z : ℂ) ≠ 0 := r2_complex_ne_zero z
  have hlhs : fderiv ℝ (fun q : C3 ↦ fsChristoffel q v w) z u -
      fderiv ℝ (fun q : C3 ↦ fsChristoffel q u w) z v +
      fsChristoffel z u (fsChristoffel z v w) - fsChristoffel z v (fsChristoffel z u w) =
      fsHerm z w v • u - fsHerm z w u • v + (fsHerm z u v - fsHerm z v u) • w := by
    rw [fderiv_fsChristoffel_apply, fderiv_fsChristoffel_apply]
    simp only [fsChristoffel_def, hinner_smul_left, hinner_add_left, fsHerm_def]
    ext <;> simp <;> field_simp [hr] <;> ring
  have hrhs (x y : C3) : fsHerm z w x • y =
      fsMetric z x w • y + fsMetric z (Complex.I • x) w • (Complex.I • y) := by
    rw [complex_smul_eq_real_smul_add, inner_fsJ_left_eq_im, fsMetric_def,
      ← conj_fsHerm z w x, Complex.conj_re, Complex.conj_im, neg_neg]
  have hrhs3 : (fsHerm z u v - fsHerm z v u) • w =
      -(2 * fsMetric z (Complex.I • u) v) • (Complex.I • w) := by
    rw [complex_smul_eq_real_smul_add, inner_fsJ_left_eq_im, ← conj_fsHerm z u v,
      Complex.sub_re, Complex.conj_re, sub_self, zero_smul, zero_add, Complex.sub_im,
      Complex.conj_im]
    congr 1; ring
  rw [hlhs, hrhs v u, hrhs u v, hrhs3]; module

/-- The exact Riemann curvature tensor of `AffineFubiniStudy3` (constant holomorphic sectional
curvature `4`):
`R(u, v) w = ⟪v, w⟫ u - ⟪u, w⟫ v + ⟪J v, w⟫ J u - ⟪J u, w⟫ J v - 2 ⟪J u, v⟫ J w`,
where `J` is multiplication by `Complex.I` in inhomogeneous coordinates. -/
theorem curvatureTensor_eq (z : AffineFubiniStudy3) (u v w : TangentSpace 𝓘(ℝ, C3) z) :
    (leviCivitaConnection 𝓘(ℝ, C3) AffineFubiniStudy3).curvatureTensor z u v w =
      inner ℝ v w • u - inner ℝ u w • v +
        inner ℝ ((tangentSpaceCastModel 𝓘(ℝ, C3) z).symm
          (Complex.I • tangentSpaceCastModel 𝓘(ℝ, C3) z v)) w •
          (tangentSpaceCastModel 𝓘(ℝ, C3) z).symm
            (Complex.I • tangentSpaceCastModel 𝓘(ℝ, C3) z u) -
        inner ℝ ((tangentSpaceCastModel 𝓘(ℝ, C3) z).symm
          (Complex.I • tangentSpaceCastModel 𝓘(ℝ, C3) z u)) w •
          (tangentSpaceCastModel 𝓘(ℝ, C3) z).symm
            (Complex.I • tangentSpaceCastModel 𝓘(ℝ, C3) z v) -
        (2 * inner ℝ ((tangentSpaceCastModel 𝓘(ℝ, C3) z).symm
          (Complex.I • tangentSpaceCastModel 𝓘(ℝ, C3) z u)) v) •
          (tangentSpaceCastModel 𝓘(ℝ, C3) z).symm
            (Complex.I • tangentSpaceCastModel 𝓘(ℝ, C3) z w) := by
  let a : C3 := tangentSpaceCastModel 𝓘(ℝ, C3) z u
  let b : C3 := tangentSpaceCastModel 𝓘(ℝ, C3) z v
  let c : C3 := tangentSpaceCastModel 𝓘(ℝ, C3) z w
  have ha : constVec a z = u := ContinuousLinearEquiv.symm_apply_apply _ _
  have hb : constVec b z = v := ContinuousLinearEquiv.symm_apply_apply _ _
  have hc : constVec c z = w := ContinuousLinearEquiv.symm_apply_apply _ _
  have hbr : mlieBracket 𝓘(ℝ, C3) (constVec a) (constVec b) z = 0 := by
    apply (tangentSpaceCastModel 𝓘(ℝ, C3) z).injective
    rw [map_zero]; exact mlieBracket_const_model_space (F := C3) a b (toProd z)
  have hcov (x y : C3) : (fun q : AffineFubiniStudy3 ↦
      leviCivitaConnection 𝓘(ℝ, C3) AffineFubiniStudy3 (constVec y) q (constVec x q)) =
      fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, C3) q).symm (fsChristoffel (toProd q) x y) := by
    funext q; apply (tangentSpaceCastModel 𝓘(ℝ, C3) q).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]; exact leviCivitaConnection_const_apply q x y
  have hdiff (x y : C3) : DifferentiableAt ℝ (fun q : C3 ↦ fsChristoffel q x y) (toProd z) :=
    (hasFDerivAt_r2_inv_complex (toProd z)).differentiableAt.neg.smul
      (((hasFDerivAt_hinner_right x (toProd z)).differentiableAt.smul_const y).add
        ((hasFDerivAt_hinner_right y (toProd z)).differentiableAt.smul_const x))
  apply (tangentSpaceCastModel 𝓘(ℝ, C3) z).injective
  rw [← ha, ← hb, ← hc, (leviCivitaConnection 𝓘(ℝ, C3) AffineFubiniStudy3).curvatureTensor_apply z
      (contMDiff_constVec a) (contMDiff_constVec b) (contMDiff_constVec c),
    CovariantDerivative.curvatureOperator_apply, hbr, map_zero, sub_zero, hcov b c, hcov a c,
    map_sub]
  have h1 := leviCivitaConnection_eq_fderiv_add z
    (fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, C3) q).symm (fsChristoffel (toProd q) b c))
    (by simpa only [ContinuousLinearEquiv.apply_symm_apply, Equiv.apply_symm_apply] using hdiff b c)
    a
  have h2 := leviCivitaConnection_eq_fderiv_add z
    (fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, C3) q).symm (fsChristoffel (toProd q) a c))
    (by simpa only [ContinuousLinearEquiv.apply_symm_apply, Equiv.apply_symm_apply] using hdiff a c)
    b
  simp only [ContinuousLinearEquiv.apply_symm_apply, Equiv.apply_symm_apply] at h1 h2
  change tangentSpaceCastModel 𝓘(ℝ, C3) z
      (leviCivitaConnection 𝓘(ℝ, C3) AffineFubiniStudy3
        (fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, C3) q).symm (fsChristoffel (toProd q) b c)) z
        ((tangentSpaceCastModel 𝓘(ℝ, C3) z).symm a)) -
    tangentSpaceCastModel 𝓘(ℝ, C3) z
      (leviCivitaConnection 𝓘(ℝ, C3) AffineFubiniStudy3
        (fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, C3) q).symm (fsChristoffel (toProd q) a c)) z
        ((tangentSpaceCastModel 𝓘(ℝ, C3) z).symm b)) = _
  rw [h1, h2]
  simp only [map_sub, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply, inner_def,
    constVec]
  convert curvature_model_formula (toProd z) a b c using 1; abel

/-- Every holomorphic tangent plane `span {u, i u}` (`u ≠ 0`) on `AffineFubiniStudy3` has
sectional curvature `4`. -/
theorem holomorphic_sectionalCurvature_eq_four (z : AffineFubiniStudy3)
    {u : TangentSpace 𝓘(ℝ, C3) z} (hu : u ≠ 0) :
    (leviCivitaConnection 𝓘(ℝ, C3) AffineFubiniStudy3).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection (I := 𝓘(ℝ, C3)) (M := AffineFubiniStudy3)) z
      u ((tangentSpaceCastModel 𝓘(ℝ, C3) z).symm
        (Complex.I • tangentSpaceCastModel 𝓘(ℝ, C3) z u)) = 4 := by
  let v : TangentSpace 𝓘(ℝ, C3) z := fsJ z u
  have huv : inner ℝ u v = 0 := by
    let x := tangentSpaceCastModel 𝓘(ℝ, C3) z u
    have hconj : starRingEnd ℂ (fsHerm (toProd z) x x) = fsHerm (toProd z) x x :=
      conj_fsHerm (toProd z) x x
    rw [inner_def, fsJ_cast, fsMetric_symm, inner_fsJ_left_eq_im,
      neg_eq_zero, Complex.conj_eq_iff_im.mp hconj]
  have hvv : inner ℝ v v = inner ℝ u u := by
    rw [inner_def, inner_def, fsJ_cast, fsMetric_def, fsMetric_def, fsHerm_smul_left,
      fsHerm_smul_right, Complex.conj_I]; ring_nf; simp
  have hJv : fsJ z v = -u := (tangentSpaceCastModel 𝓘(ℝ, C3) z).injective (by
    simp only [v, fsJ_cast, map_neg, smul_smul, Complex.I_mul_I, neg_smul, one_smul])
  have hcurv : (leviCivitaConnection 𝓘(ℝ, C3) AffineFubiniStudy3).curvatureTensor z u v v =
      (4 * inner ℝ u u) • u := by
    rw [curvatureTensor_eq]
    change inner ℝ v v • u - inner ℝ u v • v + inner ℝ (fsJ z v) v • v -
      inner ℝ v v • fsJ z v - (2 * inner ℝ v v) • fsJ z v = _
    rw [hJv, huv, hvv, inner_neg_left, huv, neg_zero]; module
  change (leviCivitaConnection 𝓘(ℝ, C3) AffineFubiniStudy3).sectionalCurvature _ z u v = 4
  rw [CovariantDerivative.sectionalCurvature_apply, Matrix.real_det_gram_fin_two, hcurv,
    real_inner_smul_left, huv, hvv]
  field_simp [(real_inner_self_pos.mpr hu).ne']; ring

private theorem finrank_tangentSpace_eq_six (z : AffineFubiniStudy3) :
    Module.finrank ℝ (TangentSpace 𝓘(ℝ, C3) z) = 6 := by
  change Module.finrank ℝ (ℂ × ℂ × ℂ) = 6
  rw [Module.finrank_prod, Module.finrank_prod, Complex.finrank_real_complex]

/-- `AffineFubiniStudy3` is Einstein with constant `8`: `Ric(u, v) = 8 ⟪u, v⟫`. -/
theorem ricciTensor_eq (z : AffineFubiniStudy3) (u v : TangentSpace 𝓘(ℝ, C3) z) :
    (leviCivitaConnection 𝓘(ℝ, C3) AffineFubiniStudy3).ricciTensor z u v = 8 * inner ℝ u v := by
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, C3) z)
  rw [(leviCivitaConnection 𝓘(ℝ, C3) AffineFubiniStudy3).ricciTensor_eq_sum_inner z b u v]
  have hJ_skew (x y : TangentSpace 𝓘(ℝ, C3) z) : inner ℝ (fsJ z x) y = -inner ℝ x (fsJ z y) := by
    rw [inner_def, inner_def, fsJ_cast, fsJ_cast, fsMetric_def, fsMetric_def, fsHerm_smul_left,
      fsHerm_smul_right, Complex.conj_I]; simp [Complex.mul_re]
  have hJ_sq (x : TangentSpace 𝓘(ℝ, C3) z) : fsJ z (fsJ z x) = -x :=
    (tangentSpaceCastModel 𝓘(ℝ, C3) z).injective (by simp [fsJ_cast, smul_smul])
  have hterm (i : Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, C3) z))) :
      inner ℝ (b i)
        ((leviCivitaConnection 𝓘(ℝ, C3) AffineFubiniStudy3).curvatureTensor z (b i) u v) =
        inner ℝ u v * inner ℝ (b i) (b i) - inner ℝ (b i) v * inner ℝ (b i) u +
          3 * (inner ℝ (b i) (fsJ z u) * inner ℝ (b i) (fsJ z v)) := by
    rw [curvatureTensor_eq]
    change inner ℝ (b i) (inner ℝ u v • b i - inner ℝ (b i) v • u +
      inner ℝ (fsJ z u) v • fsJ z (b i) - inner ℝ (fsJ z (b i)) v • fsJ z u -
      (2 * inner ℝ (fsJ z (b i)) u) • fsJ z v) = _
    have h1 : inner ℝ (b i) (fsJ z (b i)) = 0 := by
      have h := hJ_skew (b i) (b i); rw [real_inner_comm] at h; linarith
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right, h1, hJ_skew (b i) v,
      hJ_skew (b i) u]; ring
  simp_rw [hterm]
  have hsum1 : ∑ i, inner ℝ u v * inner ℝ (b i) (b i) =
      (Module.finrank ℝ (TangentSpace 𝓘(ℝ, C3) z) : ℝ) * inner ℝ u v := by
    simp [b.orthonormal.1]
  have hsum2 : ∑ i, inner ℝ (b i) v * inner ℝ (b i) u = inner ℝ u v := by
    simpa [mul_comm, real_inner_comm] using b.sum_inner_mul_inner u v
  have hsum3 : ∑ i, inner ℝ (b i) (fsJ z u) * inner ℝ (b i) (fsJ z v) = inner ℝ u v := by
    have hJJ : inner ℝ (fsJ z u) (fsJ z v) = inner ℝ u v := by
      rw [hJ_skew, hJ_sq, inner_neg_right, neg_neg]
    simpa [mul_comm, real_inner_comm, hJJ] using b.sum_inner_mul_inner (fsJ z u) (fsJ z v)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, hsum2,
    hsum3, finrank_tangentSpace_eq_six]; ring

/-- The scalar curvature of `AffineFubiniStudy3` is identically `48`. -/
theorem scalarCurvature_eq (z : AffineFubiniStudy3) :
    (leviCivitaConnection 𝓘(ℝ, C3) AffineFubiniStudy3).scalarCurvature z = 48 := by
  have hric : (leviCivitaConnection 𝓘(ℝ, C3) AffineFubiniStudy3).ricciTensor z =
      (8 : ℝ) • innerₗ (TangentSpace 𝓘(ℝ, C3) z) := by ext u v; exact ricciTensor_eq z u v
  rw [CovariantDerivative.scalarCurvature_eq_of_ricciTensor_eq_smul_inner _ z 8 hric,
    finrank_tangentSpace_eq_six]; norm_num

/-! ### Global Complex Contact Metric Structure on `AffineFubiniStudy3` -/

private def fsUCoord (z : C3) : C3 :=
  (1 + z.1 * starRingEnd ℂ z.1, -starRingEnd ℂ z.2.2 + z.2.1 * starRingEnd ℂ z.1,
    starRingEnd ℂ z.2.1 + z.2.2 * starRingEnd ℂ z.1)

private def fsGCoord (z u : C3) : C3 :=
  (-z.1 * starRingEnd ℂ u.1, starRingEnd ℂ u.2.2 - z.2.1 * starRingEnd ℂ u.1,
    -starRingEnd ℂ u.2.1 - z.2.2 * starRingEnd ℂ u.1) + ((r2 z : ℂ)⁻¹ * hinner z u) • fsUCoord z

private theorem fsGCoord_add (z u₁ u₂ : C3) :
    fsGCoord z (u₁ + u₂) = fsGCoord z u₁ + fsGCoord z u₂ := by
  simp only [fsGCoord, hinner_add_right, map_add, Prod.fst_add, Prod.snd_add, mul_add, add_smul]
  ext <;> simp <;> ring

private theorem fsGCoord_real_smul (z : C3) (c : ℝ) (u : C3) :
    fsGCoord z (c • u) = c • fsGCoord z u := by
  have hc : starRingEnd ℂ (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
  simp only [fsGCoord, hinner_real_smul_right]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Complex.real_smul,
    smul_eq_mul, map_mul, hc] <;> ring

private theorem fsGCoord_I_smul (z u : C3) :
    fsGCoord z (Complex.I • u) = -Complex.I • fsGCoord z u := by
  simp only [fsGCoord, hinner_smul_right, Complex.conj_I]; ext <;> simp [map_mul] <;> ring

private theorem fsHerm_U_U (z : C3) : fsHerm z (fsUCoord z) (fsUCoord z) = 1 := by
  have hr : (r2 z : ℂ) ≠ 0 := r2_complex_ne_zero z
  rw [fsHerm_def, hinner_def, hinner_def, hinner_def, fsUCoord]
  simp only [map_add, map_neg, map_mul, map_one, Complex.conj_conj]
  field_simp [hr]; rw [r2_complex_eq z]; ring

private theorem fsGCoord_U (z : C3) : fsGCoord z (fsUCoord z) = 0 := by
  have hr : (r2 z : ℂ) ≠ 0 := r2_complex_ne_zero z
  rw [fsGCoord, hinner_def, fsUCoord]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_zero,
    Prod.snd_zero, smul_eq_mul, map_add, map_neg, map_mul, map_one, Complex.conj_conj] <;>
    field_simp [hr] <;> rw [r2_complex_eq z] <;> ring

private theorem fsGCoord_sq (z u : C3) :
    fsGCoord z (fsGCoord z u) = -u + fsHerm z u (fsUCoord z) • fsUCoord z := by
  have hr : (r2 z : ℂ) ≠ 0 := r2_complex_ne_zero z
  simp only [fsGCoord, fsHerm_def, hinner_def, fsUCoord]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, map_add, map_sub, map_neg, map_mul, map_inv₀, map_one,
    Complex.conj_ofReal, Complex.conj_conj] <;> field_simp [hr] <;> rw [r2_complex_eq z] <;> ring

private theorem fsMetric_G_right (z u v : C3) :
    fsMetric z u (fsGCoord z v) = -fsMetric z (fsGCoord z u) v := by
  have hr : (r2 z : ℂ) ≠ 0 := r2_complex_ne_zero z
  have h : fsHerm z u (fsGCoord z v) = -fsHerm z v (fsGCoord z u) := by
    simp only [fsHerm_def, fsGCoord, hinner_def, fsUCoord, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_add, map_sub, map_neg, map_mul, map_inv₀,
      map_one, Complex.conj_ofReal, Complex.conj_conj]
    field_simp [hr]; rw [r2_complex_eq z]; ring
  rw [fsMetric_def, h, Complex.neg_re, ← fsMetric_def, fsMetric_symm]

private theorem contDiff_fsUCoord : ContDiff ℝ ∞ fsUCoord := by
  have hc (f : C3 →L[ℝ] ℂ) : ContDiff ℝ ∞ fun z : C3 ↦ starRingEnd ℂ (f z) :=
    (Complex.conjCLE.toContinuousLinearMap.comp f).contDiff
  exact (contDiff_const.add (c1L.contDiff.mul (hc c1L))).prodMk
    (((hc c3L).neg.add (c2L.contDiff.mul (hc c1L))).prodMk
      ((hc c2L).add (c3L.contDiff.mul (hc c1L))))

private theorem contDiff_fsGCoord_apply {X : C3 → C3} (hX : ContDiff ℝ ∞ X) :
    ContDiff ℝ ∞ fun z : C3 ↦ fsGCoord z (X z) := by
  have hx (f : C3 →L[ℝ] ℂ) : ContDiff ℝ ∞ fun z : C3 ↦ starRingEnd ℂ (f (X z)) :=
    (Complex.conjCLE.toContinuousLinearMap.comp f).contDiff.comp hX
  have hQ : ContDiff ℝ ∞ fun z : C3 ↦ (-z.1 * starRingEnd ℂ (X z).1,
      starRingEnd ℂ (X z).2.2 - z.2.1 * starRingEnd ℂ (X z).1,
      -starRingEnd ℂ (X z).2.1 - z.2.2 * starRingEnd ℂ (X z).1) :=
    (c1L.contDiff.neg.mul (hx c1L)).prodMk
      (((hx c3L).sub (c2L.contDiff.mul (hx c1L))).prodMk
        ((hx c2L).neg.sub (c3L.contDiff.mul (hx c1L))))
  have hhi : ContDiff ℝ ∞ fun z : C3 ↦ hinner z (X z) :=
    ((c1L.contDiff.mul (hx c1L)).add (c2L.contDiff.mul (hx c2L))).add (c3L.contDiff.mul (hx c3L))
  have hrinv : ContDiff ℝ ∞ fun z : C3 ↦ (r2 z : ℂ)⁻¹ :=
    (Complex.ofRealCLM.contDiff.comp contDiff_r2).inv r2_complex_ne_zero
  exact hQ.add ((hrinv.mul hhi).smul contDiff_fsUCoord)

private theorem contMDiff_section_iff_contDiff
    (X : Π z : AffineFubiniStudy3, TangentSpace 𝓘(ℝ, C3) z) :
    ContMDiff 𝓘(ℝ, C3) (𝓘(ℝ, C3).prod 𝓘(ℝ, C3)) ∞
        (fun z : AffineFubiniStudy3 ↦ (⟨z, X z⟩ : TangentBundle 𝓘(ℝ, C3) AffineFubiniStudy3)) ↔
      ContDiff ℝ ∞ (fun q : C3 ↦ tangentSpaceCastModel 𝓘(ℝ, C3) (toProd.symm q)
        (X (toProd.symm q))) :=
  contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞)
    (V := fun q : C3 ↦ tangentSpaceCastModel 𝓘(ℝ, C3) (toProd.symm q) (X (toProd.symm q)))

private def fsG (z : AffineFubiniStudy3) :
    TangentSpace 𝓘(ℝ, C3) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, C3) z where
  toFun w := (tangentSpaceCastModel 𝓘(ℝ, C3) z).symm
    (fsGCoord (toProd z) (tangentSpaceCastModel 𝓘(ℝ, C3) z w))
  map_add' _ _ := by simp [fsGCoord_add]
  map_smul' _ _ := by simp only [map_smul, RingHom.id_apply, fsGCoord_real_smul]

private theorem fsG_cast (z : AffineFubiniStudy3) (w : TangentSpace 𝓘(ℝ, C3) z) :
    tangentSpaceCastModel 𝓘(ℝ, C3) z (fsG z w) =
      fsGCoord (toProd z) (tangentSpaceCastModel 𝓘(ℝ, C3) z w) :=
  ContinuousLinearEquiv.apply_symm_apply _ _

private theorem hasFDerivAt_fsUCoord (z : C3) :
    HasFDerivAt fsUCoord
      ((starRingEnd ℂ z.1 • c1L + z.1 • (Complex.conjCLE.toContinuousLinearMap.comp c1L)).prod
        ((-(Complex.conjCLE.toContinuousLinearMap.comp c3L) +
            starRingEnd ℂ z.1 • c2L + z.2.1 • (Complex.conjCLE.toContinuousLinearMap.comp c1L)).prod
          ((Complex.conjCLE.toContinuousLinearMap.comp c2L) +
            starRingEnd ℂ z.1 • c3L + z.2.2 • (Complex.conjCLE.toContinuousLinearMap.comp c1L))))
      z := by
  have hconj (f : C3 →L[ℝ] ℂ) : HasFDerivAt (fun q : C3 ↦ starRingEnd ℂ (f q))
      (Complex.conjCLE.toContinuousLinearMap.comp f) z :=
    (Complex.conjCLE.toContinuousLinearMap.comp f).hasFDerivAt
  refine (((hasFDerivAt_const (1 : ℂ) z).add (hasFDerivAt_mul_conj c1L c1L z)).prodMk
    (((hconj c3L).neg.add (hasFDerivAt_mul_conj c2L c1L z)).prodMk
      ((hconj c2L).add (hasFDerivAt_mul_conj c3L c1L z)))).congr_fderiv
    (ContinuousLinearMap.ext fun w ↦ ?_)
  ext <;> simp only [ContinuousLinearMap.prod_apply, add_apply, neg_apply, smul_apply, zero_apply,
    ContinuousLinearMap.comp_apply, c1L, c2L, c3L, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul] <;> ring

private theorem fderiv_fsUCoord_apply (z w : C3) :
    fderiv ℝ fsUCoord z w =
      (w.1 * starRingEnd ℂ z.1 + z.1 * starRingEnd ℂ w.1,
        -starRingEnd ℂ w.2.2 + w.2.1 * starRingEnd ℂ z.1 + z.2.1 * starRingEnd ℂ w.1,
        starRingEnd ℂ w.2.1 + w.2.2 * starRingEnd ℂ z.1 + z.2.2 * starRingEnd ℂ w.1) := by
  rw [(hasFDerivAt_fsUCoord z).fderiv]
  ext
  · change starRingEnd ℂ z.1 * w.1 + z.1 * starRingEnd ℂ w.1 = _; ring
  · change -starRingEnd ℂ w.2.2 + starRingEnd ℂ z.1 * w.2.1 + z.2.1 * starRingEnd ℂ w.1 = _; ring
  · change starRingEnd ℂ w.2.1 + starRingEnd ℂ z.1 * w.2.2 + z.2.2 * starRingEnd ℂ w.1 = _; ring

private theorem fderiv_fsGCoord_const_apply (z w y : C3) :
    fderiv ℝ (fun q : C3 ↦ fsGCoord q y) z w =
      (-starRingEnd ℂ y.1) • w +
      ((r2 z : ℂ)⁻¹ * hinner w y -
        ((r2 z : ℂ) ^ 2)⁻¹ * (hinner w z + hinner z w) * hinner z y) • fsUCoord z +
      ((r2 z : ℂ)⁻¹ * hinner z y) • fderiv ℝ fsUCoord z w := by
  have hQ : HasFDerivAt (fun q : C3 ↦ (-q.1 * starRingEnd ℂ y.1,
      starRingEnd ℂ y.2.2 - q.2.1 * starRingEnd ℂ y.1,
      -starRingEnd ℂ y.2.1 - q.2.2 * starRingEnd ℂ y.1))
      ((-starRingEnd ℂ y.1 • c1L).prod
        ((-starRingEnd ℂ y.1 • c2L).prod (-starRingEnd ℂ y.1 • c3L))) z :=
    ((c1L.hasFDerivAt.neg.mul_const _).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp [smul_eq_mul])).prodMk
      ((((hasFDerivAt_const _ z).sub (c2L.hasFDerivAt.mul_const _)).congr_fderiv
          (ContinuousLinearMap.ext fun _ ↦ by simp [smul_eq_mul])).prodMk
        (((hasFDerivAt_const _ z).sub (c3L.hasFDerivAt.mul_const _)).congr_fderiv
          (ContinuousLinearMap.ext fun _ ↦ by simp [smul_eq_mul])))
  have hc := (hasFDerivAt_r2_inv_complex z).differentiableAt.hasFDerivAt.mul
    (hasFDerivAt_hinner_left y z).differentiableAt.hasFDerivAt
  have hU := (hasFDerivAt_fsUCoord z).differentiableAt.hasFDerivAt
  have htot : HasFDerivAt (fun q : C3 ↦ fsGCoord q y) _ z := hQ.add (hc.smul hU)
  rw [htot.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.smulRight_apply, c1L, c2L, c3L, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply, fderiv_hinner_left_apply,
    fderiv_r2_inv_complex_apply, smul_eq_mul]
  ext <;> simp <;> ring

private theorem real_im_mul_neg_I (z w : C3) :
    ((2 * (hinner w z).im / r2 z : ℝ) : ℂ) * (-Complex.I) =
      (r2 z : ℂ)⁻¹ * (hinner z w - hinner w z) := by
  have hr : (r2 z : ℂ) ≠ 0 := r2_complex_ne_zero z
  have h2im : (2 * (hinner w z).im : ℂ) * Complex.I = hinner w z - hinner z w := by
    rw [← conj_hinner w z, Complex.sub_conj]; push_cast; ring
  push_cast
  calc ((2 : ℂ) * ↑(hinner w z).im / ↑(r2 z)) * -Complex.I
      = -(r2 z : ℂ)⁻¹ * ((2 * (hinner w z).im : ℂ) * Complex.I) := by field_simp [hr]
    _ = -(r2 z : ℂ)⁻¹ * (hinner w z - hinner z w) := by rw [h2im]
    _ = (r2 z : ℂ)⁻¹ * (hinner z w - hinner w z) := by ring

private theorem real_smul_neg_I_smul (r : ℝ) (v : C3) :
    r • (-(Complex.I • v)) = ((r : ℂ) * (-Complex.I)) • v := by
  rw [← neg_smul]
  change (r : ℂ) • ((-Complex.I) • v) = _
  rw [smul_smul]

private theorem covDerivU_model_formula (z w : C3) :
    fderiv ℝ fsUCoord z w + fsChristoffel z w (fsUCoord z) =
      -fsGCoord z w + (2 * (hinner w z).im / r2 z) • (-(Complex.I • fsUCoord z)) := by
  have hr : (r2 z : ℂ) ≠ 0 := r2_complex_ne_zero z
  rw [fderiv_fsUCoord_apply, fsChristoffel_def, fsGCoord, real_smul_neg_I_smul, real_im_mul_neg_I]
  simp only [hinner_def, fsUCoord]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] <;> field_simp [hr] <;> rw [r2_complex_eq z] <;> ring

private theorem covDerivG_model_formula (z w y : C3) :
    fderiv ℝ (fun q : C3 ↦ fsGCoord q y) z w + fsChristoffel z w (fsGCoord z y) -
      fsGCoord z (fsChristoffel z w y) =
      (2 * (hinner w z).im / r2 z) • fsGCoord z (Complex.I • y) -
        fsMetric z y (fsUCoord z) • w -
        fsMetric z y (-(Complex.I • fsUCoord z)) • (Complex.I • w) +
        fsMetric z w y • fsUCoord z +
        fsMetric z (Complex.I • w) y • (-(Complex.I • fsUCoord z)) := by
  have hr : (r2 z : ℂ) ≠ 0 := r2_complex_ne_zero z
  have hsig : (2 * (hinner w z).im / r2 z) • fsGCoord z (Complex.I • y) =
      ((r2 z : ℂ)⁻¹ * (hinner z w - hinner w z)) • fsGCoord z y := by
    rw [fsGCoord_I_smul, show -Complex.I • fsGCoord z y = -(Complex.I • fsGCoord z y) by simp,
      real_smul_neg_I_smul, real_im_mul_neg_I]
  have hUterm : fsMetric z y (fsUCoord z) • w +
      fsMetric z y (-(Complex.I • fsUCoord z)) • (Complex.I • w) =
      fsHerm z (fsUCoord z) y • w := by
    have hv : fsMetric z y (-(Complex.I • fsUCoord z)) = (fsHerm z (fsUCoord z) y).im := by
      rw [fsMetric_symm, fsMetric_def, fsHerm_neg_left, fsHerm_smul_left]; simp [Complex.mul_re]
    rw [complex_smul_eq_real_smul_add (fsHerm z (fsUCoord z) y) w, fsMetric_symm z y (fsUCoord z),
      fsMetric_def, hv]
  have hWterm : fsMetric z w y • fsUCoord z +
      fsMetric z (Complex.I • w) y • (-(Complex.I • fsUCoord z)) =
      fsHerm z w y • fsUCoord z := by
    rw [complex_smul_eq_real_smul_add (fsHerm z w y) (fsUCoord z), inner_fsJ_left_eq_im,
      fsMetric_def]
    simp only [neg_smul, smul_neg, neg_neg]
  have hcombine :
      (2 * (hinner w z).im / r2 z) • fsGCoord z (Complex.I • y) -
        fsMetric z y (fsUCoord z) • w -
        fsMetric z y (-(Complex.I • fsUCoord z)) • (Complex.I • w) +
        fsMetric z w y • fsUCoord z +
        fsMetric z (Complex.I • w) y • (-(Complex.I • fsUCoord z)) =
      ((r2 z : ℂ)⁻¹ * (hinner z w - hinner w z)) • fsGCoord z y -
        fsHerm z (fsUCoord z) y • w + fsHerm z w y • fsUCoord z := by
    rw [hsig, ← hUterm, ← hWterm]; module
  rw [hcombine, fderiv_fsGCoord_const_apply, fderiv_fsUCoord_apply]
  simp only [fsChristoffel_def, fsGCoord, fsHerm_def, hinner_def, fsUCoord]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, map_add, map_neg, map_mul, map_inv₀, Complex.conj_ofReal,
    Complex.conj_conj] <;> field_simp [hr] <;> rw [r2_complex_eq z] <;> ring

end AffineFubiniStudy3

/-- The canonical global smooth complex contact metric structure on `AffineFubiniStudy3` (`ℂP³`),
coming from the quaternionic Hopf / twistor projection `ℂP³ → ℍP¹`. -/
def fubiniStudyComplexContact :
    ComplexAlmostContactMetricStructure 𝓘(ℝ, ℂ × ℂ × ℂ) AffineFubiniStudy3 where
  J := AffineFubiniStudy3.fsJ
  G := AffineFubiniStudy3.fsG
  U z := (tangentSpaceCastModel 𝓘(ℝ, ℂ × ℂ × ℂ) z).symm
    (AffineFubiniStudy3.fsUCoord (AffineFubiniStudy3.toProd z))
  contMDiff_J_apply X hX := by
    let I0 : (ℂ × ℂ × ℂ) →L[ℝ] (ℂ × ℂ × ℂ) := LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ Complex.I • w, map_add' := fun _ _ ↦ smul_add _ _ _
        map_smul' := fun c w ↦ by simpa using smul_comm Complex.I c w }
    refine (AffineFubiniStudy3.contMDiff_section_iff_contDiff _).2 ?_
    have heq : (fun q : ℂ × ℂ × ℂ ↦
        tangentSpaceCastModel 𝓘(ℝ, ℂ × ℂ × ℂ) (AffineFubiniStudy3.toProd.symm q)
          (AffineFubiniStudy3.fsJ (AffineFubiniStudy3.toProd.symm q)
            (X (AffineFubiniStudy3.toProd.symm q)))) =
        I0 ∘ fun q ↦ tangentSpaceCastModel 𝓘(ℝ, ℂ × ℂ × ℂ) (AffineFubiniStudy3.toProd.symm q)
          (X (AffineFubiniStudy3.toProd.symm q)) := funext fun q ↦ AffineFubiniStudy3.fsJ_cast _ _
    rw [heq]; exact I0.contDiff.comp ((AffineFubiniStudy3.contMDiff_section_iff_contDiff X).1 hX)
  contMDiff_G_apply X hX := (AffineFubiniStudy3.contMDiff_section_iff_contDiff _).2 (by
    simpa only [AffineFubiniStudy3.fsG_cast, Equiv.apply_symm_apply] using
      AffineFubiniStudy3.contDiff_fsGCoord_apply
        ((AffineFubiniStudy3.contMDiff_section_iff_contDiff X).1 hX))
  contMDiff_U := AffineFubiniStudy3.contMDiff_of_coord AffineFubiniStudy3.contDiff_fsUCoord
  J_sq z w := (tangentSpaceCastModel 𝓘(ℝ, ℂ × ℂ × ℂ) z).injective (by
    simp [AffineFubiniStudy3.fsJ_cast, smul_smul])
  inner_J_J z w₁ w₂ := by
    rw [AffineFubiniStudy3.inner_def, AffineFubiniStudy3.inner_def, AffineFubiniStudy3.fsJ_cast,
      AffineFubiniStudy3.fsJ_cast, AffineFubiniStudy3.fsMetric_def,
      AffineFubiniStudy3.fsMetric_def, AffineFubiniStudy3.fsHerm_smul_left,
      AffineFubiniStudy3.fsHerm_smul_right, Complex.conj_I]
    ring_nf; simp
  inner_U_U z := by
    rw [AffineFubiniStudy3.inner_def, ContinuousLinearEquiv.apply_symm_apply,
      AffineFubiniStudy3.fsMetric_def, AffineFubiniStudy3.fsHerm_U_U, Complex.one_re]
  G_sq z w := by
    apply (tangentSpaceCastModel 𝓘(ℝ, ℂ × ℂ × ℂ) z).injective
    simp only [map_add, map_neg, map_smul, AffineFubiniStudy3.fsG_cast, AffineFubiniStudy3.fsJ_cast,
      ContinuousLinearEquiv.apply_symm_apply, AffineFubiniStudy3.inner_def,
      AffineFubiniStudy3.fsGCoord_sq]
    let p := AffineFubiniStudy3.toProd z
    let x := tangentSpaceCastModel 𝓘(ℝ, ℂ × ℂ × ℂ) z w
    let u := AffineFubiniStudy3.fsUCoord p
    have hV : AffineFubiniStudy3.fsHerm p x u • u =
        AffineFubiniStudy3.fsMetric p x u • u +
        AffineFubiniStudy3.fsMetric p x (-(Complex.I • u)) • (-(Complex.I • u)) := by
      rw [AffineFubiniStudy3.complex_smul_eq_real_smul_add, AffineFubiniStudy3.fsMetric_def,
        AffineFubiniStudy3.fsMetric_def, AffineFubiniStudy3.fsHerm_neg_right,
        AffineFubiniStudy3.fsHerm_smul_right, Complex.conj_I]
      simp only [neg_mul, neg_neg, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
        zero_sub, smul_neg, neg_smul]
    change -x + AffineFubiniStudy3.fsHerm p x u • u = _
    rw [hV, add_assoc]
  G_J z w := (tangentSpaceCastModel 𝓘(ℝ, ℂ × ℂ × ℂ) z).injective (by
    simp only [map_neg, AffineFubiniStudy3.fsG_cast, AffineFubiniStudy3.fsJ_cast,
      AffineFubiniStudy3.fsGCoord_I_smul, neg_smul])
  G_U z := (tangentSpaceCastModel 𝓘(ℝ, ℂ × ℂ × ℂ) z).injective (by
    simp only [map_zero, AffineFubiniStudy3.fsG_cast, ContinuousLinearEquiv.apply_symm_apply,
      AffineFubiniStudy3.fsGCoord_U])
  inner_G_right z w₁ w₂ := by
    rw [AffineFubiniStudy3.inner_def, AffineFubiniStudy3.inner_def, AffineFubiniStudy3.fsG_cast,
      AffineFubiniStudy3.fsG_cast, AffineFubiniStudy3.fsMetric_G_right]

section FubiniStudyInvariants

local notation "C3" => ℂ × ℂ × ℂ

private theorem cast_fubiniStudy_U (z : AffineFubiniStudy3) :
    tangentSpaceCastModel 𝓘(ℝ, C3) z (fubiniStudyComplexContact.U z) =
      AffineFubiniStudy3.fsUCoord (AffineFubiniStudy3.toProd z) :=
  ContinuousLinearEquiv.apply_symm_apply _ _

private theorem cast_fubiniStudy_J (z : AffineFubiniStudy3) (w : TangentSpace 𝓘(ℝ, C3) z) :
    tangentSpaceCastModel 𝓘(ℝ, C3) z (fubiniStudyComplexContact.J z w) =
      Complex.I • tangentSpaceCastModel 𝓘(ℝ, C3) z w :=
  AffineFubiniStudy3.fsJ_cast z w

private theorem cast_fubiniStudy_G (z : AffineFubiniStudy3) (w : TangentSpace 𝓘(ℝ, C3) z) :
    tangentSpaceCastModel 𝓘(ℝ, C3) z (fubiniStudyComplexContact.G z w) =
      AffineFubiniStudy3.fsGCoord (AffineFubiniStudy3.toProd z)
        (tangentSpaceCastModel 𝓘(ℝ, C3) z w) :=
  AffineFubiniStudy3.fsG_cast z w

private theorem inner_fubiniStudy_G_swap (z : AffineFubiniStudy3)
    (w₁ w₂ : TangentSpace 𝓘(ℝ, C3) z) :
    inner ℝ w₂ (fubiniStudyComplexContact.G z w₁) =
      -inner ℝ w₁ (fubiniStudyComplexContact.G z w₂) := by
  rw [real_inner_comm, fubiniStudyComplexContact.inner_G_left]

private theorem inner_fubiniStudy_H_swap (z : AffineFubiniStudy3)
    (w₁ w₂ : TangentSpace 𝓘(ℝ, C3) z) :
    inner ℝ w₂ (fubiniStudyComplexContact.H z w₁) =
      -inner ℝ w₁ (fubiniStudyComplexContact.H z w₂) := by
  rw [real_inner_comm, fubiniStudyComplexContact.inner_H_left]

private theorem fubiniStudyComplexContact_covDerivU_raw (z : AffineFubiniStudy3)
    (w : TangentSpace 𝓘(ℝ, C3) z) :
    fubiniStudyComplexContact.covDerivU z w = -fubiniStudyComplexContact.G z w +
      (2 * (AffineFubiniStudy3.hinner (tangentSpaceCastModel 𝓘(ℝ, C3) z w)
        (AffineFubiniStudy3.toProd z)).im /
        AffineFubiniStudy3.r2 (AffineFubiniStudy3.toProd z)) •
        fubiniStudyComplexContact.V z := by
  let u : C3 := tangentSpaceCastModel 𝓘(ℝ, C3) z w
  have hw : (tangentSpaceCastModel 𝓘(ℝ, C3) z).symm u = w :=
    ContinuousLinearEquiv.symm_apply_apply _ _
  apply (tangentSpaceCastModel 𝓘(ℝ, C3) z).injective
  rw [ComplexAlmostContactMetricStructure.covDerivU_def, ← hw]
  have hfun : (fun q : C3 ↦ tangentSpaceCastModel 𝓘(ℝ, C3) (AffineFubiniStudy3.toProd.symm q)
      (fubiniStudyComplexContact.U (AffineFubiniStudy3.toProd.symm q))) =
      AffineFubiniStudy3.fsUCoord :=
    funext fun q ↦ by simpa using cast_fubiniStudy_U (AffineFubiniStudy3.toProd.symm q)
  have hlc := AffineFubiniStudy3.leviCivitaConnection_eq_fderiv_add z fubiniStudyComplexContact.U
    (by rw [hfun]; exact (AffineFubiniStudy3.hasFDerivAt_fsUCoord _).differentiableAt) u
  rw [hfun] at hlc; rw [hlc]
  simp only [map_add, map_neg, map_smul, ComplexAlmostContactMetricStructure.V_def, hw,
    cast_fubiniStudy_U, cast_fubiniStudy_G, cast_fubiniStudy_J]
  exact AffineFubiniStudy3.covDerivU_model_formula (AffineFubiniStudy3.toProd z) u

/-- Exact formula for the connection `1`-form `σ(w) = 2 Im(hinner w z) / r2 z` on
`AffineFubiniStudy3`. -/
theorem fubiniStudyComplexContact_sigma (z : AffineFubiniStudy3) (w : TangentSpace 𝓘(ℝ, C3) z) :
    fubiniStudyComplexContact.sigma z w =
      2 * (AffineFubiniStudy3.hinner (tangentSpaceCastModel 𝓘(ℝ, C3) z w)
        (AffineFubiniStudy3.toProd z)).im /
        AffineFubiniStudy3.r2 (AffineFubiniStudy3.toProd z) := by
  rw [ComplexAlmostContactMetricStructure.sigma_def, fubiniStudyComplexContact_covDerivU_raw,
    inner_add_left, inner_neg_left, real_inner_smul_left, fubiniStudyComplexContact.inner_V_V,
    fubiniStudyComplexContact.inner_V_right, fubiniStudyComplexContact.v_G]; ring

/-- Exact Levi-Civita covariant derivative `∇_w U = -G w + σ(w) V` on `AffineFubiniStudy3`. -/
theorem fubiniStudyComplexContact_covDerivU (z : AffineFubiniStudy3)
    (w : TangentSpace 𝓘(ℝ, C3) z) :
    fubiniStudyComplexContact.covDerivU z w = -fubiniStudyComplexContact.G z w +
      fubiniStudyComplexContact.sigma z w • fubiniStudyComplexContact.V z := by
  rw [fubiniStudyComplexContact_sigma]; exact fubiniStudyComplexContact_covDerivU_raw z w

/-- Kähler parallelism `∇J = 0` on `AffineFubiniStudy3`. -/
theorem fubiniStudyComplexContact_covDerivJ (z : AffineFubiniStudy3)
    (w y : TangentSpace 𝓘(ℝ, C3) z) : fubiniStudyComplexContact.covDerivJ z w y = 0 := by
  let u : C3 := tangentSpaceCastModel 𝓘(ℝ, C3) z w
  let v : C3 := tangentSpaceCastModel 𝓘(ℝ, C3) z y
  have hYz : AffineFubiniStudy3.constVec v z = y := ContinuousLinearEquiv.symm_apply_apply _ _
  have hw : (tangentSpaceCastModel 𝓘(ℝ, C3) z).symm u = w :=
    ContinuousLinearEquiv.symm_apply_apply _ _
  have hJY : (fun q : AffineFubiniStudy3 ↦
      fubiniStudyComplexContact.J q (AffineFubiniStudy3.constVec v q)) =
      AffineFubiniStudy3.constVec (Complex.I • v) := by
    funext q; apply (tangentSpaceCastModel 𝓘(ℝ, C3) q).injective
    simp [cast_fubiniStudy_J, AffineFubiniStudy3.constVec]
  apply (tangentSpaceCastModel 𝓘(ℝ, C3) z).injective
  rw [← hYz, fubiniStudyComplexContact.covDerivJ_apply
    (AffineFubiniStudy3.contMDiff_constVec v) z w, hJY, ← hw, map_sub, map_zero, cast_fubiniStudy_J]
  change tangentSpaceCastModel 𝓘(ℝ, C3) z (leviCivitaConnection 𝓘(ℝ, C3) AffineFubiniStudy3
      (fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, C3) q).symm (Complex.I • v)) z
      ((tangentSpaceCastModel 𝓘(ℝ, C3) z).symm u)) -
    Complex.I • tangentSpaceCastModel 𝓘(ℝ, C3) z (leviCivitaConnection 𝓘(ℝ, C3) AffineFubiniStudy3
      (fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, C3) q).symm v) z
      ((tangentSpaceCastModel 𝓘(ℝ, C3) z).symm u)) = 0
  rw [AffineFubiniStudy3.leviCivitaConnection_const_apply,
    AffineFubiniStudy3.leviCivitaConnection_const_apply,
    AffineFubiniStudy3.fsChristoffel_smul_right, sub_self]

/-- Exact Levi-Civita covariant derivative `∇_w V = -H w - σ(w) U` on `AffineFubiniStudy3`. -/
theorem fubiniStudyComplexContact_covDerivV (z : AffineFubiniStudy3)
    (w : TangentSpace 𝓘(ℝ, C3) z) :
    fubiniStudyComplexContact.covDerivV z w = -fubiniStudyComplexContact.H z w -
      fubiniStudyComplexContact.sigma z w • fubiniStudyComplexContact.U z := by
  have hJ := (fubiniStudyComplexContact_covDerivJ z w (fubiniStudyComplexContact.U z)).symm.trans
    (fubiniStudyComplexContact.covDerivJ_U z w)
  have hV : fubiniStudyComplexContact.covDerivV z w =
      -fubiniStudyComplexContact.J z (fubiniStudyComplexContact.covDerivU z w) :=
    eq_neg_of_add_eq_zero_left
      (by simpa [sub_eq_add_neg, add_comm] using (congrArg Neg.neg hJ).symm)
  rw [hV, fubiniStudyComplexContact_covDerivU, map_add, map_neg, map_smul,
    fubiniStudyComplexContact.J_G, fubiniStudyComplexContact.J_V]; module

/-- Exact covariant derivative of `G` on `AffineFubiniStudy3`:
`(∇_w G) y = σ(w) H y - u(y) w - v(y) J w + ⟪w, y⟫ U + ⟪J w, y⟫ V`. -/
theorem fubiniStudyComplexContact_covDerivG (z : AffineFubiniStudy3)
    (w y : TangentSpace 𝓘(ℝ, C3) z) :
    fubiniStudyComplexContact.covDerivG z w y =
      fubiniStudyComplexContact.sigma z w • fubiniStudyComplexContact.H z y -
        fubiniStudyComplexContact.u z y • w -
        fubiniStudyComplexContact.v z y • fubiniStudyComplexContact.J z w +
        inner ℝ w y • fubiniStudyComplexContact.U z +
        inner ℝ (fubiniStudyComplexContact.J z w) y • fubiniStudyComplexContact.V z := by
  let u : C3 := tangentSpaceCastModel 𝓘(ℝ, C3) z w
  let v : C3 := tangentSpaceCastModel 𝓘(ℝ, C3) z y
  have hYz : AffineFubiniStudy3.constVec v z = y := ContinuousLinearEquiv.symm_apply_apply _ _
  have hw : (tangentSpaceCastModel 𝓘(ℝ, C3) z).symm u = w :=
    ContinuousLinearEquiv.symm_apply_apply _ _
  have hGY : (fun q : AffineFubiniStudy3 ↦
      fubiniStudyComplexContact.G q (AffineFubiniStudy3.constVec v q)) =
      fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, C3) q).symm
        (AffineFubiniStudy3.fsGCoord (AffineFubiniStudy3.toProd q) v) := by
    funext q; apply (tangentSpaceCastModel 𝓘(ℝ, C3) q).injective
    simp [cast_fubiniStudy_G, AffineFubiniStudy3.constVec]
  apply (tangentSpaceCastModel 𝓘(ℝ, C3) z).injective
  rw [← hYz, fubiniStudyComplexContact.covDerivG_apply
    (AffineFubiniStudy3.contMDiff_constVec v) z w, hGY, ← hw, map_sub]
  have hdiff : DifferentiableAt ℝ (fun q : C3 ↦ AffineFubiniStudy3.fsGCoord q v)
      (AffineFubiniStudy3.toProd z) :=
    (AffineFubiniStudy3.contDiff_fsGCoord_apply (contDiff_const (c := v))).differentiable
      (by simp) _
  have hlc := AffineFubiniStudy3.leviCivitaConnection_eq_fderiv_add z
    (fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, C3) q).symm
      (AffineFubiniStudy3.fsGCoord (AffineFubiniStudy3.toProd q) v))
    (by simpa only [ContinuousLinearEquiv.apply_symm_apply, Equiv.apply_symm_apply] using hdiff) u
  simp only [ContinuousLinearEquiv.apply_symm_apply, Equiv.apply_symm_apply] at hlc
  change tangentSpaceCastModel 𝓘(ℝ, C3) z (leviCivitaConnection 𝓘(ℝ, C3) AffineFubiniStudy3
      (fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, C3) q).symm
        (AffineFubiniStudy3.fsGCoord (AffineFubiniStudy3.toProd q) v)) z
      ((tangentSpaceCastModel 𝓘(ℝ, C3) z).symm u)) -
    tangentSpaceCastModel 𝓘(ℝ, C3) z (fubiniStudyComplexContact.G z
      (leviCivitaConnection 𝓘(ℝ, C3) AffineFubiniStudy3
        (fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, C3) q).symm v) z
        ((tangentSpaceCastModel 𝓘(ℝ, C3) z).symm u))) = _
  rw [hlc, cast_fubiniStudy_G, AffineFubiniStudy3.leviCivitaConnection_const_apply,
    fubiniStudyComplexContact_sigma, hw, hYz]
  simp only [map_add, map_sub, map_smul, map_neg, ComplexAlmostContactMetricStructure.H_apply,
    ComplexAlmostContactMetricStructure.u_def, ComplexAlmostContactMetricStructure.v_def,
    ComplexAlmostContactMetricStructure.V_def, AffineFubiniStudy3.inner_def, cast_fubiniStudy_U,
    cast_fubiniStudy_G, cast_fubiniStudy_J]
  exact AffineFubiniStudy3.covDerivG_model_formula (AffineFubiniStudy3.toProd z) u v

/-- Exact covariant derivative of `H` on `AffineFubiniStudy3`:
`(∇_w H) y = -σ(w) G y + u(y) J w - v(y) w - ⟪J w, y⟫ U + ⟪w, y⟫ V`. -/
theorem fubiniStudyComplexContact_covDerivH (z : AffineFubiniStudy3)
    (w y : TangentSpace 𝓘(ℝ, C3) z) :
    fubiniStudyComplexContact.covDerivH z w y =
      -fubiniStudyComplexContact.sigma z w • fubiniStudyComplexContact.G z y +
        fubiniStudyComplexContact.u z y • fubiniStudyComplexContact.J z w -
        fubiniStudyComplexContact.v z y • w -
        inner ℝ (fubiniStudyComplexContact.J z w) y • fubiniStudyComplexContact.U z +
        inner ℝ w y • fubiniStudyComplexContact.V z := by
  rw [fubiniStudyComplexContact.covDerivH_eq_covDerivG_add_covDerivJ,
    fubiniStudyComplexContact_covDerivJ, map_zero, add_zero, fubiniStudyComplexContact_covDerivG,
    fubiniStudyComplexContact.H_J, fubiniStudyComplexContact.u_J, fubiniStudyComplexContact.v_J,
    fubiniStudyComplexContact.inner_J_right, fubiniStudyComplexContact.inner_J_J]; module

/-- Exact exterior derivative `dσ(w₁, w₂) = 2 ⟪J w₁, w₂⟫` of the connection `1`-form on
`AffineFubiniStudy3`. -/
theorem fubiniStudyComplexContact_extDerivSigma (z : AffineFubiniStudy3)
    (w₁ w₂ : TangentSpace 𝓘(ℝ, C3) z) :
    fubiniStudyComplexContact.extDerivSigma z w₁ w₂ =
      2 * inner ℝ (fubiniStudyComplexContact.J z w₁) w₂ := by
  let S := fubiniStudyComplexContact
  rw [ComplexAlmostContactMetricStructure.extDerivSigma_def, AffineFubiniStudy3.curvatureTensor_eq,
    fubiniStudyComplexContact_covDerivU, fubiniStudyComplexContact_covDerivU,
    fubiniStudyComplexContact_covDerivV, fubiniStudyComplexContact_covDerivV]
  have hcurv : inner ℝ (inner ℝ w₂ (S.U z) • w₁ - inner ℝ w₁ (S.U z) • w₂ +
      inner ℝ (S.J z w₂) (S.U z) • S.J z w₁ - inner ℝ (S.J z w₁) (S.U z) • S.J z w₂ -
      (2 * inner ℝ (S.J z w₁) w₂) • S.J z (S.U z)) (S.V z) =
      2 * inner ℝ (S.J z w₁) w₂ + 2 * S.u z w₂ * S.v z w₁ - 2 * S.u z w₁ * S.v z w₂ := by
    simp only [S.J_U, S.inner_U_right, S.inner_V_right, S.u_J, map_sub, map_add, map_smul, map_neg,
      smul_eq_mul, S.v_J, S.v_V]; ring
  change (1 / 2 : ℝ) * (inner ℝ (inner ℝ w₂ (S.U z) • w₁ - inner ℝ w₁ (S.U z) • w₂ +
      inner ℝ (S.J z w₂) (S.U z) • S.J z w₁ - inner ℝ (S.J z w₁) (S.U z) • S.J z w₂ -
      (2 * inner ℝ (S.J z w₁) w₂) • S.J z (S.U z)) (S.V z) +
      inner ℝ (-S.G z w₂ + S.sigma z w₂ • S.V z) (-S.H z w₁ - S.sigma z w₁ • S.U z) -
      inner ℝ (-S.G z w₁ + S.sigma z w₁ • S.V z) (-S.H z w₂ - S.sigma z w₂ • S.U z)) =
    2 * inner ℝ (S.J z w₁) w₂
  rw [hcurv]
  simp only [inner_add_left, inner_sub_right, inner_neg_left, inner_neg_right, real_inner_smul_left,
    real_inner_smul_right, S.inner_U_right, S.inner_V_left, map_smul, smul_eq_mul, S.u_G, S.u_V,
    S.v_H, S.inner_G_H]
  have hskew : inner ℝ w₂ (S.J z w₁) = inner ℝ (S.J z w₁) w₂ := real_inner_comm _ _
  rw [S.inner_J_left, hskew, S.inner_J_left]; ring

/-- On vertical vectors, `dσ(U, V) = -2 ≠ 0` everywhere on `AffineFubiniStudy3`. -/
theorem fubiniStudyComplexContact_extDerivSigma_U_V (z : AffineFubiniStudy3) :
    fubiniStudyComplexContact.extDerivSigma z (fubiniStudyComplexContact.U z)
      (fubiniStudyComplexContact.V z) = -2 := by
  rw [fubiniStudyComplexContact_extDerivSigma, fubiniStudyComplexContact.J_U, inner_neg_left,
    fubiniStudyComplexContact.inner_V_V]; ring

/-- On horizontal vectors `w`, the vertical curvature operator acts by `R(U, V) w = 2 • J w`
everywhere on `AffineFubiniStudy3`. -/
theorem fubiniStudyComplexContact_curvature_U_V_horiz (z : AffineFubiniStudy3)
    {w : TangentSpace 𝓘(ℝ, C3) z} (hw : fubiniStudyComplexContact.IsHorizontal z w) :
    (leviCivitaConnection 𝓘(ℝ, C3) AffineFubiniStudy3).curvatureTensor z
      (fubiniStudyComplexContact.U z) (fubiniStudyComplexContact.V z) w =
      (2 : ℝ) • fubiniStudyComplexContact.J z w := by
  let S := fubiniStudyComplexContact
  have hu : S.u z w = 0 := hw.1
  have hv : S.v z w = 0 := hw.2
  rw [AffineFubiniStudy3.curvatureTensor_eq]
  change inner ℝ (S.V z) w • S.U z - inner ℝ (S.U z) w • S.V z +
    inner ℝ (S.J z (S.V z)) w • S.J z (S.U z) - inner ℝ (S.J z (S.U z)) w • S.J z (S.V z) -
    (2 * inner ℝ (S.J z (S.U z)) (S.V z)) • S.J z w = _
  simp only [S.J_U, S.J_V, S.inner_U_left, S.inner_V_left, inner_neg_left, S.v_V, hu, hv]
  module

/-- Vertical sectional curvature witness `⟪R(U, V) V, U⟫ = 4` everywhere on
`AffineFubiniStudy3`. -/
theorem fubiniStudyComplexContact_inner_curvature_U_V_V_U (z : AffineFubiniStudy3) :
    inner ℝ ((leviCivitaConnection 𝓘(ℝ, C3) AffineFubiniStudy3).curvatureTensor z
      (fubiniStudyComplexContact.U z) (fubiniStudyComplexContact.V z)
      (fubiniStudyComplexContact.V z)) (fubiniStudyComplexContact.U z) = 4 := by
  let S := fubiniStudyComplexContact
  rw [AffineFubiniStudy3.curvatureTensor_eq]
  change inner ℝ (inner ℝ (S.V z) (S.V z) • S.U z - inner ℝ (S.U z) (S.V z) • S.V z +
      inner ℝ (S.J z (S.V z)) (S.V z) • S.J z (S.U z) -
      inner ℝ (S.J z (S.U z)) (S.V z) • S.J z (S.V z) -
      (2 * inner ℝ (S.J z (S.U z)) (S.V z)) • S.J z (S.V z)) (S.U z) = 4
  simp only [S.J_U, S.J_V, S.inner_U_right, S.inner_V_right, S.u_U, S.u_V, S.v_U, S.v_V, map_sub,
    map_add, map_smul, map_neg, smul_eq_mul]; ring

/-- `fubiniStudyComplexContact` is a genuine complex contact metric structure
(`du = ⟪·, G·⟫ + σ ∧ v` and `dv = ⟪·, H·⟫ - σ ∧ u`). -/
instance : fubiniStudyComplexContact.IsComplexContactMetric where
  extDerivU_eq z w₁ w₂ := by
    rw [ComplexAlmostContactMetricStructure.extDerivU_def,
      ComplexAlmostContactMetricStructure.covDerivUForm_def,
      ComplexAlmostContactMetricStructure.covDerivUForm_def,
      fubiniStudyComplexContact_covDerivU, fubiniStudyComplexContact_covDerivU, wedgeForm_def]
    simp only [inner_add_right, inner_neg_right, real_inner_smul_right,
      fubiniStudyComplexContact.inner_V_right]
    rw [fubiniStudyComplexContact.inner_G_right z w₂ w₁,
      real_inner_comm (fubiniStudyComplexContact.G z w₂) w₁]; ring
  extDerivV_eq z w₁ w₂ := by
    rw [ComplexAlmostContactMetricStructure.extDerivV_def,
      ComplexAlmostContactMetricStructure.covDerivVForm_def,
      ComplexAlmostContactMetricStructure.covDerivVForm_def,
      fubiniStudyComplexContact_covDerivV, fubiniStudyComplexContact_covDerivV, wedgeForm_def]
    simp only [inner_sub_right, inner_neg_right, real_inner_smul_right,
      fubiniStudyComplexContact.inner_U_right]
    rw [fubiniStudyComplexContact.inner_H_right z w₂ w₁,
      real_inner_comm (fubiniStudyComplexContact.H z w₂) w₁]; ring

/-- The first Ishihara–Konishi normality tensor `S` vanishes identically on
`AffineFubiniStudy3`. -/
theorem fubiniStudyComplexContact_ishiharaKonishiS (z : AffineFubiniStudy3)
    (w₁ w₂ : TangentSpace 𝓘(ℝ, C3) z) :
    fubiniStudyComplexContact.ishiharaKonishiS z w₁ w₂ = 0 := by
  rw [ComplexAlmostContactMetricStructure.ishiharaKonishiS_def,
    ComplexAlmostContactMetricStructure.nijenhuisG_def,
    fubiniStudyComplexContact_covDerivG, fubiniStudyComplexContact_covDerivG,
    fubiniStudyComplexContact_covDerivG, fubiniStudyComplexContact_covDerivG]
  simp only [map_add, map_sub, map_smul, fubiniStudyComplexContact.G_U,
    fubiniStudyComplexContact.G_V, fubiniStudyComplexContact.G_J, fubiniStudyComplexContact.J_G,
    inner_neg_left, fubiniStudyComplexContact.inner_G_left, fubiniStudyComplexContact.inner_H_left,
    inner_fubiniStudy_G_swap z w₁ w₂, inner_fubiniStudy_H_swap z w₁ w₂]
  module

/-- The second Ishihara–Konishi normality tensor `T` vanishes identically on
`AffineFubiniStudy3`. -/
theorem fubiniStudyComplexContact_ishiharaKonishiT (z : AffineFubiniStudy3)
    (w₁ w₂ : TangentSpace 𝓘(ℝ, C3) z) :
    fubiniStudyComplexContact.ishiharaKonishiT z w₁ w₂ = 0 := by
  rw [ComplexAlmostContactMetricStructure.ishiharaKonishiT_def,
    ComplexAlmostContactMetricStructure.nijenhuisH_def,
    fubiniStudyComplexContact_covDerivH, fubiniStudyComplexContact_covDerivH,
    fubiniStudyComplexContact_covDerivH, fubiniStudyComplexContact_covDerivH]
  simp only [map_add, map_sub, map_smul, fubiniStudyComplexContact.H_U,
    fubiniStudyComplexContact.H_V, fubiniStudyComplexContact.H_J, fubiniStudyComplexContact.H_G,
    fubiniStudyComplexContact.G_H, fubiniStudyComplexContact.J_H,
    fubiniStudyComplexContact.inner_G_left, fubiniStudyComplexContact.inner_H_left,
    inner_fubiniStudy_G_swap z w₁ w₂, inner_fubiniStudy_H_swap z w₁ w₂]
  module

/-- `fubiniStudyComplexContact` on `AffineFubiniStudy3` is Ishihara–Konishi normal. -/
instance : fubiniStudyComplexContact.IsIshiharaKonishiNormal where
  ishiharaKonishiS_eq_zero := fubiniStudyComplexContact_ishiharaKonishiS
  ishiharaKonishiT_eq_zero := fubiniStudyComplexContact_ishiharaKonishiT

/-- `fubiniStudyComplexContact` on `AffineFubiniStudy3` is Korkmaz normal. -/
instance : fubiniStudyComplexContact.IsKorkmazNormal :=
  (inferInstance : fubiniStudyComplexContact.IsIshiharaKonishiNormal).toKorkmazNormal

/-- Non-flat horizontal witness at the origin `0 : AffineFubiniStudy3`: the horizontal unit vector
`e₂ = (0, 1, 0)` satisfies `IsHorizontal`, `‖e₂‖ = 1`, `dσ(e₂, J e₂) = 2 ≠ 0`, and
`R(U, V) e₂ = 2 • J e₂`. -/
theorem fubiniStudyComplexContact_origin_horizontal_witness :
    let e₂ : TangentSpace 𝓘(ℝ, C3) (0 : AffineFubiniStudy3) :=
      (tangentSpaceCastModel 𝓘(ℝ, C3) (0 : AffineFubiniStudy3)).symm (0, 1, 0)
    fubiniStudyComplexContact.IsHorizontal (0 : AffineFubiniStudy3) e₂ ∧
      inner ℝ e₂ e₂ = 1 ∧
      fubiniStudyComplexContact.extDerivSigma (0 : AffineFubiniStudy3) e₂
        (fubiniStudyComplexContact.J (0 : AffineFubiniStudy3) e₂) = 2 ∧
      (leviCivitaConnection 𝓘(ℝ, C3) AffineFubiniStudy3).curvatureTensor (0 : AffineFubiniStudy3)
        (fubiniStudyComplexContact.U (0 : AffineFubiniStudy3))
        (fubiniStudyComplexContact.V (0 : AffineFubiniStudy3)) e₂ =
        (2 : ℝ) • fubiniStudyComplexContact.J (0 : AffineFubiniStudy3) e₂ := by
  intro e₂
  let S := fubiniStudyComplexContact
  have hu : S.u (0 : AffineFubiniStudy3) e₂ = 0 := by
    rw [ComplexAlmostContactMetricStructure.u_def, AffineFubiniStudy3.inner_def,
      cast_fubiniStudy_U]
    simp [e₂, AffineFubiniStudy3.fsUCoord, AffineFubiniStudy3.hinner_def]
  have hv : S.v (0 : AffineFubiniStudy3) e₂ = 0 := by
    rw [ComplexAlmostContactMetricStructure.v_def, ComplexAlmostContactMetricStructure.V_def,
      AffineFubiniStudy3.inner_def, map_neg, cast_fubiniStudy_J, cast_fubiniStudy_U]
    simp [e₂, AffineFubiniStudy3.fsUCoord, AffineFubiniStudy3.hinner_def]
  have hnorm : inner ℝ e₂ e₂ = 1 := by
    rw [AffineFubiniStudy3.inner_def]; simp [e₂, AffineFubiniStudy3.hinner_def]
  have hdsig : S.extDerivSigma (0 : AffineFubiniStudy3) e₂
      (S.J (0 : AffineFubiniStudy3) e₂) = 2 := by
    rw [fubiniStudyComplexContact_extDerivSigma, S.inner_J_J, hnorm]; norm_num
  exact ⟨⟨hu, hv⟩, hnorm, hdsig, fubiniStudyComplexContact_curvature_U_V_horiz 0 ⟨hu, hv⟩⟩

end FubiniStudyInvariants

end TauCeti.Manifold
