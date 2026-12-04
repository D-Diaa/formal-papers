module

public import PaperLib.Analysis.Electromagnetism.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Vector Spherical Harmonics and $H^{-1/2}(\mathrm{Div}; \partial B_2)$ Spectral Norms

This module develops vector spherical harmonics $(U_n^m, V_n^m)$ and radial harmonic vectors
$Y_n^m \hat{x}$ on $\mathbb{R}^3 \setminus \{0\}$ built on `Electromagnetism.Vec3R`,
`Electromagnetism.Vec3C`, `Electromagnetism.unitRadialNormal`, `Electromagnetism.hermitianDot`,
`Electromagnetism.complexVecNormSq`, and `Electromagnetism.tangentialTrace`, together with the
Parseval spectral norm on $H^{-1/2}(\mathrm{Div}; \partial B_2)$.

## Main declarations

* Spherical harmonic modes and witnesses: `Electromagnetism.AngularHarmonic`,
  `Electromagnetism.IsAngularHarmonic`, `Electromagnetism.sectorialAngularHarmonic`,
  `Electromagnetism.isAngularHarmonic_sectorial`, `Electromagnetism.exists_isAngularHarmonic`,
  `Electromagnetism.exists_not_isAngularHarmonic`.
* Vector spherical harmonics and pointwise geometry: `Electromagnetism.degreeFactor`,
  `Electromagnetism.vectorHarmonicU`, `Electromagnetism.vectorHarmonicV`,
  `Electromagnetism.radialHarmonicVec`, `Electromagnetism.dot_unitRadialNormal_vectorHarmonicU`,
  `Electromagnetism.dot_unitRadialNormal_vectorHarmonicV`,
  `Electromagnetism.dot_vectorHarmonicU_vectorHarmonicV`,
  `Electromagnetism.cross_unitRadialNormal_vectorHarmonicU`,
  `Electromagnetism.cross_unitRadialNormal_vectorHarmonicV`,
  `Electromagnetism.cross_unitRadialNormal_radialHarmonicVec`,
  `Electromagnetism.tangentialTrace_vectorHarmonicU`,
  `Electromagnetism.tangentialTrace_vectorHarmonicV`,
  `Electromagnetism.tangentialTrace_radialHarmonicVec`,
  `Electromagnetism.hermitianDot_vectorHarmonicU_radialHarmonicVec`,
  `Electromagnetism.hermitianDot_vectorHarmonicV_radialHarmonicVec`,
  `Electromagnetism.hermitianDot_vectorHarmonicV_eq_neg_cross`,
  `Electromagnetism.complexVecNormSq_vectorHarmonicV`,
  `Electromagnetism.complexVecNormSq_radialHarmonicVec`,
  `Electromagnetism.vectorHarmonicU_smul_pos`, `Electromagnetism.vectorHarmonicV_smul_pos`,
  `Electromagnetism.radialHarmonicVec_smul_pos`.
* Azimuthal index range and Parseval $H^{-1/2}(\mathrm{Div}; \partial B_2)$ spectral norm:
  `Electromagnetism.azimuthalRange`, `Electromagnetism.order_mem_azimuthalRange`,
  `Electromagnetism.hMinusHalfDivModeNormSq`, `Electromagnetism.hMinusHalfDivFinsetNormSq`,
  `Electromagnetism.hMinusHalfDivNormSq`,
  `Electromagnetism.hMinusHalfDivFinsetNormSq_le_of_mode_le`,
  `Electromagnetism.summable_hMinusHalfDivModeNormSq_of_mode_le`,
  `Electromagnetism.hMinusHalfDivNormSq_le_of_mode_le`.
-/

@[expose] public section

namespace Electromagnetism

open Matrix

/-! ### Angular Harmonic Modes and Concrete Sectorial Witnesses -/

section AngularHarmonics

/-- A spherical harmonic mode $(n, m, Y_n^m, \mathrm{Grad}\, Y_n^m)$ specified by its degree,
azimuthal order, scalar angular evaluation, and surface gradient on $\mathbb{R}^3$. -/
@[ext]
structure AngularHarmonic where
  /-- Spherical harmonic degree $n$. -/
  degree : ℕ
  /-- Azimuthal order $m$. -/
  order : ℤ
  /-- Scalar spherical harmonic profile $Y_n^m(\hat{x})$. -/
  eval : Vec3R → ℂ
  /-- Tangential surface gradient $\mathrm{Grad}\, Y_n^m(\hat{x})$. -/
  surfGrad : Vec3R → Vec3C

/-- Predicate characterizing a genuine spherical harmonic mode: degree $n \ge 1$, azimuthal order
$|m| \le n$, tangential surface gradient $\hat{x} \cdot \mathrm{Grad}\, Y_n^m(x) = 0$ on
$\mathbb{R}^3 \setminus \{0\}$, and positive radial zero-homogeneity for `eval` and `surfGrad`. -/
def IsAngularHarmonic (M : AngularHarmonic) : Prop :=
  1 ≤ M.degree ∧
  M.order.natAbs ≤ M.degree ∧
  (∀ x : Vec3R, x ≠ 0 → realToComplexVec (unitRadialNormal x) ⬝ᵥ M.surfGrad x = 0) ∧
  (∀ c : ℝ, 0 < c → ∀ x : Vec3R,
    M.eval (c • x) = M.eval x ∧ M.surfGrad (c • x) = M.surfGrad x)

lemma isAngularHarmonic_def (M : AngularHarmonic) :
    IsAngularHarmonic M ↔
      1 ≤ M.degree ∧
      M.order.natAbs ≤ M.degree ∧
      (∀ x : Vec3R, x ≠ 0 → realToComplexVec (unitRadialNormal x) ⬝ᵥ M.surfGrad x = 0) ∧
      (∀ c : ℝ, 0 < c → ∀ x : Vec3R,
        M.eval (c • x) = M.eval x ∧ M.surfGrad (c • x) = M.surfGrad x) := Iff.rfl

@[simp, grind =]
lemma isAngularHarmonic_iff {M : AngularHarmonic} :
    IsAngularHarmonic M ↔
      1 ≤ M.degree ∧
      M.order.natAbs ≤ M.degree ∧
      (∀ x : Vec3R, x ≠ 0 → realToComplexVec (unitRadialNormal x) ⬝ᵥ M.surfGrad x = 0) ∧
      (∀ c : ℝ, 0 < c → ∀ x : Vec3R,
        M.eval (c • x) = M.eval x ∧ M.surfGrad (c • x) = M.surfGrad x) := Iff.rfl

lemma IsAngularHarmonic.one_le_degree {M : AngularHarmonic} (hM : IsAngularHarmonic M) :
    1 ≤ M.degree := hM.1

lemma IsAngularHarmonic.natAbs_order_le {M : AngularHarmonic} (hM : IsAngularHarmonic M) :
    M.order.natAbs ≤ M.degree := hM.2.1

lemma IsAngularHarmonic.dot_unitRadialNormal_surfGrad {M : AngularHarmonic}
    (hM : IsAngularHarmonic M) {x : Vec3R} (hx : x ≠ 0) :
    realToComplexVec (unitRadialNormal x) ⬝ᵥ M.surfGrad x = 0 := hM.2.2.1 x hx

lemma IsAngularHarmonic.eval_smul_pos {M : AngularHarmonic} (hM : IsAngularHarmonic M)
    {c : ℝ} (hc : 0 < c) (x : Vec3R) : M.eval (c • x) = M.eval x := (hM.2.2.2 c hc x).1

lemma IsAngularHarmonic.surfGrad_smul_pos {M : AngularHarmonic} (hM : IsAngularHarmonic M)
    {c : ℝ} (hc : 0 < c) (x : Vec3R) : M.surfGrad (c • x) = M.surfGrad x := (hM.2.2.2 c hc x).2

/-- Concrete sectorial spherical harmonic $Y_n^n(\hat{x}) = (\hat{x}_0 + i \hat{x}_1)^n$ together
with its exact tangential surface gradient
$\mathrm{Grad}\, Y_n^n(\hat{x}) = n (\hat{x}_0 + i \hat{x}_1)^{n-1}
((1, i, 0)^T - (\hat{x}_0 + i \hat{x}_1) \hat{x})$ on $\mathbb{S}^2$. -/
noncomputable def sectorialAngularHarmonic (n : ℕ) : AngularHarmonic where
  degree := n
  order := (n : ℤ)
  eval := fun x ↦
    let u := realToComplexVec (unitRadialNormal x)
    (u 0 + Complex.I * u 1) ^ n
  surfGrad := fun x ↦
    let u := realToComplexVec (unitRadialNormal x)
    let w := u 0 + Complex.I * u 1
    ((n : ℂ) * w ^ (n - 1)) • (![(1 : ℂ), Complex.I, 0] - w • u)

@[simp, grind =]
lemma sectorialAngularHarmonic_degree (n : ℕ) : (sectorialAngularHarmonic n).degree = n := rfl

@[simp, grind =]
lemma sectorialAngularHarmonic_order (n : ℕ) : (sectorialAngularHarmonic n).order = (n : ℤ) := rfl

lemma sectorialAngularHarmonic_eval (n : ℕ) (x : Vec3R) :
    (sectorialAngularHarmonic n).eval x =
      (realToComplexVec (unitRadialNormal x) 0 +
        Complex.I * realToComplexVec (unitRadialNormal x) 1) ^ n := rfl

lemma sectorialAngularHarmonic_surfGrad (n : ℕ) (x : Vec3R) :
    (sectorialAngularHarmonic n).surfGrad x =
      ((n : ℂ) * (realToComplexVec (unitRadialNormal x) 0 +
          Complex.I * realToComplexVec (unitRadialNormal x) 1) ^ (n - 1)) •
        (![(1 : ℂ), Complex.I, 0] -
          (realToComplexVec (unitRadialNormal x) 0 +
            Complex.I * realToComplexVec (unitRadialNormal x) 1) •
          realToComplexVec (unitRadialNormal x)) := rfl

/-- For every degree $n \ge 1$, `sectorialAngularHarmonic n` satisfies `IsAngularHarmonic`. -/
theorem isAngularHarmonic_sectorial {n : ℕ} (hn : 1 ≤ n) :
    IsAngularHarmonic (sectorialAngularHarmonic n) := by
  refine ⟨hn, by simp, fun x hx ↦ ?_, fun c hc x ↦ ?_⟩
  · rw [sectorialAngularHarmonic_surfGrad, dotProduct_smul, dotProduct_sub, dotProduct_smul]
    have hunit : realToComplexVec (unitRadialNormal x) ⬝ᵥ
        realToComplexVec (unitRadialNormal x) = 1 := by
      rw [realToComplexVec_dotProduct, ← normSqR_def, normSqR_unitRadialNormal hx,
        Complex.ofReal_one]
    have hlin : realToComplexVec (unitRadialNormal x) ⬝ᵥ ![(1 : ℂ), Complex.I, 0] =
        realToComplexVec (unitRadialNormal x) 0 +
          Complex.I * realToComplexVec (unitRadialNormal x) 1 := by
      simp [dotProduct, Fin.sum_univ_three, mul_comm]
    rw [hunit, hlin]
    simp
  · simp [sectorialAngularHarmonic_eval, sectorialAngularHarmonic_surfGrad,
      unitRadialNormal_smul_pos hc x]

/-- Non-vacuity witness for `IsAngularHarmonic` with nontrivial scalar evaluation and surface
gradient. -/
theorem exists_isAngularHarmonic :
    ∃ M : AngularHarmonic, M.eval ≠ 0 ∧ M.surfGrad ≠ 0 ∧ IsAngularHarmonic M := by
  have hnorm : euclidNormR (stdBasisR 0) = 1 := by
    rw [euclidNormR_def, normSqR_eq_sum_sq]; simp
  have hunit : unitRadialNormal (stdBasisR 0) = stdBasisR 0 := by
    rw [unitRadialNormal_def, hnorm, inv_one, one_smul]
  refine ⟨sectorialAngularHarmonic 1, ?_, ?_, isAngularHarmonic_sectorial le_rfl⟩
  · intro h0
    have hev := congr_fun h0 (stdBasisR 0)
    simp [sectorialAngularHarmonic_eval, hunit] at hev
  · intro h0
    have h1 := congr_fun (congr_fun h0 (stdBasisR 0)) 1
    simp [sectorialAngularHarmonic_surfGrad, hunit, Matrix.vecHead, Matrix.vecTail] at h1

/-- Non-tautology witness for `IsAngularHarmonic`: a degree-$1$ mode with radial (non-tangential)
`surfGrad` fails `IsAngularHarmonic`. -/
theorem exists_not_isAngularHarmonic : ∃ M : AngularHarmonic, ¬ IsAngularHarmonic M := by
  refine ⟨⟨1, 0, fun _ ↦ 1, fun x ↦ realToComplexVec (unitRadialNormal x)⟩, fun hM ↦ ?_⟩
  have hx : stdBasisR 0 ≠ 0 := fun h0 ↦ by have := congr_fun h0 0; simp at this
  have hdot := hM.dot_unitRadialNormal_surfGrad hx
  rw [realToComplexVec_dotProduct, ← normSqR_def, normSqR_unitRadialNormal hx,
    Complex.ofReal_one] at hdot
  exact one_ne_zero hdot

end AngularHarmonics

/-! ### Degree Normalization Factor and Vector Spherical Harmonics -/

section VectorHarmonics

/-- Normalization factor $\sqrt{n(n+1)}$ for spherical harmonics of degree $n$. -/
noncomputable def degreeFactor (n : ℕ) : ℝ := Real.sqrt ((n : ℝ) * ((n : ℝ) + 1))

lemma degreeFactor_def (n : ℕ) : degreeFactor n = Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) := rfl

@[simp, grind =]
lemma degreeFactor_zero : degreeFactor 0 = 0 := by simp [degreeFactor]

/-- Non-negativity of `degreeFactor n`. -/
theorem degreeFactor_nonneg (n : ℕ) : 0 ≤ degreeFactor n := Real.sqrt_nonneg _

/-- Positivity of `degreeFactor n` for $n \ge 1$. -/
theorem degreeFactor_pos {n : ℕ} (hn : 1 ≤ n) : 0 < degreeFactor n := by
  rw [degreeFactor]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Non-vanishing of `degreeFactor n` for $n \ge 1$. -/
theorem degreeFactor_ne_zero {n : ℕ} (hn : 1 ≤ n) : degreeFactor n ≠ 0 :=
  (degreeFactor_pos hn).ne'

/-- Squaring `degreeFactor n` yields $n(n+1)$. -/
@[simp]
theorem sq_degreeFactor (n : ℕ) : degreeFactor n ^ 2 = (n : ℝ) * ((n : ℝ) + 1) :=
  Real.sq_sqrt (by positivity)

/-- Complex cast non-vanishing of `degreeFactor n` for $n \ge 1$. -/
theorem degreeFactor_cast_ne_zero {n : ℕ} (hn : 1 ≤ n) : (degreeFactor n : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (degreeFactor_ne_zero hn)

/-- Complex squared identity `((degreeFactor n : ℂ)) ^ 2 = n * (n + 1)`. -/
@[simp]
theorem sq_degreeFactor_cast (n : ℕ) : (degreeFactor n : ℂ) ^ 2 = (n : ℂ) * ((n : ℂ) + 1) := by
  exact_mod_cast sq_degreeFactor n

/-- Absolute value of `degreeFactor n`. -/
@[simp]
theorem abs_degreeFactor (n : ℕ) : |degreeFactor n| = degreeFactor n :=
  abs_of_nonneg (degreeFactor_nonneg n)

/-- Norm of the complex cast of `degreeFactor n`. -/
theorem norm_degreeFactor_cast (n : ℕ) : ‖(degreeFactor n : ℂ)‖ = degreeFactor n :=
  Complex.norm_of_nonneg (degreeFactor_nonneg n)

/-- First vector spherical harmonic
$U_n^m(\hat{x}) = \frac{1}{\sqrt{n(n+1)}} \mathrm{Grad}\, Y_n^m(\hat{x})$. -/
noncomputable def vectorHarmonicU (M : AngularHarmonic) (x : Vec3R) : Vec3C :=
  ((degreeFactor M.degree : ℂ))⁻¹ • M.surfGrad x

lemma vectorHarmonicU_def (M : AngularHarmonic) (x : Vec3R) :
    vectorHarmonicU M x = ((degreeFactor M.degree : ℂ))⁻¹ • M.surfGrad x := rfl

/-- Second vector spherical harmonic $V_n^m(\hat{x}) = \hat{x} \times U_n^m(\hat{x})$. -/
noncomputable def vectorHarmonicV (M : AngularHarmonic) (x : Vec3R) : Vec3C :=
  realToComplexVec (unitRadialNormal x) ⨯₃ vectorHarmonicU M x

lemma vectorHarmonicV_def (M : AngularHarmonic) (x : Vec3R) :
    vectorHarmonicV M x = realToComplexVec (unitRadialNormal x) ⨯₃ vectorHarmonicU M x := rfl

@[simp]
lemma vectorHarmonicV_zero (M : AngularHarmonic) : vectorHarmonicV M 0 = 0 := by
  simp [vectorHarmonicV]

/-- Radial spherical harmonic vector $Y_n^m(\hat{x}) \hat{x}$. -/
noncomputable def radialHarmonicVec (M : AngularHarmonic) (x : Vec3R) : Vec3C :=
  M.eval x • realToComplexVec (unitRadialNormal x)

lemma radialHarmonicVec_def (M : AngularHarmonic) (x : Vec3R) :
    radialHarmonicVec M x = M.eval x • realToComplexVec (unitRadialNormal x) := rfl

@[simp]
lemma radialHarmonicVec_zero (M : AngularHarmonic) : radialHarmonicVec M 0 = 0 := by
  simp [radialHarmonicVec]

/-- Pointwise radial orthogonality $\hat{x} \cdot U_n^m(\hat{x}) = 0$ on
$\mathbb{R}^3 \setminus \{0\}$. -/
theorem dot_unitRadialNormal_vectorHarmonicU {M : AngularHarmonic} (hM : IsAngularHarmonic M)
    {x : Vec3R} (hx : x ≠ 0) :
    realToComplexVec (unitRadialNormal x) ⬝ᵥ vectorHarmonicU M x = 0 := by
  rw [vectorHarmonicU, dotProduct_smul, hM.dot_unitRadialNormal_surfGrad hx, smul_zero]

/-- Pointwise radial orthogonality $\hat{x} \cdot V_n^m(\hat{x}) = 0$. -/
@[simp]
theorem dot_unitRadialNormal_vectorHarmonicV (M : AngularHarmonic) (x : Vec3R) :
    realToComplexVec (unitRadialNormal x) ⬝ᵥ vectorHarmonicV M x = 0 := by
  rw [vectorHarmonicV, dot_self_cross]

/-- Pointwise bilinear orthogonality $U_n^m(\hat{x}) \cdot V_n^m(\hat{x}) = 0$. -/
@[simp]
theorem dot_vectorHarmonicU_vectorHarmonicV (M : AngularHarmonic) (x : Vec3R) :
    vectorHarmonicU M x ⬝ᵥ vectorHarmonicV M x = 0 := by
  rw [vectorHarmonicV, dot_cross_self]

/-- Cross-product identity $\hat{x} \times U_n^m(\hat{x}) = V_n^m(\hat{x})$. -/
@[simp]
theorem cross_unitRadialNormal_vectorHarmonicU (M : AngularHarmonic) (x : Vec3R) :
    realToComplexVec (unitRadialNormal x) ⨯₃ vectorHarmonicU M x = vectorHarmonicV M x := rfl

/-- Cross-product identity $\hat{x} \times V_n^m(\hat{x}) = -U_n^m(\hat{x})$ on
$\mathbb{R}^3 \setminus \{0\}$. -/
theorem cross_unitRadialNormal_vectorHarmonicV {M : AngularHarmonic} (hM : IsAngularHarmonic M)
    {x : Vec3R} (hx : x ≠ 0) :
    realToComplexVec (unitRadialNormal x) ⨯₃ vectorHarmonicV M x = -vectorHarmonicU M x := by
  have hunit : realToComplexVec (unitRadialNormal x) ⬝ᵥ
      realToComplexVec (unitRadialNormal x) = 1 := by
    rw [realToComplexVec_dotProduct, ← normSqR_def, normSqR_unitRadialNormal hx,
      Complex.ofReal_one]
  rw [vectorHarmonicV]
  exact crossProduct_self_crossProduct_of_unit_of_ortho hunit
    (dot_unitRadialNormal_vectorHarmonicU hM hx)

/-- Cross-product vanishing $\hat{x} \times (Y_n^m(\hat{x}) \hat{x}) = 0$. -/
@[simp]
theorem cross_unitRadialNormal_radialHarmonicVec (M : AngularHarmonic) (x : Vec3R) :
    realToComplexVec (unitRadialNormal x) ⨯₃ radialHarmonicVec M x = 0 := by
  rw [radialHarmonicVec, map_smul, cross_self, smul_zero]

/-- Tangential trace of $U_n^m$: $\hat{x} \times U_n^m(\hat{x}) = V_n^m(\hat{x})$. -/
@[simp]
theorem tangentialTrace_vectorHarmonicU (M : AngularHarmonic) (x : Vec3R) :
    tangentialTrace unitRadialNormal (vectorHarmonicU M) x = vectorHarmonicV M x := rfl

/-- Tangential trace of $V_n^m$: $\hat{x} \times V_n^m(\hat{x}) = -U_n^m(\hat{x})$ on
$\mathbb{R}^3 \setminus \{0\}$. -/
theorem tangentialTrace_vectorHarmonicV {M : AngularHarmonic} (hM : IsAngularHarmonic M)
    {x : Vec3R} (hx : x ≠ 0) :
    tangentialTrace unitRadialNormal (vectorHarmonicV M) x = -vectorHarmonicU M x :=
  cross_unitRadialNormal_vectorHarmonicV hM hx

/-- Tangential trace of the radial harmonic vector vanishes identically. -/
theorem tangentialTrace_radialHarmonicVec (M : AngularHarmonic) (x : Vec3R) :
    tangentialTrace unitRadialNormal (radialHarmonicVec M) x = 0 :=
  cross_unitRadialNormal_radialHarmonicVec M x

/-- For any real vector $\nu \in \mathbb{R}^3$ and complex vector $u \in \mathbb{C}^3$, the
Hermitian inner product with the embedded real vector coincides with the complex dot product. -/
theorem hermitianDot_realToComplexVec_left (ν : Vec3R) (u : Vec3C) :
    hermitianDot (realToComplexVec ν) u = realToComplexVec ν ⬝ᵥ u := by
  rw [hermitianDot_def, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Hermitian inner product of a complex vector with an embedded real vector equals the conjugate
of their complex dot product. -/
theorem hermitianDot_realToComplexVec_right (u : Vec3C) (ν : Vec3R) :
    hermitianDot u (realToComplexVec ν) = star (realToComplexVec ν ⬝ᵥ u) := by
  rw [← hermitianDot_conj_symm, hermitianDot_realToComplexVec_left]

/-- Pointwise Hermitian orthogonality $\langle U_n^m(\hat{x}), Y_n^m(\hat{x})\hat{x} \rangle = 0$
on $\mathbb{R}^3 \setminus \{0\}$. -/
theorem hermitianDot_vectorHarmonicU_radialHarmonicVec {M : AngularHarmonic}
    (hM : IsAngularHarmonic M) {x : Vec3R} (hx : x ≠ 0) :
    hermitianDot (vectorHarmonicU M x) (radialHarmonicVec M x) = 0 := by
  rw [radialHarmonicVec, hermitianDot_smul_right, hermitianDot_realToComplexVec_right,
    dot_unitRadialNormal_vectorHarmonicU hM hx, star_zero, mul_zero]

/-- Pointwise Hermitian orthogonality $\langle Y_n^m(\hat{x})\hat{x}, U_n^m(\hat{x}) \rangle = 0$
on $\mathbb{R}^3 \setminus \{0\}$. -/
theorem hermitianDot_radialHarmonicVec_vectorHarmonicU {M : AngularHarmonic}
    (hM : IsAngularHarmonic M) {x : Vec3R} (hx : x ≠ 0) :
    hermitianDot (radialHarmonicVec M x) (vectorHarmonicU M x) = 0 := by
  rw [← hermitianDot_conj_symm, hermitianDot_vectorHarmonicU_radialHarmonicVec hM hx, star_zero]

/-- Pointwise Hermitian orthogonality
$\langle V_n^m(\hat{x}), Y_n^m(\hat{x})\hat{x} \rangle = 0$. -/
@[simp]
theorem hermitianDot_vectorHarmonicV_radialHarmonicVec (M : AngularHarmonic) (x : Vec3R) :
    hermitianDot (vectorHarmonicV M x) (radialHarmonicVec M x) = 0 := by
  rw [radialHarmonicVec, hermitianDot_smul_right, hermitianDot_realToComplexVec_right,
    dot_unitRadialNormal_vectorHarmonicV, star_zero, mul_zero]

/-- Pointwise Hermitian orthogonality
$\langle Y_n^m(\hat{x})\hat{x}, V_n^m(\hat{x}) \rangle = 0$. -/
@[simp]
theorem hermitianDot_radialHarmonicVec_vectorHarmonicV (M : AngularHarmonic) (x : Vec3R) :
    hermitianDot (radialHarmonicVec M x) (vectorHarmonicV M x) = 0 := by
  rw [← hermitianDot_conj_symm, hermitianDot_vectorHarmonicV_radialHarmonicVec, star_zero]

/-- Triple-product Hermitian identity
$\langle V_n^m(\hat{x}), P \rangle = -\langle U_n^m(\hat{x}), \hat{x} \times P \rangle$. -/
theorem hermitianDot_vectorHarmonicV_eq_neg_cross (M : AngularHarmonic) (x : Vec3R) (P : Vec3C) :
    hermitianDot (vectorHarmonicV M x) P =
      -hermitianDot (vectorHarmonicU M x) (realToComplexVec (unitRadialNormal x) ⨯₃ P) := by
  rw [vectorHarmonicV, hermitianDot_def, hermitianDot_def]
  simp only [Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, realToComplexVec_apply,
    Complex.star_def, map_sub, map_mul, Complex.conj_ofReal]
  ring

/-- Complex Lagrange identity: for a real unit vector $\nu \in \mathbb{R}^3$ and a complex vector
$u \in \mathbb{C}^3$ orthogonal to $\nu$, $\|\nu \times u\|_2^2 = \|u\|_2^2$. -/
theorem complexVecNormSq_cross_realToComplexVec_of_unit_of_ortho {ν : Vec3R} {u : Vec3C}
    (hν : normSqR ν = 1) (hortho : realToComplexVec ν ⬝ᵥ u = 0) :
    complexVecNormSq (realToComplexVec ν ⨯₃ u) = complexVecNormSq u := by
  apply Complex.ofReal_injective
  rw [← hermitianDot_self, ← hermitianDot_self]
  have hlag : hermitianDot (realToComplexVec ν ⨯₃ u) (realToComplexVec ν ⨯₃ u) =
      (normSqR ν : ℂ) * hermitianDot u u -
        star (realToComplexVec ν ⬝ᵥ u) * (realToComplexVec ν ⬝ᵥ u) := by
    rw [hermitianDot_def, hermitianDot_def, normSqR_eq_sum_sq, dotProduct]
    simp only [Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, realToComplexVec_apply,
      Complex.star_def, map_add, map_sub, map_mul, Complex.conj_ofReal,
      Complex.ofReal_add, Complex.ofReal_pow]
    ring
  rw [hlag, hν, hortho, Complex.ofReal_one, one_mul, star_zero, mul_zero, sub_zero]

/-- Pointwise norm equality $\|V_n^m(\hat{x})\|_2^2 = \|U_n^m(\hat{x})\|_2^2$ on
$\mathbb{R}^3 \setminus \{0\}$. -/
theorem complexVecNormSq_vectorHarmonicV {M : AngularHarmonic} (hM : IsAngularHarmonic M)
    {x : Vec3R} (hx : x ≠ 0) :
    complexVecNormSq (vectorHarmonicV M x) = complexVecNormSq (vectorHarmonicU M x) := by
  rw [vectorHarmonicV]
  exact complexVecNormSq_cross_realToComplexVec_of_unit_of_ortho
    (normSqR_unitRadialNormal hx) (dot_unitRadialNormal_vectorHarmonicU hM hx)

/-- Pointwise norm equality $\|Y_n^m(\hat{x}) \hat{x}\|_2^2 = |Y_n^m(\hat{x})|^2$ on
$\mathbb{R}^3 \setminus \{0\}$. -/
theorem complexVecNormSq_radialHarmonicVec (M : AngularHarmonic) {x : Vec3R} (hx : x ≠ 0) :
    complexVecNormSq (radialHarmonicVec M x) = ‖M.eval x‖ ^ 2 := by
  have hunit : complexVecNormSq (realToComplexVec (unitRadialNormal x)) = 1 := by
    apply Complex.ofReal_injective
    rw [← hermitianDot_self, hermitianDot_realToComplexVec_left, realToComplexVec_dotProduct,
      ← normSqR_def, normSqR_unitRadialNormal hx, Complex.ofReal_one]
  rw [radialHarmonicVec, complexVecNormSq_smul, hunit, mul_one]

/-- Positive radial scaling invariance $U_n^m(c x) = U_n^m(x)$ for $c > 0$. -/
theorem vectorHarmonicU_smul_pos {M : AngularHarmonic} (hM : IsAngularHarmonic M)
    {c : ℝ} (hc : 0 < c) (x : Vec3R) :
    vectorHarmonicU M (c • x) = vectorHarmonicU M x := by
  rw [vectorHarmonicU, hM.surfGrad_smul_pos hc x, vectorHarmonicU]

/-- Positive radial scaling invariance $V_n^m(c x) = V_n^m(x)$ for $c > 0$. -/
theorem vectorHarmonicV_smul_pos {M : AngularHarmonic} (hM : IsAngularHarmonic M)
    {c : ℝ} (hc : 0 < c) (x : Vec3R) :
    vectorHarmonicV M (c • x) = vectorHarmonicV M x := by
  rw [vectorHarmonicV, unitRadialNormal_smul_pos hc x, vectorHarmonicU_smul_pos hM hc x,
    vectorHarmonicV]

/-- Positive radial scaling invariance $(Y_n^m \hat{x})(c x) = (Y_n^m \hat{x})(x)$ for $c > 0$. -/
theorem radialHarmonicVec_smul_pos {M : AngularHarmonic} (hM : IsAngularHarmonic M)
    {c : ℝ} (hc : 0 < c) (x : Vec3R) :
    radialHarmonicVec M (c • x) = radialHarmonicVec M x := by
  rw [radialHarmonicVec, hM.eval_smul_pos hc x, unitRadialNormal_smul_pos hc x, radialHarmonicVec]

end VectorHarmonics

/-! ### Azimuthal Index Range and Parseval $H^{-1/2}(\mathrm{Div}; \partial B_2)$ Spectral Norm -/

section HMinusHalfDivNorm

/-- Azimuthal order range $\{-n, -n + 1, \dots, n\} \subset \mathbb{Z}$ for degree $n$. -/
def azimuthalRange (n : ℕ) : Finset ℤ := Finset.Icc (-(n : ℤ)) (n : ℤ)

lemma azimuthalRange_def (n : ℕ) : azimuthalRange n = Finset.Icc (-(n : ℤ)) (n : ℤ) := rfl

/-- Membership characterization: $m \in \{-n, \dots, n\}$ if and only if $|m| \le n$. -/
@[simp, grind =]
theorem order_mem_azimuthalRange {n : ℕ} {m : ℤ} : m ∈ azimuthalRange n ↔ m.natAbs ≤ n := by
  rw [azimuthalRange, Finset.mem_Icc]
  omega

/-- Cardinality of the azimuthal index range: $|\{-n, \dots, n\}| = 2n + 1$. -/
@[simp]
theorem card_azimuthalRange (n : ℕ) : (azimuthalRange n).card = 2 * n + 1 := by
  rw [azimuthalRange, Int.card_Icc]
  omega

/-- Single-mode contribution
$\sqrt{n(n+1)} |g_1|^2 + \frac{1}{\sqrt{n(n+1)}} |g_2|^2$ to the Parseval
$H^{-1/2}(\mathrm{Div}; \partial B_2)$ squared norm. -/
noncomputable def hMinusHalfDivModeNormSq (n : ℕ) (g₁ g₂ : ℂ) : ℝ :=
  degreeFactor n * ‖g₁‖ ^ 2 + (degreeFactor n)⁻¹ * ‖g₂‖ ^ 2

lemma hMinusHalfDivModeNormSq_def (n : ℕ) (g₁ g₂ : ℂ) :
    hMinusHalfDivModeNormSq n g₁ g₂ =
      degreeFactor n * ‖g₁‖ ^ 2 + (degreeFactor n)⁻¹ * ‖g₂‖ ^ 2 := rfl

@[simp]
lemma hMinusHalfDivModeNormSq_zero (n : ℕ) : hMinusHalfDivModeNormSq n 0 0 = 0 := by
  simp [hMinusHalfDivModeNormSq]

/-- Non-negativity of `hMinusHalfDivModeNormSq`. -/
theorem hMinusHalfDivModeNormSq_nonneg (n : ℕ) (g₁ g₂ : ℂ) :
    0 ≤ hMinusHalfDivModeNormSq n g₁ g₂ := by
  rw [hMinusHalfDivModeNormSq]
  have hd : 0 ≤ degreeFactor n := degreeFactor_nonneg n
  positivity

/-- Finite-mode $H^{-1/2}(\mathrm{Div}; \partial B_2)$ squared norm summed over a finite index
set $S$. -/
noncomputable def hMinusHalfDivFinsetNormSq {ι : Type*} (S : Finset ι) (deg : ι → ℕ)
    (g₁ g₂ : ι → ℂ) : ℝ :=
  ∑ i ∈ S, hMinusHalfDivModeNormSq (deg i) (g₁ i) (g₂ i)

lemma hMinusHalfDivFinsetNormSq_def {ι : Type*} (S : Finset ι) (deg : ι → ℕ) (g₁ g₂ : ι → ℂ) :
    hMinusHalfDivFinsetNormSq S deg g₁ g₂ =
      ∑ i ∈ S, hMinusHalfDivModeNormSq (deg i) (g₁ i) (g₂ i) := rfl

@[simp]
lemma hMinusHalfDivFinsetNormSq_empty {ι : Type*} (deg : ι → ℕ) (g₁ g₂ : ι → ℂ) :
    hMinusHalfDivFinsetNormSq (∅ : Finset ι) deg g₁ g₂ = 0 := by
  simp [hMinusHalfDivFinsetNormSq]

/-- Non-negativity of `hMinusHalfDivFinsetNormSq`. -/
theorem hMinusHalfDivFinsetNormSq_nonneg {ι : Type*} (S : Finset ι) (deg : ι → ℕ)
    (g₁ g₂ : ι → ℂ) : 0 ≤ hMinusHalfDivFinsetNormSq S deg g₁ g₂ :=
  Finset.sum_nonneg fun i _ ↦ hMinusHalfDivModeNormSq_nonneg (deg i) (g₁ i) (g₂ i)

/-- Full-series Parseval $H^{-1/2}(\mathrm{Div}; \partial B_2)$ squared norm over an index type
$\iota$. -/
noncomputable def hMinusHalfDivNormSq {ι : Type*} (deg : ι → ℕ) (g₁ g₂ : ι → ℂ) : ℝ :=
  ∑' i : ι, hMinusHalfDivModeNormSq (deg i) (g₁ i) (g₂ i)

lemma hMinusHalfDivNormSq_def {ι : Type*} (deg : ι → ℕ) (g₁ g₂ : ι → ℂ) :
    hMinusHalfDivNormSq deg g₁ g₂ = ∑' i : ι, hMinusHalfDivModeNormSq (deg i) (g₁ i) (g₂ i) := rfl

/-- Non-negativity of `hMinusHalfDivNormSq`. -/
theorem hMinusHalfDivNormSq_nonneg {ι : Type*} (deg : ι → ℕ) (g₁ g₂ : ι → ℂ) :
    0 ≤ hMinusHalfDivNormSq deg g₁ g₂ :=
  tsum_nonneg fun i ↦ hMinusHalfDivModeNormSq_nonneg (deg i) (g₁ i) (g₂ i)

/-- Mode-wise multiplier bound for the finite-sum $H^{-1/2}(\mathrm{Div}; \partial B_2)$ squared
norm. -/
theorem hMinusHalfDivFinsetNormSq_le_of_mode_le {ι : Type*} (S : Finset ι) (deg : ι → ℕ)
    (f₁ f₂ g₁ g₂ : ι → ℂ) (M : ℝ)
    (hmode : ∀ i ∈ S, hMinusHalfDivModeNormSq (deg i) (g₁ i) (g₂ i) ≤
      M ^ 2 * hMinusHalfDivModeNormSq (deg i) (f₁ i) (f₂ i)) :
    hMinusHalfDivFinsetNormSq S deg g₁ g₂ ≤ M ^ 2 * hMinusHalfDivFinsetNormSq S deg f₁ f₂ := by
  rw [hMinusHalfDivFinsetNormSq, hMinusHalfDivFinsetNormSq, Finset.mul_sum]
  exact Finset.sum_le_sum hmode

/-- Summability transfer for `hMinusHalfDivModeNormSq` under a uniform mode-wise multiplier bound.
-/
theorem summable_hMinusHalfDivModeNormSq_of_mode_le {ι : Type*} (deg : ι → ℕ)
    (f₁ f₂ g₁ g₂ : ι → ℂ) (M : ℝ)
    (hsum : Summable fun i ↦ hMinusHalfDivModeNormSq (deg i) (f₁ i) (f₂ i))
    (hmode : ∀ i, hMinusHalfDivModeNormSq (deg i) (g₁ i) (g₂ i) ≤
      M ^ 2 * hMinusHalfDivModeNormSq (deg i) (f₁ i) (f₂ i)) :
    Summable fun i ↦ hMinusHalfDivModeNormSq (deg i) (g₁ i) (g₂ i) :=
  Summable.of_nonneg_of_le (fun i ↦ hMinusHalfDivModeNormSq_nonneg (deg i) (g₁ i) (g₂ i))
    hmode (hsum.mul_left (M ^ 2))

/-- Mode-wise multiplier bound for the full-series Parseval $H^{-1/2}(\mathrm{Div}; \partial B_2)$
squared norm (guarded by summability of the input mode series). -/
theorem hMinusHalfDivNormSq_le_of_mode_le {ι : Type*} (deg : ι → ℕ)
    (f₁ f₂ g₁ g₂ : ι → ℂ) (M : ℝ)
    (hsum : Summable fun i ↦ hMinusHalfDivModeNormSq (deg i) (f₁ i) (f₂ i))
    (hmode : ∀ i, hMinusHalfDivModeNormSq (deg i) (g₁ i) (g₂ i) ≤
      M ^ 2 * hMinusHalfDivModeNormSq (deg i) (f₁ i) (f₂ i)) :
    hMinusHalfDivNormSq deg g₁ g₂ ≤ M ^ 2 * hMinusHalfDivNormSq deg f₁ f₂ := by
  rw [hMinusHalfDivNormSq, hMinusHalfDivNormSq, ← tsum_mul_left]
  exact (summable_hMinusHalfDivModeNormSq_of_mode_le deg f₁ f₂ g₁ g₂ M hsum hmode).tsum_le_tsum
    hmode (hsum.mul_left (M ^ 2))

end HMinusHalfDivNorm

end Electromagnetism
