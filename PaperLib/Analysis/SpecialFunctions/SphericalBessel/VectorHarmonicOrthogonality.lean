module

public import PaperLib.Analysis.SpecialFunctions.SphericalBessel.VectorHarmonics
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SolidHarmonics
public import Mathlib.Geometry.Euclidean.Volume.Measure

import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Vector Spherical Harmonic Polar Bridge and $L^2(\mathbb{S}^2)$ Orthonormality

Constructs the canonical solid-harmonic realization `Electromagnetism.sphericalAngularHarmonic` of
`Electromagnetism.AngularHarmonic` from `SphericalHarmonic.solidHarmonicPoly3D`, establishes its
colatitude-azimuth spherical triad formulas on $\mathbb{R}^3 \setminus \{0\}$, and proves full
Kronecker-delta $L^2(\mathbb{S}^2)$ orthonormality of $(U_l^m, V_l^m, Y_l^m \hat{x})$ via the
Gauss--Green divergence theorem on $B(0, 1) \subset \mathbb{R}^3$.

## Main declarations
* Spherical triad: `Electromagnetism.sphericalUnitR`, `Electromagnetism.sphericalUnitTheta`,
  `Electromagnetism.sphericalUnitPhi`, `Electromagnetism.vec3C_eq_sphericalTriad`.
* Solid-harmonic `AngularHarmonic` and polar bridges: `Electromagnetism.solidHarmonicEval`,
  `Electromagnetism.sphericalAngularHarmonic`,
  `Electromagnetism.isAngularHarmonic_sphericalAngularHarmonic`,
  `Electromagnetism.sphericalAngularHarmonic_eval_polar`,
  `Electromagnetism.sphericalAngularHarmonic_surfGrad_polar`.
* Vector $L^2(\mathbb{S}^2)$ orthonormality: `Electromagnetism.vectorSphericalInner`,
  `Electromagnetism.vectorSphericalInner_radialHarmonicVec`,
  `Electromagnetism.vectorSphericalInner_vectorHarmonicU`,
  `Electromagnetism.vectorSphericalInner_vectorHarmonicV`,
  `Electromagnetism.vectorSphericalInner_vectorHarmonicU_vectorHarmonicV`.
-/

public section
noncomputable section

open Filter Matrix Metric Set SphericalHarmonic
open Real (sin cos)
open MeasureTheory (Integrable IntegrableOn IsFiniteMeasure volume integral_congr_ae
  integral_const_mul integral_add integral_sub integral_zero setIntegral_congr_fun)
open scoped ContDiff MeasureTheory Real Topology

namespace Electromagnetism

/-! ### 1. Spherical Coordinate Unit Triad -/

/-- Radial unit vector $(\sin\theta \cos\varphi, \sin\theta \sin\varphi, \cos\theta)^T$. -/
def sphericalUnitR (θ φ : ℝ) : Vec3R := ![sin θ * cos φ, sin θ * sin φ, cos θ]

/-- Colatitude unit vector $(\cos\theta \cos\varphi, \cos\theta \sin\varphi, -\sin\theta)^T$. -/
def sphericalUnitTheta (θ φ : ℝ) : Vec3R := ![cos θ * cos φ, cos θ * sin φ, -sin θ]

/-- Azimuthal unit vector $\hat{e}_r \times \hat{e}_\theta = (-\sin\varphi, \cos\varphi, 0)^T$. -/
def sphericalUnitPhi (θ φ : ℝ) : Vec3R := sphericalUnitR θ φ ⨯₃ sphericalUnitTheta θ φ

lemma sphericalUnitR_def (θ φ : ℝ) :
    sphericalUnitR θ φ = ![sin θ * cos φ, sin θ * sin φ, cos θ] := by rfl

lemma sphericalUnitTheta_def (θ φ : ℝ) :
    sphericalUnitTheta θ φ = ![cos θ * cos φ, cos θ * sin φ, -sin θ] := by rfl

lemma sphericalUnitPhi_def (θ φ : ℝ) : sphericalUnitPhi θ φ = ![-sin φ, cos φ, 0] := by
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sphericalUnitPhi,
    sphericalUnitR, sphericalUnitTheta, cross_apply, cons_val_zero, cons_val_one, cons_val_two,
    head_cons, tail_cons]
  · linear_combination -sin φ * Real.sin_sq_add_cos_sq θ
  · linear_combination cos φ * Real.sin_sq_add_cos_sq θ
  · ring

@[simp] lemma sphericalUnitR_zero (θ φ : ℝ) : sphericalUnitR θ φ 0 = sin θ * cos φ := by rfl

@[simp] lemma sphericalUnitR_one (θ φ : ℝ) : sphericalUnitR θ φ 1 = sin θ * sin φ := by rfl

@[simp] lemma sphericalUnitR_two (θ φ : ℝ) : sphericalUnitR θ φ 2 = cos θ := by rfl

@[simp] lemma sphericalUnitTheta_zero (θ φ : ℝ) : sphericalUnitTheta θ φ 0 = cos θ * cos φ := by rfl

@[simp] lemma sphericalUnitTheta_one (θ φ : ℝ) : sphericalUnitTheta θ φ 1 = cos θ * sin φ := by rfl

@[simp] lemma sphericalUnitTheta_two (θ φ : ℝ) : sphericalUnitTheta θ φ 2 = -sin θ := by rfl

@[simp] lemma sphericalUnitPhi_zero (θ φ : ℝ) : sphericalUnitPhi θ φ 0 = -sin φ := by
  rw [sphericalUnitPhi_def]; rfl

@[simp] lemma sphericalUnitPhi_one (θ φ : ℝ) : sphericalUnitPhi θ φ 1 = cos φ := by
  rw [sphericalUnitPhi_def]; rfl

@[simp] lemma sphericalUnitPhi_two (θ φ : ℝ) : sphericalUnitPhi θ φ 2 = 0 := by
  rw [sphericalUnitPhi_def]; rfl

/-- Unit squared norm of the radial spherical basis vector `sphericalUnitR θ φ`. -/
@[simp] theorem normSqR_sphericalUnitR (θ φ : ℝ) : normSqR (sphericalUnitR θ φ) = 1 := by
  rw [normSqR_eq_sum_sq]; simp only [sphericalUnitR_zero, sphericalUnitR_one, sphericalUnitR_two]
  linear_combination sin θ ^ 2 * Real.cos_sq_add_sin_sq φ + Real.sin_sq_add_cos_sq θ

/-- Unit squared norm of the colatitude spherical basis vector `sphericalUnitTheta θ φ`. -/
@[simp] theorem normSqR_sphericalUnitTheta (θ φ : ℝ) : normSqR (sphericalUnitTheta θ φ) = 1 := by
  rw [normSqR_eq_sum_sq]; simp only [sphericalUnitTheta_zero, sphericalUnitTheta_one,
    sphericalUnitTheta_two]
  linear_combination cos θ ^ 2 * Real.cos_sq_add_sin_sq φ + Real.sin_sq_add_cos_sq θ

/-- Unit squared norm of the azimuthal spherical basis vector `sphericalUnitPhi θ φ`. -/
@[simp] theorem normSqR_sphericalUnitPhi (θ φ : ℝ) : normSqR (sphericalUnitPhi θ φ) = 1 := by
  rw [normSqR_eq_sum_sq]; simp only [sphericalUnitPhi_zero, sphericalUnitPhi_one,
    sphericalUnitPhi_two]; linear_combination Real.sin_sq_add_cos_sq φ

/-- Orthogonality of `sphericalUnitR θ φ` and `sphericalUnitTheta θ φ`. -/
@[simp] theorem dot_sphericalUnitR_sphericalUnitTheta (θ φ : ℝ) :
    sphericalUnitR θ φ ⬝ᵥ sphericalUnitTheta θ φ = 0 := by
  simp only [dotProduct, Fin.sum_univ_three, sphericalUnitR_zero, sphericalUnitR_one,
    sphericalUnitR_two, sphericalUnitTheta_zero, sphericalUnitTheta_one, sphericalUnitTheta_two]
  linear_combination sin θ * cos θ * Real.cos_sq_add_sin_sq φ

/-- Orthogonality of `sphericalUnitR θ φ` and `sphericalUnitPhi θ φ`. -/
@[simp] theorem dot_sphericalUnitR_sphericalUnitPhi (θ φ : ℝ) :
    sphericalUnitR θ φ ⬝ᵥ sphericalUnitPhi θ φ = 0 := by
  simp only [dotProduct, Fin.sum_univ_three, sphericalUnitR_zero, sphericalUnitR_one,
    sphericalUnitR_two, sphericalUnitPhi_zero, sphericalUnitPhi_one, sphericalUnitPhi_two]; ring

/-- Orthogonality of `sphericalUnitTheta θ φ` and `sphericalUnitPhi θ φ`. -/
@[simp] theorem dot_sphericalUnitTheta_sphericalUnitPhi (θ φ : ℝ) :
    sphericalUnitTheta θ φ ⬝ᵥ sphericalUnitPhi θ φ = 0 := by
  simp only [dotProduct, Fin.sum_univ_three, sphericalUnitTheta_zero, sphericalUnitTheta_one,
    sphericalUnitTheta_two, sphericalUnitPhi_zero, sphericalUnitPhi_one, sphericalUnitPhi_two]; ring

/-- Unit radial normal of `r • sphericalUnitR θ φ` for $r > 0$. -/
theorem unitRadialNormal_smul_sphericalUnitR {r : ℝ} (hr : 0 < r) (θ φ : ℝ) :
    unitRadialNormal (r • sphericalUnitR θ φ) = sphericalUnitR θ φ := by
  rw [unitRadialNormal_smul_pos hr, unitRadialNormal_def, euclidNormR_def, normSqR_sphericalUnitR,
    Real.sqrt_one, inv_one, one_smul]

/-- Coordinate representation of `polarPoint3D r θ φ` as $r\,\hat{e}_r(\theta,\varphi)$. -/
theorem ofLp_polarPoint3D (r θ φ : ℝ) : (polarPoint3D r θ φ).ofLp = r • sphericalUnitR θ φ := by
  ext i; fin_cases i <;> simp [mul_assoc]

/-- Right-handed cross product $\hat{e}_r \times \hat{e}_\theta = \hat{e}_\varphi$. -/
@[simp] theorem cross_sphericalUnitR_sphericalUnitTheta (θ φ : ℝ) :
    sphericalUnitR θ φ ⨯₃ sphericalUnitTheta θ φ = sphericalUnitPhi θ φ := by rfl

/-- Right-handed cross product $\hat{e}_r \times \hat{e}_\varphi = -\hat{e}_\theta$. -/
@[simp] theorem cross_sphericalUnitR_sphericalUnitPhi (θ φ : ℝ) :
    sphericalUnitR θ φ ⨯₃ sphericalUnitPhi θ φ = -sphericalUnitTheta θ φ := by
  rw [← cross_sphericalUnitR_sphericalUnitTheta]
  exact crossProduct_self_crossProduct_of_unit_of_ortho
    (by rw [← normSqR_def, normSqR_sphericalUnitR]) (dot_sphericalUnitR_sphericalUnitTheta θ φ)

/-- Right-handed cross product $\hat{e}_\theta \times \hat{e}_\varphi = \hat{e}_r$. -/
@[simp] theorem cross_sphericalUnitTheta_sphericalUnitPhi (θ φ : ℝ) :
    sphericalUnitTheta θ φ ⨯₃ sphericalUnitPhi θ φ = sphericalUnitR θ φ := by
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross_apply,
    cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons, sphericalUnitTheta_zero,
    sphericalUnitTheta_one, sphericalUnitTheta_two, sphericalUnitPhi_zero, sphericalUnitPhi_one,
    sphericalUnitPhi_two, sphericalUnitR_zero, sphericalUnitR_one, sphericalUnitR_two]
  · ring
  · ring
  · linear_combination cos θ * Real.cos_sq_add_sin_sq φ

/-- Orthogonal expansion of any complex vector $v \in \mathbb{C}^3$ in the spherical triad. -/
theorem vec3C_eq_sphericalTriad (θ φ : ℝ) (v : Vec3C) :
    v = (realToComplexVec (sphericalUnitR θ φ) ⬝ᵥ v) • realToComplexVec (sphericalUnitR θ φ) +
      (realToComplexVec (sphericalUnitTheta θ φ) ⬝ᵥ v) •
        realToComplexVec (sphericalUnitTheta θ φ) +
      (realToComplexVec (sphericalUnitPhi θ φ) ⬝ᵥ v) •
        realToComplexVec (sphericalUnitPhi θ φ) := by
  have hcφ : (cos φ : ℂ) ^ 2 + (sin φ : ℂ) ^ 2 = 1 := mod_cast Real.cos_sq_add_sin_sq φ
  have hcθ : (sin θ : ℂ) ^ 2 + (cos θ : ℂ) ^ 2 = 1 := mod_cast Real.sin_sq_add_cos_sq θ
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, dotProduct, Fin.sum_univ_three, realToComplexVec_apply,
    sphericalUnitR_zero, sphericalUnitR_one, sphericalUnitR_two, sphericalUnitTheta_zero,
    sphericalUnitTheta_one, sphericalUnitTheta_two, sphericalUnitPhi_zero, sphericalUnitPhi_one,
    sphericalUnitPhi_two, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_zero]
  · linear_combination -v 0 * ((cos φ : ℂ) ^ 2 * hcθ + hcφ) -
      v 1 * (sin φ : ℂ) * (cos φ : ℂ) * hcθ
  · linear_combination -v 1 * ((sin φ : ℂ) ^ 2 * hcθ + hcφ) -
      v 0 * (sin φ : ℂ) * (cos φ : ℂ) * hcθ
  · linear_combination -v 2 * hcθ

/-! ### 2. Canonical Solid-Harmonic `AngularHarmonic` -/

private lemma contDiff_mvPolyEvalC (p : MvPolynomial (Fin 3) ℂ) :
    ContDiff ℝ ⊤ (fun x : Vec3R ↦ MvPolynomial.eval (realToComplexVec x) p) := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp only [MvPolynomial.eval_C]; exact contDiff_const
  | add _ _ hp hq => simp only [map_add]; exact hp.add hq
  | mul_X _ j hp =>
    simp only [map_mul, MvPolynomial.eval_X, realToComplexVec_apply]
    exact hp.mul (Complex.ofRealCLM.contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).contDiff)

private lemma hasFDerivAt_mvPolyEvalC (p : MvPolynomial (Fin 3) ℂ) (x : Vec3R) :
    HasFDerivAt (fun y : Vec3R ↦ MvPolynomial.eval (realToComplexVec y) p)
      (∑ i : Fin 3, MvPolynomial.eval (realToComplexVec x) (MvPolynomial.pderiv i p) •
        (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i)))
      x := by
  let d (i : Fin 3) : Vec3R →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero, zero_smul,
      Finset.sum_const_zero] using hasFDerivAt_const a x
  | add _ _ hp hq => simp only [map_add]; exact (hp.add hq).congr_fderiv (by
      ext; simp [add_mul, Finset.sum_add_distrib])
  | mul_X _ j hp =>
    have hX : HasFDerivAt (fun y : Vec3R ↦ (y j : ℂ)) (d j) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt
    simp only [map_mul, MvPolynomial.eval_X, realToComplexVec_apply]
    refine (hp.mul hX).congr_fderiv ?_; ext v
    simp only [d, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, smul_eq_mul,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul,
      MvPolynomial.eval_X, realToComplexVec_apply, Fin.sum_univ_three]
    fin_cases j <;> simp <;> ring

private lemma partialDerivC_mvPolyEvalC (p : MvPolynomial (Fin 3) ℂ) (i : Fin 3) (x : Vec3R) :
    partialDerivC i (fun y ↦ MvPolynomial.eval (realToComplexVec y) p) x =
      MvPolynomial.eval (realToComplexVec x) (MvPolynomial.pderiv i p) := by
  rw [partialDerivC_def, (hasFDerivAt_mvPolyEvalC p x).fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, stdBasisR_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i] <;> simp (contextual := true)

private lemma solidHarmonicPoly3D_homog (l : ℕ) (m : ℤ) :
    (solidHarmonicPoly3D l m).IsHomogeneous l :=
  (mem_complexHarmonicHomog3D_iff.mp (solidHarmonicPoly3D_mem_complexHarmonicHomog3D l m)).1

/-- Cartesian evaluation $\Phi_l^m(x) = r^l Y_l^m(\hat{x})$ of `solidHarmonicPoly3D`. -/
def solidHarmonicEval (l : ℕ) (m : ℤ) (x : Vec3R) : ℂ :=
  MvPolynomial.eval (realToComplexVec x) (solidHarmonicPoly3D l m)

lemma solidHarmonicEval_def (l : ℕ) (m : ℤ) (x : Vec3R) : solidHarmonicEval l m x =
    MvPolynomial.eval (realToComplexVec x) (solidHarmonicPoly3D l m) := by rfl

/-- Smoothness ($C^\infty$) of `solidHarmonicEval l m` on $\mathbb{R}^3$. -/
theorem contDiff_solidHarmonicEval (l : ℕ) (m : ℤ) : ContDiff ℝ ⊤ (solidHarmonicEval l m) :=
  contDiff_mvPolyEvalC (solidHarmonicPoly3D l m)

/-- Coordinate partial derivatives of `solidHarmonicEval l m` via polynomial derivatives. -/
theorem partialDerivC_solidHarmonicEval (l : ℕ) (m : ℤ) (i : Fin 3) (x : Vec3R) :
    partialDerivC i (solidHarmonicEval l m) x =
      MvPolynomial.eval (realToComplexVec x) (MvPolynomial.pderiv i (solidHarmonicPoly3D l m)) :=
  partialDerivC_mvPolyEvalC (solidHarmonicPoly3D l m) i x

/-- Euler's homogeneous polynomial identity $x \cdot \nabla \Phi_l^m(x) = l \, \Phi_l^m(x)$. -/
theorem dot_grad3DC_solidHarmonicEval (l : ℕ) (m : ℤ) (x : Vec3R) :
    realToComplexVec x ⬝ᵥ grad3DC (solidHarmonicEval l m) x =
      (l : ℂ) * solidHarmonicEval l m x := by
  have heuler := congrArg (MvPolynomial.eval (realToComplexVec x))
    (solidHarmonicPoly3D_homog l m).sum_X_mul_pderiv
  rw [map_sum, map_nsmul, nsmul_eq_mul] at heuler
  simpa only [dotProduct, grad3DC_apply, partialDerivC_solidHarmonicEval, map_mul,
    MvPolynomial.eval_X, solidHarmonicEval_def] using heuler

/-- Harmonicity $\nabla \cdot \nabla \Phi_l^m(x) = 0$ of `solidHarmonicEval l m`. -/
@[simp] theorem div3DC_grad3DC_solidHarmonicEval (l : ℕ) (m : ℤ) (x : Vec3R) :
    div3DC (grad3DC (solidHarmonicEval l m)) x = 0 := by
  have hlap := (mem_complexHarmonicHomog3D_iff.mp
    (solidHarmonicPoly3D_mem_complexHarmonicHomog3D l m)).2
  have hfun (i : Fin 3) : (fun y ↦ grad3DC (solidHarmonicEval l m) y i) = fun y ↦
      MvPolynomial.eval (realToComplexVec y) (MvPolynomial.pderiv i (solidHarmonicPoly3D l m)) :=
    funext (partialDerivC_solidHarmonicEval l m i)
  rw [div3DC_def]; simp_rw [hfun, partialDerivC_mvPolyEvalC]; rw [← map_sum, hlap, map_zero]

/-- Degree-$l$ homogeneity $\Phi_l^m(c x) = c^l \Phi_l^m(x)$ of `solidHarmonicEval l m`. -/
theorem solidHarmonicEval_smul (l : ℕ) (m : ℤ) (c : ℝ) (x : Vec3R) :
    solidHarmonicEval l m (c • x) = (c : ℂ) ^ l * solidHarmonicEval l m x := by
  rw [solidHarmonicEval_def, realToComplexVec_smul, (solidHarmonicPoly3D_homog l m).eval_smul,
    solidHarmonicEval_def]

/-- Degree-$(l-1)$ homogeneity $\nabla \Phi_l^m(c x) = c^{l-1} \nabla \Phi_l^m(x)$. -/
theorem grad3DC_solidHarmonicEval_smul (l : ℕ) (m : ℤ) (c : ℝ) (x : Vec3R) :
    grad3DC (solidHarmonicEval l m) (c • x) =
      (c : ℂ) ^ (l - 1) • grad3DC (solidHarmonicEval l m) x := by
  ext i; rw [grad3DC_apply, Pi.smul_apply, grad3DC_apply, partialDerivC_solidHarmonicEval,
    partialDerivC_solidHarmonicEval, realToComplexVec_smul,
    (solidHarmonicPoly3D_homog l m).pderiv.eval_smul, smul_eq_mul]

/-- Canonical solid-harmonic realization of `AngularHarmonic` of degree $l$ and order $m$. -/
def sphericalAngularHarmonic (l : ℕ) (m : ℤ) : AngularHarmonic :=
  ⟨l, m, fun x ↦ solidHarmonicEval l m (unitRadialNormal x),
    fun x ↦ if x = 0 then 0 else grad3DC (solidHarmonicEval l m) (unitRadialNormal x) -
      ((l : ℂ) * solidHarmonicEval l m (unitRadialNormal x)) •
        realToComplexVec (unitRadialNormal x)⟩

@[simp, grind =] lemma sphericalAngularHarmonic_degree (l : ℕ) (m : ℤ) :
    (sphericalAngularHarmonic l m).degree = l := by rfl

@[simp, grind =] lemma sphericalAngularHarmonic_order (l : ℕ) (m : ℤ) :
    (sphericalAngularHarmonic l m).order = m := by rfl

@[simp, grind =] lemma sphericalAngularHarmonic_eval (l : ℕ) (m : ℤ) (x : Vec3R) :
    (sphericalAngularHarmonic l m).eval x = solidHarmonicEval l m (unitRadialNormal x) := by rfl

lemma sphericalAngularHarmonic_surfGrad (l : ℕ) (m : ℤ) (x : Vec3R) :
    (sphericalAngularHarmonic l m).surfGrad x = if x = 0 then 0
      else grad3DC (solidHarmonicEval l m) (unitRadialNormal x) -
        ((l : ℂ) * solidHarmonicEval l m (unitRadialNormal x)) •
          realToComplexVec (unitRadialNormal x) := by rfl

lemma sphericalAngularHarmonic_surfGrad_of_ne_zero (l : ℕ) (m : ℤ) {x : Vec3R} (hx : x ≠ 0) :
    (sphericalAngularHarmonic l m).surfGrad x =
      grad3DC (solidHarmonicEval l m) (unitRadialNormal x) -
        ((l : ℂ) * solidHarmonicEval l m (unitRadialNormal x)) •
          realToComplexVec (unitRadialNormal x) := by simp [sphericalAngularHarmonic_surfGrad, hx]

/-- At degree $l = 0$, the surface gradient $\mathrm{Grad}\,Y_0^m$ vanishes identically. -/
@[simp] theorem sphericalAngularHarmonic_surfGrad_zero_degree (m : ℤ) (x : Vec3R) :
    (sphericalAngularHarmonic 0 m).surfGrad x = 0 := by
  let c := solidHarmonicEval 0 m 0
  have hc : solidHarmonicEval 0 m = fun _ ↦ c :=
    funext fun y ↦ by simpa [c] using (solidHarmonicEval_smul 0 m 0 y).symm
  have hg (y : Vec3R) : grad3DC (solidHarmonicEval 0 m) y = 0 := by
    ext i; rw [grad3DC_apply, partialDerivC_def, hc]; simp
  by_cases hx : x = 0 <;> simp [sphericalAngularHarmonic_surfGrad, hx, hg]

/-- Tangentiality $\hat{x} \cdot \mathrm{Grad}\, Y_l^m(\hat{x}) = 0$ of the surface gradient. -/
@[simp] theorem dot_unitRadialNormal_sphericalAngularHarmonic_surfGrad (l : ℕ) (m : ℤ)
    (x : Vec3R) : realToComplexVec (unitRadialNormal x) ⬝ᵥ
      (sphericalAngularHarmonic l m).surfGrad x = 0 := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [sphericalAngularHarmonic_surfGrad_of_ne_zero l m hx, dotProduct_sub, dotProduct_smul,
      dot_grad3DC_solidHarmonicEval, realToComplexVec_dotProduct, ← normSqR_def,
      normSqR_unitRadialNormal hx, Complex.ofReal_one, smul_eq_mul, mul_one, sub_self]

/-- For $1 \le l$, $|m| \le l$, `sphericalAngularHarmonic l m` satisfies `IsAngularHarmonic`. -/
theorem isAngularHarmonic_sphericalAngularHarmonic {l : ℕ} {m : ℤ} (hl : 1 ≤ l)
    (hm : m.natAbs ≤ l) : IsAngularHarmonic (sphericalAngularHarmonic l m) := by
  refine ⟨hl, hm, fun x _ ↦ dot_unitRadialNormal_sphericalAngularHarmonic_surfGrad l m x,
    fun c hc x ↦ ⟨by simp [unitRadialNormal_smul_pos hc x], ?_⟩⟩
  by_cases hx : x = 0 <;> simp [sphericalAngularHarmonic_surfGrad, hx,
    unitRadialNormal_smul_pos hc, hc.ne']

private lemma solidHarmonicEval_sphericalUnitR (l : ℕ) (m : ℤ) {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi)
    (φ : ℝ) : solidHarmonicEval l m (sphericalUnitR θ φ) = sphericalHarmonic l m φ θ := by
  rw [solidHarmonicEval_def, show sphericalUnitR θ φ = (polarPoint3D 1 θ φ).ofLp by
    rw [ofLp_polarPoint3D, one_smul], realToComplexVec_def]
  simpa using eval_solidHarmonicPoly3D_polarPoint3D l m 1 hθ φ

/-- Polar evaluation of `sphericalAngularHarmonic` for $r > 0$ and $\theta \in [0,\pi]$. -/
theorem sphericalAngularHarmonic_eval_polar (l : ℕ) (m : ℤ) {r : ℝ} (hr : 0 < r) {θ : ℝ}
    (hθ : θ ∈ Icc 0 Real.pi) (φ : ℝ) :
    (sphericalAngularHarmonic l m).eval (r • sphericalUnitR θ φ) = sphericalHarmonic l m φ θ := by
  rw [sphericalAngularHarmonic_eval, unitRadialNormal_smul_sphericalUnitR hr,
    solidHarmonicEval_sphericalUnitR l m hθ φ]

private lemma hasDerivAt_vec3R {γ : ℝ → Vec3R} {γ' : Vec3R} {t₀ : ℝ}
    (h : ∀ i : Fin 3, HasDerivAt (fun t ↦ γ t i) (γ' i) t₀) : HasDerivAt γ γ' t₀ :=
  (hasFDerivAt_pi.mpr fun i ↦ (h i).hasFDerivAt).hasDerivAt.congr_deriv (by ext i; simp)

/-- Spherical coordinate expansion of `surfGrad` for $r > 0$ and $\theta \in (0, \pi)$. -/
theorem sphericalAngularHarmonic_surfGrad_polar (l : ℕ) (m : ℤ) {r : ℝ} (hr : 0 < r) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) :
    (sphericalAngularHarmonic l m).surfGrad (r • sphericalUnitR θ φ) =
      deriv (fun t ↦ sphericalHarmonic l m φ t) θ • realToComplexVec (sphericalUnitTheta θ φ) +
        ((sin θ : ℂ)⁻¹ * deriv (fun s ↦ sphericalHarmonic l m s θ) φ) •
          realToComplexVec (sphericalUnitPhi θ φ) := by
  have hr_ne : r • sphericalUnitR θ φ ≠ 0 := smul_ne_zero hr.ne' fun h0 ↦ by
    have := normSqR_sphericalUnitR θ φ; rw [h0, normSqR_zero] at this; norm_num at this
  have hchain {γ : ℝ → Vec3R} {γ' : Vec3R} {t₀ : ℝ} (hγ : HasDerivAt γ γ' t₀) :
      HasDerivAt (fun t ↦ solidHarmonicEval l m (γ t))
        (realToComplexVec γ' ⬝ᵥ grad3DC (solidHarmonicEval l m) (γ t₀)) t₀ :=
    ((hasFDerivAt_mvPolyEvalC (solidHarmonicPoly3D l m) _).comp_hasDerivAt _ hγ).congr_deriv <| by
      simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, smul_eq_mul, dotProduct,
        grad3DC_apply, partialDerivC_solidHarmonicEval, realToComplexVec_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have htan {w : Vec3R} (hw : sphericalUnitR θ φ ⬝ᵥ w = 0) :
      realToComplexVec w ⬝ᵥ (sphericalAngularHarmonic l m).surfGrad (r • sphericalUnitR θ φ) =
        realToComplexVec w ⬝ᵥ grad3DC (solidHarmonicEval l m) (sphericalUnitR θ φ) := by
    rw [sphericalAngularHarmonic_surfGrad_of_ne_zero l m hr_ne,
      unitRadialNormal_smul_sphericalUnitR hr, dotProduct_sub, dotProduct_smul,
      realToComplexVec_dotProduct, dotProduct_comm w _, hw, Complex.ofReal_zero, smul_zero,
      sub_zero]
  have hd_theta : HasDerivAt (fun t ↦ sphericalUnitR t φ) (sphericalUnitTheta θ φ) θ :=
    hasDerivAt_vec3R fun i ↦ by fin_cases i; exacts [(Real.hasDerivAt_sin θ).mul_const _,
      (Real.hasDerivAt_sin θ).mul_const _, Real.hasDerivAt_cos θ]
  have hd_phi : HasDerivAt (fun s ↦ sphericalUnitR θ s) (sin θ • sphericalUnitPhi θ φ) φ :=
    hasDerivAt_vec3R fun i ↦ by
      fin_cases i
      · simpa [mul_neg] using (Real.hasDerivAt_cos φ).const_mul (sin θ)
      · simpa using (Real.hasDerivAt_sin φ).const_mul (sin θ)
      · simpa using hasDerivAt_const φ (cos θ)
  have hev_theta : (fun t ↦ solidHarmonicEval l m (sphericalUnitR t φ)) =ᶠ[𝓝 θ]
      fun t ↦ sphericalHarmonic l m φ t := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht using
      solidHarmonicEval_sphericalUnitR l m (Ioo_subset_Icc_self ht) φ
  have hcomp_theta : realToComplexVec (sphericalUnitTheta θ φ) ⬝ᵥ
      (sphericalAngularHarmonic l m).surfGrad (r • sphericalUnitR θ φ) =
      deriv (fun t ↦ sphericalHarmonic l m φ t) θ := by
    rw [htan (dot_sphericalUnitR_sphericalUnitTheta θ φ), ← hev_theta.deriv_eq,
      (hchain hd_theta).deriv]
  have hcomp_phi : realToComplexVec (sphericalUnitPhi θ φ) ⬝ᵥ
      (sphericalAngularHarmonic l m).surfGrad (r • sphericalUnitR θ φ) =
      (sin θ : ℂ)⁻¹ * deriv (fun s ↦ sphericalHarmonic l m s θ) φ := by
    have hd := (hchain hd_phi).deriv
    simp_rw [solidHarmonicEval_sphericalUnitR l m (Ioo_subset_Icc_self hθ)] at hd
    rw [realToComplexVec_smul, smul_dotProduct, smul_eq_mul] at hd
    rw [htan (dot_sphericalUnitR_sphericalUnitPhi θ φ), hd,
      inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_mem_Ioo hθ).ne')]
  have hcomp_r : realToComplexVec (sphericalUnitR θ φ) ⬝ᵥ
      (sphericalAngularHarmonic l m).surfGrad (r • sphericalUnitR θ φ) = 0 := by
    simpa [unitRadialNormal_smul_sphericalUnitR hr] using
      dot_unitRadialNormal_sphericalAngularHarmonic_surfGrad l m (r • sphericalUnitR θ φ)
  conv_lhs => rw [vec3C_eq_sphericalTriad θ φ
    ((sphericalAngularHarmonic l m).surfGrad (r • sphericalUnitR θ φ))]
  rw [hcomp_r, hcomp_theta, hcomp_phi, zero_smul, zero_add]

/-! ### 3. Unit-Sphere Vector $L^2(\mathbb{S}^2)$ Inner Product and Full Orthonormality -/
/-- Unit-sphere vector $L^2(\mathbb{S}^2)$ inner product against `volume.toSphere`. -/
def vectorSphericalInner (F G : Vec3R → Vec3C) : ℂ :=
  ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    hermitianDot (F u.1.ofLp) (G u.1.ofLp) ∂volume.toSphere

lemma vectorSphericalInner_def (F G : Vec3R → Vec3C) :
    vectorSphericalInner F G = ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      hermitianDot (F u.1.ofLp) (G u.1.ofLp) ∂volume.toSphere := by rfl

/-- Left zero identity $\langle 0, G \rangle_{L^2(\mathbb{S}^2)^3} = 0$. -/
@[simp] theorem vectorSphericalInner_zero_left (G : Vec3R → Vec3C) :
    vectorSphericalInner 0 G = 0 := by simp [vectorSphericalInner_def]

/-- Right zero identity $\langle F, 0 \rangle_{L^2(\mathbb{S}^2)^3} = 0$. -/
@[simp] theorem vectorSphericalInner_zero_right (F : Vec3R → Vec3C) :
    vectorSphericalInner F 0 = 0 := by simp [vectorSphericalInner_def]

/-- Conjugate symmetry of `vectorSphericalInner`. -/
theorem vectorSphericalInner_conj_symm (F G : Vec3R → Vec3C) :
    star (vectorSphericalInner F G) = vectorSphericalInner G F := by
  rw [vectorSphericalInner_def, vectorSphericalInner_def]
  simpa only [Complex.star_def, ← integral_conj] using
    integral_congr_ae (Eventually.of_forall fun _ ↦ hermitianDot_conj_symm _ _)

/-- Conjugate linearity of `vectorSphericalInner` in its left argument. -/
theorem vectorSphericalInner_smul_left (c : ℂ) (F G : Vec3R → Vec3C) :
    vectorSphericalInner (fun x ↦ c • F x) G = star c * vectorSphericalInner F G := by
  simp only [vectorSphericalInner_def, hermitianDot_smul_left, integral_const_mul]

/-- Complex linearity of `vectorSphericalInner` in its right argument. -/
theorem vectorSphericalInner_smul_right (c : ℂ) (F G : Vec3R → Vec3C) :
    vectorSphericalInner F (fun x ↦ c • G x) = c * vectorSphericalInner F G := by
  simp only [vectorSphericalInner_def, hermitianDot_smul_right, integral_const_mul]

/-- Left additivity of `vectorSphericalInner` for integrable arguments. -/
theorem vectorSphericalInner_add_left {F₁ F₂ G : Vec3R → Vec3C}
    (h₁ : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      hermitianDot (F₁ u.1.ofLp) (G u.1.ofLp)) volume.toSphere)
    (h₂ : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      hermitianDot (F₂ u.1.ofLp) (G u.1.ofLp)) volume.toSphere) :
    vectorSphericalInner (fun x ↦ F₁ x + F₂ x) G =
      vectorSphericalInner F₁ G + vectorSphericalInner F₂ G := by
  simp only [vectorSphericalInner_def, hermitianDot_add_left]; exact integral_add h₁ h₂

/-- Right additivity of `vectorSphericalInner` for integrable arguments. -/
theorem vectorSphericalInner_add_right {F G₁ G₂ : Vec3R → Vec3C}
    (h₁ : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      hermitianDot (F u.1.ofLp) (G₁ u.1.ofLp)) volume.toSphere)
    (h₂ : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      hermitianDot (F u.1.ofLp) (G₂ u.1.ofLp)) volume.toSphere) :
    vectorSphericalInner F (fun x ↦ G₁ x + G₂ x) =
      vectorSphericalInner F G₁ + vectorSphericalInner F G₂ := by
  simp only [vectorSphericalInner_def, hermitianDot_add_right]; exact integral_add h₁ h₂

/-- Colatitude-azimuth integral representation of `vectorSphericalInner`. -/
theorem vectorSphericalInner_eq_polarIntegral {F G : Vec3R → Vec3C}
    (hFG : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      hermitianDot (F u.1.ofLp) (G u.1.ofLp)) volume.toSphere) :
    vectorSphericalInner F G = ∫ θ in (0 : ℝ)..Real.pi, (∫ φ in (0 : ℝ)..(2 * Real.pi),
      hermitianDot (F (sphericalUnitR θ φ)) (G (sphericalUnitR θ φ))) * (sin θ : ℂ) := by
  rw [vectorSphericalInner_def, integral_unitSphere3D hFG]
  simp_rw [coe_colatSpherePoint, ofLp_polarPoint3D, one_smul]

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev UnitSphere3 := sphere (0 : E3) 1

private lemma normSqR_ofLp_unitSphere (u : UnitSphere3) : normSqR u.1.ofLp = 1 := by
  have hsq : normSqR u.1.ofLp = ‖u.1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, normSqR_eq_sum_sq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hsq, mem_sphere_zero_iff_norm.mp u.2, one_pow]

private lemma unitRadialNormal_ofLp_sphere (u : UnitSphere3) :
    unitRadialNormal u.1.ofLp = u.1.ofLp := by
  rw [unitRadialNormal_def, euclidNormR_def, normSqR_ofLp_unitSphere u, Real.sqrt_one, inv_one,
    one_smul]

private lemma ofLp_ne_zero_of_mem_unitSphere (u : UnitSphere3) : u.1.ofLp ≠ 0 := fun h0 ↦ by
  have hn := normSqR_ofLp_unitSphere u; rw [h0, normSqR_zero] at hn; exact zero_ne_one hn

/-- Rescaled sphere integral identity on $\partial B(0, r_0)$ ($r_0 > 0$) for radially invariant
fields on $\mathbb{S}^2$. -/
theorem integral_sphere_hermitianDot_eq_sq_mul_vectorSphericalInner
    {F G : Vec3R → Vec3C} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hF : ∀ u : Vec3R, normSqR u = 1 → F (r₀ • u) = F u)
    (hG : ∀ u : Vec3R, normSqR u = 1 → G (r₀ • u) = G u) :
    (∫ x in sphere (0 : EuclideanSpace ℝ (Fin 3)) r₀,
        hermitianDot (F x.ofLp) (G x.ofLp) ∂μHE[2]) =
      (r₀ ^ 2 : ℂ) * vectorSphericalInner F G := by
  have hfin : (2 : ℕ) = Module.finrank ℝ E3 - 1 := by rw [finrank_euclideanSpace_fin]
  rw [TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one 2 (0 : E3) hr₀, hfin,
    TauCeti.euclideanHausdorffMeasure_restrict_sphere,
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).integral_map, ← hfin,
    Complex.real_smul, Complex.ofReal_pow, vectorSphericalInner_def]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only; rw [zero_add]; change hermitianDot (F (r₀ • u.1.ofLp)) (G (r₀ • u.1.ofLp)) = _
  rw [hF _ (normSqR_ofLp_unitSphere u), hG _ (normSqR_ofLp_unitSphere u)]

private lemma continuous_unitSphere_ofLp : Continuous (fun u : UnitSphere3 ↦ u.1.ofLp) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp continuous_subtype_val

private lemma integrable_unitSphere_of_continuous {f : UnitSphere3 → ℂ} (hf : Continuous f) :
    Integrable f volume.toSphere := by
  have : IsFiniteMeasure (volume : MeasureTheory.Measure E3).toSphere :=
    ⟨by rw [TauCeti.toSphere_volume_apply_univ]; exact ENNReal.ofReal_lt_top⟩
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma continuous_hermitianDot_comp {X : Type*} [TopologicalSpace X] {A B : X → Vec3C}
    (hA : Continuous A) (hB : Continuous B) : Continuous (fun x ↦ hermitianDot (A x) (B x)) := by
  simp only [hermitianDot_def]; exact continuous_finsetSum _ fun i _ ↦
    (continuous_star.comp ((continuous_apply i).comp hA)).mul ((continuous_apply i).comp hB)

private lemma integrable_star_solidHarmonicEval_mul (l l' : ℕ) (m m' : ℤ) :
    Integrable (fun u : UnitSphere3 ↦
      star (solidHarmonicEval l m u.1.ofLp) * solidHarmonicEval l' m' u.1.ofLp) volume.toSphere :=
  integrable_unitSphere_of_continuous <|
    (continuous_star.comp ((contDiff_solidHarmonicEval l m).continuous.comp
      continuous_unitSphere_ofLp)).mul
      ((contDiff_solidHarmonicEval l' m').continuous.comp continuous_unitSphere_ofLp)

private lemma integral_unitSphere_star_solidHarmonicEval_mul
    {l l' : ℕ} {m m' : ℤ} (hm : |m| ≤ (l : ℤ)) (hm' : |m'| ≤ (l' : ℤ)) :
    (∫ u : UnitSphere3, star (solidHarmonicEval l m u.1.ofLp) *
        solidHarmonicEval l' m' u.1.ofLp ∂volume.toSphere) =
      if (l, m) = (l', m') then 1 else 0 := by
  rw [integral_unitSphere3D (integrable_star_solidHarmonicEval_mul l l' m m')]
  trans sphericalInner (sphericalHarmonic l' m') (sphericalHarmonic l m)
  · rw [sphericalInner_def]; refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le Real.pi_pos.le] at hθ; congr 1
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    simp_rw [coe_colatSpherePoint, ofLp_polarPoint3D, one_smul,
      solidHarmonicEval_sphericalUnitR _ _ hθ φ]; exact mul_comm _ _
  · rw [sphericalInner_sphericalHarmonic hm' hm]
    by_cases heq : (l, m) = (l', m') <;> simp [heq, Ne.symm]

/-- Full Kronecker-delta $L^2(\mathbb{S}^2)$ orthonormality of $Y_l^m(\hat{x}) \hat{x}$. -/
theorem vectorSphericalInner_radialHarmonicVec {l l' : ℕ} {m m' : ℤ}
    (hm : |m| ≤ (l : ℤ)) (hm' : |m'| ≤ (l' : ℤ)) :
    vectorSphericalInner (radialHarmonicVec (sphericalAngularHarmonic l m))
        (radialHarmonicVec (sphericalAngularHarmonic l' m')) =
      if (l, m) = (l', m') then 1 else 0 := by
  rw [vectorSphericalInner_def, ← integral_unitSphere_star_solidHarmonicEval_mul hm hm']
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_); dsimp only
  rw [radialHarmonicVec_def, radialHarmonicVec_def, unitRadialNormal_ofLp_sphere u,
    sphericalAngularHarmonic_eval, sphericalAngularHarmonic_eval, unitRadialNormal_ofLp_sphere u,
    hermitianDot_smul_left, hermitianDot_smul_right, hermitianDot_realToComplexVec_left,
    realToComplexVec_dotProduct, ← normSqR_def, normSqR_ofLp_unitSphere u, Complex.ofReal_one,
    mul_one]

private theorem complex_gaussGreen_unitBall3 {W : Vec3R → Vec3C} (hW : ContDiff ℝ 1 W) :
    IntegrableOn (fun x : E3 ↦ div3DC W x.ofLp) (ball 0 1) volume ∧
      (∫ x in ball (0 : E3) 1, div3DC W x.ofLp) =
        ∫ u : UnitSphere3, realToComplexVec u.1.ofLp ⬝ᵥ W u.1.ofLp ∂volume.toSphere := by
  let e : E3 ≃L[ℝ] Vec3R := EuclideanSpace.equiv (Fin 3) ℝ
  let projC (j : Fin 3) : Vec3C →L[ℝ] ℂ := ContinuousLinearMap.proj j
  have hpart (L : ℂ →L[ℝ] ℝ) :
      IntegrableOn (fun x : E3 ↦ L (div3DC W x.ofLp)) (ball 0 1) volume ∧
        (∫ x in ball (0 : E3) 1, L (div3DC W x.ofLp)) =
          ∫ u : UnitSphere3, L (realToComplexVec u.1.ofLp ⬝ᵥ W u.1.ofLp) ∂volume.toSphere := by
    let W_L : E3 → E3 := fun x ↦ e.symm (fun i ↦ L (W (e x) i))
    have hWL : ContDiff ℝ 1 W_L := e.symm.contDiff.comp <| contDiff_pi.mpr fun i ↦
      L.contDiff.comp <| ((projC i).contDiff.comp hW).comp e.contDiff
    have hdiv : MeasureTheory.fderivDivergence W_L = fun x ↦ L (div3DC W x.ofLp) := by
      ext x; rw [MeasureTheory.fderivDivergence_apply, div3DC_def, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcomp : HasFDerivAt (fun y : E3 ↦ W_L y j)
          ((L.comp (fderiv ℝ (fun v : Vec3R ↦ W v j) (e x))).comp e.toContinuousLinearMap) x :=
        (L.hasFDerivAt.comp (e x)
          (((projC j).contDiff.comp hW).differentiable one_ne_zero (e x)).hasFDerivAt).comp x
          e.hasFDerivAt
      have hej : e (EuclideanSpace.single j 1) = stdBasisR j := by
        ext k; change (EuclideanSpace.single j (1 : ℝ)).ofLp k = stdBasisR j k
        simp [stdBasisR_apply]
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      exact congrArg L (congrArg _ hej)
    obtain ⟨hint, _, hgg⟩ := (MeasureTheory.isGaussGreenBoundaryDomain_iff.mp
      (MeasureTheory.isGaussGreenBoundaryDomain_ball3 0 one_pos)).2.2.2.2.2.2.2 W_L hWL
    rw [hdiv] at hint hgg; refine ⟨hint, hgg.trans ?_⟩
    have hfin : (2 : ℕ) = Module.finrank ℝ E3 - 1 := by rw [finrank_euclideanSpace_fin]
    rw [MeasureTheory.ballGaussGreenBundle3_boundaryMeasure,
      MeasureTheory.Measure.restrict_restrict_of_subset subset_rfl, frontier_ball 0 one_ne_zero,
      hfin, TauCeti.euclideanHausdorffMeasure_restrict_sphere,
      (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).integral_map]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_); dsimp only
    simp only [MeasureTheory.ballGaussGreenBundle3_outwardNormal, sub_zero,
      mem_sphere_zero_iff_norm.mp u.2, inv_one, one_smul, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, dotProduct, realToComplexVec_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Complex.real_smul, L.map_smul, smul_eq_mul]; dsimp only [W_L, e]; rfl
  obtain ⟨hre_int, hre_eq⟩ := hpart Complex.reCLM
  obtain ⟨him_int, him_eq⟩ := hpart Complex.imCLM
  have hint : IntegrableOn (fun x : E3 ↦ div3DC W x.ofLp) (ball 0 1) volume :=
    (hre_int.ofReal.add (him_int.ofReal.mul_const Complex.I)).congr_fun
      (fun _ _ ↦ Complex.re_add_im _) measurableSet_ball
  have hint_bd : Integrable (fun u : UnitSphere3 ↦ realToComplexVec u.1.ofLp ⬝ᵥ W u.1.ofLp)
      volume.toSphere := integrable_unitSphere_of_continuous <| by
    simp_rw [← hermitianDot_realToComplexVec_left]; exact continuous_hermitianDot_comp
      ((continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i)).comp
        continuous_unitSphere_ofLp) (hW.continuous.comp continuous_unitSphere_ofLp)
  refine ⟨hint, Complex.ext ?_ ?_⟩
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint, hre_eq,
      Complex.reCLM.integral_comp_comm hint_bd, Complex.reCLM_apply]
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint, him_eq,
      Complex.imCLM.integral_comp_comm hint_bd, Complex.imCLM_apply]

private lemma partialDerivC_star {f : Vec3R → ℂ} {x : Vec3R} (hf : DifferentiableAt ℝ f x)
    (i : Fin 3) : partialDerivC i (fun y ↦ star (f y)) x = star (partialDerivC i f x) := by
  have hcomp : HasFDerivAt (fun y ↦ Complex.conjCLE (f y))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f x)) x :=
    Complex.conjCLE.hasFDerivAt.comp x hf.hasFDerivAt
  change fderiv ℝ (fun y ↦ Complex.conjCLE (f y)) x (stdBasisR i) = _; rw [hcomp.fderiv]; rfl

private lemma div3DC_smul_field {φ : Vec3R → ℂ} {u : Vec3R → Vec3C} {x : Vec3R}
    (hφ : DifferentiableAt ℝ φ x) (hu : DifferentiableAt ℝ u x) :
    div3DC (fun y ↦ φ y • u y) x = grad3DC φ x ⬝ᵥ u x + φ x * div3DC u x := by
  rw [div3DC_def, div3DC_def, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hui : DifferentiableAt ℝ (fun y ↦ u y i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) i).differentiableAt.comp x hu
  simpa only [Pi.smul_apply, smul_eq_mul, grad3DC_apply] using partialDerivC_smul_field hφ hui i

private lemma contDiff_grad3DC_solidHarmonicEval (l : ℕ) (m : ℤ) :
    ContDiff ℝ ⊤ (grad3DC (solidHarmonicEval l m)) :=
  contDiff_pi.mpr fun i ↦ by
    have hfun : (fun x ↦ grad3DC (solidHarmonicEval l m) x i) = fun x ↦
        MvPolynomial.eval (realToComplexVec x)
          (MvPolynomial.pderiv i (solidHarmonicPoly3D l m)) :=
      funext (partialDerivC_solidHarmonicEval l m i)
    rw [hfun]; exact contDiff_mvPolyEvalC _

private lemma grad3DC_star_solidHarmonicEval (l : ℕ) (m : ℤ) :
    grad3DC (fun y ↦ star (solidHarmonicEval l m y)) =
      fun x i ↦ star (grad3DC (solidHarmonicEval l m) x i) :=
  funext fun x ↦ funext fun i ↦
    partialDerivC_star ((contDiff_solidHarmonicEval l m).differentiable (by simp) x) i

private lemma integral_Ioo_zero_one_pow (n : ℕ) :
    (∫ s in Ioo (0 : ℝ) 1, s ^ n) = 1 / ((n : ℝ) + 1) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow]; simp

/-- Full Kronecker-delta $L^2(\mathbb{S}^2)$ orthonormality of $U_l^m$ for $1 \le l, l'$ and
$|m| \le l$, $|m'| \le l'$. -/
theorem vectorSphericalInner_vectorHarmonicU {l l' : ℕ} {m m' : ℤ}
    (hl : 1 ≤ l) (hm : m.natAbs ≤ l) (hl' : 1 ≤ l') (hm' : m'.natAbs ≤ l') :
    vectorSphericalInner (vectorHarmonicU (sphericalAngularHarmonic l m))
        (vectorHarmonicU (sphericalAngularHarmonic l' m')) =
      if (l, m) = (l', m') then 1 else 0 := by
  let σ := (volume : MeasureTheory.Measure E3).toSphere
  have hmZ : |m| ≤ (l : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  have hmZ' : |m'| ≤ (l' : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  have hφs : ContDiff ℝ ⊤ (fun y ↦ star (solidHarmonicEval l m y)) :=
    Complex.conjCLE.contDiff.comp (contDiff_solidHarmonicEval l m)
  let W : Vec3R → Vec3C := fun x ↦
    star (solidHarmonicEval l m x) • grad3DC (solidHarmonicEval l' m') x
  have hdivW (x : Vec3R) : div3DC W x =
      hermitianDot (grad3DC (solidHarmonicEval l m) x) (grad3DC (solidHarmonicEval l' m') x) := by
    change div3DC (fun y ↦ star (solidHarmonicEval l m y) • grad3DC (solidHarmonicEval l' m') y)
      x = _
    rw [div3DC_smul_field (hφs.differentiable (by simp) x)
      ((contDiff_grad3DC_solidHarmonicEval l' m').differentiable (by simp) x),
      div3DC_grad3DC_solidHarmonicEval, mul_zero, add_zero, grad3DC_star_solidHarmonicEval,
      dotProduct, hermitianDot_def]
  obtain ⟨hint_ball, hgg⟩ := complex_gaussGreen_unitBall3 (W := W)
    ((hφs.smul (contDiff_grad3DC_solidHarmonicEval l' m')).of_le (by simp))
  simp_rw [show ∀ u : UnitSphere3, realToComplexVec u.1.ofLp ⬝ᵥ W u.1.ofLp =
    (l' : ℂ) * (star (solidHarmonicEval l m u.1.ofLp) * solidHarmonicEval l' m' u.1.ofLp) from
    fun _ ↦ by rw [dotProduct_smul, dot_grad3DC_solidHarmonicEval, smul_eq_mul]; ring] at hgg
  rw [integral_const_mul, integral_unitSphere_star_solidHarmonicEval_mul hmZ hmZ',
    TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint_ball, finrank_euclideanSpace_fin] at hgg
  let g_grad : UnitSphere3 → ℂ := fun u ↦
    hermitianDot (grad3DC (solidHarmonicEval l m) u.1.ofLp)
      (grad3DC (solidHarmonicEval l' m') u.1.ofLp)
  have hslice (s : ℝ) (_ : s ∈ Ioo (0 : ℝ) 1) :
      (s ^ (3 - 1) • ∫ u : UnitSphere3, div3DC W (s • u.1).ofLp ∂σ) =
        ((s ^ (l + l') : ℝ) • ∫ u : UnitSphere3, g_grad u ∂σ) := by
    have hpt (u : UnitSphere3) :
        div3DC W (s • u.1).ofLp = ((s : ℂ) ^ ((l - 1) + (l' - 1))) * g_grad u := by
      change div3DC W (s • u.1.ofLp) = _
      rw [hdivW, grad3DC_solidHarmonicEval_smul, grad3DC_solidHarmonicEval_smul,
        hermitianDot_smul_left, hermitianDot_smul_right, ← Complex.ofReal_pow, Complex.star_def,
        Complex.conj_ofReal, Complex.ofReal_pow, ← mul_assoc, ← pow_add]
    simp_rw [hpt, integral_const_mul, Complex.real_smul, Complex.ofReal_pow, ← mul_assoc,
      ← pow_add, show 3 - 1 + (l - 1 + (l' - 1)) = l + l' by omega]
  rw [setIntegral_congr_fun measurableSet_Ioo hslice, integral_smul_const,
    integral_Ioo_zero_one_pow, Complex.real_smul, one_div] at hgg
  have hden_ne : (((l + l' : ℕ) : ℝ) + 1 : ℂ) ≠ 0 :=
    mod_cast (by positivity : ((l + l' : ℕ) : ℝ) + 1 ≠ 0)
  push_cast at hgg hden_ne
  rw [inv_mul_eq_iff_eq_mul₀ hden_ne, ← mul_assoc] at hgg
  let f_rad : UnitSphere3 → ℂ := fun u ↦ ((l : ℂ) * (l' : ℂ)) *
    (star (solidHarmonicEval l m u.1.ofLp) * solidHarmonicEval l' m' u.1.ofLp)
  have hf_eq : (fun u : UnitSphere3 ↦
        hermitianDot ((sphericalAngularHarmonic l m).surfGrad u.1.ofLp)
          ((sphericalAngularHarmonic l' m').surfGrad u.1.ofLp)) =
      fun u ↦ g_grad u - f_rad u := funext fun u ↦ by
    have hortho (a : ℕ) (b : ℤ) :
        realToComplexVec u.1.ofLp ⬝ᵥ (sphericalAngularHarmonic a b).surfGrad u.1.ofLp = 0 := by
      simpa [unitRadialNormal_ofLp_sphere u] using
        dot_unitRadialNormal_sphericalAngularHarmonic_surfGrad a b u.1.ofLp
    have hg (a : ℕ) (b : ℤ) : grad3DC (solidHarmonicEval a b) u.1.ofLp =
        (sphericalAngularHarmonic a b).surfGrad u.1.ofLp +
          ((a : ℂ) * solidHarmonicEval a b u.1.ofLp) • realToComplexVec u.1.ofLp := by
      rw [sphericalAngularHarmonic_surfGrad_of_ne_zero a b (ofLp_ne_zero_of_mem_unitSphere u),
        unitRadialNormal_ofLp_sphere u, sub_add_cancel]
    dsimp only [g_grad, f_rad]
    rw [hg l m, hg l' m', hermitianDot_add_left, hermitianDot_add_right, hermitianDot_add_right,
      hermitianDot_smul_right, hermitianDot_realToComplexVec_right, hortho l m, star_zero,
      mul_zero, add_zero, hermitianDot_smul_left, hermitianDot_realToComplexVec_left,
      hortho l' m', mul_zero, zero_add, hermitianDot_smul_left, hermitianDot_smul_right,
      hermitianDot_realToComplexVec_left, realToComplexVec_dotProduct, ← normSqR_def,
      normSqR_ofLp_unitSphere u, Complex.ofReal_one, mul_one, star_mul', star_natCast]; ring
  have hint_grad : Integrable g_grad σ := integrable_unitSphere_of_continuous <|
    continuous_hermitianDot_comp
      ((contDiff_grad3DC_solidHarmonicEval l m).continuous.comp continuous_unitSphere_ofLp)
      ((contDiff_grad3DC_solidHarmonicEval l' m').continuous.comp continuous_unitSphere_ofLp)
  have hint_rad : Integrable f_rad σ :=
    (integrable_star_solidHarmonicEval_mul l l' m m').const_mul _
  rw [vectorSphericalInner_def]
  simp_rw [vectorHarmonicU_def, sphericalAngularHarmonic_degree, hermitianDot_smul_left,
    hermitianDot_smul_right, ← mul_assoc]
  rw [integral_const_mul, hf_eq, integral_sub hint_grad hint_rad, hgg, integral_const_mul,
    integral_unitSphere_star_solidHarmonicEval_mul hmZ hmZ']
  split_ifs with heq
  · rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
    have hll_ne : (l : ℂ) * ((l : ℂ) + 1) ≠ 0 := by
      rw [← sq_degreeFactor_cast]; exact pow_ne_zero 2 (degreeFactor_cast_ne_zero hl)
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← _root_.mul_inv_rev, ← sq,
      sq_degreeFactor_cast, show ((l : ℂ) + (l : ℂ) + 1) * (l : ℂ) * 1 - (l : ℂ) * (l : ℂ) * 1 =
        (l : ℂ) * ((l : ℂ) + 1) by ring, inv_mul_cancel₀ hll_ne]
  · ring

private lemma hermitianDot_cross_realToComplexVec_of_unit_of_ortho {ν : Vec3R} {A B : Vec3C}
    (hν : normSqR ν = 1) (hA : realToComplexVec ν ⬝ᵥ A = 0) :
    hermitianDot (realToComplexVec ν ⨯₃ A) (realToComplexVec ν ⨯₃ B) = hermitianDot A B := by
  have hlag : hermitianDot (realToComplexVec ν ⨯₃ A) (realToComplexVec ν ⨯₃ B) =
      (normSqR ν : ℂ) * hermitianDot A B -
        star (realToComplexVec ν ⬝ᵥ A) * (realToComplexVec ν ⬝ᵥ B) := by
    rw [hermitianDot_def, hermitianDot_def, normSqR_eq_sum_sq]
    simp only [dotProduct, Fin.sum_univ_three, cross_apply, cons_val_zero, cons_val_one,
      cons_val_two, head_cons, tail_cons, realToComplexVec_apply, Complex.star_def, map_add,
      map_sub, map_mul, Complex.conj_ofReal, Complex.ofReal_add, Complex.ofReal_pow]; ring
  rw [hlag, hν, hA, Complex.ofReal_one, one_mul, star_zero, zero_mul, sub_zero]

/-- Full Kronecker-delta $L^2(\mathbb{S}^2)$ orthonormality of $V_l^m$ for $1 \le l, l'$ and
$|m| \le l$, $|m'| \le l'$. -/
theorem vectorSphericalInner_vectorHarmonicV {l l' : ℕ} {m m' : ℤ}
    (hl : 1 ≤ l) (hm : m.natAbs ≤ l) (hl' : 1 ≤ l') (hm' : m'.natAbs ≤ l') :
    vectorSphericalInner (vectorHarmonicV (sphericalAngularHarmonic l m))
        (vectorHarmonicV (sphericalAngularHarmonic l' m')) =
      if (l, m) = (l', m') then 1 else 0 := by
  have hM := isAngularHarmonic_sphericalAngularHarmonic hl hm
  rw [← vectorSphericalInner_vectorHarmonicU hl hm hl' hm', vectorSphericalInner_def,
    vectorSphericalInner_def]
  exact integral_congr_ae (Eventually.of_forall fun u ↦
    hermitianDot_cross_realToComplexVec_of_unit_of_ortho
      (normSqR_unitRadialNormal (ofLp_ne_zero_of_mem_unitSphere u))
      (dot_unitRadialNormal_vectorHarmonicU hM (ofLp_ne_zero_of_mem_unitSphere u)))

/-- Mutual $L^2(\mathbb{S}^2)$ orthogonality $\langle U_l^m, V_{l'}^{m'} \rangle = 0$. -/
@[simp] theorem vectorSphericalInner_vectorHarmonicU_vectorHarmonicV
    (l : ℕ) (m : ℤ) (l' : ℕ) (m' : ℤ) :
    vectorSphericalInner (vectorHarmonicU (sphericalAngularHarmonic l m))
      (vectorHarmonicV (sphericalAngularHarmonic l' m')) = 0 := by
  let φ_bar : Vec3R → ℂ := fun y ↦ star (solidHarmonicEval l m y)
  let projC (j : Fin 3) : Vec3C →L[ℝ] ℂ := ContinuousLinearMap.proj j
  have hφ_bar : ContDiff ℝ ⊤ φ_bar :=
    Complex.conjCLE.contDiff.comp (contDiff_solidHarmonicEval l m)
  have hgrad_bar_smooth : ContDiff ℝ ⊤ (grad3DC φ_bar) := by
    rw [grad3DC_star_solidHarmonicEval]; exact contDiff_pi.mpr fun i ↦
      Complex.conjCLE.contDiff.comp ((projC i).contDiff.comp
        (contDiff_grad3DC_solidHarmonicEval l m))
  let U_pot : Vec3R → Vec3C := fun y ↦ solidHarmonicEval l' m' y • grad3DC φ_bar y
  have hU_pot : ContDiff ℝ ⊤ U_pot := (contDiff_solidHarmonicEval l' m').smul hgrad_bar_smooth
  let W : Vec3R → Vec3C := curl3DC U_pot
  have hW_eq (x : Vec3R) : W x = grad3DC (solidHarmonicEval l' m') x ⨯₃ grad3DC φ_bar x := by
    change curl3DC (fun y ↦ solidHarmonicEval l' m' y • grad3DC φ_bar y) x = _
    rw [curl3DC_smul_field ((contDiff_solidHarmonicEval l' m').differentiable (by simp) x)
      (hgrad_bar_smooth.differentiable (by simp) x),
      curl3DC_grad3DC (hφ_bar.contDiffAt.of_le (by simp)), smul_zero, add_zero]
  have hW_smooth : ContDiff ℝ ⊤ W := by
    rw [funext hW_eq]
    have hc (j : Fin 3) : ContDiff ℝ ⊤ fun x ↦ grad3DC (solidHarmonicEval l' m') x j :=
      (projC j).contDiff.comp (contDiff_grad3DC_solidHarmonicEval l' m')
    have hd (j : Fin 3) : ContDiff ℝ ⊤ fun x ↦ grad3DC φ_bar x j :=
      (projC j).contDiff.comp hgrad_bar_smooth
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i <;> dsimp [cross_apply]
    · exact ((hc 1).mul (hd 2)).sub ((hc 2).mul (hd 1))
    · exact ((hc 2).mul (hd 0)).sub ((hc 0).mul (hd 2))
    · exact ((hc 0).mul (hd 1)).sub ((hc 1).mul (hd 0))
  obtain ⟨_, hgg⟩ := complex_gaussGreen_unitBall3 (hW_smooth.of_le (by simp))
  simp_rw [show ∀ x : Vec3R, div3DC W x = 0 from fun _ ↦
    div3DC_curl3DC (hU_pot.contDiffAt.of_le (by simp)), integral_zero] at hgg
  rw [vectorSphericalInner_def]
  simp_rw [vectorHarmonicV_def, vectorHarmonicU_def, sphericalAngularHarmonic_degree,
    unitRadialNormal_ofLp_sphere, LinearMap.map_smul, hermitianDot_smul_left,
    hermitianDot_smul_right, ← mul_assoc]
  rw [integral_const_mul]; refine mul_eq_zero_of_right _ ((integral_congr_ae
    (Eventually.of_forall fun u ↦ ?_)).trans hgg.symm)
  have hx := ofLp_ne_zero_of_mem_unitSphere u
  rw [hW_eq, sphericalAngularHarmonic_surfGrad_of_ne_zero l m hx,
    sphericalAngularHarmonic_surfGrad_of_ne_zero l' m' hx, unitRadialNormal_ofLp_sphere u,
    grad3DC_star_solidHarmonicEval, hermitianDot_def, dotProduct]
  simp only [Fin.sum_univ_three, cross_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    realToComplexVec_apply, cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons,
    Complex.star_def, map_sub, map_mul, Complex.conj_ofReal]; ring

/-- Mutual $L^2(\mathbb{S}^2)$ orthogonality $\langle V_l^m, U_{l'}^{m'} \rangle = 0$. -/
@[simp] theorem vectorSphericalInner_vectorHarmonicV_vectorHarmonicU (l : ℕ) (m : ℤ) (l' : ℕ)
    (m' : ℤ) : vectorSphericalInner (vectorHarmonicV (sphericalAngularHarmonic l m))
      (vectorHarmonicU (sphericalAngularHarmonic l' m')) = 0 := by
  rw [← vectorSphericalInner_conj_symm, vectorSphericalInner_vectorHarmonicU_vectorHarmonicV,
    star_zero]

/-- Mutual $L^2(\mathbb{S}^2)$ orthogonality $\langle U_l^m, Y_{l'}^{m'}\hat{x} \rangle = 0$. -/
@[simp] theorem vectorSphericalInner_vectorHarmonicU_radialHarmonicVec (l : ℕ) (m : ℤ) (l' : ℕ)
    (m' : ℤ) : vectorSphericalInner (vectorHarmonicU (sphericalAngularHarmonic l m))
      (radialHarmonicVec (sphericalAngularHarmonic l' m')) = 0 := by
  simp [vectorSphericalInner_def, vectorHarmonicU_def, radialHarmonicVec_def,
    hermitianDot_smul_right, hermitianDot_realToComplexVec_right]

/-- Mutual $L^2(\mathbb{S}^2)$ orthogonality $\langle Y_l^m\hat{x}, U_{l'}^{m'} \rangle = 0$. -/
@[simp] theorem vectorSphericalInner_radialHarmonicVec_vectorHarmonicU (l : ℕ) (m : ℤ) (l' : ℕ)
    (m' : ℤ) : vectorSphericalInner (radialHarmonicVec (sphericalAngularHarmonic l m))
      (vectorHarmonicU (sphericalAngularHarmonic l' m')) = 0 := by
  rw [← vectorSphericalInner_conj_symm, vectorSphericalInner_vectorHarmonicU_radialHarmonicVec,
    star_zero]

/-- Mutual $L^2(\mathbb{S}^2)$ orthogonality $\langle V_l^m, Y_{l'}^{m'}\hat{x} \rangle = 0$. -/
@[simp] theorem vectorSphericalInner_vectorHarmonicV_radialHarmonicVec (l : ℕ) (m : ℤ) (l' : ℕ)
    (m' : ℤ) : vectorSphericalInner (vectorHarmonicV (sphericalAngularHarmonic l m))
      (radialHarmonicVec (sphericalAngularHarmonic l' m')) = 0 := by
  simp [vectorSphericalInner_def, radialHarmonicVec_def, hermitianDot_smul_right,
    hermitianDot_realToComplexVec_right]

/-- Mutual $L^2(\mathbb{S}^2)$ orthogonality $\langle Y_l^m\hat{x}, V_{l'}^{m'} \rangle = 0$. -/
@[simp] theorem vectorSphericalInner_radialHarmonicVec_vectorHarmonicV (l : ℕ) (m : ℤ) (l' : ℕ)
    (m' : ℤ) : vectorSphericalInner (radialHarmonicVec (sphericalAngularHarmonic l m))
      (vectorHarmonicV (sphericalAngularHarmonic l' m')) = 0 := by
  rw [← vectorSphericalInner_conj_symm, vectorSphericalInner_vectorHarmonicV_radialHarmonicVec,
    star_zero]

/-- At degree $l = 0$, $U_0^m$ vanishes identically on $\mathbb{R}^3$. -/
@[simp] theorem vectorHarmonicU_sphericalAngularHarmonic_zero (m : ℤ) (x : Vec3R) :
    vectorHarmonicU (sphericalAngularHarmonic 0 m) x = 0 := by simp [vectorHarmonicU_def]

/-- Sharpness at $l = 0$: $\langle U_0^m, U_0^{m'} \rangle = 0$ vs radial norm $1$. -/
@[simp] theorem vectorSphericalInner_vectorHarmonicU_zero (m m' : ℤ) :
    vectorSphericalInner (vectorHarmonicU (sphericalAngularHarmonic 0 m))
      (vectorHarmonicU (sphericalAngularHarmonic 0 m')) = 0 := by simp [vectorSphericalInner_def]
end Electromagnetism
end
