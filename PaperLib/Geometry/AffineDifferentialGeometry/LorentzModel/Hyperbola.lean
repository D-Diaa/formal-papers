module

public import PaperLib.Geometry.AffineDifferentialGeometry.HyperbolicSphere.Asymptotics
public import PaperLib.Geometry.AffineDifferentialGeometry.HyperbolicSphere.Basic
public import PaperLib.Geometry.AffineDifferentialGeometry.HyperbolicSphere.DivisibleCone
public import PaperLib.Geometry.AffineDifferentialGeometry.LorentzModel.Cone

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# The $\lambda$-Scaled Planar Hyperbola Family of Hyperbolic Affine Spheres

Explicit formalization under standard Lean axioms of the $\lambda$-scaled planar hyperbola family
`(hyperbolaImm, hyperbolaConormal)` and its unit specialization
`(unitHyperbolaImm, unitHyperbolaConormal)` as complete Blaschke-normalized hyperbolic affine
spheres in `futureLightCone2`, together with quantitative boundary-distance decay, ray-intersection
uniqueness, asymptotic cone uniqueness, and full Legendre duality in
`openDualCone futureLightCone2`.

## Main declarations

- `TauCeti.hyperbolaImm`, `TauCeti.hyperbolaConormal`, `TauCeti.unitHyperbolaImm`,
  `TauCeti.unitHyperbolaConormal`.
- `TauCeti.mvfderiv_hyperbolaImm_apply`, `TauCeti.mvfderiv_hyperbolaConormal_apply`,
  `TauCeti.isHyperbolicAffineSphere_hyperbola`, `TauCeti.isBlaschkeNormalized_hyperbola`.
- `TauCeti.infDist_hyperbolaImm_frontier_le`, `TauCeti.isAsymptoticToCone_unitHyperbola`,
  `TauCeti.existsUnique_pos_ray_unitHyperbola`, `TauCeti.range_hyperbolaImm`,
  `TauCeti.isAsymptoticToCone_hyperbola`, `TauCeti.existsUnique_pos_ray_hyperbola`,
  `TauCeti.hasUniqueAsymptoticSharpCone_hyperbola`,
  `TauCeti.hasLegendreDualInOpenDualCone_hyperbola`.
-/

public section

open Filter Manifold Metric Set Topology
open scoped Bundle ContDiff Manifold

namespace TauCeti

/-! ### The λ-scaled hyperbola family of hyperbolic affine spheres -/

section HyperbolaFamily

private noncomputable def coord0CLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  EuclideanSpace.proj (0 : Fin 1)

private noncomputable def single0CLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

private lemma coord0CLM_single0CLM (t : ℝ) : coord0CLM (single0CLM t) = t := by
  simp [coord0CLM, single0CLM]

private lemma single0CLM_coord0CLM (p : EuclideanSpace ℝ (Fin 1)) :
    single0CLM (coord0CLM p) = p := by ext i; fin_cases i; simp [coord0CLM, single0CLM]

private noncomputable def t0 {p : EuclideanSpace ℝ (Fin 1)} (X : TangentSpace (𝓡 1) p) : ℝ :=
  NormedSpace.fromTangentSpace (𝕜 := ℝ) p X 0

private lemma inner_tangent_line1 {p : EuclideanSpace ℝ (Fin 1)} (X Y : TangentSpace (𝓡 1) p) :
    inner ℝ X Y = t0 X * t0 Y := by
  change inner ℝ (NormedSpace.fromTangentSpace (𝕜 := ℝ) p X)
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p Y) = t0 X * t0 Y
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, t0, mul_comm]

private noncomputable def line1Basis (p : EuclideanSpace ℝ (Fin 1)) :
    OrthonormalBasis (Fin 1) ℝ (TangentSpace (𝓡 1) p) :=
  (EuclideanSpace.basisFun (Fin 1) ℝ).map
    { toLinearEquiv := (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm.toLinearEquiv
      norm_map' := fun v ↦ by
        rw [norm_tangentSpace_vectorSpace]
        exact congrArg norm ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).apply_symm_apply v) }

/-- The `λ`-scaled planar hyperbola immersion
`p ↦ λ^(-3/4) (cosh(√λ p₀), sinh(√λ p₀))` from `EuclideanSpace ℝ (Fin 1)` to `ℝ × ℝ`. -/
@[expose] noncomputable def hyperbolaImm (lam : ℝ) (p : EuclideanSpace ℝ (Fin 1)) : ℝ × ℝ :=
  (lam ^ (-(3 / 4 : ℝ)) * Real.cosh (Real.sqrt lam * p 0),
    lam ^ (-(3 / 4 : ℝ)) * Real.sinh (Real.sqrt lam * p 0))

/-- Definitional unfolding of `hyperbolaImm lam p`. -/
lemma hyperbolaImm_def (lam : ℝ) (p : EuclideanSpace ℝ (Fin 1)) :
    hyperbolaImm lam p =
      (lam ^ (-(3 / 4 : ℝ)) * Real.cosh (Real.sqrt lam * p 0),
        lam ^ (-(3 / 4 : ℝ)) * Real.sinh (Real.sqrt lam * p 0)) := rfl

/-- First coordinate of `hyperbolaImm lam p`. -/
@[simp, grind =] lemma hyperbolaImm_fst (lam : ℝ) (p : EuclideanSpace ℝ (Fin 1)) :
    (hyperbolaImm lam p).1 = lam ^ (-(3 / 4 : ℝ)) * Real.cosh (Real.sqrt lam * p 0) := rfl

/-- Second coordinate of `hyperbolaImm lam p`. -/
@[simp, grind =] lemma hyperbolaImm_snd (lam : ℝ) (p : EuclideanSpace ℝ (Fin 1)) :
    (hyperbolaImm lam p).2 = lam ^ (-(3 / 4 : ℝ)) * Real.sinh (Real.sqrt lam * p 0) := rfl

/-- The conormal curve of `hyperbolaImm lam`, sending
`(t, x) ↦ λ^(-1/4) (t cosh(√λ p₀) - x sinh(√λ p₀))`. -/
@[expose] noncomputable def hyperbolaConormal (lam : ℝ) (p : EuclideanSpace ℝ (Fin 1)) :
    StrongDual ℝ (ℝ × ℝ) :=
  lam ^ (-(1 / 4 : ℝ)) •
    (Real.cosh (Real.sqrt lam * p 0) • ContinuousLinearMap.fst ℝ ℝ ℝ -
      Real.sinh (Real.sqrt lam * p 0) • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Definitional unfolding of `hyperbolaConormal lam p`. -/
lemma hyperbolaConormal_def (lam : ℝ) (p : EuclideanSpace ℝ (Fin 1)) :
    hyperbolaConormal lam p =
      lam ^ (-(1 / 4 : ℝ)) •
        (Real.cosh (Real.sqrt lam * p 0) • ContinuousLinearMap.fst ℝ ℝ ℝ -
          Real.sinh (Real.sqrt lam * p 0) • ContinuousLinearMap.snd ℝ ℝ ℝ) := rfl

/-- Evaluation formula for `hyperbolaConormal lam p w`. -/
@[simp, grind =] lemma hyperbolaConormal_apply (lam : ℝ) (p : EuclideanSpace ℝ (Fin 1))
    (w : ℝ × ℝ) :
    hyperbolaConormal lam p w =
      lam ^ (-(1 / 4 : ℝ)) *
        (w.1 * Real.cosh (Real.sqrt lam * p 0) - w.2 * Real.sinh (Real.sqrt lam * p 0)) := by
  simp only [hyperbolaConormal, smul_apply, sub_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]; ring

/-- The unit hyperbola immersion `hyperbolaImm 1`. -/
@[expose] noncomputable def unitHyperbolaImm (p : EuclideanSpace ℝ (Fin 1)) : ℝ × ℝ :=
  hyperbolaImm 1 p

/-- Definitional unfolding of `unitHyperbolaImm`. -/
lemma unitHyperbolaImm_def : unitHyperbolaImm = hyperbolaImm 1 := rfl

/-- Evaluation formula for `unitHyperbolaImm p`. -/
@[simp, grind =] lemma unitHyperbolaImm_apply (p : EuclideanSpace ℝ (Fin 1)) :
    unitHyperbolaImm p = (Real.cosh (p 0), Real.sinh (p 0)) := by
  simp [unitHyperbolaImm, hyperbolaImm]

/-- The unit hyperbola conormal curve `hyperbolaConormal 1`. -/
@[expose] noncomputable def unitHyperbolaConormal (p : EuclideanSpace ℝ (Fin 1)) :
    StrongDual ℝ (ℝ × ℝ) :=
  hyperbolaConormal 1 p

/-- Definitional unfolding of `unitHyperbolaConormal`. -/
lemma unitHyperbolaConormal_def : unitHyperbolaConormal = hyperbolaConormal 1 := rfl

/-- Evaluation formula for `unitHyperbolaConormal p w`. -/
@[simp, grind =] lemma unitHyperbolaConormal_apply (p : EuclideanSpace ℝ (Fin 1)) (w : ℝ × ℝ) :
    unitHyperbolaConormal p w = w.1 * Real.cosh (p 0) - w.2 * Real.sinh (p 0) := by
  simp [unitHyperbolaConormal]

private lemma rpow_neg34_mul_sqrt {lam : ℝ} (hlam : 0 < lam) :
    lam ^ (-(3 / 4 : ℝ)) * Real.sqrt lam = lam ^ (-(1 / 4 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hlam]; norm_num

private lemma rpow_neg14_mul_sqrt {lam : ℝ} (hlam : 0 < lam) :
    lam ^ (-(1 / 4 : ℝ)) * Real.sqrt lam = lam * lam ^ (-(3 / 4 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hlam, mul_comm lam, ← Real.rpow_add_one hlam.ne']; norm_num

private lemma rpow_prod_one {lam : ℝ} (hlam : 0 < lam) :
    lam ^ (-(1 / 4 : ℝ)) * (lam * lam ^ (-(3 / 4 : ℝ))) = 1 := by
  rw [mul_comm lam, ← Real.rpow_add_one hlam.ne', ← Real.rpow_add hlam]; norm_num

private lemma hasFDerivAt_cosh_scaled (lam : ℝ) (p : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 1) ↦ Real.cosh (Real.sqrt lam * q 0))
      ((Real.sqrt lam * Real.sinh (Real.sqrt lam * p 0)) • coord0CLM) p :=
  ((Real.hasDerivAt_cosh _).comp_hasFDerivAt p
    (Real.sqrt lam • coord0CLM).hasFDerivAt).congr_fderiv (by ext v; simp [coord0CLM]; ring)

private lemma hasFDerivAt_sinh_scaled (lam : ℝ) (p : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 1) ↦ Real.sinh (Real.sqrt lam * q 0))
      ((Real.sqrt lam * Real.cosh (Real.sqrt lam * p 0)) • coord0CLM) p :=
  ((Real.hasDerivAt_sinh _).comp_hasFDerivAt p
    (Real.sqrt lam • coord0CLM).hasFDerivAt).congr_fderiv (by ext v; simp [coord0CLM]; ring)

/-- Explicit differential of `hyperbolaImm lam` for `lam > 0`. -/
lemma mvfderiv_hyperbolaImm_apply {lam : ℝ} (hlam : 0 < lam)
    (p : EuclideanSpace ℝ (Fin 1)) (X : TangentSpace (𝓡 1) p) :
    mvfderiv (𝓡 1) (hyperbolaImm lam) p X =
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p X 0) *
          (lam ^ (-(1 / 4 : ℝ)) * Real.sinh (Real.sqrt lam * p 0)),
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p X 0) *
          (lam ^ (-(1 / 4 : ℝ)) * Real.cosh (Real.sqrt lam * p 0))) := by
  have hd : HasFDerivAt (hyperbolaImm lam)
      (coord0CLM.smulRight (lam ^ (-(1 / 4 : ℝ)) * Real.sinh (Real.sqrt lam * p 0),
        lam ^ (-(1 / 4 : ℝ)) * Real.cosh (Real.sqrt lam * p 0))) p :=
    (((hasFDerivAt_cosh_scaled lam p).const_mul (lam ^ (-(3 / 4 : ℝ)))).prodMk
      ((hasFDerivAt_sinh_scaled lam p).const_mul (lam ^ (-(3 / 4 : ℝ))))).congr_fderiv (by
        ext v <;> simp only [ContinuousLinearMap.prod_apply, smul_apply,
          ContinuousLinearMap.smulRight_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          ← rpow_neg34_mul_sqrt hlam] <;> ring)
  rw [TauCeti.mvfderiv_eq_fderiv_apply, hd.fderiv]; rfl

/-- Explicit differential of `hyperbolaConormal lam` for `lam > 0`. -/
lemma mvfderiv_hyperbolaConormal_apply {lam : ℝ} (hlam : 0 < lam)
    (p : EuclideanSpace ℝ (Fin 1)) (X : TangentSpace (𝓡 1) p) (w : ℝ × ℝ) :
    mvfderiv (𝓡 1) (hyperbolaConormal lam) p X w =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p X 0) * (lam * lam ^ (-(3 / 4 : ℝ))) *
        (w.1 * Real.sinh (Real.sqrt lam * p 0) - w.2 * Real.cosh (Real.sqrt lam * p 0)) := by
  have hd : HasFDerivAt (hyperbolaConormal lam)
      (coord0CLM.smulRight ((lam * lam ^ (-(3 / 4 : ℝ))) •
        (Real.sinh (Real.sqrt lam * p 0) • ContinuousLinearMap.fst ℝ ℝ ℝ -
          Real.cosh (Real.sqrt lam * p 0) • ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
    ((((hasFDerivAt_cosh_scaled lam p).smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).sub
      ((hasFDerivAt_sinh_scaled lam p).smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))).const_smul
      (lam ^ (-(1 / 4 : ℝ)))).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun u ↦ by
        simp only [smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
        linear_combination (coord0CLM v * (Real.sinh (Real.sqrt lam * p 0) * u.1 -
          Real.cosh (Real.sqrt lam * p 0) * u.2)) * rpow_neg14_mul_sqrt hlam)
  rw [TauCeti.mvfderiv_eq_fderiv_apply, hd.fderiv]
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) p X 0) * ((lam * lam ^ (-(3 / 4 : ℝ))) *
    (Real.sinh (Real.sqrt lam * p 0) * w.1 - Real.cosh (Real.sqrt lam * p 0) * w.2)) = _
  ring

private lemma contDiff_hyperbolaImm (lam : ℝ) : ContDiff ℝ ∞ (hyperbolaImm lam) :=
  (contDiff_const.mul (Real.contDiff_cosh.comp (Real.sqrt lam • coord0CLM).contDiff)).prodMk
    (contDiff_const.mul (Real.contDiff_sinh.comp (Real.sqrt lam • coord0CLM).contDiff))

private lemma contDiff_hyperbolaConormal (lam : ℝ) : ContDiff ℝ ∞ (hyperbolaConormal lam) := by
  let A := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let B := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ)
  rw [show hyperbolaConormal lam = fun p ↦ lam ^ (-(1 / 4 : ℝ)) •
      (A (Real.cosh (Real.sqrt lam * p 0)) - B (Real.sinh (Real.sqrt lam * p 0))) from
    funext fun p ↦ ContinuousLinearMap.ext fun w ↦ by simp [hyperbolaConormal, A, B]]
  exact ((A.contDiff.comp (Real.contDiff_cosh.comp (Real.sqrt lam • coord0CLM).contDiff)).sub
    (B.contDiff.comp (Real.contDiff_sinh.comp (Real.sqrt lam • coord0CLM).contDiff))).const_smul _

/-- For every `λ > 0`, `(hyperbolaImm λ, hyperbolaConormal λ, λ)` is a hyperbolic affine sphere
on `(EuclideanSpace ℝ (Fin 1), std)` in `ℝ × ℝ`. -/
theorem isHyperbolicAffineSphere_hyperbola {lam : ℝ} (hlam : 0 < lam) :
    IsHyperbolicAffineSphere 1 (hyperbolaImm lam) (hyperbolaConormal lam) lam := by
  have hb_pos : 0 < lam ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hlam _
  have hab : lam ^ (-(1 / 4 : ℝ)) * (lam * lam ^ (-(3 / 4 : ℝ))) = 1 := rpow_prod_one hlam
  let _ : IsContMDiffRiemannianBundle (𝓡 1) ω (EuclideanSpace ℝ (Fin 1))
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ TangentSpace (𝓡 1) x) :=
    IsContMDiffRiemannianBundle.vectorSpace
  let cov := CovariantDerivative.leviCivitaConnection (𝓡 1) (EuclideanSpace ℝ (Fin 1))
  have hcov_tf : cov.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).mpr
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (𝓡 1))
  have hcov_eq : ∀ {Y : Π x : EuclideanSpace ℝ (Fin 1), TangentSpace (𝓡 1) x},
      CMDiff ∞ (T% Y) → ∀ (p : EuclideanSpace ℝ (Fin 1)) (X : TangentSpace (𝓡 1) p),
      t0 (cov Y p X) = (fderiv ℝ Y p (NormedSpace.fromTangentSpace (𝕜 := ℝ) p X)) 0 := fun hY p X ↦
    congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
      (TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space
        (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp
          (hY.mdifferentiable (by simp) p)) (NormedSpace.fromTangentSpace (𝕜 := ℝ) p X))
  have hgauss : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
      (g dg : EuclideanSpace ℝ (Fin 1) → W)
      (_ : ∀ x, HasFDerivAt g (coord0CLM.smulRight (dg x)) x)
      {Y : Π x : EuclideanSpace ℝ (Fin 1), TangentSpace (𝓡 1) x}, CMDiff ∞ (T% Y) →
      ∀ (p : EuclideanSpace ℝ (Fin 1)) (X : TangentSpace (𝓡 1) p),
      mvfderiv (𝓡 1) (fun q : EuclideanSpace ℝ (Fin 1) ↦ t0 (Y q) • g q) p X =
        t0 (cov Y p X) • g p + (t0 X * t0 (Y p)) • dg p := by
    intro W _ _ g dg hgd Y hY p X
    have hY0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 1) ↦ t0 (Y q))
        (coord0CLM.comp (fderiv ℝ Y p)) p :=
      coord0CLM.hasFDerivAt.comp p (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp
        (hY.mdifferentiable (by simp) p)).hasFDerivAt
    have hd : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 1) ↦ t0 (Y q) • g q)
        (t0 (Y p) • coord0CLM.smulRight (dg p) + (coord0CLM.comp (fderiv ℝ Y p)).smulRight (g p))
        p := hY0.smul (hgd p)
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, hd.fderiv, hcov_eq hY p X]
    change t0 (Y p) • (t0 X • dg p) +
        ((fderiv ℝ Y p (NormedSpace.fromTangentSpace (𝕜 := ℝ) p X)) 0) • g p = _
    rw [add_comm, smul_smul, mul_comm (t0 X)]
  have hnorm : ∀ p : EuclideanSpace ℝ (Fin 1),
      hyperbolaConormal lam p (lam • hyperbolaImm lam p) = 1 := fun p ↦ by
    rw [hyperbolaConormal_apply]
    simp only [Prod.smul_fst, Prod.smul_snd, hyperbolaImm_fst, hyperbolaImm_snd, smul_eq_mul]
    linear_combination (Real.cosh (Real.sqrt lam * p 0) ^ 2 -
      Real.sinh (Real.sqrt lam * p 0) ^ 2) * hab + Real.cosh_sq_sub_sinh_sq (Real.sqrt lam * p 0)
  refine ⟨hlam, (contDiff_hyperbolaImm lam).contMDiff, (contDiff_hyperbolaConormal lam).contMDiff,
    fun p X₁ X₂ h ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).injective (by
      have h2 := congrArg Prod.snd h
      rw [mvfderiv_hyperbolaImm_apply hlam, mvfderiv_hyperbolaImm_apply hlam] at h2
      ext i; fin_cases i; exact mul_right_cancel₀ (mul_pos hb_pos (Real.cosh_pos _)).ne' h2),
    fun p ↦ ?_,
    fun p X ↦ by rw [mvfderiv_hyperbolaImm_apply hlam, hyperbolaConormal_apply]; ring, hnorm,
    fun p X Y ↦ by
      rw [mvfderiv_hyperbolaConormal_apply hlam, mvfderiv_hyperbolaImm_apply hlam,
        inner_tangent_line1]
      dsimp only [t0]
      linear_combination -((NormedSpace.fromTangentSpace (𝕜 := ℝ) p X 0) *
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p Y 0)) * (Real.cosh (Real.sqrt lam * p 0) ^ 2 -
        Real.sinh (Real.sqrt lam * p 0) ^ 2) * hab -
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p X 0) *
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p Y 0)) *
        Real.cosh_sq_sub_sinh_sq (Real.sqrt lam * p 0),
    fun p X ↦ by
      rw [mvfderiv_hyperbolaConormal_apply hlam]
      simp only [Prod.smul_fst, Prod.smul_snd, hyperbolaImm_fst, hyperbolaImm_snd, smul_eq_mul]
      ring,
    cov, cov, inferInstance, inferInstance, hcov_tf, hcov_tf, ?_, ?_, fun p X ↦ by
      rw [show (((cov.difference cov p).flip X).toLinearMap) = 0 by
        ext v; change cov.difference cov p v X = 0
        rw [cov.difference_apply_eq_extend cov p v, sub_self, zero_apply], map_zero]⟩
  · rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]
    refine ⟨fun w ⟨⟨X, hX⟩, hspan⟩ ↦ ?_, fun w _ ↦ ?_⟩
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hspan
      have h0 : hyperbolaConormal lam p (c • (lam • hyperbolaImm lam p)) = 0 := by
        rw [← hX]; change hyperbolaConormal lam p (mvfderiv (𝓡 1) (hyperbolaImm lam) p X) = 0
        rw [mvfderiv_hyperbolaImm_apply hlam, hyperbolaConormal_apply]; ring
      rw [map_smul, hnorm p, smul_eq_mul, mul_one] at h0; simp [h0]
    · let c₁ : ℝ := (w.2 * Real.cosh (Real.sqrt lam * p 0) -
          w.1 * Real.sinh (Real.sqrt lam * p 0)) / lam ^ (-(1 / 4 : ℝ))
      let X₁ : TangentSpace (𝓡 1) p :=
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (single0CLM c₁)
      refine Submodule.mem_sup.mpr ⟨mvfderiv (𝓡 1) (hyperbolaImm lam) p X₁, ⟨X₁, rfl⟩,
        hyperbolaConormal lam p w • (lam • hyperbolaImm lam p),
        Submodule.mem_span_singleton.mpr ⟨_, rfl⟩, ?_⟩
      rw [mvfderiv_hyperbolaImm_apply hlam,
        show NormedSpace.fromTangentSpace (𝕜 := ℝ) p X₁ 0 = c₁ from coord0CLM_single0CLM c₁]
      have hcs := Real.cosh_sq_sub_sinh_sq (Real.sqrt lam * p 0)
      have hc1 : ∀ y : ℝ, c₁ * (lam ^ (-(1 / 4 : ℝ)) * y) =
          (w.2 * Real.cosh (Real.sqrt lam * p 0) - w.1 * Real.sinh (Real.sqrt lam * p 0)) * y :=
        fun y ↦ by dsimp [c₁]; field_simp [hb_pos.ne']
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, hyperbolaImm_fst, smul_eq_mul,
          hyperbolaConormal_apply, hc1]
        linear_combination (w.1 * Real.cosh (Real.sqrt lam * p 0) ^ 2 -
          w.2 * Real.sinh (Real.sqrt lam * p 0) * Real.cosh (Real.sqrt lam * p 0)) * hab + w.1 * hcs
      · simp only [Prod.snd_add, Prod.smul_snd, hyperbolaImm_snd, smul_eq_mul,
          hyperbolaConormal_apply, hc1]
        linear_combination (w.1 * Real.cosh (Real.sqrt lam * p 0) *
          Real.sinh (Real.sqrt lam * p 0) - w.2 * Real.sinh (Real.sqrt lam * p 0) ^ 2) * hab +
          w.2 * hcs
  · intro Y hY p X
    let g : EuclideanSpace ℝ (Fin 1) → ℝ × ℝ := fun x ↦
      (lam ^ (-(1 / 4 : ℝ)) * Real.sinh (Real.sqrt lam * x 0),
        lam ^ (-(1 / 4 : ℝ)) * Real.cosh (Real.sqrt lam * x 0))
    rw [show (fun q ↦ mvfderiv (𝓡 1) (hyperbolaImm lam) q (Y q)) = fun q ↦ t0 (Y q) • g q from
        funext fun q ↦ by rw [mvfderiv_hyperbolaImm_apply hlam]; rfl,
      hgauss g (fun x ↦ lam • hyperbolaImm lam x) (fun x ↦
        (((hasFDerivAt_sinh_scaled lam x).const_mul (lam ^ (-(1 / 4 : ℝ)))).prodMk
          ((hasFDerivAt_cosh_scaled lam x).const_mul (lam ^ (-(1 / 4 : ℝ))))).congr_fderiv (by
            ext v
            · simp only [ContinuousLinearMap.prod_apply, smul_apply,
                ContinuousLinearMap.smulRight_apply, Prod.smul_fst, hyperbolaImm_fst, smul_eq_mul]
              linear_combination (Real.cosh (Real.sqrt lam * x 0) * coord0CLM v) *
                rpow_neg14_mul_sqrt hlam
            · simp only [ContinuousLinearMap.prod_apply, smul_apply,
                ContinuousLinearMap.smulRight_apply, Prod.smul_snd, hyperbolaImm_snd, smul_eq_mul]
              linear_combination (Real.sinh (Real.sqrt lam * x 0) * coord0CLM v) *
                rpow_neg14_mul_sqrt hlam)) hY p X,
      mvfderiv_hyperbolaImm_apply hlam, inner_tangent_line1]; rfl
  · intro Y hY p X
    let g : EuclideanSpace ℝ (Fin 1) → StrongDual ℝ (ℝ × ℝ) := fun x ↦
      (lam * lam ^ (-(3 / 4 : ℝ))) •
        (Real.sinh (Real.sqrt lam * x 0) • ContinuousLinearMap.fst ℝ ℝ ℝ -
          Real.cosh (Real.sqrt lam * x 0) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hpow : lam * lam ^ (-(3 / 4 : ℝ)) * Real.sqrt lam = lam * lam ^ (-(1 / 4 : ℝ)) := by
      rw [mul_assoc, rpow_neg34_mul_sqrt hlam]
    rw [show (fun q ↦ mvfderiv (𝓡 1) (hyperbolaConormal lam) q (Y q)) = fun q ↦ t0 (Y q) • g q from
        funext fun q ↦ ContinuousLinearMap.ext fun w ↦ by
          rw [mvfderiv_hyperbolaConormal_apply hlam]; simp [g, t0]; ring,
      hgauss g (fun x ↦ lam • hyperbolaConormal lam x) (fun x ↦
        ((((hasFDerivAt_sinh_scaled lam x).smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).sub
          ((hasFDerivAt_cosh_scaled lam x).smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))).const_smul
          (lam * lam ^ (-(3 / 4 : ℝ)))).congr_fderiv
          (ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ by
            simp only [smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
              ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hyperbolaConormal_apply,
              smul_eq_mul]
            linear_combination (coord0CLM v * (w.1 * Real.cosh (Real.sqrt lam * x 0) -
              w.2 * Real.sinh (Real.sqrt lam * x 0))) * hpow)) hY p X,
      inner_tangent_line1]
    refine ContinuousLinearMap.ext fun w ↦ ?_
    rw [add_apply, smul_apply, add_apply, smul_apply, mvfderiv_hyperbolaConormal_apply hlam]
    simp only [t0, smul_apply, sub_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]; ring

/-- For every `λ > 0`, `hyperbolaImm λ` is Blaschke-normalized with respect to
`planarVolumeForm`. -/
theorem isBlaschkeNormalized_hyperbola {lam : ℝ} (hlam : 0 < lam) :
    IsBlaschkeNormalized planarVolumeForm (hyperbolaImm lam) lam := by
  refine isBlaschkeNormalized_of_exists_orthonormalBasis fun p ↦ ⟨line1Basis p, ?_⟩
  rw [planarVolumeForm_apply,
    show Fin.snoc (α := fun _ : Fin 2 ↦ ℝ × ℝ)
      (fun i : Fin 1 ↦ mvfderiv (𝓡 1) (hyperbolaImm lam) p (line1Basis p i))
      (lam • hyperbolaImm lam p) 0 = mvfderiv (𝓡 1) (hyperbolaImm lam) p (line1Basis p 0) from rfl,
    show Fin.snoc (α := fun _ : Fin 2 ↦ ℝ × ℝ)
      (fun i : Fin 1 ↦ mvfderiv (𝓡 1) (hyperbolaImm lam) p (line1Basis p i))
      (lam • hyperbolaImm lam p) 1 = lam • hyperbolaImm lam p from rfl,
    mvfderiv_hyperbolaImm_apply hlam,
    show NormedSpace.fromTangentSpace (𝕜 := ℝ) p (line1Basis p 0) 0 = 1 by simp [line1Basis],
    one_mul, one_mul]
  simp only [Prod.smul_fst, Prod.smul_snd, hyperbolaImm_fst, hyperbolaImm_snd, smul_eq_mul]
  rw [show lam ^ (-(1 / 4 : ℝ)) * Real.sinh (Real.sqrt lam * p 0) *
      (lam * (lam ^ (-(3 / 4 : ℝ)) * Real.sinh (Real.sqrt lam * p 0))) -
      lam ^ (-(1 / 4 : ℝ)) * Real.cosh (Real.sqrt lam * p 0) *
      (lam * (lam ^ (-(3 / 4 : ℝ)) * Real.cosh (Real.sqrt lam * p 0))) = -1 by
    linear_combination -(Real.cosh (Real.sqrt lam * p 0) ^ 2 -
      Real.sinh (Real.sqrt lam * p 0) ^ 2) * rpow_prod_one hlam -
      Real.cosh_sq_sub_sinh_sq (Real.sqrt lam * p 0), abs_neg, abs_one]

private lemma isClosedEmbedding_unitHyperbolaImm : Topology.IsClosedEmbedding unitHyperbolaImm := by
  have hne : ∀ v : ℝ × ℝ, v.2 + Real.sqrt (v.2 ^ 2 + 1) ≠ 0 := fun v ↦ by
    have hgt : |v.2| < Real.sqrt (v.2 ^ 2 + 1) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    linarith [neg_lt_of_abs_lt hgt]
  have hinv : Function.LeftInverse
      (fun v : ℝ × ℝ ↦ single0CLM (Real.log (v.2 + Real.sqrt (v.2 ^ 2 + 1)))) unitHyperbolaImm :=
    fun p ↦ by
      rw [unitHyperbolaImm_apply]; dsimp only
      rw [show Real.sqrt (Real.sinh (p 0) ^ 2 + 1) = Real.cosh (p 0) by
          rw [show Real.sinh (p 0) ^ 2 + 1 = Real.cosh (p 0) ^ 2 by
            linarith [Real.cosh_sq_sub_sinh_sq (p 0)], Real.sqrt_sq (Real.cosh_pos _).le],
        show Real.sinh (p 0) + Real.cosh (p 0) = Real.exp (p 0) by
          rw [Real.cosh_eq, Real.sinh_eq]; ring, Real.log_exp]
      exact single0CLM_coord0CLM p
  exact hinv.isClosedEmbedding
    (single0CLM.continuous.comp
      ((continuous_snd.add (((continuous_snd.pow 2).add continuous_const).sqrt)).log hne))
    (contDiff_hyperbolaImm 1).continuous

private lemma tendsto_scaled_unitHyperbolaImm {a σ M : ℝ} (hσ : σ ^ 2 = 1) :
    Tendsto (fun n : ℕ ↦
        (2 * a * Real.exp (-(M + n))) • unitHyperbolaImm (single0CLM (σ * (M + n))))
      atTop (𝓝 (a, σ * a)) := by
  have hc : ∀ t : ℝ, Real.cosh (σ * t) = Real.cosh t := fun t ↦ by
    rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> simp
  have hs : ∀ t : ℝ, Real.sinh (σ * t) = σ * Real.sinh t := fun t ↦ by
    rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> simp
  have hfun : (fun n : ℕ ↦
      (2 * a * Real.exp (-(M + n))) • unitHyperbolaImm (single0CLM (σ * (M + n)))) =
      fun n : ℕ ↦
        (a + a * Real.exp (-2 * (M + n)), σ * a - σ * a * Real.exp (-2 * (M + n))) := by
    ext n <;>
    · have h1 : Real.exp (-(M + n)) * Real.exp (M + n) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h2 : Real.exp (-(M + n)) * Real.exp (-(M + n)) = Real.exp (-2 * (M + n)) := by
        rw [← Real.exp_add]; congr 1; ring
      simp only [unitHyperbolaImm_apply, show (single0CLM (σ * (M + n))) 0 = σ * (M + n) from
        coord0CLM_single0CLM _, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hc, hs,
        Real.cosh_eq, Real.sinh_eq]
      first | linear_combination a * h1 + a * h2 | linear_combination σ * a * h1 - σ * a * h2
  rw [hfun]
  have hexp0 : Tendsto (fun n : ℕ ↦ Real.exp (-2 * (M + (n : ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_atTop_add_const_left atTop M tendsto_natCast_atTop_atTop).const_mul_atTop_of_neg
        (by norm_num : (-2 : ℝ) < 0))
  simpa only [mul_zero, add_zero, sub_zero] using
    (tendsto_const_nhds.add (hexp0.const_mul a)).prodMk_nhds
      (tendsto_const_nhds.sub (hexp0.const_mul (σ * a)))

private lemma exists_sign_of_abs_eq {a b : ℝ} (h : |b| = a) :
    ∃ σ : ℝ, σ ^ 2 = 1 ∧ |σ| = 1 ∧ b = σ * a :=
  (le_total 0 b).elim
    (fun hb ↦ ⟨1, by norm_num, by norm_num, by rw [one_mul, ← h, abs_of_nonneg hb]⟩)
    (fun hb ↦ ⟨-1, by norm_num, by norm_num, by rw [← h, abs_of_nonpos hb]; ring⟩)

private lemma exists_shift_bound_single0CLM_notMem {K : Set (EuclideanSpace ℝ (Fin 1))}
    (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {σ : ℝ}, |σ| = 1 → ∀ N : ℕ, single0CLM (σ * (M + N)) ∉ K := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))
  refine ⟨max R 0 + 1, by positivity, fun {σ} hσ N hmem ↦ ?_⟩
  have h1 : ‖single0CLM (σ * (max R 0 + 1 + N))‖ ≤ R := mem_closedBall_zero_iff.mp (hR hmem)
  have hnorm : ‖single0CLM (σ * (max R 0 + 1 + N))‖ = max R 0 + 1 + N := by
    rw [EuclideanSpace.norm_eq]; simp only [Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs,
      show (single0CLM (σ * (max R 0 + 1 + N))) 0 = σ * (max R 0 + 1 + N) from
        coord0CLM_single0CLM _, abs_mul, hσ, one_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ max R 0 + 1 + N)]
  linarith [le_max_left R 0, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

/-- Quantitative boundary-distance decay for the planar hyperbola family:
`dist (hyperbolaImm lam p) (frontier futureLightCone2) ≤ lam ^ (-3/4) * exp (-√lam * |p 0|)`. -/
theorem infDist_hyperbolaImm_frontier_le {lam : ℝ} (hlam : 0 < lam)
    (p : EuclideanSpace ℝ (Fin 1)) :
    Metric.infDist (hyperbolaImm lam p) (frontier futureLightCone2) ≤
      lam ^ (-(3 / 4 : ℝ)) * Real.exp (-(Real.sqrt lam * |p 0|)) := by
  let a : ℝ := lam ^ (-(3 / 4 : ℝ))
  let t : ℝ := Real.sqrt lam * p 0
  have ha : 0 < a := Real.rpow_pos_of_pos hlam _
  have hmem : (a * |Real.sinh t|, a * Real.sinh t) ∈ frontier futureLightCone2 := by
    rw [frontier_futureLightCone2_eq]; exact (abs_mul a _).trans (by rw [abs_of_pos ha])
  refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
  rw [Prod.dist_eq, max_le_iff]
  refine ⟨?_, by rw [hyperbolaImm_snd, dist_self]; positivity⟩
  rw [hyperbolaImm_fst, Real.dist_eq, show Real.sqrt lam * |p 0| = |t| by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg lam)]]
  have hsub : Real.cosh t - |Real.sinh t| = Real.exp (-|t|) := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, abs_of_nonneg (Real.sinh_nonneg_iff.mpr ht), Real.cosh_eq,
        Real.sinh_eq]; ring
    · rw [abs_of_nonpos ht, neg_neg, abs_of_nonpos (Real.sinh_nonpos_iff.mpr ht), Real.cosh_eq,
        Real.sinh_eq]; ring
  rw [show a * Real.cosh t - a * |Real.sinh t| = a * Real.exp (-|t|) by rw [← mul_sub, hsub],
    abs_of_pos (mul_pos ha (Real.exp_pos _))]

/-- The unit hyperbola immersion `unitHyperbolaImm` is asymptotic to `futureLightCone2`. -/
theorem isAsymptoticToCone_unitHyperbola :
    IsAsymptoticToCone futureLightCone2 unitHyperbolaImm := by
  have hrange : Set.range unitHyperbolaImm ⊆ futureLightCone2 := by
    rintro _ ⟨p, rfl⟩; rw [mem_futureLightCone2_iff, unitHyperbolaImm_apply]
    exact (sq_lt_sq.mp (by linarith [Real.cosh_sq_sub_sinh_sq (p 0)])).trans_eq
      (abs_of_pos (Real.cosh_pos _))
  have hprop : IsProperMap unitHyperbolaImm := isClosedEmbedding_unitHyperbolaImm.isProperMap
  have hdist : Tendsto (fun p : EuclideanSpace ℝ (Fin 1) ↦
      Metric.infDist (unitHyperbolaImm p) (frontier futureLightCone2))
      (cocompact (EuclideanSpace ℝ (Fin 1))) (𝓝 0) := by
    refine squeeze_zero (g := fun p : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-|p 0|))
      (fun _ ↦ Metric.infDist_nonneg) (fun p ↦ ?_) ?_
    · simpa [unitHyperbolaImm_def] using infDist_hyperbolaImm_frontier_le zero_lt_one p
    · simp_rw [show ∀ p : EuclideanSpace ℝ (Fin 1), |p 0| = ‖p‖ from fun p ↦ by
        rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]]
      refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (Filter.tendsto_atTop.mpr
        fun b ↦ ?_))
      filter_upwards [(isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) b).compl_mem_cocompact]
        with p hp
      simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hp; exact hp.le
  refine ⟨hrange, isClosedEmbedding_unitHyperbolaImm, hprop, hdist,
    Subset.antisymm (rayAccumulationSet_subset_frontier_of_tendsto_infDist
      isSharpConvexCone_futureLightCone2 hprop hdist) ?_⟩
  rintro ⟨a, b⟩ ⟨hv0, hv_fr⟩; rw [frontier_futureLightCone2_eq] at hv_fr
  have hab_eq : |b| = a := hv_fr
  have ha_pos : 0 < a := (abs_nonneg b).eq_or_lt.elim
    (fun hb0 ↦ False.elim (hv0 (Prod.ext (hab_eq.symm.trans hb0.symm) (abs_eq_zero.mp hb0.symm))))
    (fun hp ↦ hab_eq ▸ hp)
  refine ⟨hv0, fun U hU K hK ↦ ?_⟩
  obtain ⟨M, _, hnotMem⟩ := exists_shift_bound_single0CLM_notMem hK
  obtain ⟨σ, hσ_sq, hσ_abs, hb_eq⟩ := exists_sign_of_abs_eq hab_eq
  rw [hb_eq] at hU
  obtain ⟨N, hN⟩ := ((tendsto_scaled_unitHyperbolaImm hσ_sq (M := M)).eventually hU).exists
  exact ⟨single0CLM (σ * (M + N)), hnotMem hσ_abs N, 2 * a * Real.exp (-(M + N)), by positivity, hN⟩

/-- The unit hyperbola immersion `unitHyperbolaImm` meets every open ray in `futureLightCone2`
uniquely. -/
theorem existsUnique_pos_ray_unitHyperbola :
    ∀ v ∈ futureLightCone2, ∃! p : EuclideanSpace ℝ (Fin 1),
      ∃ t : ℝ, 0 < t ∧ unitHyperbolaImm p = t • v := by
  intro v hv; rw [mem_futureLightCone2_iff] at hv
  have hv1_pos : 0 < v.1 := lt_of_le_of_lt (abs_nonneg v.2) hv
  have hdiff : 0 < v.1 ^ 2 - v.2 ^ 2 := by
    linarith [sq_lt_sq.mpr (hv.trans_eq (abs_of_pos hv1_pos).symm)]
  let r : ℝ := Real.sqrt (v.1 ^ 2 - v.2 ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hdiff
  have hr_sq : r ^ 2 = v.1 ^ 2 - v.2 ^ 2 := Real.sq_sqrt hdiff.le
  have hsum_pos : 0 < (v.1 + v.2) / r := div_pos (by linarith [neg_lt_of_abs_lt hv]) hr_pos
  let p₀ : EuclideanSpace ℝ (Fin 1) := single0CLM (Real.log ((v.1 + v.2) / r))
  refine ⟨p₀, ⟨r⁻¹, inv_pos.mpr hr_pos, ?_⟩, ?_⟩
  · have hp : Real.exp (p₀ 0) = (v.1 + v.2) / r := by
      rw [show p₀ 0 = Real.log ((v.1 + v.2) / r) from coord0CLM_single0CLM _, Real.exp_log hsum_pos]
    have hn : Real.exp (-p₀ 0) = (v.1 - v.2) / r := by
      rw [Real.exp_neg, hp, inv_div]
      exact (div_eq_div_iff (by linarith [neg_lt_of_abs_lt hv]) hr_pos.ne').mpr (by nlinarith)
    rw [unitHyperbolaImm_apply]; ext
    · rw [Real.cosh_eq, hp, hn]; simp only [Prod.smul_fst, smul_eq_mul]
      field_simp [hr_pos.ne']; ring
    · rw [Real.sinh_eq, hp, hn]; simp only [Prod.smul_snd, smul_eq_mul]
      field_simp [hr_pos.ne']; ring
  · rintro q ⟨t, ht_pos, hq⟩; rw [unitHyperbolaImm_apply] at hq
    have hq1 : Real.cosh (q 0) = t * v.1 := congrArg Prod.fst hq
    have hq2 : Real.sinh (q 0) = t * v.2 := congrArg Prod.snd hq
    have ht_sq : t ^ 2 * r ^ 2 = 1 := by
      calc t ^ 2 * r ^ 2 = (t * v.1) ^ 2 - (t * v.2) ^ 2 := by rw [hr_sq]; ring
        _ = Real.cosh (q 0) ^ 2 - Real.sinh (q 0) ^ 2 := by rw [hq1, hq2]
        _ = 1 := Real.cosh_sq_sub_sinh_sq _
    have ht_inv : t = r⁻¹ := eq_inv_of_mul_eq_one_left (by nlinarith [ht_sq, mul_pos ht_pos hr_pos])
    have hexp_q : Real.exp (q 0) = (v.1 + v.2) / r := by
      rw [← show Real.cosh (q 0) + Real.sinh (q 0) = Real.exp (q 0) by
        rw [Real.cosh_eq, Real.sinh_eq]; ring, hq1, hq2, ht_inv]; ring
    rw [← single0CLM_coord0CLM q, show coord0CLM q = Real.log ((v.1 + v.2) / r) by
      change q 0 = _; rw [← hexp_q, Real.log_exp]]

private lemma hyperbolaImm_eq_scale_unit {lam : ℝ} (p : EuclideanSpace ℝ (Fin 1)) :
    hyperbolaImm lam p = lam ^ (-(3 / 4 : ℝ)) • unitHyperbolaImm (Real.sqrt lam • p) := by
  ext <;> simp [hyperbolaImm]

private lemma hyperbolaConormal_eq_dualJ {lam : ℝ} (hlam : 0 < lam)
    (p : EuclideanSpace ℝ (Fin 1)) :
    hyperbolaConormal lam p = dualLorentzEquiv2 (lam ^ (1 / 2 : ℝ) • hyperbolaImm lam p) :=
  ContinuousLinearMap.ext fun w ↦ by
    rw [hyperbolaConormal_apply, dualLorentzEquiv2_apply]
    simp only [Prod.smul_fst, Prod.smul_snd, hyperbolaImm_fst, hyperbolaImm_snd, smul_eq_mul]
    linear_combination (w.1 * Real.cosh (Real.sqrt lam * p 0) -
      w.2 * Real.sinh (Real.sqrt lam * p 0)) * (show lam ^ (1 / 2 : ℝ) * lam ^ (-(3 / 4 : ℝ)) =
        lam ^ (-(1 / 4 : ℝ)) by rw [← Real.rpow_add hlam]; norm_num).symm

/-- For every `λ > 0`, the image of `hyperbolaImm λ` is the hyperbola branch
`{(t, x) ∈ futureLightCone2 | t^2 - x^2 = λ^(-3/2)}`. -/
theorem range_hyperbolaImm {lam : ℝ} (hlam : 0 < lam) :
    Set.range (hyperbolaImm lam) =
      {v ∈ futureLightCone2 | v.1 ^ 2 - v.2 ^ 2 = lam ^ (-(3 / 2 : ℝ))} := by
  have ha_pos : 0 < lam ^ (-(3 / 4 : ℝ)) := Real.rpow_pos_of_pos hlam _
  have hs_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hsq_pow : (lam ^ (-(3 / 4 : ℝ))) ^ 2 = lam ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]; norm_num
  ext v; refine ⟨?_, ?_⟩
  · rintro ⟨p, rfl⟩; refine ⟨?_, ?_⟩
    · rw [hyperbolaImm_eq_scale_unit]
      exact isSharpConvexCone_futureLightCone2.smul_mem
        (isAsymptoticToCone_unitHyperbola.mem_cone _) ha_pos
    · simp only [hyperbolaImm_fst, hyperbolaImm_snd]
      linear_combination (Real.cosh (Real.sqrt lam * p 0) ^ 2 -
        Real.sinh (Real.sqrt lam * p 0) ^ 2) * hsq_pow +
        lam ^ (-(3 / 2 : ℝ)) * Real.cosh_sq_sub_sinh_sq (Real.sqrt lam * p 0)
  · rintro ⟨hvC, hhyp⟩
    obtain ⟨q, ⟨t, ht_pos, hq⟩, -⟩ := existsUnique_pos_ray_unitHyperbola v hvC
    have ht_sq : t ^ 2 * lam ^ (-(3 / 2 : ℝ)) = 1 := by
      calc t ^ 2 * lam ^ (-(3 / 2 : ℝ)) = (t * v.1) ^ 2 - (t * v.2) ^ 2 := by rw [← hhyp]; ring
        _ = Real.cosh (q 0) ^ 2 - Real.sinh (q 0) ^ 2 := by
          rw [show Real.cosh (q 0) = t * v.1 by simpa using congrArg Prod.fst hq,
            show Real.sinh (q 0) = t * v.2 by simpa using congrArg Prod.snd hq]
        _ = 1 := Real.cosh_sq_sub_sinh_sq _
    have hta : t * lam ^ (-(3 / 4 : ℝ)) = 1 := by
      have hsq : (t * lam ^ (-(3 / 4 : ℝ))) ^ 2 = 1 := by
        calc (t * lam ^ (-(3 / 4 : ℝ))) ^ 2 = t ^ 2 * (lam ^ (-(3 / 4 : ℝ))) ^ 2 := by ring
          _ = 1 := by rw [hsq_pow, ht_sq]
      nlinarith [mul_pos ht_pos ha_pos]
    refine ⟨(Real.sqrt lam)⁻¹ • q, ?_⟩
    rw [hyperbolaImm_eq_scale_unit, smul_inv_smul₀ hs_pos.ne', hq, smul_smul, mul_comm, hta,
      one_smul]

/-- For every `λ > 0`, `hyperbolaImm λ` is asymptotic to `futureLightCone2`. -/
theorem isAsymptoticToCone_hyperbola {lam : ℝ} (hlam : 0 < lam) :
    IsAsymptoticToCone futureLightCone2 (hyperbolaImm lam) := by
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  let h : EuclideanSpace ℝ (Fin 1) ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    Homeomorph.smulOfNeZero (Real.sqrt lam) hs.ne'
  have hcomp : IsAsymptoticToCone futureLightCone2 (unitHyperbolaImm ∘ h) := by
    have hA := isAsymptoticToCone_unitHyperbola
    refine ⟨by rintro _ ⟨p, rfl⟩; exact hA.mem_cone (h p),
      hA.isClosedEmbedding.comp h.isClosedEmbedding,
      hA.isProperMap.comp h.isClosedEmbedding.isProperMap,
      hA.tendsto_infDist.comp fun s hs ↦ by
        obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.mp hs
        exact Filter.mem_cocompact.mpr ⟨h.symm '' K, hK.image h.symm.continuous,
          fun x hx ↦ hKs fun hm ↦ hx ⟨h x, hm, h.symm_apply_apply x⟩⟩,
      Set.ext fun v ↦ ⟨fun ⟨hv0, hacc⟩ ↦ hA.rayAccumulationSet_eq ▸ ⟨hv0, fun U hU K hK ↦ by
        obtain ⟨x, hx, t, ht, htx⟩ := hacc hU (hK.image h.symm.continuous)
        exact ⟨h x, fun hm ↦ hx ⟨h x, hm, h.symm_apply_apply x⟩, t, ht, htx⟩⟩, fun hv ↦ ?_⟩⟩
    rw [← hA.rayAccumulationSet_eq] at hv; refine ⟨hv.1, fun U hU K hK ↦ ?_⟩
    obtain ⟨y, hy, t, ht, hty⟩ := hv.2 hU (hK.image h.continuous)
    exact ⟨h.symm y, fun hm ↦ hy ⟨h.symm y, hm, h.apply_symm_apply y⟩, t, ht, by simpa using hty⟩
  rw [show hyperbolaImm lam = fun p ↦ lam ^ (-(3 / 4 : ℝ)) • (unitHyperbolaImm ∘ h) p from
    funext fun p ↦ hyperbolaImm_eq_scale_unit p]
  exact hcomp.smul_pos isSharpConvexCone_futureLightCone2 (Real.rpow_pos_of_pos hlam _)

/-- For every `λ > 0`, `hyperbolaImm λ` meets every open ray in `futureLightCone2` uniquely. -/
theorem existsUnique_pos_ray_hyperbola {lam : ℝ} (hlam : 0 < lam) :
    ∀ v ∈ futureLightCone2, ∃! p : EuclideanSpace ℝ (Fin 1),
      ∃ t : ℝ, 0 < t ∧ hyperbolaImm lam p = t • v := by
  intro v hv; have ha := Real.rpow_pos_of_pos hlam (-(3 / 4 : ℝ))
  have hs := Real.sqrt_pos.mpr hlam
  obtain ⟨q, ⟨t, ht, hq⟩, huniq⟩ := existsUnique_pos_ray_unitHyperbola v hv
  refine ⟨(Real.sqrt lam)⁻¹ • q, ⟨lam ^ (-(3 / 4 : ℝ)) * t, mul_pos ha ht, by
    rw [hyperbolaImm_eq_scale_unit, smul_inv_smul₀ hs.ne', hq, smul_smul]⟩, ?_⟩
  rintro p ⟨s, hs_p, hp⟩; rw [hyperbolaImm_eq_scale_unit] at hp
  have hq_eq : Real.sqrt lam • p = q := huniq _ ⟨(lam ^ (-(3 / 4 : ℝ)))⁻¹ * s,
    mul_pos (inv_pos.mpr ha) hs_p, by rw [mul_smul, ← hp, inv_smul_smul₀ ha.ne']⟩
  rw [← hq_eq, inv_smul_smul₀ hs.ne']

/-- For every `λ > 0`, `hyperbolaImm λ` has a unique asymptotic sharp cone. -/
theorem hasUniqueAsymptoticSharpCone_hyperbola {lam : ℝ} (hlam : 0 < lam) :
    HasUniqueAsymptoticSharpCone (hyperbolaImm lam) :=
  hasUniqueAsymptoticSharpCone_of_exists isSharpConvexCone_futureLightCone2
    (isAsymptoticToCone_hyperbola hlam) (existsUnique_pos_ray_hyperbola hlam)

/-- For every `λ > 0`, `(hyperbolaImm λ, hyperbolaConormal λ, λ)` satisfies the full Legendre
duality conclusion in `openDualCone futureLightCone2`. -/
theorem hasLegendreDualInOpenDualCone_hyperbola {lam : ℝ} (hlam : 0 < lam) :
    HasLegendreDualInOpenDualCone planarVolumeForm futureLightCone2
      (hyperbolaImm lam) (hyperbolaConormal lam) lam := by
  have hS := isHyperbolicAffineSphere_hyperbola hlam
  have hB := isBlaschkeNormalized_hyperbola hlam
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 1 + 1 := by simp
  have hdual_asymp :
      IsAsymptoticToCone (openDualCone futureLightCone2) (hyperbolaConormal lam) := by
    rw [show hyperbolaConormal lam =
        dualLorentzEquiv2 ∘ (fun p ↦ lam ^ (1 / 2 : ℝ) • hyperbolaImm lam p) from
        funext fun p ↦ hyperbolaConormal_eq_dualJ hlam p,
      ← dualLorentzEquiv2_image_futureLightCone2]
    exact ((isAsymptoticToCone_hyperbola hlam).smul_pos isSharpConvexCone_futureLightCone2
      (Real.rpow_pos_of_pos hlam (1 / 2 : ℝ))).comp_cle isSharpConvexCone_futureLightCone2
      dualLorentzEquiv2
  refine ⟨hS.legendreDual, hB.legendreDual hdim planarVolumeForm_ne_zero hS,
    hS.volumeNormalizedLegendreDual,
    hB.volumeNormalizedLegendreDual hdim planarVolumeForm_ne_zero hS, hdual_asymp, ?_, ?_⟩
  · intro φ hφ; rw [← dualLorentzEquiv2_image_futureLightCone2] at hφ; obtain ⟨v, hvC, rfl⟩ := hφ
    obtain ⟨p, ⟨t, ht, hp⟩, huniq⟩ := existsUnique_pos_ray_hyperbola hlam v hvC
    have hh : 0 < lam ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hlam _
    refine ⟨p, ⟨lam ^ (1 / 2 : ℝ) * t, mul_pos hh ht, by
      rw [hyperbolaConormal_eq_dualJ hlam, hp, smul_smul, map_smul]⟩, ?_⟩
    rintro q ⟨s, hs, hq⟩; rw [hyperbolaConormal_eq_dualJ hlam, ← map_smul] at hq
    exact huniq q ⟨(lam ^ (1 / 2 : ℝ))⁻¹ * s, mul_pos (inv_pos.mpr hh) hs, by
      rw [mul_smul, ← dualLorentzEquiv2.injective hq, inv_smul_smul₀ hh.ne']⟩
  · rintro ⟨a, b⟩ φ hsupp U hU W hW K hK
    have hφ_apply : ∀ w : ℝ × ℝ, φ w = φ (1, 0) * w.1 + φ (0, 1) * w.2 := fun w ↦ by
      have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [hw, map_add, map_smul, map_smul]
      simp [mul_comm]
    have hab_eq : |b| = a := by have hfr := hsupp.2.2.1; rwa [frontier_futureLightCone2_eq] at hfr
    have ha_pos : 0 < a := (abs_nonneg b).eq_or_lt.elim
      (fun hb0 ↦ False.elim (hsupp.1 (Prod.ext (hab_eq.symm.trans hb0.symm)
        (abs_eq_zero.mp hb0.symm)))) (fun hp ↦ hab_eq ▸ hp)
    obtain ⟨σ, hσ_sq, hσ_abs, hb_eq⟩ := exists_sign_of_abs_eq hab_eq
    have hφ2_eq : φ (0, 1) = -σ * φ (1, 0) := by
      have h0 := hsupp.2.2.2.1; rw [hb_eq, hφ_apply] at h0
      have h2 := (mul_eq_zero.mp (by linarith : a * (φ (1, 0) + σ * φ (0, 1)) = 0)).resolve_left
        ha_pos.ne'
      linear_combination φ (0, 1) * hσ_sq.symm + σ * h2
    let c₀ : ℝ := φ (1, 0)
    have hc₀ : 0 < c₀ := hsupp.pos_on_cone isSharpConvexCone_futureLightCone2 (by simp)
    have hdual_lim : dualLorentzEquiv2 (c₀, σ * c₀) = φ := ContinuousLinearMap.ext fun w ↦ by
      rw [dualLorentzEquiv2_apply, hφ_apply w, hφ2_eq]; simp only [c₀]; ring
    have hs_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
    obtain ⟨M, _, hnotMem⟩ := exists_shift_bound_single0CLM_notMem
      (hK.image (continuous_const_smul (Real.sqrt lam)))
    rw [hb_eq] at hU
    have htend_φ : Tendsto (fun n : ℕ ↦ (2 * c₀ * Real.exp (-(M + n))) •
        dualLorentzEquiv2 (unitHyperbolaImm (single0CLM (σ * (M + n))))) atTop (𝓝 φ) := by
      have h1 := (dualLorentzEquiv2.continuous.tendsto (c₀, σ * c₀)).comp
        (tendsto_scaled_unitHyperbolaImm (a := c₀) (M := M) hσ_sq)
      rw [hdual_lim] at h1; simpa only [Function.comp_def, map_smul] using h1
    obtain ⟨N, hNU, hNW⟩ := (((tendsto_scaled_unitHyperbolaImm (a := a) (M := M)
      hσ_sq).eventually hU).and (htend_φ.eventually hW)).exists
    let q := single0CLM (σ * (M + N)); let p : EuclideanSpace ℝ (Fin 1) := (Real.sqrt lam)⁻¹ • q
    have hf_eq : hyperbolaImm lam p = lam ^ (-(3 / 4 : ℝ)) • unitHyperbolaImm q := by
      rw [hyperbolaImm_eq_scale_unit, smul_inv_smul₀ hs_pos.ne']
    have hν_eq : hyperbolaConormal lam p =
        lam ^ (-(1 / 4 : ℝ)) • dualLorentzEquiv2 (unitHyperbolaImm q) := by
      rw [hyperbolaConormal_eq_dualJ hlam, hf_eq, smul_smul, map_smul]
      congr 1; rw [← Real.rpow_add hlam]; norm_num
    refine ⟨p, fun hpK ↦ hnotMem hσ_abs N ⟨p, hpK, smul_inv_smul₀ hs_pos.ne' q⟩,
      2 * a * Real.exp (-(M + N)) * (lam ^ (-(3 / 4 : ℝ)))⁻¹,
      2 * c₀ * Real.exp (-(M + N)) * (lam ^ (-(1 / 4 : ℝ)))⁻¹, by positivity, by positivity, ?_, ?_⟩
    · rwa [hf_eq, smul_smul, mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hlam _).ne', mul_one]
    · rwa [hν_eq, smul_smul, mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hlam _).ne', mul_one]

end HyperbolaFamily

end TauCeti
