module

public import PaperLib.Analysis.KineticTransport.SphericalTurnOperator
public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannCollision

import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Unequal-Mass Binary Elastic Collision Geometry and Scattering Transforms

Unequal-mass binary elastic collision kinematics on $\mathbb{R}^d \times \mathbb{R}^d$, equivalence
between the $\omega$- and $\sigma$-representations, conservation of species-mass-weighted momentum
and total kinetic energy, center-of-mass concentric-sphere and coplanar deflection geometry, surface
measure equivalence between `sphereSurfaceMeasure` and `KineticTransport.sphereMeasure`, and
measure-preserving involutions for both collision parametrizations.

## Main declarations

- Center of mass & representations:
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.collCenterOfMass`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.collReducedMass`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiElasticPostVel`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiElasticPostVelStar`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiSigmaPostVel`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiSigmaPostVelStar`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.collSigmaOfOmega`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.collOmegaOfSigma`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiElasticPostVel_eq_multiSigmaPostVel`,
  `multiSigmaPostVel_eq_multiElasticPostVel_collOmegaOfSigma`.
- Conservation & center-of-mass geometry:
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiElasticPostVel_weighted_add`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiSigmaPostVel_weighted_add`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiElasticPostVel_weighted_norm_sq`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiSigmaPostVel_weighted_norm_sq`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.norm_multiSigmaPostVel_sub_centerOfMass`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiSigmaPostVel_sub_centerOfMass_mem_span`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.collCosTheta`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.abs_collCosTheta_le_one`.
- Measure bridge & involutions:
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.sphereSurfaceMeasure_eq_map_sphereMeasure`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integral_sphereSurfaceMeasure_eq`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.sphereSurfaceMeasure_real_univ`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integral_sphereSurfaceMeasure_id`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiElasticCollisionEquiv`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.measurePreserving_multiElasticCollisionEquiv`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiSigmaTransform`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integral_multiSigmaTransform_eq`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiSigmaSwapTransform`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integral_multiSigmaSwapTransform_eq`.
-/

public section

open Real MeasureTheory
open scoped ENNReal RealInnerProductSpace Pointwise

namespace PaperLib.Analysis.PDE.MultiSpeciesBoltzmann

/-! ### Section 1: Center of Mass, Post-Collisional Parametrizations, and Bridge -/

section PostVelRepresentations

variable {d : ℕ}

/-- Center-of-mass velocity $\mathcal{V}(v, v_*) = \frac{m_1}{m_1 + m_2} v +
\frac{m_2}{m_1 + m_2} v_*$ of two colliding particles of masses $m_1, m_2 \in \mathbb{R}$. -/
noncomputable def collCenterOfMass (m₁ m₂ : ℝ) (v vStar : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (m₁ / (m₁ + m₂)) • v + (m₂ / (m₁ + m₂)) • vStar

/-- Unfolding identity for `collCenterOfMass`. -/
theorem collCenterOfMass_def (m₁ m₂ : ℝ) (v vStar : EuclideanSpace ℝ (Fin d)) :
    collCenterOfMass m₁ m₂ v vStar =
      (m₁ / (m₁ + m₂)) • v + (m₂ / (m₁ + m₂)) • vStar := by rfl

@[simp, grind =]
lemma collCenterOfMass_self (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0)
    (v : EuclideanSpace ℝ (Fin d)) : collCenterOfMass m₁ m₂ v v = v := by
  rw [collCenterOfMass_def, ← add_smul, ← add_div, div_self hm, one_smul]

/-- Symmetry of the center-of-mass velocity upon swapping species and velocities. -/
lemma collCenterOfMass_symm (m₁ m₂ : ℝ) (v vStar : EuclideanSpace ℝ (Fin d)) :
    collCenterOfMass m₂ m₁ vStar v = collCenterOfMass m₁ m₂ v vStar := by
  simp only [collCenterOfMass_def, add_comm m₂ m₁]; rw [add_comm]

/-- Decomposition $v - \mathcal{V} = \frac{m_2}{m_1 + m_2}(v - v_*)$. -/
lemma sub_collCenterOfMass (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0)
    (v vStar : EuclideanSpace ℝ (Fin d)) :
    v - collCenterOfMass m₁ m₂ v vStar = (m₂ / (m₁ + m₂)) • (v - vStar) := by
  ext i
  simp only [collCenterOfMass_def, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hm]; ring

/-- Decomposition $v_* - \mathcal{V} = -\frac{m_1}{m_1 + m_2}(v - v_*)$. -/
lemma snd_sub_collCenterOfMass (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0)
    (v vStar : EuclideanSpace ℝ (Fin d)) :
    vStar - collCenterOfMass m₁ m₂ v vStar = -((m₁ / (m₁ + m₂)) • (v - vStar)) := by
  ext i
  simp only [collCenterOfMass_def, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
    smul_eq_mul]
  field_simp [hm]; ring

/-- Reduced mass $\mu = \frac{m_1 m_2}{m_1 + m_2}$ of a pair of particle masses $m_1, m_2$. -/
noncomputable def collReducedMass (m₁ m₂ : ℝ) : ℝ := (m₁ * m₂) / (m₁ + m₂)

/-- Unfolding identity for `collReducedMass`. -/
theorem collReducedMass_def (m₁ m₂ : ℝ) : collReducedMass m₁ m₂ = (m₁ * m₂) / (m₁ + m₂) := by rfl

lemma collReducedMass_comm (m₁ m₂ : ℝ) : collReducedMass m₁ m₂ = collReducedMass m₂ m₁ := by
  simp only [collReducedMass_def, mul_comm, add_comm]

lemma collReducedMass_pos {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    0 < collReducedMass m₁ m₂ := by
  rw [collReducedMass_def]; positivity

/-- First post-collisional velocity in the unequal-mass $\omega$-representation:
$v' = v - \frac{2 m_2}{m_1 + m_2}\langle v - v_*, \omega \rangle \omega$. -/
noncomputable def multiElasticPostVel (m₁ m₂ : ℝ)
    (v vStar ω : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  v - ((2 * m₂ / (m₁ + m₂)) * inner ℝ (v - vStar) ω) • ω

@[simp, grind =]
lemma multiElasticPostVel_apply (m₁ m₂ : ℝ) (v vStar ω : EuclideanSpace ℝ (Fin d)) :
    multiElasticPostVel m₁ m₂ v vStar ω =
      v - ((2 * m₂ / (m₁ + m₂)) * inner ℝ (v - vStar) ω) • ω := by rfl

/-- Second post-collisional velocity in the unequal-mass $\omega$-representation:
$v_*' = v_* + \frac{2 m_1}{m_1 + m_2}\langle v - v_*, \omega \rangle \omega$. -/
noncomputable def multiElasticPostVelStar (m₁ m₂ : ℝ)
    (v vStar ω : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  vStar + ((2 * m₁ / (m₁ + m₂)) * inner ℝ (v - vStar) ω) • ω

@[simp, grind =]
lemma multiElasticPostVelStar_apply (m₁ m₂ : ℝ) (v vStar ω : EuclideanSpace ℝ (Fin d)) :
    multiElasticPostVelStar m₁ m₂ v vStar ω =
      vStar + ((2 * m₁ / (m₁ + m₂)) * inner ℝ (v - vStar) ω) • ω := by rfl

/-- Equal-mass specialization: `multiElasticPostVel` reduces to `elasticPostVel`. -/
@[grind =]
lemma multiElasticPostVel_same {m : ℝ} (hm : m ≠ 0) (v vStar ω : EuclideanSpace ℝ (Fin d)) :
    multiElasticPostVel m m v vStar ω = elasticPostVel v vStar ω := by
  rw [multiElasticPostVel_apply, elasticPostVel_apply]
  congr 1; rw [show 2 * m / (m + m) = 1 by field_simp [hm]; ring, one_mul]

/-- Equal-mass specialization: `multiElasticPostVelStar` reduces to `elasticPostVelStar`. -/
@[grind =]
lemma multiElasticPostVelStar_same {m : ℝ} (hm : m ≠ 0)
    (v vStar ω : EuclideanSpace ℝ (Fin d)) :
    multiElasticPostVelStar m m v vStar ω = elasticPostVelStar v vStar ω := by
  rw [multiElasticPostVelStar_apply, elasticPostVelStar_apply]
  congr 1; rw [show 2 * m / (m + m) = 1 by field_simp [hm]; ring, one_mul]

/-- First post-collisional velocity in the unequal-mass $\sigma$-representation:
$v' = \mathcal{V}(v, v_*) + \frac{m_2}{m_1 + m_2}\lVert v - v_* \rVert \sigma$. -/
noncomputable def multiSigmaPostVel (m₁ m₂ : ℝ)
    (v vStar σ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  collCenterOfMass m₁ m₂ v vStar + ((m₂ / (m₁ + m₂)) * ‖v - vStar‖) • σ

@[simp, grind =]
lemma multiSigmaPostVel_apply (m₁ m₂ : ℝ) (v vStar σ : EuclideanSpace ℝ (Fin d)) :
    multiSigmaPostVel m₁ m₂ v vStar σ =
      collCenterOfMass m₁ m₂ v vStar + ((m₂ / (m₁ + m₂)) * ‖v - vStar‖) • σ := by rfl

/-- Second post-collisional velocity in the unequal-mass $\sigma$-representation:
$v_*' = \mathcal{V}(v, v_*) - \frac{m_1}{m_1 + m_2}\lVert v - v_* \rVert \sigma$. -/
noncomputable def multiSigmaPostVelStar (m₁ m₂ : ℝ)
    (v vStar σ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  collCenterOfMass m₁ m₂ v vStar - ((m₁ / (m₁ + m₂)) * ‖v - vStar‖) • σ

@[simp, grind =]
lemma multiSigmaPostVelStar_apply (m₁ m₂ : ℝ) (v vStar σ : EuclideanSpace ℝ (Fin d)) :
    multiSigmaPostVelStar m₁ m₂ v vStar σ =
      collCenterOfMass m₁ m₂ v vStar - ((m₁ / (m₁ + m₂)) * ‖v - vStar‖) • σ := by rfl

/-- Swapping species and negating $\sigma$ swaps the two $\sigma$-representation velocities. -/
lemma multiSigmaPostVel_swap (m₁ m₂ : ℝ) (v vStar σ : EuclideanSpace ℝ (Fin d)) :
    multiSigmaPostVel m₂ m₁ vStar v (-σ) = multiSigmaPostVelStar m₁ m₂ v vStar σ := by
  rw [multiSigmaPostVel_apply, multiSigmaPostVelStar_apply, collCenterOfMass_symm,
    norm_sub_rev, smul_neg, ← sub_eq_add_neg, add_comm m₂ m₁]

/-- Swapping species and negating $\sigma$ swaps the second $\sigma$-representation velocity. -/
lemma multiSigmaPostVelStar_swap (m₁ m₂ : ℝ) (v vStar σ : EuclideanSpace ℝ (Fin d)) :
    multiSigmaPostVelStar m₂ m₁ vStar v (-σ) = multiSigmaPostVel m₁ m₂ v vStar σ := by
  rw [multiSigmaPostVelStar_apply, multiSigmaPostVel_apply, collCenterOfMass_symm,
    norm_sub_rev, smul_neg, sub_neg_eq_add, add_comm m₂ m₁]

/-- Scattering direction $\sigma(\omega) = \lVert v - v_* \rVert^{-1}
((v - v_*) - 2 \langle v - v_*, \omega \rangle \omega)$ associated with a deflection vector
$\omega$. -/
noncomputable def collSigmaOfOmega (v vStar ω : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ‖v - vStar‖⁻¹ • ((v - vStar) - (2 * inner ℝ (v - vStar) ω) • ω)

/-- Unfolding identity for `collSigmaOfOmega`. -/
theorem collSigmaOfOmega_def (v vStar ω : EuclideanSpace ℝ (Fin d)) :
    collSigmaOfOmega v vStar ω =
      ‖v - vStar‖⁻¹ • ((v - vStar) - (2 * inner ℝ (v - vStar) ω) • ω) := by rfl

/-- Deflection vector $\omega(\sigma)$ constructed from a non-forward scattering direction
$\sigma \in \mathbb{S}^{d-1}$. -/
noncomputable def collOmegaOfSigma (v vStar σ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ‖(v - vStar) - ‖v - vStar‖ • σ‖⁻¹ • ((v - vStar) - ‖v - vStar‖ • σ)

/-- Unfolding identity for `collOmegaOfSigma`. -/
theorem collOmegaOfSigma_def (v vStar σ : EuclideanSpace ℝ (Fin d)) :
    collOmegaOfSigma v vStar σ =
      ‖(v - vStar) - ‖v - vStar‖ • σ‖⁻¹ • ((v - vStar) - ‖v - vStar‖ • σ) := by rfl

/-- When $v \neq v_*$ and $\lVert \omega \rVert = 1$, $\sigma(\omega)$ is a unit vector. -/
lemma norm_collSigmaOfOmega (v vStar : EuclideanSpace ℝ (Fin d)) (hvv : v ≠ vStar)
    {ω : EuclideanSpace ℝ (Fin d)} (hω : ‖ω‖ = 1) :
    ‖collSigmaOfOmega v vStar ω‖ = 1 := by
  have hnorm_pos : 0 < ‖v - vStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hvv)
  have hsq : ‖(v - vStar) - (2 * inner ℝ (v - vStar) ω) • ω‖ ^ 2 = ‖v - vStar‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hω, mul_one, sq_abs, inner_smul_right]
    ring
  rw [collSigmaOfOmega_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos)]
  have hnorm_eq : ‖(v - vStar) - (2 * inner ℝ (v - vStar) ω) • ω‖ = ‖v - vStar‖ := by
    nlinarith [norm_nonneg ((v - vStar) - (2 * inner ℝ (v - vStar) ω) • ω), hnorm_pos]
  rw [hnorm_eq, inv_mul_cancel₀ hnorm_pos.ne']

/-- Exact bridge identity $\langle v - v_*, \omega \rangle \omega =
\frac{1}{2}(v - v_* - \lVert v - v_* \rVert \sigma(\omega))$ for $v \neq v_*$. -/
lemma inner_smul_omega_eq_half_sub_sigma (v vStar : EuclideanSpace ℝ (Fin d)) (hvv : v ≠ vStar)
    (ω : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (v - vStar) ω • ω =
      (1 / 2 : ℝ) • ((v - vStar) - ‖v - vStar‖ • collSigmaOfOmega v vStar ω) := by
  have hne : ‖v - vStar‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hvv)
  rw [collSigmaOfOmega_def, smul_smul, mul_inv_cancel₀ hne, one_smul]
  ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Equality between $\omega$- and $\sigma$-representations under $\sigma = \sigma(\omega)$. -/
theorem multiElasticPostVel_eq_multiSigmaPostVel (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0)
    (v vStar : EuclideanSpace ℝ (Fin d)) (hvv : v ≠ vStar)
    (ω : EuclideanSpace ℝ (Fin d)) :
    multiElasticPostVel m₁ m₂ v vStar ω =
      multiSigmaPostVel m₁ m₂ v vStar (collSigmaOfOmega v vStar ω) := by
  have hne : ‖v - vStar‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hvv)
  rw [multiElasticPostVel_apply, multiSigmaPostVel_apply, collCenterOfMass_def,
    collSigmaOfOmega_def, smul_smul, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  ext i
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hm]; ring

/-- Second-particle equality between $\omega$- and $\sigma$-representations under
$\sigma = \sigma(\omega)$. -/
theorem multiElasticPostVelStar_eq_multiSigmaPostVelStar (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0)
    (v vStar : EuclideanSpace ℝ (Fin d)) (hvv : v ≠ vStar)
    (ω : EuclideanSpace ℝ (Fin d)) :
    multiElasticPostVelStar m₁ m₂ v vStar ω =
      multiSigmaPostVelStar m₁ m₂ v vStar (collSigmaOfOmega v vStar ω) := by
  have hne : ‖v - vStar‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hvv)
  rw [multiElasticPostVelStar_apply, multiSigmaPostVelStar_apply, collCenterOfMass_def,
    collSigmaOfOmega_def, smul_smul, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  ext i
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hm]; ring

/-- Inverse bridge from a non-forward scattering direction $\sigma \in \mathbb{S}^{d-1}$ to
$\omega(\sigma) \in \mathbb{S}^{d-1}$ whenever $m_1 + m_2 \neq 0$ and
$v - v_* \neq \lVert v - v_* \rVert \sigma$. -/
theorem multiSigmaPostVel_eq_multiElasticPostVel_collOmegaOfSigma (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0)
    (v vStar : EuclideanSpace ℝ (Fin d)) {σ : EuclideanSpace ℝ (Fin d)} (hσ : ‖σ‖ = 1)
    (hne : (v - vStar) - ‖v - vStar‖ • σ ≠ 0) :
    ‖collOmegaOfSigma v vStar σ‖ = 1 ∧
      multiSigmaPostVel m₁ m₂ v vStar σ =
        multiElasticPostVel m₁ m₂ v vStar (collOmegaOfSigma v vStar σ) ∧
      multiSigmaPostVelStar m₁ m₂ v vStar σ =
        multiElasticPostVelStar m₁ m₂ v vStar (collOmegaOfSigma v vStar σ) := by
  set z := (v - vStar) - ‖v - vStar‖ • σ
  have hz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hω_norm : ‖collOmegaOfSigma v vStar σ‖ = 1 := by
    rw [collOmegaOfSigma_def, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hne)), inv_mul_cancel₀ hz]
  have hinner : 2 * inner ℝ (v - vStar) z = ‖z‖ ^ 2 := by
    have hznorm : ‖z‖ ^ 2 = ‖v - vStar‖ ^ 2 - 2 * ‖v - vStar‖ * inner ℝ (v - vStar) σ +
        ‖v - vStar‖ ^ 2 := by
      dsimp [z]
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hσ,
        mul_one, inner_smul_right]; ring
    rw [hznorm]; dsimp [z]
    rw [inner_sub_right, real_inner_self_eq_norm_sq, inner_smul_right]; ring
  have hproj : inner ℝ (v - vStar) (collOmegaOfSigma v vStar σ) • collOmegaOfSigma v vStar σ =
      (1 / 2 : ℝ) • z := by
    rw [collOmegaOfSigma_def, inner_smul_right, smul_smul,
      show ‖z‖⁻¹ * inner ℝ (v - vStar) z * ‖z‖⁻¹ = (1 / 2 : ℝ) by
        field_simp [hz]; linarith]
  refine ⟨hω_norm, ?_, ?_⟩
  · have hz' := congr_arg (fun u ↦ (2 * m₂ / (m₁ + m₂)) • u) hproj
    rw [smul_smul, smul_smul] at hz'
    have hexp : ((2 * m₂ / (m₁ + m₂)) * inner ℝ (v - vStar) (collOmegaOfSigma v vStar σ)) •
        collOmegaOfSigma v vStar σ = (m₂ / (m₁ + m₂)) • z := by
      simpa only [show (2 * m₂ / (m₁ + m₂)) * (1 / 2 : ℝ) = m₂ / (m₁ + m₂) by
        field_simp [hm]] using hz'
    rw [multiElasticPostVel_apply, multiSigmaPostVel_apply, collCenterOfMass_def, hexp]
    dsimp [z]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hm]; ring
  · have hz' := congr_arg (fun u ↦ (2 * m₁ / (m₁ + m₂)) • u) hproj
    rw [smul_smul, smul_smul] at hz'
    have hexp : ((2 * m₁ / (m₁ + m₂)) * inner ℝ (v - vStar) (collOmegaOfSigma v vStar σ)) •
        collOmegaOfSigma v vStar σ = (m₁ / (m₁ + m₂)) • z := by
      simpa only [show (2 * m₁ / (m₁ + m₂)) * (1 / 2 : ℝ) = m₁ / (m₁ + m₂) by
        field_simp [hm]] using hz'
    rw [multiElasticPostVelStar_apply, multiSigmaPostVelStar_apply, collCenterOfMass_def, hexp]
    dsimp [z]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hm]; ring

end PostVelRepresentations

/-! ### Section 2: Conservation Laws and Center-of-Mass Deflection Geometry -/

section ConservationAndGeometry

variable {d : ℕ}

private lemma weighted_norm_sq_decomp (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0)
    (x y : EuclideanSpace ℝ (Fin d)) :
    m₁ * ‖x‖ ^ 2 + m₂ * ‖y‖ ^ 2 =
      (m₁ + m₂) * ‖collCenterOfMass m₁ m₂ x y‖ ^ 2 + collReducedMass m₁ m₂ * ‖x - y‖ ^ 2 := by
  have h1 : ‖collCenterOfMass m₁ m₂ x y‖ ^ 2 =
      (m₁ / (m₁ + m₂)) ^ 2 * ‖x‖ ^ 2 +
        2 * (m₁ / (m₁ + m₂)) * (m₂ / (m₁ + m₂)) * inner ℝ x y +
        (m₂ / (m₁ + m₂)) ^ 2 * ‖y‖ ^ 2 := by
    rw [collCenterOfMass_def, norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
      conj_trivial]; ring
  rw [h1, norm_sub_sq_real, collReducedMass_def]
  field_simp [hm]; ring

/-- Conservation of total momentum in the unequal-mass $\omega$-representation:
$m_1 v' + m_2 v_*' = m_1 v + m_2 v_*$. -/
lemma multiElasticPostVel_weighted_add (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0)
    (v vStar ω : EuclideanSpace ℝ (Fin d)) :
    m₁ • multiElasticPostVel m₁ m₂ v vStar ω +
        m₂ • multiElasticPostVelStar m₁ m₂ v vStar ω =
      m₁ • v + m₂ • vStar := by
  ext i
  simp only [multiElasticPostVel_apply, multiElasticPostVelStar_apply, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hm]; ring

/-- Conservation of total momentum in the unequal-mass $\sigma$-representation:
$m_1 v' + m_2 v_*' = m_1 v + m_2 v_*$. -/
lemma multiSigmaPostVel_weighted_add (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0)
    (v vStar σ : EuclideanSpace ℝ (Fin d)) :
    m₁ • multiSigmaPostVel m₁ m₂ v vStar σ +
        m₂ • multiSigmaPostVelStar m₁ m₂ v vStar σ =
      m₁ • v + m₂ • vStar := by
  ext i
  simp only [multiSigmaPostVel_apply, multiSigmaPostVelStar_apply, collCenterOfMass_def,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hm]; ring

/-- Center-of-mass preservation in the $\omega$-representation. -/
lemma collCenterOfMass_multiElasticPostVel (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0)
    (v vStar ω : EuclideanSpace ℝ (Fin d)) :
    collCenterOfMass m₁ m₂ (multiElasticPostVel m₁ m₂ v vStar ω)
        (multiElasticPostVelStar m₁ m₂ v vStar ω) =
      collCenterOfMass m₁ m₂ v vStar := by
  have h := multiElasticPostVel_weighted_add m₁ m₂ hm v vStar ω
  rw [collCenterOfMass_def, collCenterOfMass_def,
    show (m₁ / (m₁ + m₂)) • multiElasticPostVel m₁ m₂ v vStar ω +
        (m₂ / (m₁ + m₂)) • multiElasticPostVelStar m₁ m₂ v vStar ω =
      (m₁ + m₂)⁻¹ • (m₁ • multiElasticPostVel m₁ m₂ v vStar ω +
        m₂ • multiElasticPostVelStar m₁ m₂ v vStar ω) by
      simp only [smul_add, smul_smul]; congr 2 <;> ring, h,
    smul_add, smul_smul, smul_smul]; congr 2 <;> ring

/-- Center-of-mass preservation in the $\sigma$-representation. -/
lemma collCenterOfMass_multiSigmaPostVel (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0)
    (v vStar σ : EuclideanSpace ℝ (Fin d)) :
    collCenterOfMass m₁ m₂ (multiSigmaPostVel m₁ m₂ v vStar σ)
        (multiSigmaPostVelStar m₁ m₂ v vStar σ) =
      collCenterOfMass m₁ m₂ v vStar := by
  have h := multiSigmaPostVel_weighted_add m₁ m₂ hm v vStar σ
  rw [collCenterOfMass_def, collCenterOfMass_def,
    show (m₁ / (m₁ + m₂)) • multiSigmaPostVel m₁ m₂ v vStar σ +
        (m₂ / (m₁ + m₂)) • multiSigmaPostVelStar m₁ m₂ v vStar σ =
      (m₁ + m₂)⁻¹ • (m₁ • multiSigmaPostVel m₁ m₂ v vStar σ +
        m₂ • multiSigmaPostVelStar m₁ m₂ v vStar σ) by
      simp only [smul_add, smul_smul]; congr 2 <;> ring, h,
    smul_add, smul_smul, smul_smul]; congr 2 <;> ring

/-- Post-collisional relative velocity $v' - v_*' = (v - v_*) - 2 \langle v - v_*, \omega \rangle
\omega$ in the $\omega$-representation. -/
lemma multiElasticPostVel_sub_multiElasticPostVelStar (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0)
    (v vStar ω : EuclideanSpace ℝ (Fin d)) :
    multiElasticPostVel m₁ m₂ v vStar ω - multiElasticPostVelStar m₁ m₂ v vStar ω =
      (v - vStar) - (2 * inner ℝ (v - vStar) ω) • ω := by
  ext i
  simp only [multiElasticPostVel_apply, multiElasticPostVelStar_apply, PiLp.sub_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hm]; ring

/-- Post-collisional relative velocity $v' - v_*' = \lVert v - v_* \rVert \sigma$ in the
$\sigma$-representation. -/
lemma multiSigmaPostVel_sub_multiSigmaPostVelStar (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0)
    (v vStar σ : EuclideanSpace ℝ (Fin d)) :
    multiSigmaPostVel m₁ m₂ v vStar σ - multiSigmaPostVelStar m₁ m₂ v vStar σ =
      ‖v - vStar‖ • σ := by
  ext i
  simp only [multiSigmaPostVel_apply, multiSigmaPostVelStar_apply, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  field_simp [hm]; ring

/-- Preservation of relative speed $\lVert v' - v_*' \rVert = \lVert v - v_* \rVert$ in the
$\omega$-representation for unit $\omega$. -/
lemma norm_multiElasticPostVel_sub_eq (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0)
    (v vStar : EuclideanSpace ℝ (Fin d)) {ω : EuclideanSpace ℝ (Fin d)} (hω : ‖ω‖ = 1) :
    ‖multiElasticPostVel m₁ m₂ v vStar ω - multiElasticPostVelStar m₁ m₂ v vStar ω‖ =
      ‖v - vStar‖ := by
  have hsq : ‖multiElasticPostVel m₁ m₂ v vStar ω -
      multiElasticPostVelStar m₁ m₂ v vStar ω‖ ^ 2 = ‖v - vStar‖ ^ 2 := by
    rw [multiElasticPostVel_sub_multiElasticPostVelStar m₁ m₂ hm, norm_sub_sq_real, norm_smul,
      Real.norm_eq_abs, hω, mul_one, sq_abs, inner_smul_right]; ring
  nlinarith [norm_nonneg (multiElasticPostVel m₁ m₂ v vStar ω -
    multiElasticPostVelStar m₁ m₂ v vStar ω), norm_nonneg (v - vStar)]

/-- Preservation of relative speed $\lVert v' - v_*' \rVert = \lVert v - v_* \rVert$ in the
$\sigma$-representation for unit $\sigma$. -/
lemma norm_multiSigmaPostVel_sub_eq (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0)
    (v vStar : EuclideanSpace ℝ (Fin d)) {σ : EuclideanSpace ℝ (Fin d)} (hσ : ‖σ‖ = 1) :
    ‖multiSigmaPostVel m₁ m₂ v vStar σ - multiSigmaPostVelStar m₁ m₂ v vStar σ‖ =
      ‖v - vStar‖ := by
  rw [multiSigmaPostVel_sub_multiSigmaPostVelStar m₁ m₂ hm, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), hσ, mul_one]

/-- Conservation of total kinetic energy $m_1 \lVert v' \rVert^2 + m_2 \lVert v_*' \rVert^2 =
m_1 \lVert v \rVert^2 + m_2 \lVert v_* \rVert^2$ in the $\omega$-representation. -/
theorem multiElasticPostVel_weighted_norm_sq (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0)
    (v vStar : EuclideanSpace ℝ (Fin d)) {ω : EuclideanSpace ℝ (Fin d)} (hω : ‖ω‖ = 1) :
    m₁ * ‖multiElasticPostVel m₁ m₂ v vStar ω‖ ^ 2 +
        m₂ * ‖multiElasticPostVelStar m₁ m₂ v vStar ω‖ ^ 2 =
      m₁ * ‖v‖ ^ 2 + m₂ * ‖vStar‖ ^ 2 := by
  rw [weighted_norm_sq_decomp m₁ m₂ hm, collCenterOfMass_multiElasticPostVel m₁ m₂ hm,
    norm_multiElasticPostVel_sub_eq m₁ m₂ hm v vStar hω, ← weighted_norm_sq_decomp m₁ m₂ hm]

/-- Conservation of total kinetic energy $m_1 \lVert v' \rVert^2 + m_2 \lVert v_*' \rVert^2 =
m_1 \lVert v \rVert^2 + m_2 \lVert v_* \rVert^2$ in the $\sigma$-representation. -/
theorem multiSigmaPostVel_weighted_norm_sq (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0)
    (v vStar : EuclideanSpace ℝ (Fin d)) {σ : EuclideanSpace ℝ (Fin d)} (hσ : ‖σ‖ = 1) :
    m₁ * ‖multiSigmaPostVel m₁ m₂ v vStar σ‖ ^ 2 +
        m₂ * ‖multiSigmaPostVelStar m₁ m₂ v vStar σ‖ ^ 2 =
      m₁ * ‖v‖ ^ 2 + m₂ * ‖vStar‖ ^ 2 := by
  rw [weighted_norm_sq_decomp m₁ m₂ hm, collCenterOfMass_multiSigmaPostVel m₁ m₂ hm,
    norm_multiSigmaPostVel_sub_eq m₁ m₂ hm v vStar hσ, ← weighted_norm_sq_decomp m₁ m₂ hm]

/-- Concentric-sphere radius of $v'$ around the center of mass $\mathcal{V}$:
$\lVert v' - \mathcal{V} \rVert = \lVert v - \mathcal{V} \rVert =
\frac{\lvert m_2 \rvert}{\lvert m_1 + m_2 \rvert} \lVert v - v_* \rVert$. -/
theorem norm_multiSigmaPostVel_sub_centerOfMass (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0)
    (v vStar : EuclideanSpace ℝ (Fin d)) {σ : EuclideanSpace ℝ (Fin d)} (hσ : ‖σ‖ = 1) :
    ‖multiSigmaPostVel m₁ m₂ v vStar σ - collCenterOfMass m₁ m₂ v vStar‖ =
      ‖v - collCenterOfMass m₁ m₂ v vStar‖ := by
  rw [multiSigmaPostVel_apply, add_sub_cancel_left, sub_collCenterOfMass m₁ m₂ hm, norm_smul,
    norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (norm_nonneg (v - vStar)), hσ, mul_one]

/-- Concentric-sphere radius of $v_*'$ around the center of mass $\mathcal{V}$:
$\lVert v_*' - \mathcal{V} \rVert = \lVert v_* - \mathcal{V} \rVert$. -/
theorem norm_multiSigmaPostVelStar_sub_centerOfMass (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0)
    (v vStar : EuclideanSpace ℝ (Fin d)) {σ : EuclideanSpace ℝ (Fin d)} (hσ : ‖σ‖ = 1) :
    ‖multiSigmaPostVelStar m₁ m₂ v vStar σ - collCenterOfMass m₁ m₂ v vStar‖ =
      ‖vStar - collCenterOfMass m₁ m₂ v vStar‖ := by
  rw [multiSigmaPostVelStar_apply, sub_sub_cancel_left, norm_neg,
    snd_sub_collCenterOfMass m₁ m₂ hm, norm_neg, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg (v - vStar)), hσ, mul_one]

/-- Coplanarity of the pre- and post-collisional velocities: all four displacement vectors from
$\mathcal{V}$ belong to $\mathrm{span}_{\mathbb{R}}\{\sigma, v - v_*\}$. -/
theorem multiSigmaPostVel_sub_centerOfMass_mem_span (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0)
    (v vStar σ : EuclideanSpace ℝ (Fin d)) :
    v - collCenterOfMass m₁ m₂ v vStar ∈ Submodule.span ℝ {σ, v - vStar} ∧
      vStar - collCenterOfMass m₁ m₂ v vStar ∈ Submodule.span ℝ {σ, v - vStar} ∧
      multiSigmaPostVel m₁ m₂ v vStar σ - collCenterOfMass m₁ m₂ v vStar ∈
        Submodule.span ℝ {σ, v - vStar} ∧
      multiSigmaPostVelStar m₁ m₂ v vStar σ - collCenterOfMass m₁ m₂ v vStar ∈
        Submodule.span ℝ {σ, v - vStar} := by
  have hvv : v - vStar ∈ Submodule.span ℝ ({σ, v - vStar} : Set (EuclideanSpace ℝ (Fin d))) :=
    Submodule.subset_span (by simp)
  have hσ : σ ∈ Submodule.span ℝ ({σ, v - vStar} : Set (EuclideanSpace ℝ (Fin d))) :=
    Submodule.subset_span (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sub_collCenterOfMass m₁ m₂ hm]; exact Submodule.smul_mem _ _ hvv
  · rw [snd_sub_collCenterOfMass m₁ m₂ hm]; exact Submodule.neg_mem _ (Submodule.smul_mem _ _ hvv)
  · rw [multiSigmaPostVel_apply, add_sub_cancel_left]; exact Submodule.smul_mem _ _ hσ
  · rw [multiSigmaPostVelStar_apply, sub_sub_cancel_left]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ hσ)

/-- Deflection-angle cosine $\cos\theta = \langle \frac{v - v_*}{\lVert v - v_* \rVert}, \sigma
\rangle$ for binary elastic collisions. -/
noncomputable def collCosTheta (v vStar σ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  inner ℝ (‖v - vStar‖⁻¹ • (v - vStar)) σ

/-- Unfolding identity for `collCosTheta`. -/
theorem collCosTheta_def (v vStar σ : EuclideanSpace ℝ (Fin d)) :
    collCosTheta v vStar σ = inner ℝ (‖v - vStar‖⁻¹ • (v - vStar)) σ := by rfl

/-- Bound $\lvert \cos\theta \rvert \le 1$ whenever $\lVert \sigma \rVert \le 1$. -/
lemma abs_collCosTheta_le_one (v vStar : EuclideanSpace ℝ (Fin d))
    {σ : EuclideanSpace ℝ (Fin d)} (hσ : ‖σ‖ ≤ 1) :
    |collCosTheta v vStar σ| ≤ 1 := by
  rw [collCosTheta_def]
  have hunit : ‖‖v - vStar‖⁻¹ • (v - vStar)‖ ≤ 1 := by
    by_cases hvv : v - vStar = 0
    · simp [hvv]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hvv)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvv)]
  calc
    |inner ℝ (‖v - vStar‖⁻¹ • (v - vStar)) σ| ≤ ‖‖v - vStar‖⁻¹ • (v - vStar)‖ * ‖σ‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ 1 * 1 := mul_le_mul hunit hσ (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Relationship $\langle v - \mathcal{V}, v' - \mathcal{V} \rangle =
\cos\theta\,\lVert v - \mathcal{V} \rVert \lVert v' - \mathcal{V} \rVert$ in the
$\sigma$-representation whenever $m_1 + m_2 \neq 0$. -/
lemma inner_sub_centerOfMass_multiSigmaPostVel (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0)
    (v vStar : EuclideanSpace ℝ (Fin d)) {σ : EuclideanSpace ℝ (Fin d)} (hσ : ‖σ‖ = 1) :
    inner ℝ (v - collCenterOfMass m₁ m₂ v vStar)
        (multiSigmaPostVel m₁ m₂ v vStar σ - collCenterOfMass m₁ m₂ v vStar) =
      collCosTheta v vStar σ *
        (‖v - collCenterOfMass m₁ m₂ v vStar‖ *
          ‖multiSigmaPostVel m₁ m₂ v vStar σ - collCenterOfMass m₁ m₂ v vStar‖) := by
  by_cases hvv : v - vStar = 0
  · have heq : v = vStar := sub_eq_zero.mp hvv
    subst heq; simp [collCenterOfMass_self m₁ m₂ hm]
  · have hne : ‖v - vStar‖ ≠ 0 := norm_ne_zero_iff.mpr hvv
    rw [sub_collCenterOfMass m₁ m₂ hm, multiSigmaPostVel_apply, add_sub_cancel_left,
      inner_smul_left, inner_smul_right, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      hσ, mul_one, abs_mul, abs_of_nonneg (norm_nonneg (v - vStar)), collCosTheta_def,
      inner_smul_left, conj_trivial, conj_trivial]
    have habs : |m₂ / (m₁ + m₂)| * |m₂ / (m₁ + m₂)| = (m₂ / (m₁ + m₂)) ^ 2 := by
      rw [← sq, sq_abs]
    calc (m₂ / (m₁ + m₂)) * (m₂ / (m₁ + m₂) * ‖v - vStar‖ * inner ℝ (v - vStar) σ)
      _ = (m₂ / (m₁ + m₂)) ^ 2 * (‖v - vStar‖ * inner ℝ (v - vStar) σ) := by ring
      _ = (|m₂ / (m₁ + m₂)| * |m₂ / (m₁ + m₂)|) * (‖v - vStar‖ * inner ℝ (v - vStar) σ) := by
          rw [habs]
      _ = ‖v - vStar‖⁻¹ * inner ℝ (v - vStar) σ *
          (|m₂ / (m₁ + m₂)| * ‖v - vStar‖ * (|m₂ / (m₁ + m₂)| * ‖v - vStar‖)) := by
          field_simp [hne, hm]

end ConservationAndGeometry

/-! ### Section 3: Surface Measure Bridge and Measure-Preserving Involutions -/

section MeasureBridgeAndInvolutions

/-- `BoltzmannCollision.sphereSurfaceMeasure d` equals the pushforward of
`KineticTransport.sphereMeasure d` along `Subtype.val : UnitSphere d → ℝ^d`. -/
theorem sphereSurfaceMeasure_eq_map_sphereMeasure (d : ℕ) :
    sphereSurfaceMeasure d =
      (KineticTransport.sphereMeasure d).map (Subtype.val : KineticTransport.UnitSphere d → _) := by
  ext s hs
  have hrad : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖⁻¹ • x) :=
    continuous_norm.measurable.inv.smul measurable_id
  rw [sphereSurfaceMeasure_def, smul_apply, smul_eq_mul, Measure.map_apply hrad hs,
    Measure.restrict_apply (hrad hs), Measure.map_apply measurable_subtype_coe hs,
    KineticTransport.sphereMeasure_def, Measure.toSphere_apply' volume (measurable_subtype_coe hs),
    finrank_euclideanSpace_fin, ENNReal.ofReal_natCast]
  congr 1
  have hset : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖⁻¹ • x) ⁻¹' s ∩ puncturedUnitBall d =
      Set.Ioo (0 : ℝ) 1 •
        (Subtype.val '' (Subtype.val ⁻¹' s : Set (KineticTransport.UnitSphere d))) := by
    ext x; constructor
    · rintro ⟨hxs, hxb⟩
      rw [mem_puncturedUnitBall] at hxb
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hxb.2
      refine ⟨‖x‖, ⟨hx_pos, hxb.1⟩, ‖x‖⁻¹ • x, ⟨⟨‖x‖⁻¹ • x, ?_⟩, hxs, rfl⟩, ?_⟩
      · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
      · dsimp only; rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
    · rintro ⟨r, hr, y, ⟨⟨u, hu_sph⟩, hu_s, rfl⟩, hxy⟩
      dsimp only at hxy; subst hxy
      rw [Metric.mem_sphere, dist_zero_right] at hu_sph
      have hnorm : ‖r • u‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, hu_sph, mul_one]
      have hproj : ‖r • u‖⁻¹ • (r • u) = u := by
        rw [hnorm, smul_smul, inv_mul_cancel₀ hr.1.ne', one_smul]
      exact ⟨by simpa [hproj] using hu_s, mem_puncturedUnitBall.mpr
        ⟨by rw [hnorm]; exact hr.2,
          fun h0 ↦ by rw [h0, norm_zero] at hnorm; linarith [hr.1]⟩⟩
  rw [hset]

/-- Conversion between integration against `sphereSurfaceMeasure d` and
`KineticTransport.sphereMeasure d`. -/
theorem integral_sphereSurfaceMeasure_eq {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : StronglyMeasurable f) :
    (∫ ω, f ω ∂sphereSurfaceMeasure d) =
      ∫ σ : KineticTransport.UnitSphere d, f σ.1 ∂KineticTransport.sphereMeasure d := by
  rw [sphereSurfaceMeasure_eq_map_sphereMeasure,
    integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable]

/-- Real total surface area of `sphereSurfaceMeasure d` equals `KineticTransport.sphereArea d`. -/
theorem sphereSurfaceMeasure_real_univ (d : ℕ) :
    (sphereSurfaceMeasure d).real Set.univ = KineticTransport.sphereArea d := by
  rw [sphereSurfaceMeasure_eq_map_sphereMeasure, Measure.real_def,
    Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ,
    ← Measure.real_def, KineticTransport.sphereArea_def]

/-- In particular, `(sphereSurfaceMeasure 3).real Set.univ = 4 * Real.pi`. -/
@[simp]
lemma sphereSurfaceMeasure_real_univ_three :
    (sphereSurfaceMeasure 3).real Set.univ = 4 * Real.pi := by
  rw [sphereSurfaceMeasure_real_univ, KineticTransport.sphereArea_three]

/-- Isotropic vanishing of the first vector moment over `sphereSurfaceMeasure d`:
$\int_{\mathbb{S}^{d-1}} \omega \, d\sigma = 0$. -/
theorem integral_sphereSurfaceMeasure_id (d : ℕ) :
    (∫ ω : EuclideanSpace ℝ (Fin d), ω ∂sphereSurfaceMeasure d) = 0 := by
  change (∫ ω : EuclideanSpace ℝ (Fin d), id ω ∂sphereSurfaceMeasure d) = 0
  rw [integral_sphereSurfaceMeasure_eq continuous_id.stronglyMeasurable]
  ext i
  have heval := ContinuousLinearMap.integral_comp_comm (μ := KineticTransport.sphereMeasure d)
    (EuclideanSpace.proj (𝕜 := ℝ) i)
    (Continuous.integrable_of_hasCompactSupport
      (continuous_subtype_val :
        Continuous (Subtype.val : KineticTransport.UnitSphere d → EuclideanSpace ℝ (Fin d)))
      (HasCompactSupport.of_compactSpace _))
  change (EuclideanSpace.proj (𝕜 := ℝ) i)
    (∫ σ : KineticTransport.UnitSphere d, σ.1 ∂KineticTransport.sphereMeasure d) = 0
  rw [← heval]
  exact KineticTransport.integral_sphere_coord_eq_zero i

/-- Isotropic vanishing of every linear functional $\omega \mapsto \langle \omega, u \rangle$
over `sphereSurfaceMeasure d`. -/
theorem integral_sphereSurfaceMeasure_inner {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    (∫ ω, inner ℝ ω u ∂sphereSurfaceMeasure d) = 0 := by
  rw [integral_sphereSurfaceMeasure_eq (continuous_id.inner continuous_const).stronglyMeasurable]
  exact KineticTransport.integral_sphere_inner_eq_zero u

variable {d : ℕ}

/-- Involutivity of the first unequal-mass $\omega$-representation velocity for unit $\omega$. -/
lemma multiElasticPostVel_involutive (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0)
    (v vStar : EuclideanSpace ℝ (Fin d)) {ω : EuclideanSpace ℝ (Fin d)} (hω : ‖ω‖ = 1) :
    multiElasticPostVel m₁ m₂ (multiElasticPostVel m₁ m₂ v vStar ω)
      (multiElasticPostVelStar m₁ m₂ v vStar ω) ω = v := by
  have hsub := multiElasticPostVel_sub_multiElasticPostVelStar m₁ m₂ hm v vStar ω
  have hin : inner ℝ (multiElasticPostVel m₁ m₂ v vStar ω -
      multiElasticPostVelStar m₁ m₂ v vStar ω) ω = -inner ℝ (v - vStar) ω := by
    rw [hsub, inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hω]
    ring
  conv_lhs => rw [multiElasticPostVel_apply]
  rw [hin, multiElasticPostVel_apply]
  ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Involutivity of the second unequal-mass $\omega$-representation velocity for unit $\omega$. -/
lemma multiElasticPostVelStar_involutive (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0)
    (v vStar : EuclideanSpace ℝ (Fin d)) {ω : EuclideanSpace ℝ (Fin d)} (hω : ‖ω‖ = 1) :
    multiElasticPostVelStar m₁ m₂ (multiElasticPostVel m₁ m₂ v vStar ω)
      (multiElasticPostVelStar m₁ m₂ v vStar ω) ω = vStar := by
  have hsub := multiElasticPostVel_sub_multiElasticPostVelStar m₁ m₂ hm v vStar ω
  have hin : inner ℝ (multiElasticPostVel m₁ m₂ v vStar ω -
      multiElasticPostVelStar m₁ m₂ v vStar ω) ω = -inner ℝ (v - vStar) ω := by
    rw [hsub, inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hω]
    ring
  conv_lhs => rw [multiElasticPostVelStar_apply]
  rw [hin, multiElasticPostVelStar_apply]
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Two-particle $\mathbb{R}$-linear unequal-mass elastic collision map $T_{m_1, m_2, \omega}$
on $\mathbb{R}^d \times \mathbb{R}^d$. -/
noncomputable def multiElasticCollisionLinearMap (m₁ m₂ : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) where
  toFun p := (multiElasticPostVel m₁ m₂ p.1 p.2 ω, multiElasticPostVelStar m₁ m₂ p.1 p.2 ω)
  map_add' p q := Prod.ext
    (by
      ext i
      simp only [multiElasticPostVel_apply, Prod.fst_add, Prod.snd_add, PiLp.add_apply,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      rw [add_sub_add_comm, inner_add_left]; ring)
    (by
      ext i
      simp only [multiElasticPostVelStar_apply, Prod.fst_add, Prod.snd_add, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      rw [add_sub_add_comm, inner_add_left]; ring)
  map_smul' c p := Prod.ext
    (by
      ext i
      simp only [multiElasticPostVel_apply, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [← smul_sub, inner_smul_left, conj_trivial]; ring)
    (by
      ext i
      simp only [multiElasticPostVelStar_apply, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd,
        PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      rw [← smul_sub, inner_smul_left, conj_trivial]; ring)

/-- Involutive continuous $\mathbb{R}$-linear equivalence for unequal-mass elastic collisions in
the $\omega$-representation. -/
noncomputable def multiElasticCollisionEquiv (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0)
    (ω : EuclideanSpace ℝ (Fin d)) (hω : ‖ω‖ = 1) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  (LinearEquiv.ofInvolutive (multiElasticCollisionLinearMap m₁ m₂ ω) fun p ↦
    Prod.ext (multiElasticPostVel_involutive m₁ m₂ hm p.1 p.2 hω)
      (multiElasticPostVelStar_involutive m₁ m₂ hm p.1 p.2 hω)).toContinuousLinearEquiv

@[simp, grind =]
lemma multiElasticCollisionEquiv_apply (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0)
    (ω : EuclideanSpace ℝ (Fin d)) (hω : ‖ω‖ = 1)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    multiElasticCollisionEquiv m₁ m₂ hm ω hω p =
      (multiElasticPostVel m₁ m₂ p.1 p.2 ω, multiElasticPostVelStar m₁ m₂ p.1 p.2 ω) := by rfl

/-- Measure preservation of the unequal-mass $\omega$-collision involution on
$\mathbb{R}^d \times \mathbb{R}^d$. -/
theorem measurePreserving_multiElasticCollisionEquiv (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0)
    (ω : EuclideanSpace ℝ (Fin d)) (hω : ‖ω‖ = 1) :
    MeasurePreserving (multiElasticCollisionEquiv m₁ m₂ hm ω hω) volume volume := by
  let f := LinearEquiv.ofInvolutive (multiElasticCollisionLinearMap m₁ m₂ ω) fun p ↦
    Prod.ext (multiElasticPostVel_involutive m₁ m₂ hm p.1 p.2 hω)
      (multiElasticPostVelStar_involutive m₁ m₂ hm p.1 p.2 hω)
  have : (volume : Measure (EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
  have hinv : ∀ p, f (f p) = p := fun p ↦
    Prod.ext (multiElasticPostVel_involutive m₁ m₂ hm p.1 p.2 hω)
      (multiElasticPostVelStar_involutive m₁ m₂ hm p.1 p.2 hω)
  have hdet_sq : LinearMap.det f.toLinearMap * LinearMap.det f.toLinearMap = 1 := by
    rw [← LinearMap.det_comp, show f.toLinearMap.comp f.toLinearMap = LinearMap.id from
      LinearMap.ext hinv, LinearMap.det_id]
  have habs : |LinearMap.det f.toLinearMap| = 1 := by
    nlinarith [abs_nonneg (LinearMap.det f.toLinearMap),
      show |LinearMap.det f.toLinearMap| * |LinearMap.det f.toLinearMap| = 1 by
        rw [← abs_mul, hdet_sq, abs_one]]
  have hsymm : f.symm = f := LinearEquiv.ext fun p ↦ f.symm_apply_eq.mpr (hinv p).symm
  have hmeas : Measurable (multiElasticCollisionEquiv m₁ m₂ hm ω hω) :=
    (multiElasticCollisionEquiv m₁ m₂ hm ω hω).continuous.measurable
  refine ⟨hmeas, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hmeas hs, show ⇑(multiElasticCollisionEquiv m₁ m₂ hm ω hω) = ⇑f from rfl,
    Measure.addHaar_preimage_linearEquiv volume f, hsymm, habs, ENNReal.ofReal_one, one_mul]

/-- Unequal-mass $\sigma$-representation involution
$((v, v_*), \sigma) \mapsto ((v'_\sigma, v'_{*,\sigma}), \frac{v - v_*}{\lVert v - v_* \rVert})$ on
$(\mathbb{R}^d \times \mathbb{R}^d) \times \mathbb{R}^d$. -/
noncomputable def multiSigmaTransform (m₁ m₂ : ℝ)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) :=
  ((multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2, multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2),
    ‖q.1.1 - q.1.2‖⁻¹ • (q.1.1 - q.1.2))

@[simp, grind =]
lemma multiSigmaTransform_apply (m₁ m₂ : ℝ)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :
    multiSigmaTransform m₁ m₂ q =
      ((multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2, multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2),
        ‖q.1.1 - q.1.2‖⁻¹ • (q.1.1 - q.1.2)) := by rfl

lemma measurable_multiSigmaTransform (m₁ m₂ : ℝ) :
    Measurable (multiSigmaTransform (d := d) m₁ m₂) := by
  have hc1 : Continuous (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦ multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) := by
    simp only [multiSigmaPostVel_apply, collCenterOfMass_def]; fun_prop
  have hc2 : Continuous (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦ multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2) := by
    simp only [multiSigmaPostVelStar_apply, collCenterOfMass_def]; fun_prop
  have hm3 : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦ ‖q.1.1 - q.1.2‖⁻¹ • (q.1.1 - q.1.2)) :=
    ((continuous_norm.comp (continuous_fst.fst.sub continuous_fst.snd)).measurable.inv).smul
      (measurable_fst.fst.sub measurable_fst.snd)
  exact (hc1.measurable.prodMk hc2.measurable).prodMk hm3

/-- Involutivity of `multiSigmaTransform` whenever $m_1 + m_2 \neq 0$, $v \neq v_*$, and
$\lVert \sigma \rVert = 1$. -/
lemma multiSigmaTransform_involutive (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0)
    {q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)}
    (hvv : q.1.1 ≠ q.1.2) (hσ : ‖q.2‖ = 1) :
    multiSigmaTransform m₁ m₂ (multiSigmaTransform m₁ m₂ q) = q := by
  have hsub := multiSigmaPostVel_sub_multiSigmaPostVelStar m₁ m₂ hm q.1.1 q.1.2 q.2
  have hnorm := norm_multiSigmaPostVel_sub_eq m₁ m₂ hm q.1.1 q.1.2 hσ
  have hcm := collCenterOfMass_multiSigmaPostVel m₁ m₂ hm q.1.1 q.1.2 q.2
  have hne : ‖q.1.1 - q.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hvv)
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · rw [multiSigmaTransform_apply, multiSigmaTransform_apply]
    dsimp only
    rw [multiSigmaPostVel_apply, hcm, hnorm, smul_smul, mul_assoc, mul_inv_cancel₀ hne, mul_one]
    ext i; simp only [collCenterOfMass_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]; field_simp [hm]; ring
  · rw [multiSigmaTransform_apply, multiSigmaTransform_apply]
    dsimp only
    rw [multiSigmaPostVelStar_apply, hcm, hnorm, smul_smul, mul_assoc, mul_inv_cancel₀ hne, mul_one]
    ext i; simp only [collCenterOfMass_def, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]; field_simp [hm]; ring
  · rw [multiSigmaTransform_apply, multiSigmaTransform_apply]
    dsimp only
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hσ, mul_one, smul_smul,
      inv_mul_cancel₀ hne, one_smul]

private noncomputable def collCenterDiffLinearEquiv (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) where
  toFun p := (collCenterOfMass m₁ m₂ p.1 p.2, p.1 - p.2)
  invFun p := (p.1 + (m₂ / (m₁ + m₂)) • p.2, p.1 - (m₁ / (m₁ + m₂)) • p.2)
  map_add' p q := Prod.ext
    (by
      ext i
      simp only [collCenterOfMass_def, Prod.fst_add, Prod.snd_add, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]; ring)
    (by ext i; simp [Prod.fst_add, Prod.snd_add]; ring)
  map_smul' c p := Prod.ext
    (by
      ext i
      simp only [collCenterOfMass_def, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
    (by ext i; simp [Prod.smul_fst, Prod.smul_snd]; ring)
  left_inv p := Prod.ext
    (by
      ext i
      simp only [collCenterOfMass_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul]; field_simp [hm]; ring)
    (by
      ext i
      simp only [collCenterOfMass_def, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]; field_simp [hm]; ring)
  right_inv p := Prod.ext
    (by
      ext i
      simp only [collCenterOfMass_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul]; field_simp [hm]; ring)
    (by
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hm]; ring)

private lemma det_collCenterDiffLinearEquiv (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0) :
    |LinearMap.det (collCenterDiffLinearEquiv (d := d) m₁ m₂ hm).toLinearMap| = 1 := by
  let L := collCenterDiffLinearEquiv (d := d) m₁ m₂ hm
  let L₁ : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun p ↦ (p.1 - (m₂ / (m₁ + m₂)) • p.2, p.2)
      map_add' := fun p q ↦ Prod.ext (by ext i; simp; ring) rfl
      map_smul' := fun c p ↦ Prod.ext (by ext i; simp; ring) rfl }
  let L₂ : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun p ↦ (p.1, p.1 - p.2)
      map_add' := fun p q ↦ Prod.ext rfl (by simp; abel)
      map_smul' := fun c p ↦ Prod.ext rfl (by simp [smul_sub]) }
  have hcomp : L.toLinearMap = L₁.comp L₂ := by
    refine LinearMap.ext fun p ↦ Prod.ext ?_ rfl
    ext i
    change (collCenterOfMass m₁ m₂ p.1 p.2) i = (p.1 - (m₂ / (m₁ + m₂)) • (p.1 - p.2)) i
    rw [collCenterOfMass_def]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hm]; ring
  have hL₂_inv : L₂.comp L₂ = LinearMap.id := LinearMap.ext fun p ↦ Prod.ext rfl (by simp [L₂])
  have hL₂_det : |LinearMap.det L₂| = 1 := by
    have hsq : LinearMap.det L₂ * LinearMap.det L₂ = 1 := by
      rw [← LinearMap.det_comp, hL₂_inv, LinearMap.det_id]
    nlinarith [abs_nonneg (LinearMap.det L₂),
      show |LinearMap.det L₂| * |LinearMap.det L₂| = 1 by rw [← abs_mul, hsq, abs_one]]
  let S : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun p ↦ (p.1 + (m₂ / (m₁ + m₂)) • p.2, -p.2)
      map_add' := fun p q ↦ Prod.ext (by simp [smul_add]; abel) (by simp; abel)
      map_smul' := fun c p ↦ Prod.ext (by ext i; simp; ring) (by simp) }
  have hS_inv : S.comp S = LinearMap.id := LinearMap.ext fun p ↦ Prod.ext
    (by
      ext i
      dsimp only [S, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
      simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring)
    (by
      ext i
      dsimp only [S, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
      simp only [PiLp.neg_apply]; ring)
  have hS_det : |LinearMap.det S| = 1 := by
    have hsq : LinearMap.det S * LinearMap.det S = 1 := by
      rw [← LinearMap.det_comp, hS_inv, LinearMap.det_id]
    nlinarith [abs_nonneg (LinearMap.det S),
      show |LinearMap.det S| * |LinearMap.det S| = 1 by rw [← abs_mul, hsq, abs_one]]
  let F : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun p ↦ (p.1, -p.2)
      map_add' := fun _ _ ↦ Prod.ext rfl (by simp; abel)
      map_smul' := fun _ _ ↦ Prod.ext rfl (by simp) }
  have hF_inv : F.comp F = LinearMap.id := LinearMap.ext fun p ↦ Prod.ext rfl (by simp [F])
  have hF_det : |LinearMap.det F| = 1 := by
    have hsq : LinearMap.det F * LinearMap.det F = 1 := by
      rw [← LinearMap.det_comp, hF_inv, LinearMap.det_id]
    nlinarith [abs_nonneg (LinearMap.det F),
      show |LinearMap.det F| * |LinearMap.det F| = 1 by rw [← abs_mul, hsq, abs_one]]
  have hL₁_eq : L₁ = S.comp F := LinearMap.ext fun p ↦ Prod.ext
    (by
      ext i
      dsimp only [L₁, S, F, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      ring)
    (by
      ext i
      dsimp only [L₁, S, F, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [PiLp.neg_apply]; ring)
  rw [hcomp, LinearMap.det_comp, hL₁_eq, LinearMap.det_comp, abs_mul, abs_mul, hS_det, hF_det,
    hL₂_det, one_mul, one_mul]

private lemma measurePreserving_collCenterDiff (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0) :
    MeasurePreserving
      ((collCenterDiffLinearEquiv (d := d) m₁ m₂ hm
        ).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv)
      volume volume := by
  let L := collCenterDiffLinearEquiv (d := d) m₁ m₂ hm
  have : (volume : Measure (EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
  have hmeas : Measurable L.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv :=
    L.toContinuousLinearEquiv.continuous.measurable
  refine ⟨hmeas, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hmeas hs,
    show ⇑L.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv = ⇑L from rfl,
    Measure.addHaar_preimage_linearEquiv volume L]
  have hdet_symm : |LinearMap.det L.symm.toLinearMap| = 1 := by
    have h1 : L.symm.toLinearMap.comp L.toLinearMap = LinearMap.id :=
      LinearMap.ext fun p ↦ L.left_inv p
    have hmul := congrArg (fun M ↦ |LinearMap.det M|) h1
    rw [LinearMap.det_comp, LinearMap.det_id, abs_mul, abs_one,
      det_collCenterDiffLinearEquiv m₁ m₂ hm, mul_one] at hmul
    exact hmul
  rw [hdet_symm, ENNReal.ofReal_one, one_mul]

private lemma measurePreserving_swapUnitSpheres {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μA : Measure α) (μB : Measure β) (μC : Measure γ) [SigmaFinite μB] [SigmaFinite μC] :
    MeasurePreserving (fun z : (α × (β × γ)) × β ↦ ((z.1.1, (z.2, z.1.2.2)), z.1.2.1))
      ((μA.prod (μB.prod μC)).prod μB) ((μA.prod (μB.prod μC)).prod μB) := by
  let f : (α × (β × γ)) × β → (α × (β × γ)) × β :=
    fun z ↦ ((z.1.1, (z.2, z.1.2.2)), z.1.2.1)
  have hf_meas : Measurable f := by fun_prop
  refine ⟨hf_meas, Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.map_apply hf_meas hA, ← lintegral_indicator_one hA,
    ← lintegral_indicator_one (hf_meas hA)]
  change (∫⁻ z, A.indicator 1 (f z) ∂((μA.prod (μB.prod μC)).prod μB)) =
    ∫⁻ z, A.indicator 1 z ∂((μA.prod (μB.prod μC)).prod μB)
  let g : (α × (β × γ)) × β → ℝ≥0∞ := A.indicator 1
  have hg : Measurable g := measurable_one.indicator hA
  change (∫⁻ z, (g ∘ f) z ∂((μA.prod (μB.prod μC)).prod μB)) =
    ∫⁻ z, g z ∂((μA.prod (μB.prod μC)).prod μB)
  rw [lintegral_prod _ (hg.comp hf_meas).aemeasurable, lintegral_prod _ hg.aemeasurable]
  rw [lintegral_prod _ (hg.comp hf_meas).lintegral_prod_right'.aemeasurable,
    lintegral_prod _ hg.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun a ↦ ?_
  dsimp only [Function.comp_apply, f]
  have hg_a : Measurable (fun q : (β × γ) × β ↦ g ((a, q.1), q.2)) :=
    hg.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hga_swap : Measurable (fun q : (β × γ) × β ↦ g ((a, (q.2, q.1.2)), q.1.1)) :=
    hg.comp ((measurable_const.prodMk (measurable_snd.prodMk measurable_fst.snd)).prodMk
      measurable_fst.fst)
  rw [lintegral_prod _ hga_swap.lintegral_prod_right'.aemeasurable,
    lintegral_prod _ hg_a.lintegral_prod_right'.aemeasurable]
  dsimp only
  have hs1 : (∫⁻ b : β, ∫⁻ bc : γ, ∫⁻ σ : β, g ((a, (σ, bc)), b) ∂μB ∂μC ∂μB) =
      ∫⁻ b : β, ∫⁻ σ : β, ∫⁻ bc : γ, g ((a, (σ, bc)), b) ∂μC ∂μB ∂μB :=
    lintegral_congr fun b ↦ lintegral_lintegral_swap
      (by exact (hg.comp ((measurable_const.prodMk (measurable_snd.prodMk measurable_fst)).prodMk
        measurable_const)).aemeasurable)
  have hs2 : (∫⁻ b : β, ∫⁻ σ : β, ∫⁻ bc : γ, g ((a, (σ, bc)), b) ∂μC ∂μB ∂μB) =
      ∫⁻ σ : β, ∫⁻ b : β, ∫⁻ bc : γ, g ((a, (σ, bc)), b) ∂μC ∂μB ∂μB :=
    lintegral_lintegral_swap (by
      exact (Measurable.lintegral_prod_right'
        (hg.comp ((measurable_const.prodMk (measurable_fst.snd.prodMk measurable_snd)).prodMk
          measurable_fst.fst))).aemeasurable)
  have hs3 : (∫⁻ σ : β, ∫⁻ b : β, ∫⁻ bc : γ, g ((a, (σ, bc)), b) ∂μC ∂μB ∂μB) =
      ∫⁻ σ : β, ∫⁻ bc : γ, ∫⁻ b : β, g ((a, (σ, bc)), b) ∂μB ∂μC ∂μB :=
    lintegral_congr fun σ ↦ lintegral_lintegral_swap
      (by exact (hg.comp ((measurable_const.prodMk (measurable_const.prodMk measurable_snd)).prodMk
        measurable_fst)).aemeasurable)
  exact hs1.trans (hs2.trans hs3)

private lemma nontrivial_euclideanSpace {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  Fin.pos_iff_nonempty.mp hd |>.elim fun i ↦
    ⟨⟨EuclideanSpace.single i 1, 0, fun h ↦ by simpa using congrArg (· i) h⟩⟩

private noncomputable def multiSigmaPolarChart {d : ℕ} (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0) :
    (EuclideanSpace ℝ (Fin d) × (KineticTransport.UnitSphere d × Set.Ioi (0 : ℝ))) ×
        KineticTransport.UnitSphere d →
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) :=
  fun z ↦ ((collCenterDiffLinearEquiv (d := d) m₁ m₂ hm).symm
    (z.1.1, z.1.2.2.1 • z.1.2.1.1), z.2.1)

private noncomputable def multiSigmaPolarSwap {d : ℕ} :
    ((EuclideanSpace ℝ (Fin d) × (KineticTransport.UnitSphere d × Set.Ioi (0 : ℝ))) ×
        KineticTransport.UnitSphere d) ≃ᵐ
      ((EuclideanSpace ℝ (Fin d) × (KineticTransport.UnitSphere d × Set.Ioi (0 : ℝ))) ×
        KineticTransport.UnitSphere d) where
  toFun z := ((z.1.1, (z.2, z.1.2.2)), z.1.2.1)
  invFun z := ((z.1.1, (z.2, z.1.2.2)), z.1.2.1)
  left_inv z := by rcases z with ⟨⟨_, ⟨_, _⟩⟩, _⟩; rfl
  right_inv z := by rcases z with ⟨⟨_, ⟨_, _⟩⟩, _⟩; rfl
  measurable_toFun :=
    (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd.snd)).prodMk
      measurable_fst.snd.fst
  measurable_invFun :=
    (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd.snd)).prodMk
      measurable_fst.snd.fst

private lemma measurableEmbedding_multiSigmaPolarChart {d : ℕ} (hd : 1 ≤ d) (m₁ m₂ : ℝ)
    (hm : m₁ + m₂ ≠ 0) :
    MeasurableEmbedding (multiSigmaPolarChart (d := d) m₁ m₂ hm) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace hd
  let L := collCenterDiffLinearEquiv (d := d) m₁ m₂ hm
  let H := homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d))
  have h1 : MeasurableEmbedding
      (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          KineticTransport.UnitSphere d ↦ (L.symm p.1, p.2.1)) :=
    (L.symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv).measurableEmbedding.prodMap
      (MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet)
  have h2 : MeasurableEmbedding
      (fun z : (EuclideanSpace ℝ (Fin d) × (KineticTransport.UnitSphere d × Set.Ioi (0 : ℝ))) ×
          KineticTransport.UnitSphere d ↦ ((z.1.1, (H.symm z.1.2).1), z.2)) :=
    ((MeasurableEmbedding.id.prodMap
      ((MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl).comp
        H.symm.toMeasurableEquiv.measurableEmbedding)).prodMap MeasurableEmbedding.id)
  exact h1.comp h2

private lemma measurePreserving_multiSigmaPolarChart {d : ℕ} (hd : 1 ≤ d) (m₁ m₂ : ℝ)
    (hm : m₁ + m₂ ≠ 0) :
    MeasurePreserving (multiSigmaPolarChart (d := d) m₁ m₂ hm)
      (((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
          ((KineticTransport.sphereMeasure d).prod
            (Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1)))).prod
        (KineticTransport.sphereMeasure d))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace hd
  let L := collCenterDiffLinearEquiv (d := d) m₁ m₂ hm
  let μV := (volume : Measure (EuclideanSpace ℝ (Fin d)))
  let μS := KineticTransport.sphereMeasure d
  let μR := Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1)
  let H := homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d))
  have hmp1 : MeasurePreserving
      (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          KineticTransport.UnitSphere d ↦ (L.symm p.1, p.2.1))
      ((μV.prod μV).prod μS) ((μV.prod μV).prod (sphereSurfaceMeasure d)) := by
    rw [sphereSurfaceMeasure_eq_map_sphereMeasure d]
    exact ((measurePreserving_collCenterDiff m₁ m₂ hm).symm
      L.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv).prod
      ⟨measurable_subtype_coe, rfl⟩
  have hH_symm : MeasurePreserving (fun y ↦ (H.symm y).1) (μS.prod μR) μV := by
    have h1 : MeasurePreserving (⇑H.symm) (μS.prod μR) (μV.comap Subtype.val) := by
      simpa [μS, μR, KineticTransport.sphereMeasure_def, finrank_euclideanSpace_fin] using
        (μV.measurePreserving_homeomorphUnitSphereProd).symm H.toMeasurableEquiv
    have h2 : MeasurePreserving (Subtype.val : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) → _)
        (μV.comap Subtype.val) μV := by
      refine ⟨measurable_subtype_coe, Measure.ext fun s hs ↦ ?_⟩
      rw [Measure.map_apply measurable_subtype_coe hs,
        comap_subtype_coe_apply (measurableSet_singleton _).compl,
        Subtype.image_preimage_coe, Set.inter_comm, ← Measure.restrict_apply hs,
        restrict_compl_singleton]
    exact h2.comp h1
  have hmp2 : MeasurePreserving
      (fun z : (EuclideanSpace ℝ (Fin d) × (KineticTransport.UnitSphere d × Set.Ioi (0 : ℝ))) ×
          KineticTransport.UnitSphere d ↦ ((z.1.1, (H.symm z.1.2).1), z.2))
      ((μV.prod (μS.prod μR)).prod μS) ((μV.prod μV).prod μS) :=
    ((MeasurePreserving.id μV).prod hH_symm).prod (MeasurePreserving.id μS)
  exact hmp1.comp hmp2

private lemma multiSigmaTransform_comp_polarChart {d : ℕ} (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0) :
    multiSigmaTransform m₁ m₂ ∘ multiSigmaPolarChart (d := d) m₁ m₂ hm =
      multiSigmaPolarChart (d := d) m₁ m₂ hm ∘ multiSigmaPolarSwap := by
  let L := collCenterDiffLinearEquiv (d := d) m₁ m₂ hm
  funext z
  rcases z with ⟨⟨V₀, ⟨u, r⟩⟩, σ⟩
  have hr_pos : 0 < r.1 := r.2
  have hu_norm : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hcm_eq : collCenterOfMass m₁ m₂ (L.symm (V₀, r.1 • u.1)).1
      (L.symm (V₀, r.1 • u.1)).2 = V₀ :=
    congrArg Prod.fst (L.right_inv (V₀, r.1 • u.1))
  have hdiff_eq : (L.symm (V₀, r.1 • u.1)).1 - (L.symm (V₀, r.1 • u.1)).2 = r.1 • u.1 :=
    congrArg Prod.snd (L.right_inv (V₀, r.1 • u.1))
  have hnorm_diff : ‖r.1 • u.1‖ = r.1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, hu_norm, mul_one]
  simp only [Function.comp_apply, multiSigmaPolarChart, multiSigmaPolarSwap,
    multiSigmaTransform_apply, multiSigmaPostVel_apply, multiSigmaPostVelStar_apply]
  change ((collCenterOfMass m₁ m₂ (L.symm (V₀, r.1 • u.1)).1 (L.symm (V₀, r.1 • u.1)).2 +
      ((m₂ / (m₁ + m₂)) * ‖(L.symm (V₀, r.1 • u.1)).1 - (L.symm (V₀, r.1 • u.1)).2‖) • σ.1,
      collCenterOfMass m₁ m₂ (L.symm (V₀, r.1 • u.1)).1 (L.symm (V₀, r.1 • u.1)).2 -
      ((m₁ / (m₁ + m₂)) * ‖(L.symm (V₀, r.1 • u.1)).1 - (L.symm (V₀, r.1 • u.1)).2‖) • σ.1),
      ‖(L.symm (V₀, r.1 • u.1)).1 - (L.symm (V₀, r.1 • u.1)).2‖⁻¹ •
        ((L.symm (V₀, r.1 • u.1)).1 - (L.symm (V₀, r.1 • u.1)).2)) =
    (L.symm (V₀, r.1 • σ.1), u.1)
  rw [hcm_eq, hdiff_eq, hnorm_diff, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
  refine Prod.ext (Prod.ext ?_ ?_) rfl <;> ext i <;>
    simp only [L, collCenterDiffLinearEquiv, LinearEquiv.coe_symm_mk, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

/-- Measure preservation of `multiSigmaTransform m₁ m₂` on
`((ℝ^d × ℝ^d) × ℝ^d)` with respect to `(volume.prod volume).prod (sphereSurfaceMeasure d)` for
every `1 ≤ d` and `m₁ + m₂ ≠ 0`. -/
theorem measurePreserving_multiSigmaTransform {d : ℕ} (hd : 1 ≤ d) (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0) :
    MeasurePreserving (multiSigmaTransform (d := d) m₁ m₂)
      ((volume.prod volume).prod (sphereSurfaceMeasure d))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  let μV := (volume : Measure (EuclideanSpace ℝ (Fin d)))
  let μS := KineticTransport.sphereMeasure d
  let μR := Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1)
  have hmp_dom := measurePreserving_multiSigmaPolarChart (d := d) hd m₁ m₂ hm
  have hsw : MeasurePreserving (multiSigmaPolarSwap (d := d))
      ((μV.prod (μS.prod μR)).prod μS) ((μV.prod (μS.prod μR)).prod μS) :=
    measurePreserving_swapUnitSpheres μV μS μR
  refine ⟨measurable_multiSigmaTransform m₁ m₂, ?_⟩
  calc
    Measure.map (multiSigmaTransform m₁ m₂) ((μV.prod μV).prod (sphereSurfaceMeasure d))
      = Measure.map (multiSigmaTransform m₁ m₂)
          (Measure.map (multiSigmaPolarChart m₁ m₂ hm) ((μV.prod (μS.prod μR)).prod μS)) := by
          rw [hmp_dom.map_eq]
    _ = Measure.map (multiSigmaTransform m₁ m₂ ∘ multiSigmaPolarChart m₁ m₂ hm)
          ((μV.prod (μS.prod μR)).prod μS) :=
        Measure.map_map (measurable_multiSigmaTransform m₁ m₂) hmp_dom.measurable
    _ = Measure.map (multiSigmaPolarChart m₁ m₂ hm ∘ multiSigmaPolarSwap)
          ((μV.prod (μS.prod μR)).prod μS) := by
        rw [multiSigmaTransform_comp_polarChart m₁ m₂ hm]
    _ = Measure.map (multiSigmaPolarChart m₁ m₂ hm)
          (Measure.map multiSigmaPolarSwap ((μV.prod (μS.prod μR)).prod μS)) :=
        (Measure.map_map hmp_dom.measurable hsw.measurable).symm
    _ = Measure.map (multiSigmaPolarChart m₁ m₂ hm) ((μV.prod (μS.prod μR)).prod μS) := by
        rw [hsw.map_eq]
    _ = (μV.prod μV).prod (sphereSurfaceMeasure d) := hmp_dom.map_eq

/-- Change of variables under `multiSigmaTransform`: for any `1 ≤ d`, `m₁ + m₂ ≠ 0`, and
function `F`, the integral over `(volume.prod volume).prod (sphereSurfaceMeasure d)` is invariant
under `multiSigmaTransform m₁ m₂`. -/
theorem integral_multiSigmaTransform_eq {d : ℕ} (hd : 1 ≤ d) (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) → E) :
    (∫ q, F (multiSigmaTransform m₁ m₂ q)
        ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) =
      ∫ q, F q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  let μV := (volume : Measure (EuclideanSpace ℝ (Fin d)))
  let μS := KineticTransport.sphereMeasure d
  let μR := Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1)
  have hmp_dom := measurePreserving_multiSigmaPolarChart (d := d) hd m₁ m₂ hm
  have hemb_dom := measurableEmbedding_multiSigmaPolarChart (d := d) hd m₁ m₂ hm
  have hsw : MeasurePreserving (multiSigmaPolarSwap (d := d))
      ((μV.prod (μS.prod μR)).prod μS) ((μV.prod (μS.prod μR)).prod μS) :=
    measurePreserving_swapUnitSpheres μV μS μR
  calc
    (∫ q, F (multiSigmaTransform m₁ m₂ q) ∂((μV.prod μV).prod (sphereSurfaceMeasure d)))
      = ∫ z, F (multiSigmaTransform m₁ m₂ (multiSigmaPolarChart m₁ m₂ hm z))
          ∂((μV.prod (μS.prod μR)).prod μS) :=
        (hmp_dom.integral_comp hemb_dom (fun q ↦ F (multiSigmaTransform m₁ m₂ q))).symm
    _ = ∫ z, F (multiSigmaPolarChart m₁ m₂ hm (multiSigmaPolarSwap z))
          ∂((μV.prod (μS.prod μR)).prod μS) := by
        simp_rw [← Function.comp_apply (f := multiSigmaTransform m₁ m₂),
          multiSigmaTransform_comp_polarChart m₁ m₂ hm, Function.comp_apply]
    _ = ∫ z, F (multiSigmaPolarChart m₁ m₂ hm z) ∂((μV.prod (μS.prod μR)).prod μS) :=
        hsw.integral_comp (multiSigmaPolarSwap (d := d)).measurableEmbedding
          (fun z ↦ F (multiSigmaPolarChart m₁ m₂ hm z))
    _ = ∫ q, F q ∂((μV.prod μV).prod (sphereSurfaceMeasure d)) :=
        hmp_dom.integral_comp hemb_dom F

/-- Partner swap + antipodal reflection `((v, v_*), σ) ↦ ((v_*, v), -σ)`. -/
def multiSigmaSwapTransform
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) :=
  (q.1.swap, -q.2)

@[simp, grind =]
lemma multiSigmaSwapTransform_apply
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :
    multiSigmaSwapTransform q = (q.1.swap, -q.2) := by rfl

private noncomputable def measurableEquiv_multiSigmaSwapTransform :
    ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) ≃ᵐ
      ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :=
  MeasurableEquiv.prodComm.prodCongr (Homeomorph.neg (EuclideanSpace ℝ (Fin d))).toMeasurableEquiv

/-- Measure preservation of `multiSigmaSwapTransform` on `(volume.prod volume).prod
(sphereSurfaceMeasure d)`. -/
theorem measurePreserving_multiSigmaSwapTransform (d : ℕ) :
    MeasurePreserving (multiSigmaSwapTransform (d := d))
      ((volume.prod volume).prod (sphereSurfaceMeasure d))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  have hswap : MeasurePreserving Prod.swap
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume) :=
    Measure.measurePreserving_swap
  have hneg : MeasurePreserving (Neg.neg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (sphereSurfaceMeasure d) (sphereSurfaceMeasure d) := by
    rw [sphereSurfaceMeasure_eq_map_sphereMeasure]
    let negU := (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d))).unitSphereEquiv
    have hmpU := KineticTransport.measurePreserving_unitSphereEquiv
      (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d)))
    have hcomm : Neg.neg ∘ Subtype.val = Subtype.val ∘ (negU : KineticTransport.UnitSphere d → _) :=
      funext fun u ↦ by simp [negU, LinearIsometryEquiv.coe_unitSphereEquiv_apply]
    refine ⟨measurable_neg, ?_⟩
    rw [Measure.map_map measurable_neg measurable_subtype_coe, hcomm,
      ← Measure.map_map measurable_subtype_coe hmpU.measurable, hmpU.map_eq]
  exact hswap.prod hneg

/-- Change of variables under `multiSigmaSwapTransform`. -/
theorem integral_multiSigmaSwapTransform_eq {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (F : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) → E) :
    (∫ q, F (multiSigmaSwapTransform q)
        ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) =
      ∫ q, F q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  change (∫ q, F (measurableEquiv_multiSigmaSwapTransform (d := d) q)
      ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) = _
  exact (measurePreserving_multiSigmaSwapTransform d).integral_comp
    (measurableEquiv_multiSigmaSwapTransform (d := d)).measurableEmbedding F

end MeasureBridgeAndInvolutions

end PaperLib.Analysis.PDE.MultiSpeciesBoltzmann
