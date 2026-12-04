/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.HomogeneousBoltzmann.Basic

import Mathlib.MeasureTheory.Group.Prod
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Bi-Species 3D Elastic Boltzmann Collisions: Kinematics and Pre-Post Involution

Elastic binary collision kinematics for monatomic gas mixtures with species masses $m_1, m_2 > 0$
on three-dimensional Euclidean velocity space $\mathbb{R}^3$
(`PaperLib.Analysis.PDE.HomogeneousBoltzmann.VelSpace3`) in the $\sigma$-representation over the
unit sphere `Metric.sphere (0 : VelSpace3) 1`, together with the mono-species and bi-species strong
collision operators, the measure-preserving center-of-mass change of variables, the pre-post
collision involution theorem, and the mono-species particle exchange symmetry.

## Main declarations

* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.biSpeciesPostVel`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.biSpeciesPostVelStar`: post-collisional velocities
  $v'$ and $v'_*$ for unequal masses $m_1, m_2$ in the $\sigma$-representation, reducing to
  `sigmaPostVel` and `sigmaPostVelStar` when $m_1 = m_2 \ne 0$.
* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.biSpecies_momentum_conservation`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.biSpecies_energy_conservation`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.biSpecies_conservation_iff_exists_unit_sphere`:
  momentum and kinetic energy conservation and complete characterization of all elastic collision
  outcomes $(v', v'_*)$ for $m_1, m_2 > 0$.
* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.biSpeciesCollisionOp`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.monoSpeciesCollisionOp`: strong bi-species and
  mono-species Boltzmann collision operators on $\mathbb{R}^3$.
* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.biSpeciesCmHomeomorph`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.measurePreserving_biSpeciesCmHomeomorph`:
  measure-preserving center-of-mass and relative-velocity homeomorphism on
  $\mathbb{R}^3 \times \mathbb{R}^3$.
* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.integral_biSpecies_prePost_involution`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.integral_monoSpecies_exchange_involution`: pre-post
  collision change of variables and particle-exchange symmetries for Banach-space-valued Bochner
  integrals on $(\mathbb{R}^3 \times \mathbb{R}^3) \times S^2$.

## References

* L. Arkeryd, *On the Boltzmann equation*, Arch. Ration. Mech. Anal. 45 (1972), 1–16,
  `doi:10.1007/bf00253392`.
* C. Cercignani, *The Boltzmann Equation and Its Applications*, Springer, 1988,
  `doi:10.1007/978-1-4612-1039-9`.
* C. Cercignani, R. Illner, and M. Pulvirenti, *The Mathematical Theory of Dilute Gases*,
  Springer, 1994, `doi:10.1007/978-1-4419-8524-8`.
* L. Desvillettes, *On asymptotics of the Boltzmann equation when the collisions become grazing*,
  Transport Theory Statist. Phys. 21 (1992), 259–276, `doi:10.1080/00411459208203923`.
* C. Villani, *A Review of Mathematical Topics in Collisional Kinetic Theory*, Handbook of
  Mathematical Fluid Dynamics, Vol. I, Elsevier, 2002, `doi:10.1016/s1874-5792(02)80004-0`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace PaperLib.Analysis.PDE.HomogeneousBoltzmann

/-! ### 1. Bi-species elastic collision kinematics and conservation laws -/

/-- Post-collisional velocity of a particle of mass $m_1$ colliding elastically with a particle of
mass $m_2$ in the $\sigma$-representation:
$v' = \frac{1}{m_1 + m_2}(m_1 v + m_2 v_* + m_2 \|v - v_*\| \sigma)$. -/
def biSpeciesPostVel (m₁ m₂ : ℝ) (v vStar σ : VelSpace3) : VelSpace3 :=
  (m₁ + m₂)⁻¹ • (m₁ • v + m₂ • vStar + (m₂ * ‖v - vStar‖) • σ)

/-- Post-collisional velocity of the collision partner of mass $m_2$ in the $\sigma$-representation:
$v'_* = \frac{1}{m_1 + m_2}(m_1 v + m_2 v_* - m_1 \|v - v_*\| \sigma)$. -/
def biSpeciesPostVelStar (m₁ m₂ : ℝ) (v vStar σ : VelSpace3) : VelSpace3 :=
  (m₁ + m₂)⁻¹ • (m₁ • v + m₂ • vStar - (m₁ * ‖v - vStar‖) • σ)

lemma biSpeciesPostVel_def (m₁ m₂ : ℝ) (v vStar σ : VelSpace3) :
    biSpeciesPostVel m₁ m₂ v vStar σ =
      (m₁ + m₂)⁻¹ • (m₁ • v + m₂ • vStar + (m₂ * ‖v - vStar‖) • σ) := by rfl

lemma biSpeciesPostVelStar_def (m₁ m₂ : ℝ) (v vStar σ : VelSpace3) :
    biSpeciesPostVelStar m₁ m₂ v vStar σ =
      (m₁ + m₂)⁻¹ • (m₁ • v + m₂ • vStar - (m₁ * ‖v - vStar‖) • σ) := by rfl

@[simp]
lemma biSpeciesPostVel_self {m₁ m₂ : ℝ} (hm : m₁ + m₂ ≠ 0) (v σ : VelSpace3) :
    biSpeciesPostVel m₁ m₂ v v σ = v := by
  rw [biSpeciesPostVel_def, sub_self, norm_zero, mul_zero, zero_smul, add_zero, ← add_smul,
    smul_smul, inv_mul_cancel₀ hm, one_smul]

@[simp]
lemma biSpeciesPostVelStar_self {m₁ m₂ : ℝ} (hm : m₁ + m₂ ≠ 0) (v σ : VelSpace3) :
    biSpeciesPostVelStar m₁ m₂ v v σ = v := by
  rw [biSpeciesPostVelStar_def, sub_self, norm_zero, mul_zero, zero_smul, sub_zero, ← add_smul,
    smul_smul, inv_mul_cancel₀ hm, one_smul]

/-- For equal non-zero masses, `biSpeciesPostVel` reduces to `sigmaPostVel`. -/
lemma biSpeciesPostVel_self_mass {m : ℝ} (hm : m ≠ 0) (v vStar σ : VelSpace3) :
    biSpeciesPostVel m m v vStar σ = sigmaPostVel v vStar σ := by
  rw [biSpeciesPostVel_def, sigmaPostVel_def]
  have hm2 : m + m ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero hm
  have hc1 : (m + m)⁻¹ * m = (2 : ℝ)⁻¹ := by field_simp [hm, hm2]; ring
  have hc2 : (m + m)⁻¹ * (m * ‖v - vStar‖) = ‖v - vStar‖ / 2 := by field_simp [hm, hm2]; ring
  simp only [smul_add, smul_smul, hc1, hc2]

/-- For equal non-zero masses, `biSpeciesPostVelStar` reduces to `sigmaPostVelStar`. -/
lemma biSpeciesPostVelStar_self_mass {m : ℝ} (hm : m ≠ 0) (v vStar σ : VelSpace3) :
    biSpeciesPostVelStar m m v vStar σ = sigmaPostVelStar v vStar σ := by
  rw [biSpeciesPostVelStar_def, sigmaPostVelStar_def]
  have hm2 : m + m ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero hm
  have hc1 : (m + m)⁻¹ * m = (2 : ℝ)⁻¹ := by field_simp [hm, hm2]; ring
  have hc2 : (m + m)⁻¹ * (m * ‖v - vStar‖) = ‖v - vStar‖ / 2 := by field_simp [hm, hm2]; ring
  simp only [smul_sub, smul_add, smul_smul, hc1, hc2]

/-- Post-collisional relative velocity equals $\|v - v_*\| \sigma$. -/
lemma biSpeciesPostVel_sub_biSpeciesPostVelStar {m₁ m₂ : ℝ} (hm : m₁ + m₂ ≠ 0)
    (v vStar σ : VelSpace3) :
    biSpeciesPostVel m₁ m₂ v vStar σ - biSpeciesPostVelStar m₁ m₂ v vStar σ =
      ‖v - vStar‖ • σ := by
  rw [biSpeciesPostVel_def, biSpeciesPostVelStar_def, ← smul_sub]
  have hsub : (m₁ • v + m₂ • vStar + (m₂ * ‖v - vStar‖) • σ) -
      (m₁ • v + m₂ • vStar - (m₁ * ‖v - vStar‖) • σ) = ((m₁ + m₂) * ‖v - vStar‖) • σ := by
    rw [add_mul, add_smul]
    abel
  rw [hsub, smul_smul, inv_mul_cancel_left₀ hm]

/-- Conservation of relative speed $\|v' - v'_*\| = \|v - v_*\|$ for $\|\sigma\| = 1$. -/
lemma norm_biSpeciesPostVel_sub_biSpeciesPostVelStar {m₁ m₂ : ℝ} (hm : m₁ + m₂ ≠ 0)
    (v vStar : VelSpace3) {σ : VelSpace3} (hσ : ‖σ‖ = 1) :
    ‖biSpeciesPostVel m₁ m₂ v vStar σ - biSpeciesPostVelStar m₁ m₂ v vStar σ‖ = ‖v - vStar‖ := by
  rw [biSpeciesPostVel_sub_biSpeciesPostVelStar hm, norm_smul,
    Real.norm_of_nonneg (norm_nonneg _), hσ, mul_one]

/-- Conservation of linear momentum for bi-species elastic collisions:
$m_1 v' + m_2 v'_* = m_1 v + m_2 v_*$. -/
theorem biSpecies_momentum_conservation {m₁ m₂ : ℝ} (hm : m₁ + m₂ ≠ 0)
    (v vStar σ : VelSpace3) :
    m₁ • biSpeciesPostVel m₁ m₂ v vStar σ + m₂ • biSpeciesPostVelStar m₁ m₂ v vStar σ =
      m₁ • v + m₂ • vStar := by
  rw [biSpeciesPostVel_def, biSpeciesPostVelStar_def]
  simp only [smul_add, smul_sub, smul_smul]
  have h1 : m₁ * ((m₁ + m₂)⁻¹ * m₁) + m₂ * ((m₁ + m₂)⁻¹ * m₁) = m₁ := by
    field_simp [hm]
  have h2 : m₁ * ((m₁ + m₂)⁻¹ * m₂) + m₂ * ((m₁ + m₂)⁻¹ * m₂) = m₂ := by
    field_simp [hm]
  have h3 : m₁ * ((m₁ + m₂)⁻¹ * (m₂ * ‖v - vStar‖)) -
      m₂ * ((m₁ + m₂)⁻¹ * (m₁ * ‖v - vStar‖)) = 0 := by
    field_simp [hm]; ring
  calc
    (m₁ * ((m₁ + m₂)⁻¹ * m₁)) • v + (m₁ * ((m₁ + m₂)⁻¹ * m₂)) • vStar +
        (m₁ * ((m₁ + m₂)⁻¹ * (m₂ * ‖v - vStar‖))) • σ +
      ((m₂ * ((m₁ + m₂)⁻¹ * m₁)) • v + (m₂ * ((m₁ + m₂)⁻¹ * m₂)) • vStar -
        (m₂ * ((m₁ + m₂)⁻¹ * (m₁ * ‖v - vStar‖))) • σ)
      = (m₁ * ((m₁ + m₂)⁻¹ * m₁) + m₂ * ((m₁ + m₂)⁻¹ * m₁)) • v +
        (m₁ * ((m₁ + m₂)⁻¹ * m₂) + m₂ * ((m₁ + m₂)⁻¹ * m₂)) • vStar +
        (m₁ * ((m₁ + m₂)⁻¹ * (m₂ * ‖v - vStar‖)) -
          m₂ * ((m₁ + m₂)⁻¹ * (m₁ * ‖v - vStar‖))) • σ := by
        simp only [add_smul, sub_smul]
        abel
    _ = m₁ • v + m₂ • vStar := by rw [h1, h2, h3, zero_smul, add_zero]

private lemma weighted_norm_sq_decomp (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0) (u w : VelSpace3) :
    (m₁ + m₂) * (m₁ * ‖u‖ ^ 2 + m₂ * ‖w‖ ^ 2) =
      ‖m₁ • u + m₂ • w‖ ^ 2 + m₁ * m₂ * ‖u - w‖ ^ 2 := by
  have h1 : ‖m₁ • u + m₂ • w‖ ^ 2 =
      m₁ ^ 2 * ‖u‖ ^ 2 + 2 * m₁ * m₂ * ⟪u, w⟫ + m₂ ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    ring
  have h2 : ‖u - w‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, w⟫ + ‖w‖ ^ 2 := norm_sub_sq_real u w
  have _ := hm
  rw [h1, h2]
  ring

/-- Conservation of microscopic kinetic energy for bi-species elastic collisions:
$\frac{1}{2} m_1 \|v'\|^2 + \frac{1}{2} m_2 \|v'_*\|^2 =
\frac{1}{2} m_1 \|v\|^2 + \frac{1}{2} m_2 \|v_*\|^2$ for $\|\sigma\| = 1$. -/
theorem biSpecies_energy_conservation {m₁ m₂ : ℝ} (hm : m₁ + m₂ ≠ 0)
    (v vStar : VelSpace3) {σ : VelSpace3} (hσ : ‖σ‖ = 1) :
    (1 / 2 : ℝ) * m₁ * ‖biSpeciesPostVel m₁ m₂ v vStar σ‖ ^ 2 +
        (1 / 2 : ℝ) * m₂ * ‖biSpeciesPostVelStar m₁ m₂ v vStar σ‖ ^ 2 =
      (1 / 2 : ℝ) * m₁ * ‖v‖ ^ 2 + (1 / 2 : ℝ) * m₂ * ‖vStar‖ ^ 2 := by
  have h1 := weighted_norm_sq_decomp m₁ m₂ hm
    (biSpeciesPostVel m₁ m₂ v vStar σ) (biSpeciesPostVelStar m₁ m₂ v vStar σ)
  have h2 := weighted_norm_sq_decomp m₁ m₂ hm v vStar
  rw [biSpecies_momentum_conservation hm,
    norm_biSpeciesPostVel_sub_biSpeciesPostVelStar hm v vStar hσ] at h1
  have h_eq : m₁ * ‖biSpeciesPostVel m₁ m₂ v vStar σ‖ ^ 2 +
      m₂ * ‖biSpeciesPostVelStar m₁ m₂ v vStar σ‖ ^ 2 =
      m₁ * ‖v‖ ^ 2 + m₂ * ‖vStar‖ ^ 2 :=
    mul_left_cancel₀ hm (h1.trans h2.symm)
  linarith

/-- Complete characterization of elastic bi-species collision outcomes for positive masses
$m_1, m_2 > 0$: a pair $(v', v'_*)$ conserves linear momentum and kinetic energy if and only if
it arises from the $\sigma$-representation for some unit vector $\sigma \in S^2$. -/
theorem biSpecies_conservation_iff_exists_unit_sphere {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (v vStar v' vStar' : VelSpace3) :
    (m₁ • v' + m₂ • vStar' = m₁ • v + m₂ • vStar ∧
        (1 / 2 : ℝ) * m₁ * ‖v'‖ ^ 2 + (1 / 2 : ℝ) * m₂ * ‖vStar'‖ ^ 2 =
          (1 / 2 : ℝ) * m₁ * ‖v‖ ^ 2 + (1 / 2 : ℝ) * m₂ * ‖vStar‖ ^ 2) ↔
      ∃ σ : Metric.sphere (0 : VelSpace3) 1,
        v' = biSpeciesPostVel m₁ m₂ v vStar σ ∧
          vStar' = biSpeciesPostVelStar m₁ m₂ v vStar σ := by
  have hm : m₁ + m₂ ≠ 0 := (add_pos hm₁ hm₂).ne'
  constructor
  · rintro ⟨hmom, hen⟩
    have h1 := weighted_norm_sq_decomp m₁ m₂ hm v' vStar'
    have h2 := weighted_norm_sq_decomp m₁ m₂ hm v vStar
    have h_en2 : m₁ * ‖v'‖ ^ 2 + m₂ * ‖vStar'‖ ^ 2 = m₁ * ‖v‖ ^ 2 + m₂ * ‖vStar‖ ^ 2 := by
      linarith
    have h_rel_sq : ‖v' - vStar'‖ ^ 2 = ‖v - vStar‖ ^ 2 := by
      have hmul : m₁ * m₂ * ‖v' - vStar'‖ ^ 2 = m₁ * m₂ * ‖v - vStar‖ ^ 2 := by
        rw [hmom, h_en2] at h1
        linarith
      exact mul_left_cancel₀ (mul_pos hm₁ hm₂).ne' hmul
    have h_rel : ‖v' - vStar'‖ = ‖v - vStar‖ := by
      nlinarith [norm_nonneg (v' - vStar'), norm_nonneg (v - vStar)]
    by_cases hvv : v = vStar
    · have hv'_eq : v' = vStar' := by
        have h0 : ‖v' - vStar'‖ = 0 := by rw [h_rel, hvv, sub_self, norm_zero]
        exact sub_eq_zero.mp (norm_eq_zero.mp h0)
      have hv'_v : v' = v := by
        rw [← hv'_eq, ← hvv, ← add_smul, ← add_smul] at hmom
        have hsm := congrArg ((m₁ + m₂)⁻¹ • ·) hmom
        simpa only [smul_smul, inv_mul_cancel₀ hm, one_smul] using hsm
      let e0 : Metric.sphere (0 : VelSpace3) 1 :=
        ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simp⟩
      refine ⟨e0, ?_, ?_⟩
      · rw [← hvv, biSpeciesPostVel_self hm, hv'_v]
      · rw [← hvv, biSpeciesPostVelStar_self hm, ← hv'_eq, hv'_v]
    · have hne : ‖v - vStar‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hvv)
      have hne' : ‖v' - vStar'‖ ≠ 0 := h_rel ▸ hne
      let σ : Metric.sphere (0 : VelSpace3) 1 :=
        ⟨‖v' - vStar'‖⁻¹ • (v' - vStar'), by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hne']⟩
      have hσ_mul : ‖v - vStar‖ • (σ : VelSpace3) = v' - vStar' := by
        change ‖v - vStar‖ • (‖v' - vStar'‖⁻¹ • (v' - vStar')) = v' - vStar'
        rw [← h_rel, smul_smul, mul_inv_cancel₀ hne', one_smul]
      refine ⟨σ, ?_, ?_⟩
      · rw [biSpeciesPostVel_def, ← hmom, mul_smul, hσ_mul]
        have h_id : m₁ • v' + m₂ • vStar' + m₂ • (v' - vStar') = (m₁ + m₂) • v' := by
          rw [smul_sub, add_smul]
          abel
        rw [h_id, smul_smul, inv_mul_cancel₀ hm, one_smul]
      · rw [biSpeciesPostVelStar_def, ← hmom, mul_smul, hσ_mul]
        have h_id : m₁ • v' + m₂ • vStar' - m₁ • (v' - vStar') = (m₁ + m₂) • vStar' := by
          rw [smul_sub, add_smul]
          abel
        rw [h_id, smul_smul, inv_mul_cancel₀ hm, one_smul]
  · rintro ⟨σ, rfl, rfl⟩
    have hσ : ‖(σ : VelSpace3)‖ = 1 := norm_eq_of_mem_sphere σ
    exact ⟨biSpecies_momentum_conservation hm v vStar σ,
      biSpecies_energy_conservation hm v vStar hσ⟩

/-- Quadratic energy bound for post-collisional velocity:
$\|v'\|^2 \le \|v\|^2 + \frac{m_2}{m_1}\|v_*\|^2$. -/
lemma biSpeciesPostVel_norm_sq_le {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (v vStar : VelSpace3) {σ : VelSpace3} (hσ : ‖σ‖ = 1) :
    ‖biSpeciesPostVel m₁ m₂ v vStar σ‖ ^ 2 ≤ ‖v‖ ^ 2 + (m₂ / m₁) * ‖vStar‖ ^ 2 := by
  have hen := biSpecies_energy_conservation (add_pos hm₁ hm₂).ne' v vStar hσ
  have hnn : 0 ≤ (1 / 2 : ℝ) * m₂ * ‖biSpeciesPostVelStar m₁ m₂ v vStar σ‖ ^ 2 := by positivity
  have h1 : m₁ * ‖biSpeciesPostVel m₁ m₂ v vStar σ‖ ^ 2 ≤ m₁ * ‖v‖ ^ 2 + m₂ * ‖vStar‖ ^ 2 := by
    linarith
  have h2 := (le_div_iff₀' hm₁).mpr h1
  calc
    ‖biSpeciesPostVel m₁ m₂ v vStar σ‖ ^ 2
      ≤ (m₁ * ‖v‖ ^ 2 + m₂ * ‖vStar‖ ^ 2) / m₁ := h2
    _ = ‖v‖ ^ 2 + (m₂ / m₁) * ‖vStar‖ ^ 2 := by field_simp [hm₁.ne']

/-- Polynomial weight bound for post-collisional velocity:
$1 + \|v'\|^2 \le (1 + m_2 / m_1) w_2(v) w_2(v_*)$. -/
lemma velPolyWeight_two_biSpeciesPostVel_le {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (v vStar : VelSpace3) {σ : VelSpace3} (hσ : ‖σ‖ = 1) :
    velPolyWeight 2 (biSpeciesPostVel m₁ m₂ v vStar σ) ≤
      (1 + m₂ / m₁) * velPolyWeight 2 v * velPolyWeight 2 vStar := by
  rw [velPolyWeight_two, velPolyWeight_two, velPolyWeight_two]
  have hsq := biSpeciesPostVel_norm_sq_le hm₁ hm₂ v vStar hσ
  have hratio : 0 ≤ m₂ / m₁ := div_nonneg hm₂.le hm₁.le
  nlinarith [sq_nonneg ‖v‖, sq_nonneg ‖vStar‖, mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖vStar‖)]

/-! ### 2. Strong bi-species and mono-species Boltzmann collision operators -/

/-- Strong bi-species Boltzmann collision operator
$Q^b(f, g)(v) = \int_{\mathbb{R}^3} \int_{S^2} [f(v') g(v'_*) - f(v) g(v_*)]
B(v, v_*, \sigma)\,d\sigma\,dv_*$ for particle masses $m_1, m_2$. -/
def biSpeciesCollisionOp (m₁ m₂ : ℝ) (B : VelSpace3 → VelSpace3 → VelSpace3 → ℝ)
    (f g : VelSpace3 → ℝ) (v : VelSpace3) : ℝ :=
  ∫ vStar : VelSpace3,
    ∫ σ : Metric.sphere (0 : VelSpace3) 1,
      (f (biSpeciesPostVel m₁ m₂ v vStar σ) * g (biSpeciesPostVelStar m₁ m₂ v vStar σ) -
        f v * g vStar) * B v vStar σ ∂(volume : Measure VelSpace3).toSphere

/-- Strong mono-species Boltzmann collision operator
$Q^m(f, f)(v) = \int_{\mathbb{R}^3} \int_{S^2} [f(v') f(v'_*) - f(v) f(v_*)]
B(v, v_*, \sigma)\,d\sigma\,dv_*$ for equal-mass collisions. -/
def monoSpeciesCollisionOp (B : VelSpace3 → VelSpace3 → VelSpace3 → ℝ)
    (f : VelSpace3 → ℝ) (v : VelSpace3) : ℝ :=
  ∫ vStar : VelSpace3,
    ∫ σ : Metric.sphere (0 : VelSpace3) 1,
      (f (sigmaPostVel v vStar σ) * f (sigmaPostVelStar v vStar σ) -
        f v * f vStar) * B v vStar σ ∂(volume : Measure VelSpace3).toSphere

lemma biSpeciesCollisionOp_def (m₁ m₂ : ℝ) (B : VelSpace3 → VelSpace3 → VelSpace3 → ℝ)
    (f g : VelSpace3 → ℝ) (v : VelSpace3) :
    biSpeciesCollisionOp m₁ m₂ B f g v =
      ∫ vStar : VelSpace3,
        ∫ σ : Metric.sphere (0 : VelSpace3) 1,
          (f (biSpeciesPostVel m₁ m₂ v vStar σ) * g (biSpeciesPostVelStar m₁ m₂ v vStar σ) -
            f v * g vStar) * B v vStar σ ∂(volume : Measure VelSpace3).toSphere := by rfl

lemma monoSpeciesCollisionOp_def (B : VelSpace3 → VelSpace3 → VelSpace3 → ℝ)
    (f : VelSpace3 → ℝ) (v : VelSpace3) :
    monoSpeciesCollisionOp B f v =
      ∫ vStar : VelSpace3,
        ∫ σ : Metric.sphere (0 : VelSpace3) 1,
          (f (sigmaPostVel v vStar σ) * f (sigmaPostVelStar v vStar σ) -
            f v * f vStar) * B v vStar σ ∂(volume : Measure VelSpace3).toSphere := by rfl

/-- For equal positive masses, `biSpeciesCollisionOp` coincides with `monoSpeciesCollisionOp`. -/
lemma biSpeciesCollisionOp_self_mass {m : ℝ} (hm : m ≠ 0)
    (B : VelSpace3 → VelSpace3 → VelSpace3 → ℝ) (f : VelSpace3 → ℝ) (v : VelSpace3) :
    biSpeciesCollisionOp m m B f f v = monoSpeciesCollisionOp B f v := by
  simp only [biSpeciesCollisionOp_def, monoSpeciesCollisionOp_def,
    biSpeciesPostVel_self_mass hm, biSpeciesPostVelStar_self_mass hm]

/-! ### 3. Center-of-mass homeomorphism and pre-post collision involution -/

/-- Center-of-mass and relative-velocity homeomorphism on $\mathbb{R}^3 \times \mathbb{R}^3$ for
masses $m_1, m_2$ with $m_1 + m_2 \ne 0$:
$(V, w) \mapsto \bigl(V + \frac{m_2}{m_1 + m_2} w, V - \frac{m_1}{m_1 + m_2} w\bigr)$. -/
def biSpeciesCmHomeomorph (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0) :
    (VelSpace3 × VelSpace3) ≃ₜ (VelSpace3 × VelSpace3) where
  toFun p := (p.1 + (m₂ / (m₁ + m₂)) • p.2, p.1 - (m₁ / (m₁ + m₂)) • p.2)
  invFun q := ((m₁ / (m₁ + m₂)) • q.1 + (m₂ / (m₁ + m₂)) • q.2, q.1 - q.2)
  left_inv p := by
    have hsum : m₁ / (m₁ + m₂) + m₂ / (m₁ + m₂) = 1 := by field_simp [hm]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [smul_add, smul_sub, smul_smul, smul_smul]
      have hcross : m₁ / (m₁ + m₂) * (m₂ / (m₁ + m₂)) -
          m₂ / (m₁ + m₂) * (m₁ / (m₁ + m₂)) = 0 := by ring
      calc
        (m₁ / (m₁ + m₂)) • p.1 + (m₁ / (m₁ + m₂) * (m₂ / (m₁ + m₂))) • p.2 +
            ((m₂ / (m₁ + m₂)) • p.1 - (m₂ / (m₁ + m₂) * (m₁ / (m₁ + m₂))) • p.2)
          = (m₁ / (m₁ + m₂) + m₂ / (m₁ + m₂)) • p.1 +
              (m₁ / (m₁ + m₂) * (m₂ / (m₁ + m₂)) -
                m₂ / (m₁ + m₂) * (m₁ / (m₁ + m₂))) • p.2 := by
            simp only [add_smul, sub_smul]; abel
        _ = p.1 := by rw [hsum, hcross, one_smul, zero_smul, add_zero]
    · dsimp only
      calc
        p.1 + (m₂ / (m₁ + m₂)) • p.2 - (p.1 - (m₁ / (m₁ + m₂)) • p.2)
          = (m₁ / (m₁ + m₂) + m₂ / (m₁ + m₂)) • p.2 := by rw [add_smul]; abel
        _ = p.2 := by rw [hsum, one_smul]
  right_inv q := by
    have hsum : m₁ / (m₁ + m₂) + m₂ / (m₁ + m₂) = 1 := by field_simp [hm]
    refine Prod.ext ?_ ?_
    · dsimp only
      calc
        (m₁ / (m₁ + m₂)) • q.1 + (m₂ / (m₁ + m₂)) • q.2 + (m₂ / (m₁ + m₂)) • (q.1 - q.2)
          = (m₁ / (m₁ + m₂) + m₂ / (m₁ + m₂)) • q.1 := by rw [smul_sub, add_smul]; abel
        _ = q.1 := by rw [hsum, one_smul]
    · dsimp only
      calc
        (m₁ / (m₁ + m₂)) • q.1 + (m₂ / (m₁ + m₂)) • q.2 - (m₁ / (m₁ + m₂)) • (q.1 - q.2)
          = (m₁ / (m₁ + m₂) + m₂ / (m₁ + m₂)) • q.2 := by rw [smul_sub, add_smul]; abel
        _ = q.2 := by rw [hsum, one_smul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma biSpeciesCmHomeomorph_apply {m₁ m₂ : ℝ} (hm : m₁ + m₂ ≠ 0) (V w : VelSpace3) :
    biSpeciesCmHomeomorph m₁ m₂ hm (V, w) =
      (V + (m₂ / (m₁ + m₂)) • w, V - (m₁ / (m₁ + m₂)) • w) := by rfl

/-- The bi-species center-of-mass homeomorphism preserves Lebesgue measure on
$\mathbb{R}^3 \times \mathbb{R}^3$. -/
theorem measurePreserving_biSpeciesCmHomeomorph {m₁ m₂ : ℝ} (hm : m₁ + m₂ ≠ 0) :
    MeasurePreserving (biSpeciesCmHomeomorph m₁ m₂ hm)
      (volume.prod volume) (volume.prod volume) := by
  set μ₂ : ℝ := m₂ / (m₁ + m₂)
  have hμ : μ₂ - 1 = -(m₁ / (m₁ + m₂)) := by dsimp only [μ₂]; field_simp [hm]; ring
  have h_shear : MeasurePreserving
      (fun p : VelSpace3 × VelSpace3 ↦ (p.1, p.2 + μ₂ • p.1))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (by fun_prop)
      (Filter.Eventually.of_forall fun w ↦ (measurePreserving_add_right volume (μ₂ • w)).map_eq)
  have h_step1 : MeasurePreserving
      (fun p : VelSpace3 × VelSpace3 ↦ (p.1 + μ₂ • p.2, p.2))
      (volume.prod volume) (volume.prod volume) :=
    (Measure.measurePreserving_swap.comp h_shear).comp Measure.measurePreserving_swap
  have h_step2 : MeasurePreserving
      (fun p : VelSpace3 × VelSpace3 ↦ (p.1, p.1 - p.2))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (by fun_prop)
      (Filter.Eventually.of_forall fun v ↦ by
        have hmp := (measurePreserving_add_left volume v).comp
          (Measure.measurePreserving_neg volume)
        convert hmp.map_eq using 2
        funext w
        exact sub_eq_add_neg v w)
  convert h_step2.comp h_step1 using 1
  ext p : 1
  have hp : biSpeciesCmHomeomorph m₁ m₂ hm p =
      (p.1 + (m₂ / (m₁ + m₂)) • p.2, p.1 - (m₁ / (m₁ + m₂)) • p.2) :=
    biSpeciesCmHomeomorph_apply hm p.1 p.2
  rw [hp]
  refine Prod.ext rfl ?_
  change p.1 - (m₁ / (m₁ + m₂)) • p.2 = p.1 + μ₂ • p.2 - p.2
  calc
    p.1 - (m₁ / (m₁ + m₂)) • p.2 = p.1 + (μ₂ - 1) • p.2 := by rw [hμ, neg_smul, sub_eq_add_neg]
    _ = p.1 + μ₂ • p.2 - p.2 := by rw [sub_smul, one_smul]; abel

private lemma biSpeciesCmHomeomorph_polar_identities {m₁ m₂ : ℝ} (hm : m₁ + m₂ ≠ 0)
    (V : VelSpace3) {r : ℝ} (hr : 0 < r) (n σ : Metric.sphere (0 : VelSpace3) 1) :
    let p_n := biSpeciesCmHomeomorph m₁ m₂ hm (V, r • (n : VelSpace3))
    let p_σ := biSpeciesCmHomeomorph m₁ m₂ hm (V, r • (σ : VelSpace3))
    relVelDir p_n.1 p_n.2 = (n : VelSpace3) ∧
      biSpeciesPostVel m₁ m₂ p_n.1 p_n.2 (σ : VelSpace3) = p_σ.1 ∧
      biSpeciesPostVelStar m₁ m₂ p_n.1 p_n.2 (σ : VelSpace3) = p_σ.2 := by
  intro p_n p_σ
  have hn1 : ‖(n : VelSpace3)‖ = 1 := norm_eq_of_mem_sphere n
  have hsum : m₁ / (m₁ + m₂) + m₂ / (m₁ + m₂) = 1 := by field_simp [hm]
  have hp_n : p_n = (V + (m₂ / (m₁ + m₂)) • (r • (n : VelSpace3)),
      V - (m₁ / (m₁ + m₂)) • (r • (n : VelSpace3))) :=
    biSpeciesCmHomeomorph_apply hm V (r • (n : VelSpace3))
  have hp_σ : p_σ = (V + (m₂ / (m₁ + m₂)) • (r • (σ : VelSpace3)),
      V - (m₁ / (m₁ + m₂)) • (r • (σ : VelSpace3))) :=
    biSpeciesCmHomeomorph_apply hm V (r • (σ : VelSpace3))
  have h_diff : p_n.1 - p_n.2 = r • (n : VelSpace3) := by
    rw [hp_n]
    calc
      V + (m₂ / (m₁ + m₂)) • (r • (n : VelSpace3)) -
          (V - (m₁ / (m₁ + m₂)) • (r • (n : VelSpace3)))
        = (m₁ / (m₁ + m₂) + m₂ / (m₁ + m₂)) • (r • (n : VelSpace3)) := by rw [add_smul]; abel
      _ = r • (n : VelSpace3) := by rw [hsum, one_smul]
  have h_norm : ‖p_n.1 - p_n.2‖ = r := by
    rw [h_diff, norm_smul, Real.norm_of_nonneg hr.le, hn1, mul_one]
  have h_cm : m₁ • p_n.1 + m₂ • p_n.2 = (m₁ + m₂) • V := by
    rw [hp_n]
    dsimp only
    simp only [smul_add, smul_sub, smul_smul]
    have hmul : m₁ * (m₂ / (m₁ + m₂) * r) = m₂ * (m₁ / (m₁ + m₂) * r) := by ring
    rw [hmul, add_smul]
    abel
  have h_dir : relVelDir p_n.1 p_n.2 = (n : VelSpace3) := by
    rw [relVelDir_def, h_norm, h_diff, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have h_post : biSpeciesPostVel m₁ m₂ p_n.1 p_n.2 (σ : VelSpace3) = p_σ.1 := by
    rw [biSpeciesPostVel_def, h_cm, h_norm, smul_add, smul_smul, inv_mul_cancel₀ hm, one_smul,
      smul_smul, hp_σ]
    dsimp only
    rw [smul_smul]
    congr 2
    field_simp [hm]
  have h_postStar : biSpeciesPostVelStar m₁ m₂ p_n.1 p_n.2 (σ : VelSpace3) = p_σ.2 := by
    rw [biSpeciesPostVelStar_def, h_cm, h_norm, smul_sub, smul_smul, inv_mul_cancel₀ hm, one_smul,
      smul_smul, hp_σ]
    dsimp only
    rw [smul_smul]
    congr 2
    field_simp [hm]
  exact ⟨h_dir, h_post, h_postStar⟩

private lemma measurable_biSpecies_prePost_map {m₁ m₂ : ℝ} :
    Measurable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      ((biSpeciesPostVel m₁ m₂ z.1.1 z.1.2 (z.2 : VelSpace3),
        biSpeciesPostVelStar m₁ m₂ z.1.1 z.1.2 (z.2 : VelSpace3)),
        relVelDir z.1.1 z.1.2)) := by
  have h1 : Continuous (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      biSpeciesPostVel m₁ m₂ z.1.1 z.1.2 (z.2 : VelSpace3)) := by
    simp only [biSpeciesPostVel_def]; fun_prop
  have h2 : Continuous (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      biSpeciesPostVelStar m₁ m₂ z.1.1 z.1.2 (z.2 : VelSpace3)) := by
    simp only [biSpeciesPostVelStar_def]; fun_prop
  have h3 : Measurable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      relVelDir z.1.1 z.1.2) := by
    simp only [relVelDir_def]; fun_prop
  exact (h1.measurable.prodMk h2.measurable).prodMk h3

private lemma lintegral_prod_toSphere_polar {m₁ m₂ : ℝ} (hm : m₁ + m₂ ≠ 0)
    {h : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ z, h z ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) =
      ∫⁻ V : VelSpace3, ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (Module.finrank ℝ VelSpace3 - 1)) *
          ∫⁻ n : Metric.sphere (0 : VelSpace3) 1,
            ∫⁻ σ : Metric.sphere (0 : VelSpace3) 1,
              h (biSpeciesCmHomeomorph m₁ m₂ hm (V, r • (n : VelSpace3)), σ)
              ∂(volume : Measure VelSpace3).toSphere
            ∂(volume : Measure VelSpace3).toSphere := by
  let cm := biSpeciesCmHomeomorph m₁ m₂ hm
  have hcm_mp := measurePreserving_biSpeciesCmHomeomorph hm
  have h_cm_eq : ∫⁻ x : VelSpace3 × VelSpace3,
      ∫⁻ σ : Metric.sphere (0 : VelSpace3) 1,
        h (x, σ) ∂(volume : Measure VelSpace3).toSphere ∂(volume.prod volume) =
      ∫⁻ q : VelSpace3 × VelSpace3,
        ∫⁻ σ : Metric.sphere (0 : VelSpace3) 1,
          h (cm q, σ) ∂(volume : Measure VelSpace3).toSphere ∂(volume.prod volume) :=
    (hcm_mp.lintegral_comp_emb cm.measurableEmbedding
      (fun x ↦ ∫⁻ σ : Metric.sphere (0 : VelSpace3) 1,
        h (x, σ) ∂(volume : Measure VelSpace3).toSphere)).symm
  have h_cm_meas : Measurable (fun q : VelSpace3 × VelSpace3 ↦
      ∫⁻ σ : Metric.sphere (0 : VelSpace3) 1,
        h (cm q, σ) ∂(volume : Measure VelSpace3).toSphere) :=
    hh.lintegral_prod_right'.comp cm.measurable
  rw [lintegral_prod h hh.aemeasurable, h_cm_eq,
    lintegral_prod (fun q : VelSpace3 × VelSpace3 ↦
      ∫⁻ σ : Metric.sphere (0 : VelSpace3) 1,
        h (cm q, σ) ∂(volume : Measure VelSpace3).toSphere) h_cm_meas.aemeasurable]
  refine lintegral_congr fun V ↦ ?_
  have hV : Measurable (fun w : VelSpace3 ↦
      ∫⁻ σ : Metric.sphere (0 : VelSpace3) 1,
        h (cm (V, w), σ) ∂(volume : Measure VelSpace3).toSphere) :=
    h_cm_meas.comp (measurable_const.prodMk measurable_id)
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hV]
  have h_inner_meas : Measurable (fun p : Metric.sphere (0 : VelSpace3) 1 × ℝ ↦
      ENNReal.ofReal (p.2 ^ (Module.finrank ℝ VelSpace3 - 1)) *
        ∫⁻ σ : Metric.sphere (0 : VelSpace3) 1,
          h (cm (V, p.2 • (p.1 : VelSpace3)), σ) ∂(volume : Measure VelSpace3).toSphere) := by
    have h_pow : Measurable (fun p : Metric.sphere (0 : VelSpace3) 1 × ℝ ↦
        ENNReal.ofReal (p.2 ^ (Module.finrank ℝ VelSpace3 - 1))) :=
      ENNReal.measurable_ofReal.comp ((continuous_pow _).measurable.comp measurable_snd)
    have h_smul : Measurable (fun p : Metric.sphere (0 : VelSpace3) 1 × ℝ ↦
        p.2 • (p.1 : VelSpace3)) :=
      measurable_snd.smul (continuous_subtype_val.measurable.comp measurable_fst)
    exact h_pow.mul (hV.comp h_smul)
  rw [lintegral_lintegral_swap h_inner_meas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  exact lintegral_const_mul _
    (hV.comp (by fun_prop : Continuous fun x : Metric.sphere (0 : VelSpace3) 1 ↦
      r • (x : VelSpace3)).measurable)

/-- Measure preservation of the bi-species pre-post collision involution in Lebesgue lintegral
form: for $m_1 + m_2 \ne 0$ and measurable $g \colon \mathbb{R}^3 \times \mathbb{R}^3 \times
\mathbb{R}^3 \to [0, \infty]$, swapping $(v, v_*, \sigma) \mapsto (v', v'_*, n(v, v_*))$ leaves
the triple integral invariant. -/
theorem lintegral_biSpecies_prePost_involution {m₁ m₂ : ℝ} (hm : m₁ + m₂ ≠ 0)
    {g : VelSpace3 → VelSpace3 → VelSpace3 → ℝ≥0∞}
    (hg : Measurable (fun z : (VelSpace3 × VelSpace3) × VelSpace3 ↦ g z.1.1 z.1.2 z.2)) :
    ∫⁻ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
        g (biSpeciesPostVel m₁ m₂ z.1.1 z.1.2 (z.2 : VelSpace3))
          (biSpeciesPostVelStar m₁ m₂ z.1.1 z.1.2 (z.2 : VelSpace3))
          (relVelDir z.1.1 z.1.2)
        ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) =
      ∫⁻ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
        g z.1.1 z.1.2 (z.2 : VelSpace3)
        ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) := by
  let cm := biSpeciesCmHomeomorph m₁ m₂ hm
  have hg_post : Measurable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      g (biSpeciesPostVel m₁ m₂ z.1.1 z.1.2 (z.2 : VelSpace3))
        (biSpeciesPostVelStar m₁ m₂ z.1.1 z.1.2 (z.2 : VelSpace3))
        (relVelDir z.1.1 z.1.2)) :=
    hg.comp measurable_biSpecies_prePost_map
  have hg_pre : Measurable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      g z.1.1 z.1.2 (z.2 : VelSpace3)) :=
    hg.comp (measurable_fst.prodMk (continuous_subtype_val.measurable.comp measurable_snd))
  rw [lintegral_prod_toSphere_polar hm hg_post, lintegral_prod_toSphere_polar hm hg_pre]
  refine lintegral_congr fun V ↦ ?_
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  congr 1
  have h_swap_meas : Measurable (fun p : Metric.sphere (0 : VelSpace3) 1 ×
      Metric.sphere (0 : VelSpace3) 1 ↦
        g (cm (V, r • (p.2 : VelSpace3))).1 (cm (V, r • (p.2 : VelSpace3))).2
          (p.1 : VelSpace3)) := by
    have h1 : Continuous (fun p : Metric.sphere (0 : VelSpace3) 1 ×
        Metric.sphere (0 : VelSpace3) 1 ↦ (V, r • (p.2 : VelSpace3))) := by fun_prop
    exact hg.comp ((cm.continuous.comp h1).measurable.prodMk
      (continuous_subtype_val.measurable.comp measurable_fst))
  calc
    ∫⁻ n : Metric.sphere (0 : VelSpace3) 1, ∫⁻ σ : Metric.sphere (0 : VelSpace3) 1,
        g (biSpeciesPostVel m₁ m₂ (cm (V, r • (n : VelSpace3))).1
              (cm (V, r • (n : VelSpace3))).2 (σ : VelSpace3))
          (biSpeciesPostVelStar m₁ m₂ (cm (V, r • (n : VelSpace3))).1
              (cm (V, r • (n : VelSpace3))).2 (σ : VelSpace3))
          (relVelDir (cm (V, r • (n : VelSpace3))).1 (cm (V, r • (n : VelSpace3))).2)
        ∂(volume : Measure VelSpace3).toSphere
      ∂(volume : Measure VelSpace3).toSphere
      = ∫⁻ n : Metric.sphere (0 : VelSpace3) 1, ∫⁻ σ : Metric.sphere (0 : VelSpace3) 1,
          g (cm (V, r • (σ : VelSpace3))).1 (cm (V, r • (σ : VelSpace3))).2 (n : VelSpace3)
          ∂(volume : Measure VelSpace3).toSphere
        ∂(volume : Measure VelSpace3).toSphere := by
        refine lintegral_congr fun n ↦ lintegral_congr fun σ ↦ ?_
        obtain ⟨hdir, hpost, hpostStar⟩ := biSpeciesCmHomeomorph_polar_identities hm V hr n σ
        dsimp only [cm]
        rw [hdir, hpost, hpostStar]
    _ = ∫⁻ σ : Metric.sphere (0 : VelSpace3) 1, ∫⁻ n : Metric.sphere (0 : VelSpace3) 1,
          g (cm (V, r • (σ : VelSpace3))).1 (cm (V, r • (σ : VelSpace3))).2 (n : VelSpace3)
          ∂(volume : Measure VelSpace3).toSphere
        ∂(volume : Measure VelSpace3).toSphere :=
        lintegral_lintegral_swap h_swap_meas.aemeasurable

/-- Pre-post collision change-of-variables theorem for Banach-space-valued Bochner integrals:
for $m_1 + m_2 \ne 0$ and any strongly measurable $F \colon \mathbb{R}^3 \times \mathbb{R}^3 \times
\mathbb{R}^3 \to E$ whose restriction to $(\mathbb{R}^3 \times \mathbb{R}^3) \times S^2$ is
integrable, the post-collisional pullback $(v, v_*, \sigma) \mapsto F(v', v'_*, n(v, v_*))$ is
also integrable and has the same triple integral. -/
theorem integral_biSpecies_prePost_involution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m₁ m₂ : ℝ} (hm : m₁ + m₂ ≠ 0) {F : VelSpace3 → VelSpace3 → VelSpace3 → E}
    (hF_meas : StronglyMeasurable
      (fun z : (VelSpace3 × VelSpace3) × VelSpace3 ↦ F z.1.1 z.1.2 z.2))
    (hF_int : Integrable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      F z.1.1 z.1.2 (z.2 : VelSpace3))
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere)) :
    Integrable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
        F (biSpeciesPostVel m₁ m₂ z.1.1 z.1.2 (z.2 : VelSpace3))
          (biSpeciesPostVelStar m₁ m₂ z.1.1 z.1.2 (z.2 : VelSpace3))
          (relVelDir z.1.1 z.1.2))
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) ∧
      ∫ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
          F (biSpeciesPostVel m₁ m₂ z.1.1 z.1.2 (z.2 : VelSpace3))
            (biSpeciesPostVelStar m₁ m₂ z.1.1 z.1.2 (z.2 : VelSpace3))
            (relVelDir z.1.1 z.1.2)
          ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) =
        ∫ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
          F z.1.1 z.1.2 (z.2 : VelSpace3)
          ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) := by
  let cm := biSpeciesCmHomeomorph m₁ m₂ hm
  have hcm_mp := measurePreserving_biSpeciesCmHomeomorph hm
  have hF_post_meas : StronglyMeasurable (fun z : (VelSpace3 × VelSpace3) ×
      Metric.sphere (0 : VelSpace3) 1 ↦
        F (biSpeciesPostVel m₁ m₂ z.1.1 z.1.2 (z.2 : VelSpace3))
          (biSpeciesPostVelStar m₁ m₂ z.1.1 z.1.2 (z.2 : VelSpace3))
          (relVelDir z.1.1 z.1.2)) :=
    hF_meas.comp_measurable measurable_biSpecies_prePost_map
  have hF_pre_meas : StronglyMeasurable (fun z : (VelSpace3 × VelSpace3) ×
      Metric.sphere (0 : VelSpace3) 1 ↦ F z.1.1 z.1.2 (z.2 : VelSpace3)) :=
    hF_meas.comp_measurable
      (measurable_fst.prodMk (continuous_subtype_val.measurable.comp measurable_snd))
  have hF_post_int : Integrable (fun z : (VelSpace3 × VelSpace3) ×
      Metric.sphere (0 : VelSpace3) 1 ↦
        F (biSpeciesPostVel m₁ m₂ z.1.1 z.1.2 (z.2 : VelSpace3))
          (biSpeciesPostVelStar m₁ m₂ z.1.1 z.1.2 (z.2 : VelSpace3))
          (relVelDir z.1.1 z.1.2))
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) := by
    refine ⟨hF_post_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral,
      lintegral_biSpecies_prePost_involution hm (g := fun v vStar σ ↦ ‖F v vStar σ‖ₑ) hF_meas.eNorm]
    exact hF_int.2
  refine ⟨hF_post_int, ?_⟩
  have h_to_polar : ∀ (H : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 → E),
      Integrable H ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) →
      ∫ z, H z ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) =
        ∫ V : VelSpace3, ∫ r in Ioi (0 : ℝ),
          r ^ (Module.finrank ℝ VelSpace3 - 1) •
            ∫ n : Metric.sphere (0 : VelSpace3) 1,
              ∫ σ : Metric.sphere (0 : VelSpace3) 1,
                H (cm (V, r • (n : VelSpace3)), σ)
                ∂(volume : Measure VelSpace3).toSphere
              ∂(volume : Measure VelSpace3).toSphere := by
    intro H hH
    rw [integral_prod H hH]
    have hH_cm : Integrable (fun q : VelSpace3 × VelSpace3 ↦
        ∫ σ : Metric.sphere (0 : VelSpace3) 1,
          H (cm q, σ) ∂(volume : Measure VelSpace3).toSphere) (volume.prod volume) :=
      (hcm_mp.integrable_comp_emb cm.measurableEmbedding).mpr hH.integral_prod_left
    rw [← hcm_mp.integral_comp cm.measurableEmbedding, integral_prod _ hH_cm]
    refine integral_congr_ae (hH_cm.prod_right_ae.mono fun V hV ↦ ?_)
    exact TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hV
  rw [h_to_polar _ hF_post_int, h_to_polar _ hF_int]
  have h_fin_polar : ∫⁻ V : VelSpace3, ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (Module.finrank ℝ VelSpace3 - 1)) *
        ∫⁻ n : Metric.sphere (0 : VelSpace3) 1,
          ∫⁻ σ : Metric.sphere (0 : VelSpace3) 1,
            ‖F (cm (V, r • (n : VelSpace3))).1 (cm (V, r • (n : VelSpace3))).2 (σ : VelSpace3)‖ₑ
            ∂(volume : Measure VelSpace3).toSphere
          ∂(volume : Measure VelSpace3).toSphere < ⊤ := by
    rw [← lintegral_prod_toSphere_polar hm hF_pre_meas.eNorm]
    exact hF_int.2
  have h_meas_r : Measurable (fun p : VelSpace3 × ℝ ↦
      ENNReal.ofReal (p.2 ^ (Module.finrank ℝ VelSpace3 - 1)) *
        ∫⁻ n : Metric.sphere (0 : VelSpace3) 1,
          ∫⁻ σ : Metric.sphere (0 : VelSpace3) 1,
            ‖F (cm (p.1, p.2 • (n : VelSpace3))).1 (cm (p.1, p.2 • (n : VelSpace3))).2
              (σ : VelSpace3)‖ₑ
            ∂(volume : Measure VelSpace3).toSphere
          ∂(volume : Measure VelSpace3).toSphere) := by
    have h_pow : Measurable (fun p : VelSpace3 × ℝ ↦
        ENNReal.ofReal (p.2 ^ (Module.finrank ℝ VelSpace3 - 1))) :=
      ENNReal.measurable_ofReal.comp ((continuous_pow _).measurable.comp measurable_snd)
    have h_inner : Measurable (fun z : ((VelSpace3 × ℝ) × Metric.sphere (0 : VelSpace3) 1) ×
        Metric.sphere (0 : VelSpace3) 1 ↦
          ‖F (cm (z.1.1.1, z.1.1.2 • (z.1.2 : VelSpace3))).1
            (cm (z.1.1.1, z.1.1.2 • (z.1.2 : VelSpace3))).2 (z.2 : VelSpace3)‖ₑ) := by
      have h1 : Continuous (fun z : ((VelSpace3 × ℝ) × Metric.sphere (0 : VelSpace3) 1) ×
          Metric.sphere (0 : VelSpace3) 1 ↦ (z.1.1.1, z.1.1.2 • (z.1.2 : VelSpace3))) := by
        fun_prop
      exact hF_meas.eNorm.comp ((cm.continuous.comp h1).measurable.prodMk
        (continuous_subtype_val.measurable.comp measurable_snd))
    exact h_pow.mul h_inner.lintegral_prod_right'.lintegral_prod_right'
  have h_ae_V : ∀ᵐ V : VelSpace3 ∂volume,
      ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (Module.finrank ℝ VelSpace3 - 1)) *
          ∫⁻ n : Metric.sphere (0 : VelSpace3) 1,
            ∫⁻ σ : Metric.sphere (0 : VelSpace3) 1,
              ‖F (cm (V, r • (n : VelSpace3))).1 (cm (V, r • (n : VelSpace3))).2 (σ : VelSpace3)‖ₑ
              ∂(volume : Measure VelSpace3).toSphere
            ∂(volume : Measure VelSpace3).toSphere < ⊤ :=
    ae_lt_top (h_meas_r.lintegral_prod_right') h_fin_polar.ne
  refine integral_congr_ae (h_ae_V.mono fun V hV ↦ ?_)
  have h_ae_r : ∀ᵐ r : ℝ ∂volume.restrict (Ioi (0 : ℝ)),
      ENNReal.ofReal (r ^ (Module.finrank ℝ VelSpace3 - 1)) *
        ∫⁻ n : Metric.sphere (0 : VelSpace3) 1,
          ∫⁻ σ : Metric.sphere (0 : VelSpace3) 1,
            ‖F (cm (V, r • (n : VelSpace3))).1 (cm (V, r • (n : VelSpace3))).2 (σ : VelSpace3)‖ₑ
            ∂(volume : Measure VelSpace3).toSphere
          ∂(volume : Measure VelSpace3).toSphere < ⊤ :=
    ae_lt_top (h_meas_r.comp (measurable_const.prodMk measurable_id)) hV.ne
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  filter_upwards [ae_restrict_iff' measurableSet_Ioi |>.mp h_ae_r] with r hr_fin hr
  congr 1
  have h_pow_pos : ENNReal.ofReal (r ^ (Module.finrank ℝ VelSpace3 - 1)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne'
  have h_lint_lt : ∫⁻ n : Metric.sphere (0 : VelSpace3) 1,
      ∫⁻ σ : Metric.sphere (0 : VelSpace3) 1,
        ‖F (cm (V, r • (n : VelSpace3))).1 (cm (V, r • (n : VelSpace3))).2 (σ : VelSpace3)‖ₑ
        ∂(volume : Measure VelSpace3).toSphere
      ∂(volume : Measure VelSpace3).toSphere < ⊤ := by
    by_contra h_top
    have h_eq_top : ∫⁻ n : Metric.sphere (0 : VelSpace3) 1,
        ∫⁻ σ : Metric.sphere (0 : VelSpace3) 1,
          ‖F (cm (V, r • (n : VelSpace3))).1 (cm (V, r • (n : VelSpace3))).2 (σ : VelSpace3)‖ₑ
          ∂(volume : Measure VelSpace3).toSphere
        ∂(volume : Measure VelSpace3).toSphere = ⊤ := eq_top_iff.mpr (not_lt.mp h_top)
    have hmul_top : ENNReal.ofReal (r ^ (Module.finrank ℝ VelSpace3 - 1)) *
        ∫⁻ n : Metric.sphere (0 : VelSpace3) 1,
          ∫⁻ σ : Metric.sphere (0 : VelSpace3) 1,
            ‖F (cm (V, r • (n : VelSpace3))).1 (cm (V, r • (n : VelSpace3))).2 (σ : VelSpace3)‖ₑ
            ∂(volume : Measure VelSpace3).toSphere
          ∂(volume : Measure VelSpace3).toSphere = ⊤ := by
      rw [h_eq_top, ENNReal.mul_top h_pow_pos]
    exact (hr_fin hr).ne hmul_top
  have h_slice_meas : StronglyMeasurable (fun p : Metric.sphere (0 : VelSpace3) 1 ×
      Metric.sphere (0 : VelSpace3) 1 ↦
        F (cm (V, r • (p.1 : VelSpace3))).1 (cm (V, r • (p.1 : VelSpace3))).2
          (p.2 : VelSpace3)) := by
    have h1 : Continuous (fun p : Metric.sphere (0 : VelSpace3) 1 ×
        Metric.sphere (0 : VelSpace3) 1 ↦ (V, r • (p.1 : VelSpace3))) := by fun_prop
    exact hF_meas.comp_measurable ((cm.continuous.comp h1).measurable.prodMk
      (continuous_subtype_val.measurable.comp measurable_snd))
  have h_slice_int : Integrable (fun p : Metric.sphere (0 : VelSpace3) 1 ×
      Metric.sphere (0 : VelSpace3) 1 ↦
        F (cm (V, r • (p.1 : VelSpace3))).1 (cm (V, r • (p.1 : VelSpace3))).2 (p.2 : VelSpace3))
      ((volume : Measure VelSpace3).toSphere.prod (volume : Measure VelSpace3).toSphere) := by
    refine ⟨h_slice_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ h_slice_meas.eNorm.aemeasurable]
    exact h_lint_lt
  calc
    ∫ n : Metric.sphere (0 : VelSpace3) 1, ∫ σ : Metric.sphere (0 : VelSpace3) 1,
        F (biSpeciesPostVel m₁ m₂ (cm (V, r • (n : VelSpace3))).1
              (cm (V, r • (n : VelSpace3))).2 (σ : VelSpace3))
          (biSpeciesPostVelStar m₁ m₂ (cm (V, r • (n : VelSpace3))).1
              (cm (V, r • (n : VelSpace3))).2 (σ : VelSpace3))
          (relVelDir (cm (V, r • (n : VelSpace3))).1 (cm (V, r • (n : VelSpace3))).2)
        ∂(volume : Measure VelSpace3).toSphere
      ∂(volume : Measure VelSpace3).toSphere
      = ∫ n : Metric.sphere (0 : VelSpace3) 1, ∫ σ : Metric.sphere (0 : VelSpace3) 1,
          F (cm (V, r • (σ : VelSpace3))).1 (cm (V, r • (σ : VelSpace3))).2 (n : VelSpace3)
          ∂(volume : Measure VelSpace3).toSphere
        ∂(volume : Measure VelSpace3).toSphere := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun n ↦
          integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ ?_))
        obtain ⟨hdir, hpost, hpostStar⟩ := biSpeciesCmHomeomorph_polar_identities hm V hr n σ
        dsimp only [cm]
        rw [hdir, hpost, hpostStar]
    _ = ∫ σ : Metric.sphere (0 : VelSpace3) 1, ∫ n : Metric.sphere (0 : VelSpace3) 1,
          F (cm (V, r • (σ : VelSpace3))).1 (cm (V, r • (σ : VelSpace3))).2 (n : VelSpace3)
          ∂(volume : Measure VelSpace3).toSphere
        ∂(volume : Measure VelSpace3).toSphere :=
        (integral_integral_swap h_slice_int).symm

/-- Antipodal map $\sigma \mapsto -\sigma$ on the unit sphere $S^2 \subset \mathbb{R}^3$
preserves the canonical spherical measure `volume.toSphere`. -/
theorem measurePreserving_neg_toSphere_velSpace3 :
    MeasurePreserving
      (Subtype.map (LinearIsometryEquiv.neg ℝ : VelSpace3 ≃ₗᵢ[ℝ] VelSpace3)
        fun x (hx : x ∈ Metric.sphere (0 : VelSpace3) 1) ↦ by simpa using hx)
      (volume : Measure VelSpace3).toSphere (volume : Measure VelSpace3).toSphere := by
  refine ⟨?_, ?_⟩
  · exact (continuous_neg.comp continuous_subtype_val).subtype_mk _ |>.measurable
  · rw [LinearIsometryEquiv.map_toSphere (LinearIsometryEquiv.neg ℝ) (volume : Measure VelSpace3)]
    congr 1
    exact (Measure.measurePreserving_neg (volume : Measure VelSpace3)).map_eq

/-- Particle-exchange symmetry $(v, v_*, \sigma) \mapsto (v_*, v, -\sigma)$ for Bochner integrals
on $(\mathbb{R}^3 \times \mathbb{R}^3) \times S^2$. -/
theorem integral_monoSpecies_exchange_involution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : VelSpace3 → VelSpace3 → VelSpace3 → E} :
    ∫ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
        F z.1.2 z.1.1 (-(z.2 : VelSpace3))
        ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) =
      ∫ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
        F z.1.1 z.1.2 (z.2 : VelSpace3)
        ∂((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) := by
  let negSph : Metric.sphere (0 : VelSpace3) 1 ≃ₜ Metric.sphere (0 : VelSpace3) 1 :=
    { toFun := Subtype.map (LinearIsometryEquiv.neg ℝ : VelSpace3 ≃ₗᵢ[ℝ] VelSpace3)
        fun x (hx : x ∈ Metric.sphere (0 : VelSpace3) 1) ↦ by simpa using hx
      invFun := Subtype.map (LinearIsometryEquiv.neg ℝ : VelSpace3 ≃ₗᵢ[ℝ] VelSpace3)
        fun x (hx : x ∈ Metric.sphere (0 : VelSpace3) 1) ↦ by simpa using hx
      left_inv := fun σ ↦ Subtype.ext (neg_neg (σ : VelSpace3))
      right_inv := fun σ ↦ Subtype.ext (neg_neg (σ : VelSpace3))
      continuous_toFun := (continuous_neg.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_neg.comp continuous_subtype_val).subtype_mk _ }
  let exch : ((VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1) ≃ₜ
      ((VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1) :=
    Homeomorph.prodCongr (Homeomorph.prodComm VelSpace3 VelSpace3) negSph
  have hmp : MeasurePreserving exch
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere)
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) :=
    Measure.measurePreserving_swap.prod measurePreserving_neg_toSphere_velSpace3
  exact hmp.integral_comp exch.measurableEmbedding
    (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      F z.1.1 z.1.2 (z.2 : VelSpace3))

end PaperLib.Analysis.PDE.HomogeneousBoltzmann
