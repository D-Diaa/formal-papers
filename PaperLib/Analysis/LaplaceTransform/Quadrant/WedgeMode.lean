module

public import PaperLib.Analysis.LaplaceTransform.Quadrant.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import PaperLib.Analysis.LaplaceTransform.Quadrant.Monomial

/-!
# Polar and Sheared Wedge Eigenmode Quadrant Laplace Transforms

This module establishes radial–angular Laplace transform formulas for polar-homogeneous profiles
$r^\mu m(\varphi)$ and covariance-sheared wedge profiles on $(0, \infty)^2$ for all $\mu > -2$,
and proves smoothness and the exact elliptic eigenvalue action
$\mathcal{G}_\Sigma W_{\mu, b} = \frac{1}{2}(\mu^2 - b^2) W_{\mu - 2, b}$ via slit-plane
logarithmic coordinates.

## Main declarations

- `polarHomogProfile`, `shearedWedgeProfile`, `shearedWedgeSineMode`, `slitComplexMode`:
  polar-homogeneous profiles, covariance-sheared wedge profiles, sheared sine eigenmodes, and
  slit-plane complex logarithmic modes
- `quadrantLaplace_shearedWedgeProfile`, `quadrantLaplace_polarHomogProfile`: radial Gamma
  evaluation reducing $\mathcal{L}_Q$ to one-dimensional angular integrals over $(0, \theta_\Sigma)$
  and $(0, \pi / 2)$ for $\mu > -2$
- `contDiffOn_shearedWedgeSineMode_compl`, `contDiffAt_shearedWedgeSineMode`,
  `anisotropicGen_shearedWedgeSineMode`: slit-plane smoothness and eigenvalue relation
  $\mathcal{G}_\Sigma W_{\mu, b} = \frac{1}{2}(\mu^2 - b^2) W_{\mu - 2, b}$
-/

@[expose] public section

section ShearedWedgeDefs

open MeasureTheory Set Filter
open scoped Topology

/-- Polar-homogeneous profile $F_{\mu, m}(u, v) = (u^2 + v^2)^{\mu / 2} m(\arg(u + i v))$ on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def polarHomogProfile (μ : ℝ) (m : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ^ μ * m (Complex.arg ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))

/-- Unfolding equality for `polarHomogProfile`. -/
lemma polarHomogProfile_def (μ : ℝ) (m : ℝ → ℝ) :
    polarHomogProfile μ m = fun p ↦
      Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ^ μ * m (Complex.arg ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) :=
  rfl

/-- Pointwise evaluation of `polarHomogProfile` in Cartesian coordinates. -/
@[simp, grind =]
lemma polarHomogProfile_apply (μ : ℝ) (m : ℝ → ℝ) (p : ℝ × ℝ) :
    polarHomogProfile μ m p =
      Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ^ μ * m (Complex.arg ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) :=
  (rfl)

/-- A polar-homogeneous profile with zero angular factor vanishes identically. -/
lemma polarHomogProfile_zero_right (μ : ℝ) (p : ℝ × ℝ) :
    polarHomogProfile μ 0 p = 0 := by
  simp [polarHomogProfile_apply]

/-- Polar coordinate evaluation of `polarHomogProfile`: for $r > 0$ and $\varphi \in (-\pi, \pi)$,
$F_{\mu, m}(r \cos\varphi, r \sin\varphi) = r^\mu m(\varphi)$. -/
theorem polarHomogProfile_polar (μ : ℝ) (m : ℝ → ℝ) {r φ : ℝ} (hr : 0 < r)
    (hφ : φ ∈ Ioo (-Real.pi) Real.pi) :
    polarHomogProfile μ m (r * Real.cos φ, r * Real.sin φ) = r ^ μ * m φ := by
  rw [polarHomogProfile_apply]
  dsimp only
  have hrad : Real.sqrt ((r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2) = r := by
    have hsq : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
      calc (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2
          = r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [hsq, Real.sqrt_sq hr.le]
  have harg : Complex.arg (((r * Real.cos φ : ℝ) : ℂ) + ((r * Real.sin φ : ℝ) : ℂ) * Complex.I) =
      φ := by
    have hc : ((r * Real.cos φ : ℝ) : ℂ) + ((r * Real.sin φ : ℝ) : ℂ) * Complex.I =
        (r : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I) := by push_cast; ring
    rw [hc]
    exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨hφ.1, hφ.2.le⟩
  rw [hrad, harg]

/-- Covariance-sheared wedge profile $S_{\mu, m}(p) = F_{\mu, m}(\Phi_\Sigma(p))$. -/
noncomputable def shearedWedgeProfile (σ₁₁ σ₁₂ σ₂₂ μ : ℝ) (m : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  polarHomogProfile μ m (covShearMap σ₁₁ σ₁₂ σ₂₂ p)

/-- Unfolding equality for `shearedWedgeProfile` as `polarHomogProfile` composed with
`covShearMap`. -/
lemma shearedWedgeProfile_def (σ₁₁ σ₁₂ σ₂₂ μ : ℝ) (m : ℝ → ℝ) :
    shearedWedgeProfile σ₁₁ σ₁₂ σ₂₂ μ m =
      fun p ↦ polarHomogProfile μ m (covShearMap σ₁₁ σ₁₂ σ₂₂ p) :=
  rfl

/-- Pointwise evaluation of `shearedWedgeProfile` via `polarHomogProfile` and `covShearMap`. -/
@[simp, grind =]
lemma shearedWedgeProfile_apply (σ₁₁ σ₁₂ σ₂₂ μ : ℝ) (m : ℝ → ℝ) (p : ℝ × ℝ) :
    shearedWedgeProfile σ₁₁ σ₁₂ σ₂₂ μ m p =
      polarHomogProfile μ m (covShearMap σ₁₁ σ₁₂ σ₂₂ p) :=
  (rfl)

/-- A covariance-sheared wedge profile with zero angular factor vanishes identically. -/
lemma shearedWedgeProfile_zero_right (σ₁₁ σ₁₂ σ₂₂ μ : ℝ) (p : ℝ × ℝ) :
    shearedWedgeProfile σ₁₁ σ₁₂ σ₂₂ μ 0 p = 0 := by
  simp [shearedWedgeProfile_apply]

/-- For the standard identity covariance $(\sigma_{11}, \sigma_{12}, \sigma_{22}) = (1, 0, 1)$,
`shearedWedgeProfile` reduces to `polarHomogProfile`. -/
lemma shearedWedgeProfile_std (μ : ℝ) (m : ℝ → ℝ) :
    shearedWedgeProfile 1 0 1 μ m = polarHomogProfile μ m := by
  ext p
  have hid : covShearMap 1 0 1 p = p := by
    ext <;> simp [covShearMap_apply, covDet_apply]
  rw [shearedWedgeProfile_apply, hid]

/-- Covariance-sheared sine mode $W_{\mu, b}(p) = S_{\mu, \eta \mapsto \sin(b\eta)}(p)$. -/
noncomputable def shearedWedgeSineMode (σ₁₁ σ₁₂ σ₂₂ μ b : ℝ) (p : ℝ × ℝ) : ℝ :=
  shearedWedgeProfile σ₁₁ σ₁₂ σ₂₂ μ (fun η ↦ Real.sin (b * η)) p

/-- Unfolding equality for `shearedWedgeSineMode` in terms of `shearedWedgeProfile`. -/
lemma shearedWedgeSineMode_def (σ₁₁ σ₁₂ σ₂₂ μ b : ℝ) :
    shearedWedgeSineMode σ₁₁ σ₁₂ σ₂₂ μ b =
      shearedWedgeProfile σ₁₁ σ₁₂ σ₂₂ μ (fun η ↦ Real.sin (b * η)) :=
  rfl

/-- Pointwise evaluation of `shearedWedgeSineMode` as `shearedWedgeProfile` with angular factor
$\eta \mapsto \sin(b \eta)$. -/
@[simp, grind =]
lemma shearedWedgeSineMode_apply (σ₁₁ σ₁₂ σ₂₂ μ b : ℝ) (p : ℝ × ℝ) :
    shearedWedgeSineMode σ₁₁ σ₁₂ σ₂₂ μ b p =
      shearedWedgeProfile σ₁₁ σ₁₂ σ₂₂ μ (fun η ↦ Real.sin (b * η)) p :=
  (rfl)

/-- A covariance-sheared sine mode with zero angular frequency $b = 0$ vanishes identically. -/
lemma shearedWedgeSineMode_zero_ang (σ₁₁ σ₁₂ σ₂₂ μ : ℝ) (p : ℝ × ℝ) :
    shearedWedgeSineMode σ₁₁ σ₁₂ σ₂₂ μ 0 p = 0 := by
  simp [shearedWedgeSineMode_apply, polarHomogProfile_apply]

end ShearedWedgeDefs

section ShearedWedgeRadialAngular

open MeasureTheory Set Filter
open scoped Topology

private lemma sheared_rate_pos_on_Icc {σ₁₁ σ₁₂ σ₂₂ x y : ℝ}
    (hσ₂₂ : 0 < σ₂₂) (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) (hx : 0 < x) (hy : 0 < y)
    {η : ℝ} (hη : η ∈ Icc 0 (covAngle σ₁₁ σ₁₂ σ₂₂)) :
    0 < x * Real.sqrt σ₁₁ * Real.sin (covAngle σ₁₁ σ₁₂ σ₂₂ - η) +
      y * Real.sqrt σ₂₂ * Real.sin η := by
  have hσ₁₁ := pos_fst_of_pos_covDet hσ₂₂ hD
  have hθ := covAngle_mem_Ioo hσ₂₂ hD
  rcases eq_or_lt_of_le hη.1 with rfl | hη_pos
  · rw [sub_zero, Real.sin_zero, mul_zero, add_zero]
    exact mul_pos (mul_pos hx (Real.sqrt_pos.mpr hσ₁₁))
      (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  · rcases eq_or_lt_of_le hη.2 with rfl | hη_lt
    · rw [sub_self, Real.sin_zero, mul_zero, zero_add]
      exact mul_pos (mul_pos hy (Real.sqrt_pos.mpr hσ₂₂))
        (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
    · have hs1 := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hη_lt) (by linarith [hθ.2])
      have hs2 := Real.sin_pos_of_pos_of_lt_pi hη_pos (lt_trans hη_lt hθ.2)
      exact add_pos (mul_pos (mul_pos hx (Real.sqrt_pos.mpr hσ₁₁)) hs1)
        (mul_pos (mul_pos hy (Real.sqrt_pos.mpr hσ₂₂)) hs2)

private lemma integrableOn_polar_sector_kernel {σ₁₁ σ₁₂ σ₂₂ μ x y : ℝ} {m : ℝ → ℝ}
    (hσ₂₂ : 0 < σ₂₂) (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) (hμ : -2 < μ)
    (hm : Continuous m) (hx : 0 < x) (hy : 0 < y) :
    IntegrableOn (fun p : ℝ × ℝ ↦
      (Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) * p.1) •
        (Real.exp (-((x * Real.sqrt σ₁₁ * Real.sin (covAngle σ₁₁ σ₁₂ σ₂₂ - p.2) +
          y * Real.sqrt σ₂₂ * Real.sin p.2) * p.1)) * (p.1 ^ μ * m p.2)))
      (Ioi (0 : ℝ) ×ˢ Ioo 0 (covAngle σ₁₁ σ₁₂ σ₂₂)) := by
  set θ := covAngle σ₁₁ σ₁₂ σ₂₂
  have hθ := covAngle_mem_Ioo hσ₂₂ hD
  let ω : ℝ → ℝ := fun η ↦
    x * Real.sqrt σ₁₁ * Real.sin (θ - η) + y * Real.sqrt σ₂₂ * Real.sin η
  have hω_cont : Continuous ω := by fun_prop
  have hIcc_ne : (Icc (0 : ℝ) θ).Nonempty := ⟨0, le_rfl, hθ.1.le⟩
  obtain ⟨η₀, hη₀_mem, hη₀_min⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hω_cont.continuousOn
  set c₀ := ω η₀
  have hc₀_pos : 0 < c₀ := sheared_rate_pos_on_Icc hσ₂₂ hD hx hy hη₀_mem
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) θ) hm.continuousOn
  let S := Ioi (0 : ℝ) ×ˢ Ioo 0 θ
  have hS_meas : MeasurableSet S := measurableSet_Ioi.prod measurableSet_Ioo
  have hdom : IntegrableOn (fun p : ℝ × ℝ ↦
      (Real.exp (-(c₀ * p.1)) * p.1 ^ (μ + 1)) *
        (Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) * max M 0)) S := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hr := (integrableOn_exp_neg_mul_rpow_Ioi (by linarith : -1 < μ + 1) hc₀_pos).integrable
    have hη_int : Integrable (fun _ : ℝ ↦ Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) * max M 0)
        (volume.restrict (Ioo (0 : ℝ) θ)) := by
      rw [← IntegrableOn, integrableOn_const_iff]
      exact Or.inr (by simp [Real.volume_Ioo])
    exact hr.mul_prod hη_int
  have h_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      (Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) * p.1) •
        (Real.exp (-(ω p.2 * p.1)) * (p.1 ^ μ * m p.2))) (volume.restrict S) := by
    refine ContinuousOn.aestronglyMeasurable ?_ hS_meas
    refine (continuousOn_const.mul continuousOn_fst).smul
      ((Continuous.continuousOn (by fun_prop)).mul ?_)
    exact (continuousOn_fst.rpow_const fun p (hp : p ∈ S) ↦ Or.inl hp.1.ne').mul
      (hm.continuousOn.comp continuousOn_snd (mapsTo_univ _ _))
  refine hdom.mono' h_meas ?_
  filter_upwards [ae_restrict_mem hS_meas] with p ⟨hr_pos, hη_mem⟩
  have hω_ge : c₀ ≤ ω p.2 := hη₀_min ⟨hη_mem.1.le, hη_mem.2.le⟩
  have hm_le : ‖m p.2‖ ≤ max M 0 :=
    (hM p.2 ⟨hη_mem.1.le, hη_mem.2.le⟩).trans (le_max_left M 0)
  have hexp_le : Real.exp (-(ω p.2 * p.1)) ≤ Real.exp (-(c₀ * p.1)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hω_ge hr_pos.le))
  have hrpow : p.1 * p.1 ^ μ = p.1 ^ (μ + 1) := by
    calc p.1 * p.1 ^ μ = p.1 ^ (1 : ℝ) * p.1 ^ μ := by rw [Real.rpow_one]
      _ = p.1 ^ (μ + 1) := by rw [← Real.rpow_add hr_pos, add_comm]
  have hsD_pos : 0 < Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) := Real.sqrt_pos.mpr hD
  rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_pos hsD_pos, abs_of_pos hr_pos, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.rpow_pos_of_pos hr_pos μ), ← Real.norm_eq_abs (m p.2)]
  calc Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) * p.1 *
        (Real.exp (-(ω p.2 * p.1)) * (p.1 ^ μ * ‖m p.2‖))
      = (Real.exp (-(ω p.2 * p.1)) * (p.1 * p.1 ^ μ)) *
          (Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) * ‖m p.2‖) := by ring
    _ = (Real.exp (-(ω p.2 * p.1)) * p.1 ^ (μ + 1)) *
          (Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) * ‖m p.2‖) := by rw [hrpow]
    _ ≤ (Real.exp (-(c₀ * p.1)) * p.1 ^ (μ + 1)) *
          (Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) * max M 0) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hexp_le (Real.rpow_nonneg hr_pos.le _))
          (mul_le_mul_of_nonneg_left hm_le hsD_pos.le)
          (mul_nonneg hsD_pos.le (norm_nonneg _))
          (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hr_pos.le _))

private lemma sheared_polar_integrand_eq {σ₁₁ σ₁₂ σ₂₂ μ x y : ℝ} (m : ℝ → ℝ)
    (hσ₂₂ : 0 < σ₂₂) (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) {p : ℝ × ℝ}
    (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioo 0 (covAngle σ₁₁ σ₁₂ σ₂₂)) :
    |((covShearInvMap σ₁₁ σ₁₂ σ₂₂).comp (fderivPolarCoordSymm p)).det| •
      (Real.exp (-(x * (covShearInvMap σ₁₁ σ₁₂ σ₂₂ (polarCoord.symm p)).1 +
        y * (covShearInvMap σ₁₁ σ₁₂ σ₂₂ (polarCoord.symm p)).2)) •
        shearedWedgeProfile σ₁₁ σ₁₂ σ₂₂ μ m
          (covShearInvMap σ₁₁ σ₁₂ σ₂₂ (polarCoord.symm p))) =
    (Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) * p.1) •
      (Real.exp (-((x * Real.sqrt σ₁₁ * Real.sin (covAngle σ₁₁ σ₁₂ σ₂₂ - p.2) +
        y * Real.sqrt σ₂₂ * Real.sin p.2) * p.1)) * (p.1 ^ μ * m p.2)) := by
  have hθ := covAngle_mem_Ioo hσ₂₂ hD
  have hdet : |((covShearInvMap σ₁₁ σ₁₂ σ₂₂).comp (fderivPolarCoordSymm p)).det| =
      Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) * p.1 := by
    change |LinearMap.det
      ((covShearInvMap σ₁₁ σ₁₂ σ₂₂).toLinearMap.comp (fderivPolarCoordSymm p).toLinearMap)| = _
    rw [LinearMap.det_comp]
    change |(covShearInvMap σ₁₁ σ₁₂ σ₂₂).det * (fderivPolarCoordSymm p).det| = _
    rw [det_covShearInvMap hσ₂₂ hD, det_fderivPolarCoordSymm,
      abs_of_pos (mul_pos (Real.sqrt_pos.mpr hD) hp.1)]
  have hval : shearedWedgeProfile σ₁₁ σ₁₂ σ₂₂ μ m
      (covShearInvMap σ₁₁ σ₁₂ σ₂₂ (polarCoord.symm p)) = p.1 ^ μ * m p.2 := by
    rw [shearedWedgeProfile_apply, ← covShearCLE_symm_apply hσ₂₂ hD,
      ← covShearCLE_apply hσ₂₂ hD, ContinuousLinearEquiv.apply_symm_apply,
      polarCoord_symm_apply, polarHomogProfile_polar μ m hp.1
        ⟨lt_trans (neg_neg_of_pos Real.pi_pos) hp.2.1, lt_trans hp.2.2 hθ.2⟩]
  have hexp : x * (covShearInvMap σ₁₁ σ₁₂ σ₂₂ (polarCoord.symm p)).1 +
      y * (covShearInvMap σ₁₁ σ₁₂ σ₂₂ (polarCoord.symm p)).2 =
      (x * Real.sqrt σ₁₁ * Real.sin (covAngle σ₁₁ σ₁₂ σ₂₂ - p.2) +
        y * Real.sqrt σ₂₂ * Real.sin p.2) * p.1 := by
    rw [polarCoord_symm_apply, covShearInvMap_polar hσ₂₂ hD]
    ring
  rw [hdet, hval, hexp, smul_eq_mul, smul_eq_mul, smul_eq_mul]

private lemma sheared_polar_map_props {σ₁₁ σ₁₂ σ₂₂ : ℝ}
    (hσ₂₂ : 0 < σ₂₂) (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) :
    MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioo 0 (covAngle σ₁₁ σ₁₂ σ₂₂)) ∧
      ((fun p ↦ covShearInvMap σ₁₁ σ₁₂ σ₂₂ (polarCoord.symm p)) ''
        (Ioi (0 : ℝ) ×ˢ Ioo 0 (covAngle σ₁₁ σ₁₂ σ₂₂)) = posQuadrant) ∧
      InjOn (fun p ↦ covShearInvMap σ₁₁ σ₁₂ σ₂₂ (polarCoord.symm p))
        (Ioi (0 : ℝ) ×ˢ Ioo 0 (covAngle σ₁₁ σ₁₂ σ₂₂)) ∧
      (∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo 0 (covAngle σ₁₁ σ₁₂ σ₂₂),
        HasFDerivWithinAt (fun q ↦ covShearInvMap σ₁₁ σ₁₂ σ₂₂ (polarCoord.symm q))
          ((covShearInvMap σ₁₁ σ₁₂ σ₂₂).comp (fderivPolarCoordSymm p))
          (Ioi (0 : ℝ) ×ˢ Ioo 0 (covAngle σ₁₁ σ₁₂ σ₂₂)) p) := by
  have hθ := covAngle_mem_Ioo hσ₂₂ hD
  have hS_sub : Ioi (0 : ℝ) ×ˢ Ioo 0 (covAngle σ₁₁ σ₁₂ σ₂₂) ⊆ polarCoord.target := fun p hp ↦
    ⟨hp.1, lt_trans (neg_neg_of_pos Real.pi_pos) hp.2.1, lt_trans hp.2.2 hθ.2⟩
  refine ⟨measurableSet_Ioi.prod measurableSet_Ioo, ?_, ?_, ?_⟩
  · change ((covShearCLE hσ₂₂ hD).symm ∘ polarCoord.symm) '' _ = posQuadrant
    rw [image_comp, ← covPolarWedge_def, covShearCLE_symm_image_wedge hσ₂₂ hD]
  · exact (covShearCLE hσ₂₂ hD).symm.injective.injOn.comp
      (polarCoord.symm.injOn.mono hS_sub) (mapsTo_univ _ _)
  · exact fun p _ ↦ ((covShearInvMap σ₁₁ σ₁₂ σ₂₂).hasFDerivAt.comp p
      (hasFDerivAt_polarCoord_symm p)).hasFDerivWithinAt

/-- Quadrant-Laplace integrability of `shearedWedgeProfile` when $\sigma_{22} > 0$,
$D_\Sigma > 0$, $\mu > -2$, $m$ is continuous, and $x, y > 0$. -/
theorem quadrantLaplaceIntegrableAt_shearedWedgeProfile {σ₁₁ σ₁₂ σ₂₂ μ x y : ℝ} {m : ℝ → ℝ}
    (hσ₂₂ : 0 < σ₂₂) (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) (hμ : -2 < μ)
    (hm : Continuous m) (hx : 0 < x) (hy : 0 < y) :
    QuadrantLaplaceIntegrableAt (shearedWedgeProfile σ₁₁ σ₁₂ σ₂₂ μ m) x y := by
  obtain ⟨hS_meas, hΦ_img, hΦ_inj, hΦ_deriv⟩ := sheared_polar_map_props hσ₂₂ hD
  rw [quadrantLaplaceIntegrableAt_iff, ← hΦ_img,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS_meas hΦ_deriv hΦ_inj]
  exact (integrableOn_polar_sector_kernel hσ₂₂ hD hμ hm hx hy).congr_fun
    (fun p hp ↦ (sheared_polar_integrand_eq m hσ₂₂ hD hp).symm) hS_meas

/-- Radial–angular Laplace transform formula for `shearedWedgeProfile` on $(0, \infty)^2$:
for $\mu > -2$, continuous $m$, and $x, y > 0$,
$\mathcal{L}_Q(S_{\mu, m})(x, y) = \sqrt{D_\Sigma}\,\Gamma(\mu + 2)
\int_0^{\theta_\Sigma} m(\eta)\,(x\sqrt{\sigma_{11}}\sin(\theta_\Sigma - \eta) +
y\sqrt{\sigma_{22}}\sin\eta)^{-(\mu + 2)}\,\mathrm{d}\eta$. -/
theorem quadrantLaplace_shearedWedgeProfile {σ₁₁ σ₁₂ σ₂₂ μ x y : ℝ} {m : ℝ → ℝ}
    (hσ₂₂ : 0 < σ₂₂) (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) (hμ : -2 < μ)
    (hm : Continuous m) (hx : 0 < x) (hy : 0 < y) :
    quadrantLaplace (shearedWedgeProfile σ₁₁ σ₁₂ σ₂₂ μ m) x y =
      Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) * Real.Gamma (μ + 2) *
        ∫ η in Ioo 0 (covAngle σ₁₁ σ₁₂ σ₂₂),
          m η / (x * Real.sqrt σ₁₁ * Real.sin (covAngle σ₁₁ σ₁₂ σ₂₂ - η) +
            y * Real.sqrt σ₂₂ * Real.sin η) ^ (μ + 2) := by
  obtain ⟨hS_meas, hΦ_img, hΦ_inj, hΦ_deriv⟩ := sheared_polar_map_props hσ₂₂ hD
  rw [quadrantLaplace_apply, ← hΦ_img,
    integral_image_eq_integral_abs_det_fderiv_smul volume hS_meas hΦ_deriv hΦ_inj,
    setIntegral_congr_fun hS_meas (fun p hp ↦ sheared_polar_integrand_eq m hσ₂₂ hD hp)]
  have hint := integrableOn_polar_sector_kernel hσ₂₂ hD hμ hm hx hy
  rw [Measure.volume_eq_prod] at hint
  rw [Measure.volume_eq_prod, ← setIntegral_prod_swap]
  rw [show (fun z : ℝ × ℝ ↦
      (Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) * z.swap.1) •
        (Real.exp (-((x * Real.sqrt σ₁₁ * Real.sin (covAngle σ₁₁ σ₁₂ σ₂₂ - z.swap.2) +
          y * Real.sqrt σ₂₂ * Real.sin z.swap.2) * z.swap.1)) * (z.swap.1 ^ μ * m z.swap.2))) =
      (fun p : ℝ × ℝ ↦
        (Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) * p.1) •
          (Real.exp (-((x * Real.sqrt σ₁₁ * Real.sin (covAngle σ₁₁ σ₁₂ σ₂₂ - p.2) +
            y * Real.sqrt σ₂₂ * Real.sin p.2) * p.1)) * (p.1 ^ μ * m p.2))) ∘ Prod.swap from rfl,
    setIntegral_prod _ hint.swap, mul_assoc, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun η hη ↦ ?_
  dsimp only [Function.comp_apply, Prod.swap]
  set ωη := x * Real.sqrt σ₁₁ * Real.sin (covAngle σ₁₁ σ₁₂ σ₂₂ - η) +
    y * Real.sqrt σ₂₂ * Real.sin η
  have hω_pos : 0 < ωη := sheared_rate_pos_on_Icc hσ₂₂ hD hx hy ⟨hη.1.le, hη.2.le⟩
  have hcongr_r : (∫ r in Ioi (0 : ℝ),
        (Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) * r) •
          (Real.exp (-(ωη * r)) * (r ^ μ * m η))) =
      (Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) * m η) *
        ∫ r in Ioi (0 : ℝ), Real.exp (-(ωη * r)) * r ^ (μ + 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hrpow : r * r ^ μ = r ^ (μ + 1) := by
      calc r * r ^ μ = r ^ (1 : ℝ) * r ^ μ := by rw [Real.rpow_one]
        _ = r ^ (μ + 1) := by rw [← Real.rpow_add (mem_Ioi.mp hr), add_comm]
    rw [smul_eq_mul]
    calc Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) * r * (Real.exp (-(ωη * r)) * (r ^ μ * m η))
        = (Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) * m η) * (Real.exp (-(ωη * r)) * (r * r ^ μ)) := by ring
      _ = (Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) * m η) * (Real.exp (-(ωη * r)) * r ^ (μ + 1)) := by
          rw [hrpow]
  rw [hcongr_r, integral_exp_neg_mul_rpow_Ioi (by linarith : -1 < μ + 1) hω_pos]
  have hμ2 : μ + 1 + 1 = μ + 2 := by ring
  rw [hμ2]
  ring

/-- Quadrant-Laplace integrability of untwisted polar-homogeneous profiles $r^\mu m(\varphi)$ on
$(0, \infty)^2$ for $\mu > -2$, continuous $m$, and $x, y > 0$. -/
theorem quadrantLaplaceIntegrableAt_polarHomogProfile {μ x y : ℝ} {m : ℝ → ℝ}
    (hμ : -2 < μ) (hm : Continuous m) (hx : 0 < x) (hy : 0 < y) :
    QuadrantLaplaceIntegrableAt (polarHomogProfile μ m) x y := by
  rw [← shearedWedgeProfile_std]
  exact quadrantLaplaceIntegrableAt_shearedWedgeProfile zero_lt_one
    (by norm_num [covDet_apply]) hμ hm hx hy

/-- Radial–angular Laplace transform formula for untwisted polar-homogeneous profiles on
$(0, \infty)^2$: for $\mu > -2$, continuous $m$, and $x, y > 0$,
$\mathcal{L}_Q(F_{\mu, m})(x, y) = \Gamma(\mu + 2)
\int_0^{\pi / 2} m(\varphi)\,(x\cos\varphi + y\sin\varphi)^{-(\mu + 2)}\,\mathrm{d}\varphi$. -/
theorem quadrantLaplace_polarHomogProfile {μ x y : ℝ} {m : ℝ → ℝ}
    (hμ : -2 < μ) (hm : Continuous m) (hx : 0 < x) (hy : 0 < y) :
    quadrantLaplace (polarHomogProfile μ m) x y =
      Real.Gamma (μ + 2) *
        ∫ φ in Ioo 0 (Real.pi / 2), m φ / (x * Real.cos φ + y * Real.sin φ) ^ (μ + 2) := by
  rw [← shearedWedgeProfile_std,
    quadrantLaplace_shearedWedgeProfile zero_lt_one (by norm_num [covDet_apply]) hμ hm hx hy]
  have h1 : covDet 1 0 1 = 1 := by norm_num [covDet_apply]
  rw [h1, Real.sqrt_one, one_mul, covAngle_std]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun φ _ ↦ ?_
  rw [Real.sin_pi_div_two_sub, mul_one, mul_one]

end ShearedWedgeRadialAngular

section SlitPlaneLogarithmicModes

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff

/-- Complex logarithmic slit-plane mode
$\exp(\alpha \log(u + i v) + \beta \overline{\log(u + i v)})$ on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def slitComplexMode (α β : ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp ((α : ℂ) * Complex.log ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) +
    (β : ℂ) * conj (Complex.log ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)))

/-- Unfolding equality for `slitComplexMode`. -/
lemma slitComplexMode_def (α β : ℝ) :
    slitComplexMode α β = fun p ↦
      Complex.exp ((α : ℂ) * Complex.log ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) +
        (β : ℂ) * conj (Complex.log ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))) :=
  rfl

/-- Pointwise evaluation of `slitComplexMode` in terms of `Complex.log` and conjugation. -/
@[simp, grind =]
lemma slitComplexMode_apply (α β : ℝ) (p : ℝ × ℝ) :
    slitComplexMode α β p =
      Complex.exp ((α : ℂ) * Complex.log ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) +
        (β : ℂ) * conj (Complex.log ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))) :=
  (rfl)

/-- On the slit plane $u + i v \in \mathbb{C} \setminus (-\infty, 0]$, the real and imaginary parts
of `slitComplexMode` with exponents $(\mu + b)/2$ and $(\mu - b)/2$ equal the polar-homogeneous
cosine and sine profiles $r^\mu \cos(b\eta)$ and $r^\mu \sin(b\eta)$. -/
lemma slitComplexMode_eq_polarHomog (μ b : ℝ) {p : ℝ × ℝ}
    (hz : ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∈ Complex.slitPlane) :
    (slitComplexMode ((μ + b) / 2) ((μ - b) / 2) p).re =
        polarHomogProfile μ (fun η ↦ Real.cos (b * η)) p ∧
      (slitComplexMode ((μ + b) / 2) ((μ - b) / 2) p).im =
        polarHomogProfile μ (fun η ↦ Real.sin (b * η)) p := by
  set z : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  set r : ℝ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
  have hz_ne : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hnorm : ‖z‖ = r := by
    rw [Complex.norm_def, Complex.normSq_add_mul_I]
  have hr_pos : 0 < r := hnorm ▸ norm_pos_iff.mpr hz_ne
  have hlog : Complex.log z = (Real.log r : ℂ) + (Complex.arg z : ℂ) * Complex.I := by
    rw [← Complex.re_add_im (Complex.log z), Complex.log_re, Complex.log_im, hnorm]
  have hconj : conj (Complex.log z) = (Real.log r : ℂ) - (Complex.arg z : ℂ) * Complex.I := by
    rw [hlog, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
      mul_neg, sub_eq_add_neg]
  have hlin : (((μ + b) / 2 : ℝ) : ℂ) * Complex.log z +
      (((μ - b) / 2 : ℝ) : ℂ) * conj (Complex.log z) =
      ((μ * Real.log r : ℝ) : ℂ) + ((b * Complex.arg z : ℝ) : ℂ) * Complex.I := by
    rw [hconj, hlog]
    push_cast
    ring
  have hval : slitComplexMode ((μ + b) / 2) ((μ - b) / 2) p =
      ((r ^ μ : ℝ) : ℂ) * Complex.exp (((b * Complex.arg z : ℝ) : ℂ) * Complex.I) := by
    rw [slitComplexMode_apply, hlin, Complex.exp_add, ← Complex.ofReal_exp,
      Real.rpow_def_of_pos hr_pos, mul_comm μ (Real.log r)]
  rw [hval, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, polarHomogProfile_apply, polarHomogProfile_apply]
  exact ⟨rfl, rfl⟩

private lemma contDiffAt_slitComplexMode (α β : ℝ) {p : ℝ × ℝ}
    (hz : ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∈ Complex.slitPlane) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (slitComplexMode α β) p := by
  let emb : (ℝ × ℝ) →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  have hemb_p : emb p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
    simp [emb, Complex.equivRealProdCLM_symm_apply]
  have hlog_c : ContDiffAt ℂ n Complex.log (emb p) :=
    Complex.expOpenPartialHomeomorph.contDiffAt_symm_deriv (Complex.exp_ne_zero _)
      (hemb_p.symm ▸ hz) (Complex.hasDerivAt_exp _) Complex.contDiff_exp.contDiffAt
  have hlog : ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ Complex.log (emb q)) p :=
    (hlog_c.restrict_scalars ℝ).comp p emb.contDiff.contDiffAt
  have hconj : ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ conj (Complex.log (emb q))) p :=
    Complex.conjCLE.contDiff.contDiffAt.comp p hlog
  have hexp_arg : ContDiffAt ℝ n (fun q : ℝ × ℝ ↦
      (α : ℂ) * Complex.log (emb q) + (β : ℂ) * conj (Complex.log (emb q))) p :=
    (contDiffAt_const.mul hlog).add (contDiffAt_const.mul hconj)
  have hcomp : ContDiffAt ℝ n (fun q : ℝ × ℝ ↦
      Complex.exp ((α : ℂ) * Complex.log (emb q) + (β : ℂ) * conj (Complex.log (emb q)))) p :=
    Complex.contDiff_exp.contDiffAt.comp p hexp_arg
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)
  simp [slitComplexMode_apply, emb, Complex.equivRealProdCLM_symm_apply]

private lemma hasDerivAt_conj_real {G : ℝ → ℂ} {w : ℂ} {t : ℝ} (hG : HasDerivAt G w t) :
    HasDerivAt (fun s ↦ conj (G s)) (conj w) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (Complex.conjCLE.continuous.tendsto _).comp
    (hasDerivAt_iff_tendsto_slope.mp hG) |>.congr' (Eventually.of_forall fun u ↦ ?_)
  rw [Function.comp_apply, slope_def_module, slope_def_module, map_smul, map_sub]
  rfl

/-- Taking the imaginary part of a differentiable map $G : \mathbb{R} \to \mathbb{C}$ differentiates
componentwise: if $G$ has derivative $w$ at $t$, then $s \mapsto \mathrm{Im}(G(s))$ has derivative
$\mathrm{Im}(w)$ at $t$. -/
lemma hasDerivAt_im_real {G : ℝ → ℂ} {w : ℂ} {t : ℝ} (hG : HasDerivAt G w t) :
    HasDerivAt (fun s ↦ (G s).im) w.im t := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (Complex.continuous_im.tendsto _).comp
    (hasDerivAt_iff_tendsto_slope.mp hG) |>.congr' (Eventually.of_forall fun u ↦ ?_)
  rw [Function.comp_apply, slope_def_module, slope_def_module, Complex.real_smul,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.sub_im,
    smul_eq_mul]

/-- Directional derivative of `slitComplexMode` along an affine line $t \mapsto L(q + (t - t_0) w)$
for a continuous linear map $L : \mathbb{R}^2 \to_L \mathbb{R}^2$ at a point whose image $L(q)$
lies in `Complex.slitPlane`. -/
lemma hasDerivAt_slitComplexMode_line (α β : ℝ) {q w : ℝ × ℝ} {t₀ : ℝ}
    (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    (hz : (((L q).1 : ℂ) + ((L q).2 : ℂ) * Complex.I) ∈ Complex.slitPlane) :
    HasDerivAt (fun t : ℝ ↦ slitComplexMode α β (L (q + (t - t₀) • w)))
      ((α : ℂ) * (((L w).1 : ℂ) + ((L w).2 : ℂ) * Complex.I) * slitComplexMode (α - 1) β (L q) +
        (β : ℂ) * (((L w).1 : ℂ) - ((L w).2 : ℂ) * Complex.I) *
          slitComplexMode α (β - 1) (L q)) t₀ := by
  set z : ℂ := ((L q).1 : ℂ) + ((L q).2 : ℂ) * Complex.I
  set c₁ : ℂ := ((L w).1 : ℂ) + ((L w).2 : ℂ) * Complex.I
  set c₂ : ℂ := ((L w).1 : ℂ) - ((L w).2 : ℂ) * Complex.I
  have hz_ne : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hline : ∀ t : ℝ, ((L (q + (t - t₀) • w)).1 : ℂ) +
      ((L (q + (t - t₀) • w)).2 : ℂ) * Complex.I =
      z + ((t - t₀ : ℝ) : ℂ) * c₁ := fun t ↦ by
    simp only [map_add, map_smul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, z, c₁]
    push_cast; ring
  have hz_d : HasDerivAt (fun t : ℝ ↦ z + ((t - t₀ : ℝ) : ℂ) * c₁) c₁ t₀ := by
    have hsub : HasDerivAt (fun t : ℝ ↦ ((t - t₀ : ℝ) : ℂ)) 1 t₀ := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t - t₀) 1 t₀ :=
        ((hasDerivAt_id t₀).sub (hasDerivAt_const t₀ t₀)).congr_deriv (sub_zero 1)
      exact h1.ofReal_comp.congr_deriv Complex.ofReal_one
    have hm := (hasDerivAt_const t₀ z).add (hsub.mul_const c₁)
    exact hm.congr_deriv (by ring)
  have hsub0 : z + ((t₀ - t₀ : ℝ) : ℂ) * c₁ = z := by simp
  have hlog_z : HasDerivAt Complex.log z⁻¹ (z + ((t₀ - t₀ : ℝ) : ℂ) * c₁) := by
    rw [hsub0]
    exact (Complex.expOpenPartialHomeomorph.hasStrictDerivAt_symm hz hz_ne
      (by simpa [Complex.exp_log hz_ne] using!
        Complex.hasStrictDerivAt_exp (Complex.log z))).hasDerivAt
  have hlog_d : HasDerivAt (fun t : ℝ ↦ Complex.log (z + ((t - t₀ : ℝ) : ℂ) * c₁))
      (c₁ / z) t₀ := by
    refine ((hlog_z.scomp t₀ hz_d).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    rw [smul_eq_mul, div_eq_mul_inv]
  have hconj_d := hasDerivAt_conj_real hlog_d
  have hlin_d : HasDerivAt (fun t : ℝ ↦
      (α : ℂ) * Complex.log (z + ((t - t₀ : ℝ) : ℂ) * c₁) +
        (β : ℂ) * conj (Complex.log (z + ((t - t₀ : ℝ) : ℂ) * c₁)))
      ((α : ℂ) * (c₁ / z) + (β : ℂ) * conj (c₁ / z)) t₀ :=
    (hlog_d.const_mul (α : ℂ)).add (hconj_d.const_mul (β : ℂ))
  have hexp_d : HasDerivAt (fun t : ℝ ↦
      Complex.exp ((α : ℂ) * Complex.log (z + ((t - t₀ : ℝ) : ℂ) * c₁) +
        (β : ℂ) * conj (Complex.log (z + ((t - t₀ : ℝ) : ℂ) * c₁))))
      (slitComplexMode α β (L q) *
        ((α : ℂ) * (c₁ / z) + (β : ℂ) * conj (c₁ / z))) t₀ := by
    have h := (Complex.hasDerivAt_exp
      ((α : ℂ) * Complex.log (z + ((t₀ - t₀ : ℝ) : ℂ) * c₁) +
        (β : ℂ) * conj (Complex.log (z + ((t₀ - t₀ : ℝ) : ℂ) * c₁)))).scomp t₀ hlin_d
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    rw [hsub0]
    simp only [slitComplexMode_apply, z, smul_eq_mul]
    ring
  have hcongr_fn : (fun t : ℝ ↦ slitComplexMode α β (L (q + (t - t₀) • w))) =
      fun t : ℝ ↦ Complex.exp ((α : ℂ) * Complex.log (z + ((t - t₀ : ℝ) : ℂ) * c₁) +
        (β : ℂ) * conj (Complex.log (z + ((t - t₀ : ℝ) : ℂ) * c₁))) := by
    ext t; simp only [slitComplexMode_apply, hline t]
  rw [hcongr_fn]
  refine hexp_d.congr_deriv ?_
  have hz_inv : z⁻¹ = Complex.exp (-Complex.log z) := by
    rw [Complex.exp_neg, Complex.exp_log hz_ne]
  have hconj_inv : conj z⁻¹ = Complex.exp (-conj (Complex.log z)) := by
    rw [hz_inv, ← Complex.exp_conj, map_neg]
  have hs1 : slitComplexMode α β (L q) * z⁻¹ = slitComplexMode (α - 1) β (L q) := by
    rw [slitComplexMode_apply, slitComplexMode_apply, hz_inv, ← Complex.exp_add]
    congr 1; simp only [z]; push_cast; ring
  have hs2 : slitComplexMode α β (L q) * conj z⁻¹ = slitComplexMode α (β - 1) (L q) := by
    rw [slitComplexMode_apply, slitComplexMode_apply, hconj_inv, ← Complex.exp_add]
    congr 1; simp only [z]; push_cast; ring
  have hc1_conj : conj c₁ = c₂ := by
    simp only [c₁, c₂, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
      sub_eq_add_neg]
  rw [div_eq_mul_inv, map_mul, hc1_conj]
  calc slitComplexMode α β (L q) * ((α : ℂ) * (c₁ * z⁻¹) + (β : ℂ) * (c₂ * conj z⁻¹))
      = (α : ℂ) * c₁ * (slitComplexMode α β (L q) * z⁻¹) +
          (β : ℂ) * c₂ * (slitComplexMode α β (L q) * conj z⁻¹) := by ring
    _ = (α : ℂ) * c₁ * slitComplexMode (α - 1) β (L q) +
          (β : ℂ) * c₂ * slitComplexMode α (β - 1) (L q) := by rw [hs1, hs2]

private lemma hasDerivAt_slitComplexMode_fst (α β : ℝ) {p : ℝ × ℝ}
    (hz : ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∈ Complex.slitPlane) :
    HasDerivAt (fun u ↦ slitComplexMode α β (u, p.2))
      ((α : ℂ) * slitComplexMode (α - 1) β p + (β : ℂ) * slitComplexMode α (β - 1) p) p.1 := by
  have h := hasDerivAt_slitComplexMode_line α β (q := p) (w := (1, 0)) (t₀ := p.1)
    (ContinuousLinearMap.id ℝ (ℝ × ℝ)) hz
  have hfn : (fun u : ℝ ↦ slitComplexMode α β (p + (u - p.1) • (1, 0))) =
      fun u ↦ slitComplexMode α β (u, p.2) := by
    ext u; congr 1; ext <;> simp
  simp only [ContinuousLinearMap.id_apply] at h
  rw [hfn] at h
  refine h.congr_deriv ?_
  push_cast; ring

private lemma hasDerivAt_slitComplexMode_snd (α β : ℝ) {p : ℝ × ℝ}
    (hz : ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∈ Complex.slitPlane) :
    HasDerivAt (fun v ↦ slitComplexMode α β (p.1, v))
      (Complex.I * ((α : ℂ) * slitComplexMode (α - 1) β p -
        (β : ℂ) * slitComplexMode α (β - 1) p)) p.2 := by
  have h := hasDerivAt_slitComplexMode_line α β (q := p) (w := (0, 1)) (t₀ := p.2)
    (ContinuousLinearMap.id ℝ (ℝ × ℝ)) hz
  have hfn : (fun v : ℝ ↦ slitComplexMode α β (p + (v - p.2) • (0, 1))) =
      fun v ↦ slitComplexMode α β (p.1, v) := by
    ext v; congr 1; ext <;> simp
  simp only [ContinuousLinearMap.id_apply] at h
  rw [hfn] at h
  refine h.congr_deriv ?_
  push_cast; ring

/-- First-coordinate partial derivative of the polar sine profile $r^\mu \sin(b\eta)$ at a point
$p$ with $p.1 + i\,p.2 \in \mathbb{C} \setminus (-\infty, 0]$. -/
lemma deriv_polarSine_fst (μ b : ℝ) {p : ℝ × ℝ}
    (hz : ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∈ Complex.slitPlane) :
    deriv (fun u ↦ polarHomogProfile μ (fun η ↦ Real.sin (b * η)) (u, p.2)) p.1 =
      ((μ + b) / 2) * polarHomogProfile (μ - 1) (fun η ↦ Real.sin ((b - 1) * η)) p +
        ((μ - b) / 2) * polarHomogProfile (μ - 1) (fun η ↦ Real.sin ((b + 1) * η)) p := by
  have hopen : IsOpen {u : ℝ | ((u : ℂ) + (p.2 : ℂ) * Complex.I) ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage (by fun_prop)
  have hev : (fun u ↦ polarHomogProfile μ (fun η ↦ Real.sin (b * η)) (u, p.2)) =ᶠ[𝓝 p.1]
      fun u ↦ (slitComplexMode ((μ + b) / 2) ((μ - b) / 2) (u, p.2)).im := by
    filter_upwards [hopen.mem_nhds hz] with u hu
    exact (slitComplexMode_eq_polarHomog μ b hu).2.symm
  rw [hev.deriv_eq,
    (hasDerivAt_im_real (hasDerivAt_slitComplexMode_fst ((μ + b) / 2) ((μ - b) / 2) hz)).deriv]
  have ha1 : (μ + b) / 2 - 1 = ((μ - 1) + (b - 1)) / 2 := by ring
  have hb1 : (μ - b) / 2 = ((μ - 1) - (b - 1)) / 2 := by ring
  have ha2 : (μ + b) / 2 = ((μ - 1) + (b + 1)) / 2 := by ring
  have hb2 : (μ - b) / 2 - 1 = ((μ - 1) - (b + 1)) / 2 := by ring
  rw [Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
  conv_lhs =>
    arg 1; arg 2; rw [ha1, hb1, (slitComplexMode_eq_polarHomog (μ - 1) (b - 1) hz).2]
  conv_lhs =>
    arg 2; arg 2; rw [ha2, hb2, (slitComplexMode_eq_polarHomog (μ - 1) (b + 1) hz).2]

/-- Second-coordinate partial derivative of the polar sine profile $r^\mu \sin(b\eta)$ at a point
$p$ with $p.1 + i\,p.2 \in \mathbb{C} \setminus (-\infty, 0]$. -/
lemma deriv_polarSine_snd (μ b : ℝ) {p : ℝ × ℝ}
    (hz : ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∈ Complex.slitPlane) :
    deriv (fun v ↦ polarHomogProfile μ (fun η ↦ Real.sin (b * η)) (p.1, v)) p.2 =
      ((μ + b) / 2) * polarHomogProfile (μ - 1) (fun η ↦ Real.cos ((b - 1) * η)) p -
        ((μ - b) / 2) * polarHomogProfile (μ - 1) (fun η ↦ Real.cos ((b + 1) * η)) p := by
  have hopen : IsOpen {v : ℝ | ((p.1 : ℂ) + (v : ℂ) * Complex.I) ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage (by fun_prop)
  have hev : (fun v ↦ polarHomogProfile μ (fun η ↦ Real.sin (b * η)) (p.1, v)) =ᶠ[𝓝 p.2]
      fun v ↦ (slitComplexMode ((μ + b) / 2) ((μ - b) / 2) (p.1, v)).im := by
    filter_upwards [hopen.mem_nhds hz] with v hv
    exact (slitComplexMode_eq_polarHomog μ b hv).2.symm
  rw [hev.deriv_eq,
    (hasDerivAt_im_real (hasDerivAt_slitComplexMode_snd ((μ + b) / 2) ((μ - b) / 2) hz)).deriv]
  have ha1 : (μ + b) / 2 - 1 = ((μ - 1) + (b - 1)) / 2 := by ring
  have hb1 : (μ - b) / 2 = ((μ - 1) - (b - 1)) / 2 := by ring
  have ha2 : (μ + b) / 2 = ((μ - 1) + (b + 1)) / 2 := by ring
  have hb2 : (μ - b) / 2 - 1 = ((μ - 1) - (b + 1)) / 2 := by ring
  rw [Complex.I_mul_im, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  conv_lhs =>
    arg 1; arg 2; rw [ha1, hb1, (slitComplexMode_eq_polarHomog (μ - 1) (b - 1) hz).1]
  conv_lhs =>
    arg 2; arg 2; rw [ha2, hb2, (slitComplexMode_eq_polarHomog (μ - 1) (b + 1) hz).1]

end SlitPlaneLogarithmicModes

section ShearedWedgeEigenmodes

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff

private lemma laplacian_polarSine_slit (μ b : ℝ) {p : ℝ × ℝ}
    (hz : ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∈ Complex.slitPlane) :
    deriv (fun u ↦ deriv (fun u' ↦
        polarHomogProfile μ (fun η ↦ Real.sin (b * η)) (u', p.2)) u) p.1 +
      deriv (fun v ↦ deriv (fun v' ↦
        polarHomogProfile μ (fun η ↦ Real.sin (b * η)) (p.1, v')) v) p.2 =
      (μ ^ 2 - b ^ 2) * polarHomogProfile (μ - 2) (fun η ↦ Real.sin (b * η)) p := by
  set α := (μ + b) / 2
  set β := (μ - b) / 2
  have hu_open : IsOpen {u : ℝ | ((u : ℂ) + (p.2 : ℂ) * Complex.I) ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage (by fun_prop)
  have hv_open : IsOpen {v : ℝ | ((p.1 : ℂ) + (v : ℂ) * Complex.I) ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage (by fun_prop)
  have hu1_ev : (fun u ↦ deriv (fun u' ↦
        polarHomogProfile μ (fun η ↦ Real.sin (b * η)) (u', p.2)) u) =ᶠ[𝓝 p.1]
      fun u ↦ ((α : ℂ) * slitComplexMode (α - 1) β (u, p.2) +
        (β : ℂ) * slitComplexMode α (β - 1) (u, p.2)).im := by
    filter_upwards [hu_open.mem_nhds hz] with u hu
    have hev : (fun u' ↦ polarHomogProfile μ (fun η ↦ Real.sin (b * η)) (u', p.2)) =ᶠ[𝓝 u]
        fun u' ↦ (slitComplexMode α β (u', p.2)).im := by
      filter_upwards [hu_open.mem_nhds hu] with u' hu'
      exact (slitComplexMode_eq_polarHomog μ b hu').2.symm
    rw [hev.deriv_eq,
      (hasDerivAt_im_real (hasDerivAt_slitComplexMode_fst α β (p := (u, p.2)) hu)).deriv]
  have hv1_ev : (fun v ↦ deriv (fun v' ↦
        polarHomogProfile μ (fun η ↦ Real.sin (b * η)) (p.1, v')) v) =ᶠ[𝓝 p.2]
      fun v ↦ (Complex.I * ((α : ℂ) * slitComplexMode (α - 1) β (p.1, v) -
        (β : ℂ) * slitComplexMode α (β - 1) (p.1, v))).im := by
    filter_upwards [hv_open.mem_nhds hz] with v hv
    have hev : (fun v' ↦ polarHomogProfile μ (fun η ↦ Real.sin (b * η)) (p.1, v')) =ᶠ[𝓝 v]
        fun v' ↦ (slitComplexMode α β (p.1, v')).im := by
      filter_upwards [hv_open.mem_nhds hv] with v' hv'
      exact (slitComplexMode_eq_polarHomog μ b hv').2.symm
    rw [hev.deriv_eq,
      (hasDerivAt_im_real (hasDerivAt_slitComplexMode_snd α β (p := (p.1, v)) hv)).deriv]
  have hu2 : HasDerivAt
      (fun u ↦ ((α : ℂ) * slitComplexMode (α - 1) β (u, p.2) +
        (β : ℂ) * slitComplexMode α (β - 1) (u, p.2)).im)
      ((α : ℂ) * (((α - 1 : ℝ) : ℂ) * slitComplexMode (α - 1 - 1) β p +
          (β : ℂ) * slitComplexMode (α - 1) (β - 1) p) +
        (β : ℂ) * ((α : ℂ) * slitComplexMode (α - 1) (β - 1) p +
          ((β - 1 : ℝ) : ℂ) * slitComplexMode α (β - 1 - 1) p)).im p.1 :=
    (hasDerivAt_im_real
      (((hasDerivAt_slitComplexMode_fst (α - 1) β hz).const_mul (α : ℂ)).add
        ((hasDerivAt_slitComplexMode_fst α (β - 1) hz).const_mul (β : ℂ)))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hv2 : HasDerivAt
      (fun v ↦ (Complex.I * ((α : ℂ) * slitComplexMode (α - 1) β (p.1, v) -
        (β : ℂ) * slitComplexMode α (β - 1) (p.1, v))).im)
      (Complex.I * ((α : ℂ) * (Complex.I * (((α - 1 : ℝ) : ℂ) * slitComplexMode (α - 1 - 1) β p -
          (β : ℂ) * slitComplexMode (α - 1) (β - 1) p)) -
        (β : ℂ) * (Complex.I * ((α : ℂ) * slitComplexMode (α - 1) (β - 1) p -
          ((β - 1 : ℝ) : ℂ) * slitComplexMode α (β - 1 - 1) p)))).im p.2 :=
    (hasDerivAt_im_real
      ((((hasDerivAt_slitComplexMode_snd (α - 1) β hz).const_mul (α : ℂ)).sub
        ((hasDerivAt_slitComplexMode_snd α (β - 1) hz).const_mul (β : ℂ))).const_mul
          Complex.I)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rw [hu1_ev.deriv_eq, hv1_ev.deriv_eq, hu2.deriv, hv2.deriv, ← Complex.add_im]
  have hcancel : (α : ℂ) * (((α - 1 : ℝ) : ℂ) * slitComplexMode (α - 1 - 1) β p +
        (β : ℂ) * slitComplexMode (α - 1) (β - 1) p) +
      (β : ℂ) * ((α : ℂ) * slitComplexMode (α - 1) (β - 1) p +
        ((β - 1 : ℝ) : ℂ) * slitComplexMode α (β - 1 - 1) p) +
      Complex.I * ((α : ℂ) * (Complex.I * (((α - 1 : ℝ) : ℂ) * slitComplexMode (α - 1 - 1) β p -
        (β : ℂ) * slitComplexMode (α - 1) (β - 1) p)) -
        (β : ℂ) * (Complex.I * ((α : ℂ) * slitComplexMode (α - 1) (β - 1) p -
          ((β - 1 : ℝ) : ℂ) * slitComplexMode α (β - 1 - 1) p))) =
      ((4 * α * β : ℝ) : ℂ) * slitComplexMode (α - 1) (β - 1) p := by
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    push_cast
    linear_combination ((α : ℂ) * (((α : ℂ) - 1) * slitComplexMode (α - 1 - 1) β p -
      (β : ℂ) * slitComplexMode (α - 1) (β - 1) p) -
      (β : ℂ) * ((α : ℂ) * slitComplexMode (α - 1) (β - 1) p -
        ((β : ℂ) - 1) * slitComplexMode α (β - 1 - 1) p)) * hI2
  rw [hcancel, Complex.im_ofReal_mul]
  have hab : 4 * α * β = μ ^ 2 - b ^ 2 := by simp only [α, β]; ring
  have ha_sub : α - 1 = ((μ - 2) + b) / 2 := by simp only [α]; ring
  have hb_sub : β - 1 = ((μ - 2) - b) / 2 := by simp only [β]; ring
  rw [hab, ha_sub, hb_sub, (slitComplexMode_eq_polarHomog (μ - 2) b hz).2]

private lemma mem_slitPlane_of_notMem_nonposAxis {q : ℝ × ℝ}
    (hq : q ∉ Iic (0 : ℝ) ×ˢ {(0 : ℝ)}) :
    ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
    add_zero, zero_add, Complex.add_im, Complex.mul_I_im]
  by_contra hnot
  push Not at hnot
  exact hq ⟨hnot.1, hnot.2⟩

/-- Every nonzero point $p \in [0, \infty)^2 \setminus \{(0, 0)\}$ maps under `covShearMap`
outside the nonpositive horizontal ray $(-\infty, 0] \times \{0\}$ when $\sigma_{22} > 0$ and
$D_\Sigma > 0$. -/
theorem covShearMap_notMem_nonposAxis_of_nonneg {σ₁₁ σ₁₂ σ₂₂ : ℝ} (hσ₂₂ : 0 < σ₂₂)
    (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) {p : ℝ × ℝ}
    (hp : p ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) (hp0 : p ≠ (0, 0)) :
    covShearMap σ₁₁ σ₁₂ σ₂₂ p ∉ Iic (0 : ℝ) ×ˢ {(0 : ℝ)} := by
  rintro ⟨h1, h2⟩
  simp only [mem_Iic, mem_singleton_iff] at h1 h2
  rcases eq_or_lt_of_le hp.2 with hv0 | hv_pos
  · have hu_pos : 0 < p.1 :=
      lt_of_le_of_ne hp.1 fun hu0 ↦ hp0 (Prod.ext hu0.symm hv0.symm)
    rw [covShearMap_apply, ← hv0, mul_zero, add_zero] at h1
    linarith [mul_pos (Real.sqrt_pos.mpr (div_pos hσ₂₂ hD)) hu_pos]
  · rw [covShearMap_apply] at h2
    exact (mul_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hσ₂₂)) hv_pos).ne' h2

/-- When $\sigma_{22} > 0$ and $D_\Sigma > 0$, the punctured closed quadrant
$[0, \infty)^2 \setminus \{(0, 0)\}$ is contained in the slit-plane pullback complement
$\mathbb{R}^2 \setminus \Phi_\Sigma^{-1}((-\infty, 0] \times \{0\})$. -/
theorem Ici_prod_diff_zero_subset_compl_covShearCLE_symm_image {σ₁₁ σ₁₂ σ₂₂ : ℝ}
    (hσ₂₂ : 0 < σ₂₂) (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) :
    (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) \ {(0, 0)} ⊆
      ((covShearCLE hσ₂₂ hD).symm '' (Iic (0 : ℝ) ×ˢ {(0 : ℝ)}))ᶜ := by
  rintro p ⟨hp, hp0⟩ ⟨q, hq, rfl⟩
  have hmap : covShearMap σ₁₁ σ₁₂ σ₂₂ ((covShearCLE hσ₂₂ hD).symm q) = q := by
    rw [← covShearCLE_apply hσ₂₂ hD, ContinuousLinearEquiv.apply_symm_apply]
  rw [← hmap] at hq
  exact covShearMap_notMem_nonposAxis_of_nonneg hσ₂₂ hD hp (mem_singleton_iff.not.mp hp0) hq

/-- When $\sigma_{22} > 0$ and $D_\Sigma > 0$, every nonzero point $p \in [0, \infty)^2$ maps under
`covShearMap` into `Complex.slitPlane`. -/
lemma covShearMap_slitPlane {σ₁₁ σ₁₂ σ₂₂ : ℝ} (hσ₂₂ : 0 < σ₂₂)
    (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) {p : ℝ × ℝ}
    (hp : p ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) (hp0 : p ≠ (0, 0)) :
    (((covShearMap σ₁₁ σ₁₂ σ₂₂ p).1 : ℂ) +
      ((covShearMap σ₁₁ σ₁₂ σ₂₂ p).2 : ℂ) * Complex.I) ∈ Complex.slitPlane :=
  mem_slitPlane_of_notMem_nonposAxis (covShearMap_notMem_nonposAxis_of_nonneg hσ₂₂ hD hp hp0)

/-- Smoothness of the polar sine profile $q \mapsto r^\mu \sin(b\eta)$ at every point
$q \in \mathbb{R}^2$ with $q.1 + i\,q.2 \in \mathbb{C} \setminus (-\infty, 0]$. -/
lemma contDiffAt_polarSine_slit (μ b : ℝ) {q : ℝ × ℝ}
    (hz : ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) ∈ Complex.slitPlane) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (polarHomogProfile μ (fun η ↦ Real.sin (b * η))) q := by
  have hopen : IsOpen {z : ℝ × ℝ | ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage (by fun_prop)
  have h_im : ContDiffAt ℝ n
      (fun z : ℝ × ℝ ↦ (slitComplexMode ((μ + b) / 2) ((μ - b) / 2) z).im) q :=
    Complex.imCLM.contDiff.contDiffAt.comp q
      (contDiffAt_slitComplexMode ((μ + b) / 2) ((μ - b) / 2) hz n)
  refine h_im.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hz] with z hz'
  exact (slitComplexMode_eq_polarHomog μ b hz').2.symm

/-- Pointwise smoothness of `shearedWedgeSineMode` at every $p \in \mathbb{R} \times \mathbb{R}$
whose sheared image `covShearMap` avoids $(-\infty, 0] \times \{0\}$. -/
theorem contDiffAt_shearedWedgeSineMode_of_covShearMap_notMem {σ₁₁ σ₁₂ σ₂₂ : ℝ}
    (μ b : ℝ) {p : ℝ × ℝ}
    (hp : covShearMap σ₁₁ σ₁₂ σ₂₂ p ∉ Iic (0 : ℝ) ×ˢ {(0 : ℝ)}) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (shearedWedgeSineMode σ₁₁ σ₁₂ σ₂₂ μ b) p :=
  (contDiffAt_polarSine_slit μ b (mem_slitPlane_of_notMem_nonposAxis hp) n).comp p
    (covShearMap σ₁₁ σ₁₂ σ₂₂).contDiff.contDiffAt

/-- Pointwise smoothness of `shearedWedgeSineMode` on the full slit-plane pullback complement
$\mathbb{R}^2 \setminus \Phi_\Sigma^{-1}((-\infty, 0] \times \{0\})$ when $\sigma_{22} > 0$
and $D_\Sigma > 0$. -/
theorem contDiffAt_shearedWedgeSineMode_of_notMem {σ₁₁ σ₁₂ σ₂₂ : ℝ}
    (hσ₂₂ : 0 < σ₂₂) (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) (μ b : ℝ) {p : ℝ × ℝ}
    (hp : p ∉ (covShearCLE hσ₂₂ hD).symm '' (Iic (0 : ℝ) ×ˢ {(0 : ℝ)}))
    (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (shearedWedgeSineMode σ₁₁ σ₁₂ σ₂₂ μ b) p := by
  refine contDiffAt_shearedWedgeSineMode_of_covShearMap_notMem μ b (fun hmem ↦ hp ?_) n
  exact ⟨covShearMap σ₁₁ σ₁₂ σ₂₂ p, hmem, (covShearCLE hσ₂₂ hD).symm_apply_apply p⟩

/-- Smoothness of `shearedWedgeSineMode` on the full slit-plane pullback complement
$\mathbb{R}^2 \setminus \Phi_\Sigma^{-1}((-\infty, 0] \times \{0\})$ when $\sigma_{22} > 0$
and $D_\Sigma > 0$. -/
theorem contDiffOn_shearedWedgeSineMode_compl {σ₁₁ σ₁₂ σ₂₂ : ℝ}
    (hσ₂₂ : 0 < σ₂₂) (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) (μ b : ℝ) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (shearedWedgeSineMode σ₁₁ σ₁₂ σ₂₂ μ b)
      (((covShearCLE hσ₂₂ hD).symm '' (Iic (0 : ℝ) ×ˢ {(0 : ℝ)}))ᶜ) :=
  fun _ hp ↦ (contDiffAt_shearedWedgeSineMode_of_notMem hσ₂₂ hD μ b hp n).contDiffWithinAt

/-- Smoothness of `shearedWedgeSineMode` on $[0, \infty)^2 \setminus \{(0, 0)\}$ when
$\sigma_{22} > 0$ and $D_\Sigma > 0$. -/
theorem contDiffAt_shearedWedgeSineMode {σ₁₁ σ₁₂ σ₂₂ : ℝ} (hσ₂₂ : 0 < σ₂₂)
    (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) (μ b : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) (hp0 : p ≠ (0, 0)) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (shearedWedgeSineMode σ₁₁ σ₁₂ σ₂₂ μ b) p :=
  contDiffAt_shearedWedgeSineMode_of_notMem hσ₂₂ hD μ b
    (Ici_prod_diff_zero_subset_compl_covShearCLE_symm_image hσ₂₂ hD
      ⟨hp, mem_singleton_iff.not.mpr hp0⟩) n

/-- Eigenvalue action $\mathcal{G}_\Sigma W_{\mu, b}(p) =
\frac{1}{2}(\mu^2 - b^2) W_{\mu - 2, b}(p)$ on the full slit-plane pullback complement
$p \notin \Phi_\Sigma^{-1}((-\infty, 0] \times \{0\})$ when $\sigma_{22} > 0$ and
$D_\Sigma > 0$. -/
theorem anisotropicGen_shearedWedgeSineMode_of_notMem {σ₁₁ σ₁₂ σ₂₂ : ℝ} (hσ₂₂ : 0 < σ₂₂)
    (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) (μ b : ℝ) {p : ℝ × ℝ}
    (hp : p ∉ (covShearCLE hσ₂₂ hD).symm '' (Iic (0 : ℝ) ×ˢ {(0 : ℝ)})) :
    anisotropicGen σ₁₁ σ₁₂ σ₂₂ (shearedWedgeSineMode σ₁₁ σ₁₂ σ₂₂ μ b) p =
      ((μ ^ 2 - b ^ 2) / 2) * shearedWedgeSineMode σ₁₁ σ₁₂ σ₂₂ (μ - 2) b p := by
  have hnot : covShearMap σ₁₁ σ₁₂ σ₂₂ p ∉ Iic (0 : ℝ) ×ˢ {(0 : ℝ)} := fun hmem ↦
    hp ⟨covShearMap σ₁₁ σ₁₂ σ₂₂ p, hmem, (covShearCLE hσ₂₂ hD).symm_apply_apply p⟩
  have hz := mem_slitPlane_of_notMem_nonposAxis hnot
  have hg_c2 := contDiffAt_polarSine_slit μ b hz 2
  have hfn : shearedWedgeSineMode σ₁₁ σ₁₂ σ₂₂ μ b =
      polarHomogProfile μ (fun η ↦ Real.sin (b * η)) ∘ covShearMap σ₁₁ σ₁₂ σ₂₂ := rfl
  rw [hfn, anisotropicGen_comp_covShearMap hσ₂₂ hD hg_c2, laplacian_polarSine_slit μ b hz,
    shearedWedgeSineMode_apply, shearedWedgeProfile_apply]
  ring

/-- Eigenvalue action $\mathcal{G}_\Sigma W_{\mu, b}(p) =
\frac{1}{2}(\mu^2 - b^2) W_{\mu - 2, b}(p)$ on $[0, \infty)^2 \setminus \{(0, 0)\}$ (and in
particular on $(0, \infty)^2$) when $\sigma_{22} > 0$ and $D_\Sigma > 0$. -/
theorem anisotropicGen_shearedWedgeSineMode {σ₁₁ σ₁₂ σ₂₂ : ℝ} (hσ₂₂ : 0 < σ₂₂)
    (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) (μ b : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) (hp0 : p ≠ (0, 0)) :
    anisotropicGen σ₁₁ σ₁₂ σ₂₂ (shearedWedgeSineMode σ₁₁ σ₁₂ σ₂₂ μ b) p =
      ((μ ^ 2 - b ^ 2) / 2) * shearedWedgeSineMode σ₁₁ σ₁₂ σ₂₂ (μ - 2) b p :=
  anisotropicGen_shearedWedgeSineMode_of_notMem hσ₂₂ hD μ b
    (Ici_prod_diff_zero_subset_compl_covShearCLE_symm_image hσ₂₂ hD
      ⟨hp, mem_singleton_iff.not.mpr hp0⟩)

end ShearedWedgeEigenmodes
