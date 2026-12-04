module

public import PaperLib.Analysis.LaplaceTransform.Quadrant.WedgeMode
import PaperLib.Analysis.LaplaceTransform.Quadrant.GreenIdentity
import PaperLib.Analysis.LaplaceTransform.Quadrant.Monomial

/-!
# Principal Anisotropic Harmonic Mode and Boundary Laplace Transforms

This module studies the principal covariance-sheared Dirichlet harmonic mode
$h_\Sigma = W_{\pi/\theta_\Sigma, \pi/\theta_\Sigma}$ on the open first quadrant $(0, \infty)^2$,
establishing its Dirichlet vanishing along both positive axes, strict interior positivity,
$\mathcal{G}_\Sigma$-harmonicity, exact boundary normal derivatives, one-dimensional boundary
Laplace transforms, and closed-form rational-power bivariate Laplace transform.

## Main declarations

- `principalHarmonicMode`, `principalHarmonicCoeff`: the principal $\mathcal{G}_\Sigma$-harmonic
  Dirichlet mode $h_\Sigma = W_{\pi/\theta_\Sigma, \pi/\theta_\Sigma}$ and its vertical boundary
  Laplace coefficient
- `principalHarmonicMode_zero_snd`, `principalHarmonicMode_zero_fst`, `principalHarmonicMode_pos`,
  `anisotropicGen_principalHarmonicMode`: axis vanishing, quadrant positivity, and
  $\mathcal{G}_\Sigma$-harmonicity
- `deriv_principalHarmonicMode_fst_zero`, `deriv_principalHarmonicMode_snd_zero`: exact normal
  derivatives along $\{0\} \times (0, \infty)$ and $(0, \infty) \times \{0\}$
- `quadrantBoundaryLaplaceFst_principalHarmonicMode`,
  `quadrantBoundaryLaplaceSnd_principalHarmonicMode`,
  `quadrantLaplace_principalHarmonicMode`, `quadrantLaplace_principalHarmonicMode_poly`: closed-form
  boundary and bivariate quadrant Laplace transforms of $h_\Sigma$
-/

@[expose] public section

section PrincipalHarmonicBoundaryValues

open Set

/-- Principal anisotropic $\mathcal{G}_\Sigma$-harmonic Dirichlet mode
$h_\Sigma = W_{\pi/\theta_\Sigma, \pi/\theta_\Sigma}$ on $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def principalHarmonicMode (σ₁₁ σ₁₂ σ₂₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  shearedWedgeSineMode σ₁₁ σ₁₂ σ₂₂ (Real.pi / covAngle σ₁₁ σ₁₂ σ₂₂)
    (Real.pi / covAngle σ₁₁ σ₁₂ σ₂₂) p

/-- Unfolding equality for `principalHarmonicMode` as a sheared wedge sine mode with parameters
$\mu = b = \pi / \theta_\Sigma$. -/
lemma principalHarmonicMode_def (σ₁₁ σ₁₂ σ₂₂ : ℝ) :
    principalHarmonicMode σ₁₁ σ₁₂ σ₂₂ =
      shearedWedgeSineMode σ₁₁ σ₁₂ σ₂₂ (Real.pi / covAngle σ₁₁ σ₁₂ σ₂₂)
        (Real.pi / covAngle σ₁₁ σ₁₂ σ₂₂) :=
  rfl

/-- Pointwise evaluation of `principalHarmonicMode` as `shearedWedgeSineMode` with radial and
angular index $\pi / \theta_\Sigma$. -/
@[simp, grind =]
lemma principalHarmonicMode_apply (σ₁₁ σ₁₂ σ₂₂ : ℝ) (p : ℝ × ℝ) :
    principalHarmonicMode σ₁₁ σ₁₂ σ₂₂ p =
      shearedWedgeSineMode σ₁₁ σ₁₂ σ₂₂ (Real.pi / covAngle σ₁₁ σ₁₂ σ₂₂)
        (Real.pi / covAngle σ₁₁ σ₁₂ σ₂₂) p :=
  (rfl)

/-- Leading vertical boundary Laplace coefficient
$a_1(\Sigma) = (\Gamma(\nu + 1) / \sqrt{D_\Sigma})(\sqrt{\sigma_{11} / D_\Sigma})^{\nu - 2}$
with $\nu = \pi / \theta_\Sigma$. -/
noncomputable def principalHarmonicCoeff (σ₁₁ σ₁₂ σ₂₂ : ℝ) : ℝ :=
  (Real.Gamma (Real.pi / covAngle σ₁₁ σ₁₂ σ₂₂ + 1) /
    Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂)) *
    Real.sqrt (σ₁₁ / covDet σ₁₁ σ₁₂ σ₂₂) ^ (Real.pi / covAngle σ₁₁ σ₁₂ σ₂₂ - 2)

/-- Unfolding equality for `principalHarmonicCoeff` in terms of `Real.Gamma`, `covAngle`, and
`covDet`. -/
lemma principalHarmonicCoeff_def :
    principalHarmonicCoeff = fun (σ₁₁ σ₁₂ σ₂₂ : ℝ) ↦
      (Real.Gamma (Real.pi / covAngle σ₁₁ σ₁₂ σ₂₂ + 1) /
        Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂)) *
        Real.sqrt (σ₁₁ / covDet σ₁₁ σ₁₂ σ₂₂) ^ (Real.pi / covAngle σ₁₁ σ₁₂ σ₂₂ - 2) :=
  rfl

/-- Evaluation formula for `principalHarmonicCoeff` in terms of `Real.Gamma`, `covAngle`, and
`covDet`. -/
@[simp, grind =]
lemma principalHarmonicCoeff_apply (σ₁₁ σ₁₂ σ₂₂ : ℝ) :
    principalHarmonicCoeff σ₁₁ σ₁₂ σ₂₂ =
      (Real.Gamma (Real.pi / covAngle σ₁₁ σ₁₂ σ₂₂ + 1) /
        Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂)) *
        Real.sqrt (σ₁₁ / covDet σ₁₁ σ₁₂ σ₂₂) ^ (Real.pi / covAngle σ₁₁ σ₁₂ σ₂₂ - 2) :=
  (rfl)

/-- When $\sigma_{22} > 0$ and $D_\Sigma > 0$, `principalHarmonicMode` vanishes along the open
positive horizontal axis $(0, \infty) \times \{0\}$: $h_\Sigma(u, 0) = 0$ for all $u > 0$. -/
theorem principalHarmonicMode_zero_snd {σ₁₁ σ₁₂ σ₂₂ u : ℝ}
    (hσ₂₂ : 0 < σ₂₂) (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) (hu : 0 < u) :
    principalHarmonicMode σ₁₁ σ₁₂ σ₂₂ (u, 0) = 0 := by
  have hr : 0 < Real.sqrt (σ₂₂ / covDet σ₁₁ σ₁₂ σ₂₂) * u :=
    mul_pos (Real.sqrt_pos.mpr (div_pos hσ₂₂ hD)) hu
  have hmap : covShearMap σ₁₁ σ₁₂ σ₂₂ (u, 0) =
      ((Real.sqrt (σ₂₂ / covDet σ₁₁ σ₁₂ σ₂₂) * u) * Real.cos 0,
        (Real.sqrt (σ₂₂ / covDet σ₁₁ σ₁₂ σ₂₂) * u) * Real.sin 0) := by
    ext <;> simp [covShearMap_apply]
  rw [principalHarmonicMode_apply, shearedWedgeSineMode_apply, shearedWedgeProfile_apply,
    hmap, polarHomogProfile_polar _ _ hr ⟨neg_neg_of_pos Real.pi_pos, Real.pi_pos⟩,
    mul_zero, Real.sin_zero, mul_zero]

private lemma covShearMap_zero_fst_eq_polar {σ₁₁ σ₁₂ σ₂₂ : ℝ}
    (hσ₂₂ : 0 < σ₂₂) (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) (v : ℝ) :
    covShearMap σ₁₁ σ₁₂ σ₂₂ (0, v) =
      ((Real.sqrt (σ₁₁ / covDet σ₁₁ σ₁₂ σ₂₂) * v) * Real.cos (covAngle σ₁₁ σ₁₂ σ₂₂),
        (Real.sqrt (σ₁₁ / covDet σ₁₁ σ₁₂ σ₂₂) * v) * Real.sin (covAngle σ₁₁ σ₁₂ σ₂₂)) := by
  have hσ₁₁ := pos_fst_of_pos_covDet hσ₂₂ hD
  have hs1 : Real.sqrt σ₁₁ ≠ 0 := (Real.sqrt_pos.mpr hσ₁₁).ne'
  have hs2 : Real.sqrt σ₂₂ ≠ 0 := (Real.sqrt_pos.mpr hσ₂₂).ne'
  have hsD : Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  ext
  · rw [covShearMap_apply, cos_covAngle hσ₂₂ hD, Real.sqrt_div hσ₁₁.le,
      Real.sqrt_mul hσ₁₁.le, Real.sqrt_mul hσ₂₂.le]
    dsimp only
    field_simp [hs1, hs2, hsD]
    ring
  · rw [covShearMap_apply, sin_covAngle hσ₂₂ hD, Real.sqrt_div hσ₁₁.le,
      Real.sqrt_mul hσ₁₁.le]
    dsimp only
    field_simp [hs1, hs2, hsD]

/-- When $\sigma_{22} > 0$ and $D_\Sigma > 0$, `principalHarmonicMode` vanishes along the open
positive vertical axis $\{0\} \times (0, \infty)$: $h_\Sigma(0, v) = 0$ for all $v > 0$. -/
theorem principalHarmonicMode_zero_fst {σ₁₁ σ₁₂ σ₂₂ v : ℝ}
    (hσ₂₂ : 0 < σ₂₂) (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) (hv : 0 < v) :
    principalHarmonicMode σ₁₁ σ₁₂ σ₂₂ (0, v) = 0 := by
  have hσ₁₁ := pos_fst_of_pos_covDet hσ₂₂ hD
  have hθ := covAngle_mem_Ioo hσ₂₂ hD
  have hr : 0 < Real.sqrt (σ₁₁ / covDet σ₁₁ σ₁₂ σ₂₂) * v :=
    mul_pos (Real.sqrt_pos.mpr (div_pos hσ₁₁ hD)) hv
  rw [principalHarmonicMode_apply, shearedWedgeSineMode_apply, shearedWedgeProfile_apply,
    covShearMap_zero_fst_eq_polar hσ₂₂ hD v,
    polarHomogProfile_polar _ _ hr ⟨lt_trans (neg_neg_of_pos Real.pi_pos) hθ.1, hθ.2⟩,
    div_mul_cancel₀ _ hθ.1.ne', Real.sin_pi, mul_zero]

/-- Strict positivity of `principalHarmonicMode` on the open first quadrant $(0, \infty)^2$ when
$\sigma_{22} > 0$ and $D_\Sigma > 0$. -/
theorem principalHarmonicMode_pos {σ₁₁ σ₁₂ σ₂₂ : ℝ}
    (hσ₂₂ : 0 < σ₂₂) (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) {p : ℝ × ℝ} (hp : p ∈ posQuadrant) :
    0 < principalHarmonicMode σ₁₁ σ₁₂ σ₂₂ p := by
  have hθ := covAngle_mem_Ioo hσ₂₂ hD
  have hmem : covShearMap σ₁₁ σ₁₂ σ₂₂ p ∈ covPolarWedge (covAngle σ₁₁ σ₁₂ σ₂₂) := by
    rw [← covShearCLE_image_posQuadrant hσ₂₂ hD]
    exact ⟨p, hp, rfl⟩
  rw [mem_covPolarWedge_iff] at hmem
  rcases hmem with ⟨⟨r, η⟩, ⟨hr, hη0, hηθ⟩, hsymm⟩
  dsimp only at hr hη0 hηθ
  rw [polarCoord_symm_apply] at hsymm
  rw [principalHarmonicMode_apply, shearedWedgeSineMode_apply, shearedWedgeProfile_apply,
    ← hsymm, polarHomogProfile_polar _ _ hr
      ⟨lt_trans (neg_neg_of_pos Real.pi_pos) hη0, lt_trans hηθ hθ.2⟩]
  have harg_pos : 0 < Real.pi / covAngle σ₁₁ σ₁₂ σ₂₂ * η :=
    mul_pos (div_pos Real.pi_pos hθ.1) hη0
  have harg_lt : Real.pi / covAngle σ₁₁ σ₁₂ σ₂₂ * η < Real.pi := by
    calc Real.pi / covAngle σ₁₁ σ₁₂ σ₂₂ * η
        < Real.pi / covAngle σ₁₁ σ₁₂ σ₂₂ * covAngle σ₁₁ σ₁₂ σ₂₂ :=
          mul_lt_mul_of_pos_left hηθ (div_pos Real.pi_pos hθ.1)
      _ = Real.pi := div_mul_cancel₀ _ hθ.1.ne'
  exact mul_pos (Real.rpow_pos_of_pos hr _) (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt)

/-- Anisotropic harmonicity $\mathcal{G}_\Sigma h_\Sigma = 0$ of `principalHarmonicMode` on the
open first quadrant $(0, \infty)^2$ when $\sigma_{22} > 0$ and $D_\Sigma > 0$. -/
theorem anisotropicGen_principalHarmonicMode {σ₁₁ σ₁₂ σ₂₂ : ℝ}
    (hσ₂₂ : 0 < σ₂₂) (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) {p : ℝ × ℝ} (hp : p ∈ posQuadrant) :
    anisotropicGen σ₁₁ σ₁₂ σ₂₂ (principalHarmonicMode σ₁₁ σ₁₂ σ₂₂) p = 0 := by
  rcases mem_posQuadrant_iff.mp hp with ⟨hp1, hp2⟩
  rw [principalHarmonicMode_def,
    anisotropicGen_shearedWedgeSineMode hσ₂₂ hD _ _ ⟨hp1.le, hp2.le⟩
      (fun h ↦ hp1.ne' (Prod.mk.inj h).1),
    sub_self, zero_div, zero_mul]

end PrincipalHarmonicBoundaryValues

section PrincipalHarmonicBoundaryTraces

open MeasureTheory Set Filter

private lemma fderiv_apply_eq_deriv_comp {g : ℝ × ℝ → ℝ} {z₀ w : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    {t : ℝ} (hg : DifferentiableAt ℝ g z₀) (hγ : HasDerivAt γ w t) (hγt : γ t = z₀) :
    fderiv ℝ g z₀ w = deriv (fun s ↦ g (γ s)) t := by
  rw [← hγt] at hg ⊢
  exact ((hg.hasFDerivAt.comp_hasDerivAt t hγ).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).deriv.symm

private lemma mul_rpow_sub_one_eq {a b ν : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a * b) ^ (ν - 1) = a ^ (ν - 2) * a * b ^ (ν - 1) := by
  rw [Real.mul_rpow ha.le hb.le]
  have hsplit : a ^ (ν - 1) = a ^ (ν - 2) * a ^ (1 : ℝ) := by
    rw [← Real.rpow_add ha]; congr 1; ring
  rw [hsplit, Real.rpow_one]

/-- Vertical boundary normal derivative of `principalHarmonicMode`: for $v > 0$,
$\partial_1 h_\Sigma(0, v) = (\nu / \sqrt{D_\Sigma})(\sqrt{\sigma_{11}/D_\Sigma})^{\nu - 2}
v^{\nu - 1}$ with $\nu = \pi / \theta_\Sigma$. -/
theorem deriv_principalHarmonicMode_fst_zero {σ₁₁ σ₁₂ σ₂₂ v : ℝ}
    (hσ₂₂ : 0 < σ₂₂) (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) (hv : 0 < v) :
    deriv (fun u ↦ principalHarmonicMode σ₁₁ σ₁₂ σ₂₂ (u, v)) 0 =
      ((Real.pi / covAngle σ₁₁ σ₁₂ σ₂₂) / Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂)) *
        Real.sqrt (σ₁₁ / covDet σ₁₁ σ₁₂ σ₂₂) ^ (Real.pi / covAngle σ₁₁ σ₁₂ σ₂₂ - 2) *
        v ^ (Real.pi / covAngle σ₁₁ σ₁₂ σ₂₂ - 1) := by
  have hσ₁₁ := pos_fst_of_pos_covDet hσ₂₂ hD
  set θ := covAngle σ₁₁ σ₁₂ σ₂₂
  set ν := Real.pi / θ
  have hθ := covAngle_mem_Ioo hσ₂₂ hD
  let L := covShearMap σ₁₁ σ₁₂ σ₂₂
  let g := polarHomogProfile ν (fun η ↦ Real.sin (ν * η))
  set z₀ : ℝ × ℝ := L (0, v)
  have hz : ((z₀.1 : ℂ) + (z₀.2 : ℂ) * Complex.I) ∈ Complex.slitPlane :=
    covShearMap_slitPlane hσ₂₂ hD (p := (0, v)) ⟨le_rfl, hv.le⟩
      (fun h ↦ hv.ne' (Prod.mk.inj h).2)
  have hg_diff : DifferentiableAt ℝ g z₀ :=
    (contDiffAt_polarSine_slit ν ν hz 2).differentiableAt (by norm_num)
  have hinj : HasDerivAt (fun u : ℝ ↦ L (u, v)) (L (1, 0)) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) v))
  have hcomp_d : HasDerivAt (fun u ↦ g (L (u, v))) (fderiv ℝ g z₀ (L (1, 0))) 0 :=
    (hg_diff.hasFDerivAt.comp_hasDerivAt 0 hinj).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hL10 : L (1, 0) = Real.sqrt (σ₂₂ / covDet σ₁₁ σ₁₂ σ₂₂) • (1, 0) := by
    ext <;> simp [L, covShearMap_apply]
  have hfderiv10 : fderiv ℝ g z₀ (1, 0) = deriv (fun ξ ↦ g (ξ, z₀.2)) z₀.1 :=
    fderiv_apply_eq_deriv_comp hg_diff ((hasDerivAt_id z₀.1).prodMk (hasDerivAt_const z₀.1 z₀.2))
      (Prod.mk.eta (p := z₀))
  have hfn_u : (fun u ↦ principalHarmonicMode σ₁₁ σ₁₂ σ₂₂ (u, v)) = fun u ↦ g (L (u, v)) := by
    ext u; simp [g, L, ν, θ]
  rw [hfn_u]
  rw [hcomp_d.deriv, hL10, map_smul, smul_eq_mul, hfderiv10]
  have hg_d := deriv_polarSine_fst ν ν hz
  rw [sub_self, zero_div, zero_mul, add_zero, add_self_div_two] at hg_d
  rw [hg_d]
  have hs_pos : 0 < Real.sqrt (σ₁₁ / covDet σ₁₁ σ₁₂ σ₂₂) :=
    Real.sqrt_pos.mpr (div_pos hσ₁₁ hD)
  have hr : 0 < Real.sqrt (σ₁₁ / covDet σ₁₁ σ₁₂ σ₂₂) * v := mul_pos hs_pos hv
  rw [show z₀ = covShearMap σ₁₁ σ₁₂ σ₂₂ (0, v) from rfl,
    covShearMap_zero_fst_eq_polar hσ₂₂ hD v,
    polarHomogProfile_polar _ _ hr ⟨lt_trans (neg_neg_of_pos Real.pi_pos) hθ.1, hθ.2⟩]
  have hsin_θ : Real.sin ((ν - 1) * θ) =
      Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) / Real.sqrt (σ₁₁ * σ₂₂) := by
    have harg : (ν - 1) * θ = Real.pi - θ := by
      have hθ_ne : θ ≠ 0 := hθ.1.ne'
      simp only [ν]; field_simp [hθ_ne]
    rw [harg, Real.sin_pi_sub, sin_covAngle hσ₂₂ hD]
  rw [hsin_θ, mul_rpow_sub_one_eq hs_pos hv, Real.sqrt_div hσ₂₂.le, Real.sqrt_div hσ₁₁.le,
    Real.sqrt_mul hσ₁₁.le]
  have hs1 : Real.sqrt σ₁₁ ≠ 0 := (Real.sqrt_pos.mpr hσ₁₁).ne'
  have hs2 : Real.sqrt σ₂₂ ≠ 0 := (Real.sqrt_pos.mpr hσ₂₂).ne'
  have hsD : Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  field_simp [hs1, hs2, hsD]

/-- Horizontal boundary normal derivative of `principalHarmonicMode`: for $u > 0$,
$\partial_2 h_\Sigma(u, 0) = (\nu / \sqrt{D_\Sigma})(\sqrt{\sigma_{22}/D_\Sigma})^{\nu - 2}
u^{\nu - 1}$ with $\nu = \pi / \theta_\Sigma$. -/
theorem deriv_principalHarmonicMode_snd_zero {σ₁₁ σ₁₂ σ₂₂ u : ℝ}
    (hσ₂₂ : 0 < σ₂₂) (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) (hu : 0 < u) :
    deriv (fun v ↦ principalHarmonicMode σ₁₁ σ₁₂ σ₂₂ (u, v)) 0 =
      ((Real.pi / covAngle σ₁₁ σ₁₂ σ₂₂) / Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂)) *
        Real.sqrt (σ₂₂ / covDet σ₁₁ σ₁₂ σ₂₂) ^ (Real.pi / covAngle σ₁₁ σ₁₂ σ₂₂ - 2) *
        u ^ (Real.pi / covAngle σ₁₁ σ₁₂ σ₂₂ - 1) := by
  set θ := covAngle σ₁₁ σ₁₂ σ₂₂
  set ν := Real.pi / θ
  let L := covShearMap σ₁₁ σ₁₂ σ₂₂
  let g := polarHomogProfile ν (fun η ↦ Real.sin (ν * η))
  set z₀ : ℝ × ℝ := L (u, 0)
  have hz : ((z₀.1 : ℂ) + (z₀.2 : ℂ) * Complex.I) ∈ Complex.slitPlane :=
    covShearMap_slitPlane hσ₂₂ hD (p := (u, 0)) ⟨hu.le, le_rfl⟩
      (fun h ↦ hu.ne' (Prod.mk.inj h).1)
  have hg_diff : DifferentiableAt ℝ g z₀ :=
    (contDiffAt_polarSine_slit ν ν hz 2).differentiableAt (by norm_num)
  have hinj : HasDerivAt (fun v : ℝ ↦ L (u, v)) (L (0, 1)) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const (0 : ℝ) u).prodMk (hasDerivAt_id (0 : ℝ)))
  have hcomp_d : HasDerivAt (fun v ↦ g (L (u, v))) (fderiv ℝ g z₀ (L (0, 1))) 0 :=
    (hg_diff.hasFDerivAt.comp_hasDerivAt 0 hinj).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hL01 : L (0, 1) = (-σ₁₂ / Real.sqrt (σ₂₂ * covDet σ₁₁ σ₁₂ σ₂₂)) • (1, 0) +
      (1 / Real.sqrt σ₂₂) • (0, 1) := by
    ext <;> simp [L, covShearMap_apply]
  have hfderiv10 : fderiv ℝ g z₀ (1, 0) = deriv (fun ξ ↦ g (ξ, z₀.2)) z₀.1 :=
    fderiv_apply_eq_deriv_comp hg_diff ((hasDerivAt_id z₀.1).prodMk (hasDerivAt_const z₀.1 z₀.2))
      (Prod.mk.eta (p := z₀))
  have hfderiv01 : fderiv ℝ g z₀ (0, 1) = deriv (fun ζ ↦ g (z₀.1, ζ)) z₀.2 :=
    fderiv_apply_eq_deriv_comp hg_diff ((hasDerivAt_const z₀.2 z₀.1).prodMk (hasDerivAt_id z₀.2))
      (Prod.mk.eta (p := z₀))
  have hfn_v : (fun v ↦ principalHarmonicMode σ₁₁ σ₁₂ σ₂₂ (u, v)) = fun v ↦ g (L (u, v)) := by
    ext v; simp [g, L, ν, θ]
  rw [hfn_v]
  rw [hcomp_d.deriv, hL01, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    hfderiv10, hfderiv01]
  have hg_d1 := deriv_polarSine_fst ν ν hz
  have hg_d2 := deriv_polarSine_snd ν ν hz
  rw [sub_self, zero_div, zero_mul, add_zero, add_self_div_two] at hg_d1
  rw [sub_self, zero_div, zero_mul, sub_zero, add_self_div_two] at hg_d2
  rw [hg_d1, hg_d2]
  have hs_pos : 0 < Real.sqrt (σ₂₂ / covDet σ₁₁ σ₁₂ σ₂₂) :=
    Real.sqrt_pos.mpr (div_pos hσ₂₂ hD)
  have hr : 0 < Real.sqrt (σ₂₂ / covDet σ₁₁ σ₁₂ σ₂₂) * u := mul_pos hs_pos hu
  have hLu0 : z₀ =
      ((Real.sqrt (σ₂₂ / covDet σ₁₁ σ₁₂ σ₂₂) * u) * Real.cos 0,
        (Real.sqrt (σ₂₂ / covDet σ₁₁ σ₁₂ σ₂₂) * u) * Real.sin 0) := by
    ext <;> simp [z₀, L]
  rw [hLu0, polarHomogProfile_polar _ _ hr ⟨neg_neg_of_pos Real.pi_pos, Real.pi_pos⟩,
    polarHomogProfile_polar _ _ hr ⟨neg_neg_of_pos Real.pi_pos, Real.pi_pos⟩,
    mul_zero, Real.sin_zero, Real.cos_zero, mul_zero, mul_zero, mul_zero, zero_add, mul_one,
    mul_rpow_sub_one_eq hs_pos hu, Real.sqrt_div hσ₂₂.le]
  have hs2 : Real.sqrt σ₂₂ ≠ 0 := (Real.sqrt_pos.mpr hσ₂₂).ne'
  have hsD : Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  field_simp [hs2, hsD]

/-- Closed-form vertical boundary Laplace transform $\mathcal{L}_1(h_\Sigma)(y)$ for $y > 0$. -/
theorem quadrantBoundaryLaplaceFst_principalHarmonicMode {σ₁₁ σ₁₂ σ₂₂ y : ℝ}
    (hσ₂₂ : 0 < σ₂₂) (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) (hy : 0 < y) :
    quadrantBoundaryLaplaceFst (principalHarmonicMode σ₁₁ σ₁₂ σ₂₂) y =
      principalHarmonicCoeff σ₁₁ σ₁₂ σ₂₂ / y ^ (Real.pi / covAngle σ₁₁ σ₁₂ σ₂₂) := by
  have hθ := covAngle_mem_Ioo hσ₂₂ hD
  set ν := Real.pi / covAngle σ₁₁ σ₁₂ σ₂₂
  have hν_gt1 : 1 < ν := (one_lt_div hθ.1).mpr hθ.2
  have hν_pos : 0 < ν := lt_trans zero_lt_one hν_gt1
  set C₁ := (ν / Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂)) *
    Real.sqrt (σ₁₁ / covDet σ₁₁ σ₁₂ σ₂₂) ^ (ν - 2)
  rw [quadrantBoundaryLaplaceFst_apply, principalHarmonicCoeff_apply]
  have hcongr : (∫ v in Ioi (0 : ℝ),
        Real.exp (-(y * v)) • deriv (fun u ↦ principalHarmonicMode σ₁₁ σ₁₂ σ₂₂ (u, v)) 0) =
      C₁ * ∫ v in Ioi (0 : ℝ), Real.exp (-(y * v)) * v ^ (ν - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    rw [deriv_principalHarmonicMode_fst_zero hσ₂₂ hD (mem_Ioi.mp hv), smul_eq_mul]
    dsimp only [C₁, ν]; ring
  rw [hcongr, integral_exp_neg_mul_rpow_Ioi (by linarith : -1 < ν - 1) hy,
    sub_add_cancel, Real.Gamma_add_one hν_pos.ne']
  dsimp only [C₁, ν]; ring

/-- Closed-form horizontal boundary Laplace transform $\mathcal{L}_2(h_\Sigma)(x)$ for $x > 0$. -/
theorem quadrantBoundaryLaplaceSnd_principalHarmonicMode {σ₁₁ σ₁₂ σ₂₂ x : ℝ}
    (hσ₂₂ : 0 < σ₂₂) (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) (hx : 0 < x) :
    quadrantBoundaryLaplaceSnd (principalHarmonicMode σ₁₁ σ₁₂ σ₂₂) x =
      principalHarmonicCoeff σ₂₂ σ₁₂ σ₁₁ / x ^ (Real.pi / covAngle σ₁₁ σ₁₂ σ₂₂) := by
  have hθ := covAngle_mem_Ioo hσ₂₂ hD
  set ν := Real.pi / covAngle σ₁₁ σ₁₂ σ₂₂
  have hν_gt1 : 1 < ν := (one_lt_div hθ.1).mpr hθ.2
  have hν_pos : 0 < ν := lt_trans zero_lt_one hν_gt1
  set C₂ := (ν / Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂)) *
    Real.sqrt (σ₂₂ / covDet σ₁₁ σ₁₂ σ₂₂) ^ (ν - 2)
  have hsymm_D : covDet σ₂₂ σ₁₂ σ₁₁ = covDet σ₁₁ σ₁₂ σ₂₂ := by
    simp only [covDet_apply, mul_comm σ₂₂ σ₁₁]
  have hsymm_θ : covAngle σ₂₂ σ₁₂ σ₁₁ = covAngle σ₁₁ σ₁₂ σ₂₂ := by
    simp only [covAngle_apply, mul_comm σ₂₂ σ₁₁]
  rw [quadrantBoundaryLaplaceSnd_apply, principalHarmonicCoeff_apply, hsymm_D, hsymm_θ]
  have hcongr : (∫ u in Ioi (0 : ℝ),
        Real.exp (-(x * u)) • deriv (fun v ↦ principalHarmonicMode σ₁₁ σ₁₂ σ₂₂ (u, v)) 0) =
      C₂ * ∫ u in Ioi (0 : ℝ), Real.exp (-(x * u)) * u ^ (ν - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [deriv_principalHarmonicMode_snd_zero hσ₂₂ hD (mem_Ioi.mp hu), smul_eq_mul]
    dsimp only [C₂, ν]; ring
  rw [hcongr, integral_exp_neg_mul_rpow_Ioi (by linarith : -1 < ν - 1) hx,
    sub_add_cancel, Real.Gamma_add_one hν_pos.ne']
  dsimp only [C₂, ν]; ring

end PrincipalHarmonicBoundaryTraces

section PrincipalHarmonicQuadrantLaplace

open MeasureTheory Set Filter
open scoped Topology

private lemma ae_posQuadrant_slitPlane {σ₁₁ σ₁₂ σ₂₂ : ℝ}
    (hσ₂₂ : 0 < σ₂₂) (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) :
    ∀ᵐ p ∂volume.restrict posQuadrant,
      (((covShearMap σ₁₁ σ₁₂ σ₂₂ p).1 : ℂ) +
        ((covShearMap σ₁₁ σ₁₂ σ₂₂ p).2 : ℂ) * Complex.I) ∈ Complex.slitPlane := by
  filter_upwards [ae_restrict_mem measurableSet_posQuadrant] with p hp
  rcases mem_posQuadrant_iff.mp hp with ⟨hp1, hp2⟩
  exact covShearMap_slitPlane hσ₂₂ hD ⟨hp1.le, hp2.le⟩
    (fun h0 ↦ hp1.ne' (Prod.mk.inj h0).1)

private lemma sheared_slit_mul_im_integrable {σ₁₁ σ₁₂ σ₂₂ α x y : ℝ} (c : ℂ)
    (hσ₂₂ : 0 < σ₂₂) (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) (hα : -2 < α)
    (hx : 0 < x) (hy : 0 < y) :
    QuadrantLaplaceIntegrableAt
      (fun p ↦ (c * slitComplexMode α 0 (covShearMap σ₁₁ σ₁₂ σ₂₂ p)).im) x y := by
  have him : QuadrantLaplaceIntegrableAt
      (fun p ↦ (slitComplexMode α 0 (covShearMap σ₁₁ σ₁₂ σ₂₂ p)).im) x y := by
    refine (quadrantLaplaceIntegrableAt_shearedWedgeProfile hσ₂₂ hD hα
      (m := fun η ↦ Real.sin (α * η)) (by fun_prop) hx hy).congr_ae ?_
    refine (ae_posQuadrant_slitPlane hσ₂₂ hD).mono fun p hz ↦ ?_
    have heq := (slitComplexMode_eq_polarHomog α α hz).2
    rw [add_self_div_two, sub_self, zero_div] at heq
    exact heq.symm
  have hre : QuadrantLaplaceIntegrableAt
      (fun p ↦ (slitComplexMode α 0 (covShearMap σ₁₁ σ₁₂ σ₂₂ p)).re) x y := by
    refine (quadrantLaplaceIntegrableAt_shearedWedgeProfile hσ₂₂ hD hα
      (m := fun η ↦ Real.cos (α * η)) (by fun_prop) hx hy).congr_ae ?_
    refine (ae_posQuadrant_slitPlane hσ₂₂ hD).mono fun p hz ↦ ?_
    have heq := (slitComplexMode_eq_polarHomog α α hz).1
    rw [add_self_div_two, sub_self, zero_div] at heq
    exact heq.symm
  refine ((him.smul c.re).add (hre.smul c.im)).congr_ae (Eventually.of_forall fun p ↦ ?_)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.mul_im]

private lemma deriv_line_eq_sheared_slit_im {σ₁₁ σ₁₂ σ₂₂ α : ℝ} (c : ℂ) {g : ℝ × ℝ → ℝ}
    {q w : ℝ × ℝ} {γ : ℝ → ℝ × ℝ} {t₀ : ℝ} (hγ_cont : Continuous γ)
    (hγ_eq : ∀ s : ℝ, γ s = q + (s - t₀) • w)
    (hz : (((covShearMap σ₁₁ σ₁₂ σ₂₂ q).1 : ℂ) +
      ((covShearMap σ₁₁ σ₁₂ σ₂₂ q).2 : ℂ) * Complex.I) ∈ Complex.slitPlane)
    (hg : ∀ z : ℝ × ℝ,
      (((covShearMap σ₁₁ σ₁₂ σ₂₂ z).1 : ℂ) +
        ((covShearMap σ₁₁ σ₁₂ σ₂₂ z).2 : ℂ) * Complex.I) ∈ Complex.slitPlane →
      g z = (c * slitComplexMode α 0 (covShearMap σ₁₁ σ₁₂ σ₂₂ z)).im) :
    deriv (fun s ↦ g (γ s)) t₀ =
      (c * (α : ℂ) * (((covShearMap σ₁₁ σ₁₂ σ₂₂ w).1 : ℂ) +
        ((covShearMap σ₁₁ σ₁₂ σ₂₂ w).2 : ℂ) * Complex.I) *
        slitComplexMode (α - 1) 0 (covShearMap σ₁₁ σ₁₂ σ₂₂ q)).im := by
  let L := covShearMap σ₁₁ σ₁₂ σ₂₂
  have hγ0 : γ t₀ = q := by rw [hγ_eq t₀, sub_self, zero_smul, add_zero]
  have hopen : IsOpen {s : ℝ |
      (((L (γ s)).1 : ℂ) + ((L (γ s)).2 : ℂ) * Complex.I) ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage (by fun_prop)
  have ht₀_mem : (((L (γ t₀)).1 : ℂ) + ((L (γ t₀)).2 : ℂ) * Complex.I) ∈ Complex.slitPlane := by
    rwa [hγ0]
  have hev : (fun s ↦ g (γ s)) =ᶠ[𝓝 t₀]
      fun s ↦ (c * slitComplexMode α 0 (L (q + (s - t₀) • w))).im := by
    filter_upwards [hopen.mem_nhds ht₀_mem] with s hs
    rw [hg (γ s) hs, hγ_eq s]
  have hd := hasDerivAt_im_real
    ((hasDerivAt_slitComplexMode_line α 0 (q := q) (w := w) (t₀ := t₀) L hz).const_mul c)
  rw [hev.deriv_eq, hd.deriv]
  congr 1
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  ring

private lemma deriv_fst_eq_sheared_slit_im {σ₁₁ σ₁₂ σ₂₂ α : ℝ} (c : ℂ) {g : ℝ × ℝ → ℝ}
    {q : ℝ × ℝ}
    (hz : (((covShearMap σ₁₁ σ₁₂ σ₂₂ q).1 : ℂ) +
      ((covShearMap σ₁₁ σ₁₂ σ₂₂ q).2 : ℂ) * Complex.I) ∈ Complex.slitPlane)
    (hg : ∀ z : ℝ × ℝ,
      (((covShearMap σ₁₁ σ₁₂ σ₂₂ z).1 : ℂ) +
        ((covShearMap σ₁₁ σ₁₂ σ₂₂ z).2 : ℂ) * Complex.I) ∈ Complex.slitPlane →
      g z = (c * slitComplexMode α 0 (covShearMap σ₁₁ σ₁₂ σ₂₂ z)).im) :
    deriv (fun u ↦ g (u, q.2)) q.1 =
      (c * (α : ℂ) * (((covShearMap σ₁₁ σ₁₂ σ₂₂ (1, 0)).1 : ℂ) +
        ((covShearMap σ₁₁ σ₁₂ σ₂₂ (1, 0)).2 : ℂ) * Complex.I) *
        slitComplexMode (α - 1) 0 (covShearMap σ₁₁ σ₁₂ σ₂₂ q)).im :=
  deriv_line_eq_sheared_slit_im c (γ := fun u ↦ (u, q.2)) (w := (1, 0)) (t₀ := q.1)
    (by fun_prop) (fun s ↦ by ext <;> simp) hz hg

private lemma deriv_snd_eq_sheared_slit_im {σ₁₁ σ₁₂ σ₂₂ α : ℝ} (c : ℂ) {g : ℝ × ℝ → ℝ}
    {q : ℝ × ℝ}
    (hz : (((covShearMap σ₁₁ σ₁₂ σ₂₂ q).1 : ℂ) +
      ((covShearMap σ₁₁ σ₁₂ σ₂₂ q).2 : ℂ) * Complex.I) ∈ Complex.slitPlane)
    (hg : ∀ z : ℝ × ℝ,
      (((covShearMap σ₁₁ σ₁₂ σ₂₂ z).1 : ℂ) +
        ((covShearMap σ₁₁ σ₁₂ σ₂₂ z).2 : ℂ) * Complex.I) ∈ Complex.slitPlane →
      g z = (c * slitComplexMode α 0 (covShearMap σ₁₁ σ₁₂ σ₂₂ z)).im) :
    deriv (fun v ↦ g (q.1, v)) q.2 =
      (c * (α : ℂ) * (((covShearMap σ₁₁ σ₁₂ σ₂₂ (0, 1)).1 : ℂ) +
        ((covShearMap σ₁₁ σ₁₂ σ₂₂ (0, 1)).2 : ℂ) * Complex.I) *
        slitComplexMode (α - 1) 0 (covShearMap σ₁₁ σ₁₂ σ₂₂ q)).im :=
  deriv_line_eq_sheared_slit_im c (γ := fun v ↦ (q.1, v)) (w := (0, 1)) (t₀ := q.2)
    (by fun_prop) (fun s ↦ by ext <;> simp) hz hg

/-- Closed-form bivariate quadrant Laplace transform of `principalHarmonicMode`:
for $x, y > 0$, $\mathcal{L}_Q(h_\Sigma)(x, y) =
\frac{\sigma_{11}\,\mathcal{L}_1(h_\Sigma)(y) + \sigma_{22}\,\mathcal{L}_2(h_\Sigma)(x)}
{2\,\gamma_\Sigma(x, y)}$. -/
theorem quadrantLaplace_principalHarmonicMode {σ₁₁ σ₁₂ σ₂₂ x y : ℝ}
    (hσ₂₂ : 0 < σ₂₂) (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) (hx : 0 < x) (hy : 0 < y) :
    quadrantLaplace (principalHarmonicMode σ₁₁ σ₁₂ σ₂₂) x y =
      (σ₁₁ * quadrantBoundaryLaplaceFst (principalHarmonicMode σ₁₁ σ₁₂ σ₂₂) y +
        σ₂₂ * quadrantBoundaryLaplaceSnd (principalHarmonicMode σ₁₁ σ₁₂ σ₂₂) x) /
        (2 * anisotropicKernel σ₁₁ σ₁₂ σ₂₂ x y) := by
  have hσ₁₁ := pos_fst_of_pos_covDet hσ₂₂ hD
  have hθ := covAngle_mem_Ioo hσ₂₂ hD
  set ν := Real.pi / covAngle σ₁₁ σ₁₂ σ₂₂ with hν_def
  have hν_gt1 : 1 < ν := (one_lt_div hθ.1).mpr hθ.2
  let h := principalHarmonicMode σ₁₁ σ₁₂ σ₂₂
  let L := covShearMap σ₁₁ σ₁₂ σ₂₂
  have hh_slit : ∀ q : ℝ × ℝ, (((L q).1 : ℂ) + ((L q).2 : ℂ) * Complex.I) ∈ Complex.slitPlane →
      h q = ((1 : ℂ) * slitComplexMode ν 0 (L q)).im := fun q hq ↦ by
    have heq := (slitComplexMode_eq_polarHomog ν ν hq).2
    rw [add_self_div_two, sub_self, zero_div] at heq
    simp only [h, L, principalHarmonicMode_apply, ← hν_def, shearedWedgeSineMode_apply,
      shearedWedgeProfile_apply, one_mul, heq]
  let c₁₀ : ℂ := ((L (1, 0)).1 : ℂ) + ((L (1, 0)).2 : ℂ) * Complex.I
  let c₀₁ : ℂ := ((L (0, 1)).1 : ℂ) + ((L (0, 1)).2 : ℂ) * Complex.I
  have hd1_eq : ∀ q : ℝ × ℝ, (((L q).1 : ℂ) + ((L q).2 : ℂ) * Complex.I) ∈ Complex.slitPlane →
      deriv (fun u ↦ h (u, q.2)) q.1 =
        ((1 : ℂ) * (ν : ℂ) * c₁₀ * slitComplexMode (ν - 1) 0 (L q)).im :=
    fun _ hq ↦ deriv_fst_eq_sheared_slit_im 1 hq hh_slit
  have hd2_eq : ∀ q : ℝ × ℝ, (((L q).1 : ℂ) + ((L q).2 : ℂ) * Complex.I) ∈ Complex.slitPlane →
      deriv (fun v ↦ h (q.1, v)) q.2 =
        ((1 : ℂ) * (ν : ℂ) * c₀₁ * slitComplexMode (ν - 1) 0 (L q)).im :=
    fun _ hq ↦ deriv_snd_eq_sheared_slit_im 1 hq hh_slit
  have hae := ae_posQuadrant_slitPlane hσ₂₂ hD
  have hh_int : QuadrantLaplaceIntegrableAt h x y := by
    rw [show h = shearedWedgeProfile σ₁₁ σ₁₂ σ₂₂ ν (fun η ↦ Real.sin (ν * η)) by
      ext p; simp only [h, principalHarmonicMode_apply, ← hν_def, shearedWedgeSineMode_apply]]
    exact quadrantLaplaceIntegrableAt_shearedWedgeProfile hσ₂₂ hD (by linarith : -2 < ν)
      (m := fun η ↦ Real.sin (ν * η)) (by fun_prop) hx hy
  have hfx_int : QuadrantLaplaceIntegrableAt (fun p ↦ deriv (fun u ↦ h (u, p.2)) p.1) x y :=
    (sheared_slit_mul_im_integrable ((1 : ℂ) * (ν : ℂ) * c₁₀) hσ₂₂ hD
      (by linarith : -2 < ν - 1) hx hy).congr_ae
      (hae.mono fun _ hz ↦ (hd1_eq _ hz).symm)
  have hfy_int : QuadrantLaplaceIntegrableAt (fun p ↦ deriv (fun v ↦ h (p.1, v)) p.2) x y :=
    (sheared_slit_mul_im_integrable ((1 : ℂ) * (ν : ℂ) * c₀₁) hσ₂₂ hD
      (by linarith : -2 < ν - 1) hx hy).congr_ae
      (hae.mono fun _ hz ↦ (hd2_eq _ hz).symm)
  have hfxx_int : QuadrantLaplaceIntegrableAt
      (fun p ↦ deriv (fun u ↦ deriv (fun u' ↦ h (u', p.2)) u) p.1) x y :=
    (sheared_slit_mul_im_integrable
      (((1 : ℂ) * (ν : ℂ) * c₁₀) * ((ν - 1 : ℝ) : ℂ) * c₁₀) hσ₂₂ hD
      (by linarith : -2 < ν - 1 - 1) hx hy).congr_ae
      (hae.mono fun _ hz ↦ (deriv_fst_eq_sheared_slit_im _ hz hd1_eq).symm)
  have hfxy_int : QuadrantLaplaceIntegrableAt
      (fun p ↦ deriv (fun u ↦ deriv (fun v ↦ h (u, v)) p.2) p.1) x y :=
    (sheared_slit_mul_im_integrable
      (((1 : ℂ) * (ν : ℂ) * c₀₁) * ((ν - 1 : ℝ) : ℂ) * c₁₀) hσ₂₂ hD
      (by linarith : -2 < ν - 1 - 1) hx hy).congr_ae
      (hae.mono fun _ hz ↦ (deriv_fst_eq_sheared_slit_im _ hz hd2_eq).symm)
  have hfyy_int : QuadrantLaplaceIntegrableAt
      (fun p ↦ deriv (fun v ↦ deriv (fun v' ↦ h (p.1, v')) v) p.2) x y :=
    (sheared_slit_mul_im_integrable
      (((1 : ℂ) * (ν : ℂ) * c₀₁) * ((ν - 1 : ℝ) : ℂ) * c₀₁) hσ₂₂ hD
      (by linarith : -2 < ν - 1 - 1) hx hy).congr_ae
      (hae.mono fun _ hz ↦ (deriv_snd_eq_sheared_slit_im _ hz hd2_eq).symm)
  have hh_reg : ∀ p ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ), p ≠ (0, 0) → ContDiffAt ℝ 2 h p := by
    rw [show h = shearedWedgeSineMode σ₁₁ σ₁₂ σ₂₂ ν ν from principalHarmonicMode_def σ₁₁ σ₁₂ σ₂₂]
    exact fun p hp hp0 ↦ contDiffAt_shearedWedgeSineMode hσ₂₂ hD ν ν hp hp0 2
  have hfeq := anisotropicKernel_smul_quadrantLaplace_eq_of_harmonic σ₁₁ σ₁₂ σ₂₂ hh_reg
    (fun u hu ↦ principalHarmonicMode_zero_snd hσ₂₂ hD hu)
    (fun v hv ↦ principalHarmonicMode_zero_fst hσ₂₂ hD hv)
    (fun p hp ↦ anisotropicGen_principalHarmonicMode hσ₂₂ hD hp)
    hh_int hfx_int hfy_int hfxx_int hfxy_int hfyy_int
  have hker_pos : 0 < anisotropicKernel σ₁₁ σ₁₂ σ₂₂ x y :=
    anisotropicKernel_pos hσ₁₁ hD (fun h0 ↦ hx.ne' (Prod.mk.inj h0).1)
  simp only [smul_eq_mul] at hfeq
  rw [eq_div_iff (mul_ne_zero two_ne_zero hker_pos.ne')]
  linarith

/-- Degree-one polynomial functional representation of $\mathcal{L}_Q(h_\Sigma)(x, y)$:
writing $P_1(z) = a_1(\Sigma)\,z$, we have
$\mathcal{L}_Q(h_\Sigma)(x, y) = \frac{\sigma_{11}}{2}
\frac{P_1(y^{-\nu}) - P_1(-c^{-\nu} x^{-\nu})}{\gamma_\Sigma(x, y)}$. -/
theorem quadrantLaplace_principalHarmonicMode_poly {σ₁₁ σ₁₂ σ₂₂ x y : ℝ}
    (hσ₂₂ : 0 < σ₂₂) (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) (hx : 0 < x) (hy : 0 < y) :
    quadrantLaplace (principalHarmonicMode σ₁₁ σ₁₂ σ₂₂) x y =
      (σ₁₁ / 2) *
        ((Polynomial.C (principalHarmonicCoeff σ₁₁ σ₁₂ σ₂₂) * Polynomial.X).eval
            (1 / y ^ (Real.pi / covAngle σ₁₁ σ₁₂ σ₂₂)) -
          (Polynomial.C (principalHarmonicCoeff σ₁₁ σ₁₂ σ₂₂) * Polynomial.X).eval
            (-1 / (Real.sqrt (σ₁₁ / σ₂₂) ^ (Real.pi / covAngle σ₁₁ σ₁₂ σ₂₂) *
              x ^ (Real.pi / covAngle σ₁₁ σ₁₂ σ₂₂)))) /
        anisotropicKernel σ₁₁ σ₁₂ σ₂₂ x y := by
  have hσ₁₁ := pos_fst_of_pos_covDet hσ₂₂ hD
  set ν := Real.pi / covAngle σ₁₁ σ₁₂ σ₂₂
  set c := Real.sqrt (σ₁₁ / σ₂₂)
  rw [quadrantLaplace_principalHarmonicMode hσ₂₂ hD hx hy,
    quadrantBoundaryLaplaceFst_principalHarmonicMode hσ₂₂ hD hy,
    quadrantBoundaryLaplaceSnd_principalHarmonicMode hσ₂₂ hD hx]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hsymm_D : covDet σ₂₂ σ₁₂ σ₁₁ = covDet σ₁₁ σ₁₂ σ₂₂ := by
    simp only [covDet_apply, mul_comm σ₂₂ σ₁₁]
  have hsymm_θ : covAngle σ₂₂ σ₁₂ σ₁₁ = covAngle σ₁₁ σ₁₂ σ₂₂ := by
    simp only [covAngle_apply, mul_comm σ₂₂ σ₁₁]
  have hc_ratio : principalHarmonicCoeff σ₂₂ σ₁₂ σ₁₁ =
      (σ₁₁ / σ₂₂) * (1 / c ^ ν) * principalHarmonicCoeff σ₁₁ σ₁₂ σ₂₂ := by
    rw [principalHarmonicCoeff_apply, principalHarmonicCoeff_apply, hsymm_D, hsymm_θ]
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hσ₁₁ hσ₂₂)
    have hs1_pos : 0 < Real.sqrt (σ₁₁ / covDet σ₁₁ σ₁₂ σ₂₂) :=
      Real.sqrt_pos.mpr (div_pos hσ₁₁ hD)
    have hprod_eq : Real.sqrt (σ₂₂ / covDet σ₁₁ σ₁₂ σ₂₂) =
        c⁻¹ * Real.sqrt (σ₁₁ / covDet σ₁₁ σ₁₂ σ₂₂) := by
      simp only [c, Real.sqrt_div hσ₁₁.le, Real.sqrt_div hσ₂₂.le]
      have hs1 : Real.sqrt σ₁₁ ≠ 0 := (Real.sqrt_pos.mpr hσ₁₁).ne'
      have hs2 : Real.sqrt σ₂₂ ≠ 0 := (Real.sqrt_pos.mpr hσ₂₂).ne'
      have hsD : Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
      field_simp [hs1, hs2, hsD]
    change (Real.Gamma (ν + 1) / Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂)) *
        Real.sqrt (σ₂₂ / covDet σ₁₁ σ₁₂ σ₂₂) ^ (ν - 2) =
      (σ₁₁ / σ₂₂) * (1 / c ^ ν) *
        ((Real.Gamma (ν + 1) / Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂)) *
          Real.sqrt (σ₁₁ / covDet σ₁₁ σ₁₂ σ₂₂) ^ (ν - 2))
    rw [hprod_eq, Real.mul_rpow (inv_pos.mpr hc_pos).le hs1_pos.le]
    have hcinv : (c⁻¹) ^ (ν - 2) = (σ₁₁ / σ₂₂) * (1 / c ^ ν) := by
      have hc2 : c ^ (2 : ℝ) = σ₁₁ / σ₂₂ := by
        rw [Real.rpow_two]; exact Real.sq_sqrt (div_nonneg hσ₁₁.le hσ₂₂.le)
      rw [Real.inv_rpow hc_pos.le, Real.rpow_sub hc_pos, hc2, inv_div]
      field_simp [(Real.rpow_pos_of_pos hc_pos ν).ne', hσ₁₁.ne', hσ₂₂.ne']
    rw [hcinv]
    ring
  rw [hc_ratio]
  have hker_ne : anisotropicKernel σ₁₁ σ₁₂ σ₂₂ x y ≠ 0 :=
    (anisotropicKernel_pos hσ₁₁ hD (fun h0 ↦ hx.ne' (Prod.mk.inj h0).1)).ne'
  have hcν_ne : c ^ ν ≠ 0 :=
    (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (div_pos hσ₁₁ hσ₂₂)) ν).ne'
  have hxν_ne : x ^ ν ≠ 0 := (Real.rpow_pos_of_pos hx ν).ne'
  have hyν_ne : y ^ ν ≠ 0 := (Real.rpow_pos_of_pos hy ν).ne'
  field_simp [hσ₂₂.ne', hker_ne, hcν_ne, hxν_ne, hyν_ne]
  ring

end PrincipalHarmonicQuadrantLaplace
