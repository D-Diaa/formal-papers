module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Polar-Coordinate Green, Wolff, and $\bar\partial$ Identities on the Unit Disc

This module establishes the three smooth polar-coordinate integral identities on the closed unit
disc $\overline{\mathbb{D}}$ used in Wolff's $\bar\partial$ proof of the Carleson corona theorem:

- `Complex.DiskPolar.disk_green_and_mean_mono`: smooth Green–Jensen identity and circle-mean
  monotonicity for subharmonic functions;
- `Complex.DiskPolar.disk_wolff_ibp`: Wolff radial integration by parts with logarithmic weight;
- `Complex.DiskPolar.disk_dbar_boundary`: boundary $\bar\partial$ Green identity on
  $\partial\mathbb{D}$.
-/

open Set Metric Filter MeasureTheory Real
open scoped ENNReal NNReal Topology Real

namespace Complex

namespace DiskPolar

@[expose] public section

/-- Unit circle parametrization $\theta \mapsto e^{i\theta}$. -/
noncomputable def eCircle (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * I)

/-- Polar parametrization $(r, \theta) \mapsto r e^{i\theta}$. -/
noncomputable def polarPt (r θ : ℝ) : ℂ := (r : ℂ) * eCircle θ

/-- Real partial derivative in the $x$-direction (`1`). -/
noncomputable def dx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℂ → E) (z : ℂ) : E := fderiv ℝ u z 1

/-- Real partial derivative in the $y$-direction (`I`). -/
noncomputable def dy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℂ → E) (z : ℂ) : E := fderiv ℝ u z I

/-- Planar Laplacian $\Delta u = \partial_x^2 u + \partial_y^2 u$. -/
noncomputable def lap (u : ℂ → ℝ) (z : ℂ) : ℝ := dx (dx u) z + dy (dy u) z

/-- Wirtinger derivative $\partial_z u = (\partial_x u - i \partial_y u) / 2$. -/
noncomputable def dz (u : ℂ → ℂ) (z : ℂ) : ℂ := (dx u z - I * dy u z) / 2

/-- Wirtinger derivative $\partial_{\bar z} u = (\partial_x u + i \partial_y u) / 2$. -/
noncomputable def dzbar (u : ℂ → ℂ) (z : ℂ) : ℂ := (dx u z + I * dy u z) / 2

end

public section

lemma eCircle_def (θ : ℝ) : eCircle θ = Complex.exp ((θ : ℂ) * I) := rfl

lemma dx_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : ℂ → E) (z : ℂ) :
    dx u z = fderiv ℝ u z 1 := rfl

lemma dy_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : ℂ → E) (z : ℂ) :
    dy u z = fderiv ℝ u z I := rfl

lemma lap_def (u : ℂ → ℝ) (z : ℂ) : lap u z = dx (dx u) z + dy (dy u) z := rfl

lemma dz_def (u : ℂ → ℂ) (z : ℂ) : dz u z = (dx u z - I * dy u z) / 2 := rfl

lemma dzbar_def (u : ℂ → ℂ) (z : ℂ) : dzbar u z = (dx u z + I * dy u z) / 2 := rfl

@[simp]
lemma eCircle_norm (θ : ℝ) : ‖eCircle θ‖ = 1 := by
  simp [eCircle]

lemma polarPt_norm {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖polarPt r θ‖ = r := by
  rw [polarPt, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, eCircle_norm, mul_one]

lemma eCircle_periodic (θ : ℝ) : eCircle (θ + 2 * π) = eCircle θ := by
  simp only [eCircle, Complex.ofReal_add, add_mul, Complex.exp_add]
  have h : Complex.exp (((2 * π : ℝ) : ℂ) * I) = 1 := by
    simpa [Complex.ofReal_mul, mul_assoc] using Complex.exp_two_pi_mul_I
  rw [h, mul_one]

@[simp]
lemma eCircle_two_pi : eCircle (2 * π) = eCircle 0 := by
  simpa using eCircle_periodic 0

lemma continuous_eCircle : Continuous eCircle :=
  (Complex.continuous_ofReal.mul continuous_const).cexp

lemma continuous_polarPt_theta (r : ℝ) : Continuous (polarPt r) :=
  continuous_const.mul continuous_eCircle

lemma continuous_polarPt : Continuous (fun p : ℝ × ℝ ↦ polarPt p.1 p.2) :=
  (Complex.continuous_ofReal.comp continuous_fst).mul (continuous_eCircle.comp continuous_snd)

lemma hasDerivAt_eCircle (θ : ℝ) : HasDerivAt eCircle (I * eCircle θ) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * I) I θ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const I
  exact (h1.cexp).congr_deriv (by simp [eCircle, mul_comm])

lemma hasDerivAt_polarPt_r (r θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ polarPt t θ) (eCircle θ) r := by
  simpa [polarPt] using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (eCircle θ)

lemma hasDerivAt_polarPt_theta (r θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ polarPt r t) ((r : ℂ) * (I * eCircle θ)) θ := by
  simpa [polarPt] using (hasDerivAt_eCircle θ).const_mul (r : ℂ)

lemma eCircle_eq_cos_add_sin (θ : ℝ) :
    eCircle θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
  rw [eCircle, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

end

private lemma I_mul_eCircle_eq (θ : ℝ) :
    I * eCircle θ = ((-Real.sin θ : ℝ) : ℂ) + (Real.cos θ : ℂ) * I := by
  rw [eCircle_eq_cos_add_sin, Complex.ofReal_neg]
  linear_combination (Real.sin θ : ℂ) * Complex.I_sq

private lemma fderiv_apply_eCircle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℂ →L[ℝ] E) (θ : ℝ) :
    L (eCircle θ) = Real.cos θ • L 1 + Real.sin θ • L I := by
  have h1 : eCircle θ = Real.cos θ • (1 : ℂ) + Real.sin θ • I := by
    rw [eCircle_eq_cos_add_sin, Complex.real_smul, Complex.real_smul, mul_one]
  rw [h1, map_add, map_smul, map_smul]

private lemma fderiv_apply_I_mul_eCircle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℂ →L[ℝ] E) (θ : ℝ) :
    L (I * eCircle θ) = (-Real.sin θ) • L 1 + Real.cos θ • L I := by
  have h1 : I * eCircle θ = (-Real.sin θ) • (1 : ℂ) + Real.cos θ • I := by
    rw [I_mul_eCircle_eq, Complex.real_smul, Complex.real_smul, mul_one]
  rw [h1, map_add, map_smul, map_smul]

private lemma hasDerivAt_comp_polar_r {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℂ → E} {r θ : ℝ} (hu : DifferentiableAt ℝ u (polarPt r θ)) :
    HasDerivAt (fun t : ℝ ↦ u (polarPt t θ))
      (Real.cos θ • dx u (polarPt r θ) + Real.sin θ • dy u (polarPt r θ)) r := by
  have h := hu.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_polarPt_r r θ)
  rwa [fderiv_apply_eCircle] at h

private lemma hasDerivAt_comp_polar_theta {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℂ → E} {r θ : ℝ} (hu : DifferentiableAt ℝ u (polarPt r θ)) :
    HasDerivAt (fun t : ℝ ↦ u (polarPt r t))
      (r • ((-Real.sin θ) • dx u (polarPt r θ) + Real.cos θ • dy u (polarPt r θ))) θ := by
  have h := hu.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_polarPt_theta r θ)
  have hsmul : (r : ℂ) * (I * eCircle θ) = r • (I * eCircle θ) := by rw [Complex.real_smul]
  rw [hsmul, map_smul, fderiv_apply_I_mul_eCircle] at h
  exact h

private lemma fderiv_dir_eq {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) (v w : ℂ) :
    fderiv ℝ (fun ζ ↦ fderiv ℝ u ζ w) z v = fderiv ℝ (fderiv ℝ u) z v w := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ u) z := hu.fderiv_right (by norm_num)
  have hfd := ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp z
    (h1.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ w) ∘ fderiv ℝ u) z v = _
  rw [hfd]; rfl

private lemma differentiableAt_dir {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) (w : ℂ) :
    DifferentiableAt ℝ (fun ζ ↦ fderiv ℝ u ζ w) z := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ u) z := hu.fderiv_right (by norm_num)
  exact ((ContinuousLinearMap.apply ℝ ℝ w).contDiff.contDiffAt.comp _ h1).differentiableAt
    (by norm_num)

public lemma continuousOn_polar_circleMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℂ → E} (hg : ContinuousOn g (closedBall 0 1)) :
    ContinuousOn (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * π), g (polarPt r θ)) (Icc 0 1) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg
  have hpol_mem : ∀ r ∈ Icc (0 : ℝ) 1, ∀ θ : ℝ, polarPt r θ ∈ closedBall (0 : ℂ) 1 :=
    fun r hr θ ↦ by rw [mem_closedBall_zero_iff, polarPt_norm hr.1]; exact hr.2
  have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
  have heq : EqOn (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * π), g (polarPt r θ))
      (fun r : ℝ ↦ ∫ θ in Ioc (0 : ℝ) (2 * π), g (polarPt r θ)) (Icc 0 1) :=
    fun r _ ↦ intervalIntegral.integral_of_le h2pi
  refine ContinuousOn.congr ?_ heq
  intro r hr
  refine MeasureTheory.continuousWithinAt_of_dominated
      (F := fun t θ ↦ g (polarPt t θ)) (bound := fun _ ↦ |M|) ?_ ?_ ?_ ?_
  · exact eventually_nhdsWithin_of_forall fun t ht ↦
      (hg.comp_continuous (continuous_polarPt_theta t) (hpol_mem t ht)).aestronglyMeasurable
  · exact eventually_nhdsWithin_of_forall fun t ht ↦ .of_forall fun θ ↦
      (hM (polarPt t θ) (hpol_mem t ht θ)).trans (le_abs_self M)
  · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  · refine .of_forall fun θ ↦ ?_
    have hpol_t : Continuous (fun t : ℝ ↦ polarPt t θ) :=
      Complex.continuous_ofReal.mul continuous_const
    exact (hg.comp hpol_t.continuousOn fun t ht ↦ hpol_mem t ht θ) r hr

private lemma polar_laplacian_identity {u : ℂ → ℝ} {R : ℝ} (hR : 1 < R)
    (hu : ContDiffOn ℝ 2 u (ball 0 R)) (r θ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    HasDerivAt (fun t : ℝ ↦ t * (Real.cos θ * dx u (polarPt t θ) +
        Real.sin θ * dy u (polarPt t θ)))
      (r * lap u (polarPt r θ) -
        deriv (fun s : ℝ ↦ (-Real.sin s) * dx u (polarPt r s) +
          Real.cos s * dy u (polarPt r s)) θ) r := by
  have hmem : polarPt r θ ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, polarPt_norm hr0]; linarith
  have hu2 : ContDiffAt ℝ 2 u (polarPt r θ) := hu.contDiffAt (isOpen_ball.mem_nhds hmem)
  have hdx_diff : DifferentiableAt ℝ (dx u) (polarPt r θ) := differentiableAt_dir hu2 1
  have hdy_diff : DifferentiableAt ℝ (dy u) (polarPt r θ) := differentiableAt_dir hu2 I
  have hsym : dy (dx u) (polarPt r θ) = dx (dy u) (polarPt r θ) := by
    change fderiv ℝ (fun ζ ↦ fderiv ℝ u ζ 1) (polarPt r θ) I =
      fderiv ℝ (fun ζ ↦ fderiv ℝ u ζ I) (polarPt r θ) 1
    rw [fderiv_dir_eq hu2 I 1, fderiv_dir_eq hu2 1 I]
    exact (hu2.isSymmSndFDerivAt (by norm_num)).eq I 1
  have hrad : HasDerivAt (fun t : ℝ ↦ Real.cos θ * dx u (polarPt t θ) +
      Real.sin θ * dy u (polarPt t θ))
      (Real.cos θ * (Real.cos θ * dx (dx u) (polarPt r θ) +
        Real.sin θ * dy (dx u) (polarPt r θ)) +
      Real.sin θ * (Real.cos θ * dx (dy u) (polarPt r θ) +
        Real.sin θ * dy (dy u) (polarPt r θ))) r := by
    have h1 := ((hasDerivAt_comp_polar_r hdx_diff).const_mul (Real.cos θ)).fun_add
      ((hasDerivAt_comp_polar_r hdy_diff).const_mul (Real.sin θ))
    simpa only [smul_eq_mul] using h1
  have hmul := (hasDerivAt_id r).fun_mul hrad
  have hth : HasDerivAt (fun s : ℝ ↦ (-Real.sin s) * dx u (polarPt r s) +
      Real.cos s * dy u (polarPt r s))
      ((-Real.cos θ) * dx u (polarPt r θ) + (-Real.sin θ) *
          (r * ((-Real.sin θ) * dx (dx u) (polarPt r θ) + Real.cos θ * dy (dx u) (polarPt r θ))) +
        ((-Real.sin θ) * dy u (polarPt r θ) + Real.cos θ *
          (r * ((-Real.sin θ) * dx (dy u) (polarPt r θ) +
            Real.cos θ * dy (dy u) (polarPt r θ))))) θ := by
    have h1 := (((Real.hasDerivAt_sin θ).fun_neg).fun_mul
      (hasDerivAt_comp_polar_theta hdx_diff)).fun_add
      ((Real.hasDerivAt_cos θ).fun_mul (hasDerivAt_comp_polar_theta hdy_diff))
    simpa only [smul_eq_mul] using h1
  rw [hth.deriv]
  refine hmul.congr_deriv ?_
  simp only [id_eq, one_mul, lap]
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  rw [hsym]
  linear_combination r * (dx (dx u) (polarPt r θ) + dy (dy u) (polarPt r θ)) * hsc

/-- Smooth Green–Jensen identity on the unit disc in polar coordinates, together with the radial
derivative identity `r * M'(r) = ∫_0^r t * L(t) dt`. -/
public lemma disk_green_and_mean_mono {u : ℂ → ℝ} {R : ℝ} (hR : 1 < R)
    (hu : ContDiffOn ℝ 2 u (ball 0 R)) :
    ((2 * π)⁻¹ * (∫ θ in (0 : ℝ)..(2 * π), u (eCircle θ)) - u 0 =
      (2 * π)⁻¹ * ∫ r in (0 : ℝ)..1,
        (-Real.log r) * r * ∫ θ in (0 : ℝ)..(2 * π), lap u (polarPt r θ)) ∧
    ((∀ z ∈ closedBall (0 : ℂ) 1, 0 ≤ lap u z) →
      ∀ r ∈ Icc (0 : ℝ) 1,
        ∫ θ in (0 : ℝ)..(2 * π), u (polarPt r θ) ≤
          ∫ θ in (0 : ℝ)..(2 * π), u (eCircle θ)) := by
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 R := closedBall_subset_ball hR
  have hcont_u : ContinuousOn u (closedBall 0 1) := hu.continuousOn.mono hsub
  have hcont_fd : ContinuousOn (fderiv ℝ u) (closedBall 0 1) := fun z hz ↦
    ((hu.contDiffAt (isOpen_ball.mem_nhds (hsub hz))).fderiv_right (m := (1 : ℕ))
      (by norm_num)).continuousAt.continuousWithinAt
  have hcont_dx : ContinuousOn (dx u) (closedBall 0 1) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp_continuousOn hcont_fd
  have hcont_dy : ContinuousOn (dy u) (closedBall 0 1) :=
    (ContinuousLinearMap.apply ℝ ℝ (I : ℂ)).continuous.comp_continuousOn hcont_fd
  have hcont_d2 : ∀ v w : ℂ,
      ContinuousOn (fun z ↦ fderiv ℝ (fderiv ℝ u) z v w) (closedBall 0 1) := fun v w z hz ↦ by
    have h2 : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ u)) z :=
      ((hu.contDiffAt (isOpen_ball.mem_nhds (hsub hz))).fderiv_right (m := (1 : ℕ))
        (by norm_num)).fderiv_right (m := (0 : ℕ)) (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ ℝ w).continuous.comp
      (ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℝ) v).continuous).continuousAt.comp
      h2.continuousAt |>.continuousWithinAt
  have hcont_lap : ContinuousOn (lap u) (closedBall 0 1) := by
    have hdx_eq : EqOn (dx (dx u)) (fun z ↦ fderiv ℝ (fderiv ℝ u) z 1 1) (closedBall 0 1) :=
      fun z hz ↦ fderiv_dir_eq (hu.contDiffAt (isOpen_ball.mem_nhds (hsub hz))) 1 1
    have hdy_eq : EqOn (dy (dy u)) (fun z ↦ fderiv ℝ (fderiv ℝ u) z I I) (closedBall 0 1) :=
      fun z hz ↦ fderiv_dir_eq (hu.contDiffAt (isOpen_ball.mem_nhds (hsub hz))) I I
    exact ((hcont_d2 1 1).congr hdx_eq).add ((hcont_d2 I I).congr hdy_eq)
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont_dx
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont_dy
  obtain ⟨M₃, hM₃⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont_lap
  obtain ⟨K₁₁, hK₁₁⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn (hcont_d2 1 1)
  obtain ⟨Kᵢ₁, hKᵢ₁⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn (hcont_d2 I 1)
  obtain ⟨K₁ᵢ, hK₁ᵢ⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn (hcont_d2 1 I)
  obtain ⟨Kᵢᵢ, hKᵢᵢ⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn (hcont_d2 I I)
  let M₄ : ℝ := max (max |K₁₁| |Kᵢ₁|) (max |K₁ᵢ| |Kᵢᵢ|)
  let M : ℝ → ℝ := fun r ↦ ∫ θ in (0 : ℝ)..(2 * π), u (polarPt r θ)
  let N : ℝ → ℝ := fun r ↦ ∫ θ in (0 : ℝ)..(2 * π),
    (Real.cos θ * dx u (polarPt r θ) + Real.sin θ * dy u (polarPt r θ))
  let L : ℝ → ℝ := fun r ↦ ∫ θ in (0 : ℝ)..(2 * π), lap u (polarPt r θ)
  have hpol_mem : ∀ r θ, 0 ≤ r → r ≤ 1 → polarPt r θ ∈ closedBall (0 : ℂ) 1 := fun r θ hr0 hr1 ↦ by
    rw [mem_closedBall_zero_iff, polarPt_norm hr0]; exact hr1
  have hpol_ball : ∀ r θ, 0 ≤ r → r ≤ 1 → polarPt r θ ∈ ball (0 : ℂ) R := fun r θ hr0 hr1 ↦
    hsub (hpol_mem r θ hr0 hr1)
  have hM_deriv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt M (N r) r := fun r hr ↦ by
    have hball : Ioo (0 : ℝ) 1 ∈ 𝓝 r := isOpen_Ioo.mem_nhds hr
    have hbd : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ θ : ℝ,
        ‖Real.cos θ * dx u (polarPt t θ) + Real.sin θ * dy u (polarPt t θ)‖ ≤ |M₁| + |M₂| :=
      fun t ht θ ↦ by
        have h1 := (hM₁ _ (hpol_mem t θ ht.1.le ht.2.le)).trans (le_abs_self _)
        have h2 := (hM₂ _ (hpol_mem t θ ht.1.le ht.2.le)).trans (le_abs_self _)
        calc ‖Real.cos θ * dx u (polarPt t θ) + Real.sin θ * dy u (polarPt t θ)‖
            ≤ ‖Real.cos θ * dx u (polarPt t θ)‖ + ‖Real.sin θ * dy u (polarPt t θ)‖ :=
              norm_add_le _ _
          _ ≤ 1 * |M₁| + 1 * |M₂| := by
              gcongr
              · rw [norm_mul, Real.norm_eq_abs]
                exact mul_le_mul (Real.abs_cos_le_one θ) h1 (norm_nonneg _) zero_le_one
              · rw [norm_mul, Real.norm_eq_abs]
                exact mul_le_mul (Real.abs_sin_le_one θ) h2 (norm_nonneg _) zero_le_one
          _ = |M₁| + |M₂| := by ring
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (a := 0) (b := 2 * π)
      (F := fun t θ ↦ u (polarPt t θ))
      (F' := fun t θ ↦ Real.cos θ * dx u (polarPt t θ) + Real.sin θ * dy u (polarPt t θ))
      (bound := fun _ ↦ |M₁| + |M₂|) hball
      (Eventually.mono hball fun t ht ↦
        (hcont_u.comp_continuous (continuous_polarPt_theta t)
          fun θ ↦ hpol_mem t θ ht.1.le ht.2.le).aestronglyMeasurable)
      ((hcont_u.comp_continuous (continuous_polarPt_theta r)
        fun θ ↦ hpol_mem r θ hr.1.le hr.2.le).intervalIntegrable 0 (2 * π))
      (((Real.continuous_cos.mul (hcont_dx.comp_continuous (continuous_polarPt_theta r)
          fun θ ↦ hpol_mem r θ hr.1.le hr.2.le)).add
        (Real.continuous_sin.mul (hcont_dy.comp_continuous (continuous_polarPt_theta r)
          fun θ ↦ hpol_mem r θ hr.1.le hr.2.le))).aestronglyMeasurable)
      (.of_forall fun θ _ t ht ↦ hbd t ht θ)
      intervalIntegrable_const
      (.of_forall fun θ _ t ht ↦ by
        simpa [smul_eq_mul] using hasDerivAt_comp_polar_r (r := t) (θ := θ)
          ((hu.differentiableOn (by norm_num)).differentiableAt
            (isOpen_ball.mem_nhds (hpol_ball t θ ht.1.le ht.2.le))))).2
  have hrN_deriv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t * N t) (r * L r) r := by
    intro r hr
    have hball : Ioo (0 : ℝ) 1 ∈ 𝓝 r := isOpen_Ioo.mem_nhds hr
    let G : ℝ → ℝ → ℝ := fun t θ ↦
      t * (Real.cos θ * dx u (polarPt t θ) + Real.sin θ * dy u (polarPt t θ))
    let G' : ℝ → ℝ → ℝ := fun t θ ↦
      t * lap u (polarPt t θ) -
        deriv (fun s : ℝ ↦ (-Real.sin s) * dx u (polarPt t s) +
          Real.cos s * dy u (polarPt t s)) θ
    have hG'_eq : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ θ : ℝ,
        G' t θ = (Real.cos θ * dx u (polarPt t θ) + Real.sin θ * dy u (polarPt t θ)) +
          t * (Real.cos θ * (Real.cos θ * fderiv ℝ (fderiv ℝ u) (polarPt t θ) 1 1 +
              Real.sin θ * fderiv ℝ (fderiv ℝ u) (polarPt t θ) I 1) +
            Real.sin θ * (Real.cos θ * fderiv ℝ (fderiv ℝ u) (polarPt t θ) 1 I +
              Real.sin θ * fderiv ℝ (fderiv ℝ u) (polarPt t θ) I I)) := by
      intro t ht θ
      have hu2 : ContDiffAt ℝ 2 u (polarPt t θ) :=
        hu.contDiffAt (isOpen_ball.mem_nhds (hpol_ball t θ ht.1.le ht.2.le))
      have h1 := polar_laplacian_identity hR hu t θ ht.1.le ht.2.le
      have h2 := (hasDerivAt_id t).fun_mul
        (((hasDerivAt_comp_polar_r (differentiableAt_dir hu2 1)).const_mul (Real.cos θ)).fun_add
          ((hasDerivAt_comp_polar_r (differentiableAt_dir hu2 I)).const_mul (Real.sin θ)))
      dsimp only [G']
      rw [h1.unique h2]
      simp only [id_eq, one_mul, smul_eq_mul, dx, dy, fderiv_dir_eq hu2]
    let B : ℝ := |M₁| + |M₂| + 4 * M₄
    have hG'_bd : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ θ : ℝ, ‖G' t θ‖ ≤ B := fun t ht θ ↦ by
      rw [hG'_eq t ht θ]
      have hz := hpol_mem t θ ht.1.le ht.2.le
      have h1 : |dx u (polarPt t θ)| ≤ |M₁| := by
        simpa [Real.norm_eq_abs] using (hM₁ _ hz).trans (le_abs_self _)
      have h2 : |dy u (polarPt t θ)| ≤ |M₂| := by
        simpa [Real.norm_eq_abs] using (hM₂ _ hz).trans (le_abs_self _)
      have hc : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
      have hs : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
      have h411 : |fderiv ℝ (fderiv ℝ u) (polarPt t θ) 1 1| ≤ M₄ := by
        have h := (hK₁₁ _ hz).trans (le_abs_self _)
        rw [Real.norm_eq_abs] at h
        exact h.trans ((le_max_left _ _).trans (le_max_left _ _))
      have h4I1 : |fderiv ℝ (fderiv ℝ u) (polarPt t θ) I 1| ≤ M₄ := by
        have h := (hKᵢ₁ _ hz).trans (le_abs_self _)
        rw [Real.norm_eq_abs] at h
        exact h.trans ((le_max_right _ _).trans (le_max_left _ _))
      have h41I : |fderiv ℝ (fderiv ℝ u) (polarPt t θ) 1 I| ≤ M₄ := by
        have h := (hK₁ᵢ _ hz).trans (le_abs_self _)
        rw [Real.norm_eq_abs] at h
        exact h.trans ((le_max_left _ _).trans (le_max_right _ _))
      have h4II : |fderiv ℝ (fderiv ℝ u) (polarPt t θ) I I| ≤ M₄ := by
        have h := (hKᵢᵢ _ hz).trans (le_abs_self _)
        rw [Real.norm_eq_abs] at h
        exact h.trans ((le_max_right _ _).trans (le_max_right _ _))
      have hstep : |Real.cos θ * (Real.cos θ * fderiv ℝ (fderiv ℝ u) (polarPt t θ) 1 1 +
            Real.sin θ * fderiv ℝ (fderiv ℝ u) (polarPt t θ) I 1) +
          Real.sin θ * (Real.cos θ * fderiv ℝ (fderiv ℝ u) (polarPt t θ) 1 I +
            Real.sin θ * fderiv ℝ (fderiv ℝ u) (polarPt t θ) I I)| ≤ 4 * M₄ := by
        calc _ ≤ |Real.cos θ| * (|Real.cos θ| * |fderiv ℝ (fderiv ℝ u) (polarPt t θ) 1 1| +
              |Real.sin θ| * |fderiv ℝ (fderiv ℝ u) (polarPt t θ) I 1|) +
            |Real.sin θ| * (|Real.cos θ| * |fderiv ℝ (fderiv ℝ u) (polarPt t θ) 1 I| +
              |Real.sin θ| * |fderiv ℝ (fderiv ℝ u) (polarPt t θ) I I|) := by
              refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;>
                (rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
                  (by simp only [abs_mul]; rfl)) (abs_nonneg _))
          _ ≤ 1 * (1 * M₄ + 1 * M₄) + 1 * (1 * M₄ + 1 * M₄) := by gcongr
          _ = 4 * M₄ := by ring
      rw [Real.norm_eq_abs]
      calc _ ≤ |Real.cos θ * dx u (polarPt t θ) + Real.sin θ * dy u (polarPt t θ)| +
            |t| * |Real.cos θ * (Real.cos θ * fderiv ℝ (fderiv ℝ u) (polarPt t θ) 1 1 +
                Real.sin θ * fderiv ℝ (fderiv ℝ u) (polarPt t θ) I 1) +
              Real.sin θ * (Real.cos θ * fderiv ℝ (fderiv ℝ u) (polarPt t θ) 1 I +
                Real.sin θ * fderiv ℝ (fderiv ℝ u) (polarPt t θ) I I)| :=
            (abs_add_le _ _).trans (by rw [abs_mul])
        _ ≤ (|Real.cos θ| * |dx u (polarPt t θ)| + |Real.sin θ| * |dy u (polarPt t θ)|) +
            1 * (4 * M₄) := by
            gcongr
            · exact (abs_add_le _ _).trans (by simp only [abs_mul]; rfl)
            · rw [abs_of_nonneg ht.1.le]; exact ht.2.le
        _ ≤ (1 * |M₁| + 1 * |M₂|) + 1 * (4 * M₄) := by gcongr
        _ = B := by dsimp [B]; ring
    have hG_eq : ∀ t, t * N t = ∫ θ in (0 : ℝ)..(2 * π), G t θ := fun t ↦ by
      simp [N, G, intervalIntegral.integral_const_mul]
    have hG'_cont : Continuous (fun θ : ℝ ↦ G' r θ) := by
      rw [show (fun θ ↦ G' r θ) = _ from funext (hG'_eq r hr)]
      have hpol_c := continuous_polarPt_theta r
      have hdx_c := hcont_dx.comp_continuous hpol_c fun θ ↦ hpol_mem r θ hr.1.le hr.2.le
      have hdy_c := hcont_dy.comp_continuous hpol_c fun θ ↦ hpol_mem r θ hr.1.le hr.2.le
      have h11 := (hcont_d2 1 1).comp_continuous hpol_c fun θ ↦ hpol_mem r θ hr.1.le hr.2.le
      have hI1 := (hcont_d2 I 1).comp_continuous hpol_c fun θ ↦ hpol_mem r θ hr.1.le hr.2.le
      have h1I := (hcont_d2 1 I).comp_continuous hpol_c fun θ ↦ hpol_mem r θ hr.1.le hr.2.le
      have hII := (hcont_d2 I I).comp_continuous hpol_c fun θ ↦ hpol_mem r θ hr.1.le hr.2.le
      fun_prop
    have hderiv_G : HasDerivAt (fun t : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * π), G t θ)
        (∫ θ in (0 : ℝ)..(2 * π), G' r θ) r :=
      (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (a := 0) (b := 2 * π)
        (F := G) (F' := G') (bound := fun _ ↦ B) hball
        (Eventually.mono hball fun t ht ↦
          (continuous_const.mul ((Real.continuous_cos.mul (hcont_dx.comp_continuous
            (continuous_polarPt_theta t) fun θ ↦ hpol_mem t θ ht.1.le ht.2.le)).add
            (Real.continuous_sin.mul (hcont_dy.comp_continuous (continuous_polarPt_theta t)
              fun θ ↦ hpol_mem t θ ht.1.le ht.2.le)))).aestronglyMeasurable)
        ((continuous_const.mul ((Real.continuous_cos.mul (hcont_dx.comp_continuous
          (continuous_polarPt_theta r) fun θ ↦ hpol_mem r θ hr.1.le hr.2.le)).add
          (Real.continuous_sin.mul (hcont_dy.comp_continuous (continuous_polarPt_theta r)
            fun θ ↦ hpol_mem r θ hr.1.le hr.2.le)))).intervalIntegrable 0 (2 * π))
        hG'_cont.aestronglyMeasurable
        (.of_forall fun θ _ t ht ↦ hG'_bd t ht θ)
        intervalIntegrable_const
        (.of_forall fun θ _ t ht ↦ polar_laplacian_identity hR hu t θ ht.1.le ht.2.le)).2
    have hzero : ∫ θ in (0 : ℝ)..(2 * π),
        deriv (fun s : ℝ ↦ (-Real.sin s) * dx u (polarPt r s) +
          Real.cos s * dy u (polarPt r s)) θ = 0 := by
      let φ : ℝ → ℝ := fun s ↦ (-Real.sin s) * dx u (polarPt r s) + Real.cos s * dy u (polarPt r s)
      have hφ_diff : ∀ s ∈ uIcc (0 : ℝ) (2 * π), DifferentiableAt ℝ φ s := fun s _ ↦ by
        have hu2 := hu.contDiffAt (isOpen_ball.mem_nhds (hpol_ball r s hr.1.le hr.2.le))
        exact (((Real.hasDerivAt_sin s).neg.differentiableAt).mul
          (hasDerivAt_comp_polar_theta (differentiableAt_dir hu2 1)).differentiableAt).add
          ((Real.hasDerivAt_cos s).differentiableAt.mul
            (hasDerivAt_comp_polar_theta (differentiableAt_dir hu2 I)).differentiableAt)
      have hderiv_int : IntervalIntegrable (deriv φ) volume 0 (2 * π) := by
        rw [show deriv φ = fun θ ↦ r * lap u (polarPt r θ) - G' r θ from
          funext fun θ ↦ by dsimp only [G', φ]; ring]
        exact ((continuous_const.mul (hcont_lap.comp_continuous (continuous_polarPt_theta r)
          fun θ ↦ hpol_mem r θ hr.1.le hr.2.le)).sub hG'_cont).intervalIntegrable 0 (2 * π)
      rw [intervalIntegral.integral_deriv_eq_sub hφ_diff hderiv_int]
      simp [φ, polarPt, eCircle_two_pi, Real.sin_two_pi, Real.cos_two_pi]
    have hint_eq : ∫ θ in (0 : ℝ)..(2 * π), G' r θ = r * L r := by
      have hlap_int : IntervalIntegrable (fun θ ↦ r * lap u (polarPt r θ)) volume 0 (2 * π) :=
        (continuous_const.mul (hcont_lap.comp_continuous (continuous_polarPt_theta r)
          fun θ ↦ hpol_mem r θ hr.1.le hr.2.le)).intervalIntegrable 0 (2 * π)
      have hder_int : IntervalIntegrable (fun θ ↦ deriv (fun s : ℝ ↦
          (-Real.sin s) * dx u (polarPt r s) + Real.cos s * dy u (polarPt r s)) θ)
          volume 0 (2 * π) := by
        rw [show (fun θ ↦ deriv (fun s : ℝ ↦ (-Real.sin s) * dx u (polarPt r s) +
            Real.cos s * dy u (polarPt r s)) θ) = fun θ ↦ r * lap u (polarPt r θ) - G' r θ from
          funext fun θ ↦ by dsimp only [G']; ring]
        exact hlap_int.sub (hG'_cont.intervalIntegrable 0 (2 * π))
      calc ∫ θ in (0 : ℝ)..(2 * π), G' r θ
          = (∫ θ in (0 : ℝ)..(2 * π), r * lap u (polarPt r θ)) -
              ∫ θ in (0 : ℝ)..(2 * π), deriv (fun s : ℝ ↦ (-Real.sin s) * dx u (polarPt r s) +
                Real.cos s * dy u (polarPt r s)) θ :=
            intervalIntegral.integral_sub hlap_int hder_int
        _ = r * L r := by rw [hzero, sub_zero, intervalIntegral.integral_const_mul]
    rw [funext hG_eq]; rwa [hint_eq] at hderiv_G
  have hM_cont : ContinuousOn M (Icc 0 1) := continuousOn_polar_circleMean hcont_u
  have hL_cont : ContinuousOn L (Icc 0 1) := continuousOn_polar_circleMean hcont_lap
  have hN_bd : ∀ t ∈ Icc (0 : ℝ) 1, |N t| ≤ 2 * π * (|M₁| + |M₂|) := fun t ht ↦ by
    have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
    rw [← Real.norm_eq_abs]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := |M₁| + |M₂|)
      (a := 0) (b := 2 * π) (f := fun θ ↦ Real.cos θ * dx u (polarPt t θ) +
        Real.sin θ * dy u (polarPt t θ)) fun θ _ ↦ by
          have h1 := (hM₁ _ (hpol_mem t θ ht.1 ht.2)).trans (le_abs_self _)
          have h2 := (hM₂ _ (hpol_mem t θ ht.1 ht.2)).trans (le_abs_self _)
          calc ‖Real.cos θ * dx u (polarPt t θ) + Real.sin θ * dy u (polarPt t θ)‖
              ≤ ‖Real.cos θ * dx u (polarPt t θ)‖ + ‖Real.sin θ * dy u (polarPt t θ)‖ :=
                norm_add_le _ _
            _ ≤ 1 * |M₁| + 1 * |M₂| := by
                gcongr
                · rw [norm_mul, Real.norm_eq_abs]
                  exact mul_le_mul (Real.abs_cos_le_one θ) h1 (norm_nonneg _) zero_le_one
                · rw [norm_mul, Real.norm_eq_abs]
                  exact mul_le_mul (Real.abs_sin_le_one θ) h2 (norm_nonneg _) zero_le_one
            _ = |M₁| + |M₂| := by ring
    rw [sub_zero, abs_of_nonneg h2pi] at hle
    exact hle.trans (by ring_nf; rfl)
  have hM0 : M 0 = 2 * π * u 0 := by simp [M, polarPt]
  have hM1 : M 1 = ∫ θ in (0 : ℝ)..(2 * π), u (eCircle θ) := by simp [M, polarPt]
  -- Integrability of `(-log r) * r * L r` on `[0, 1]`
  have hlogr_cont : ContinuousOn (fun r : ℝ ↦ (-Real.log r) * r * L r) (Icc 0 1) := by
    have h1 : ContinuousOn (fun r : ℝ ↦ - (r * Real.log r)) (Icc 0 1) :=
      Real.continuous_mul_log.neg.continuousOn
    refine (h1.mul hL_cont).congr fun r _ ↦ ?_
    dsimp only [Pi.mul_apply]; ring
  constructor
  · -- Part 1: Green–Jensen identity via FTC on `[ρ, r₁]` and limits `ρ → 0⁺`, `r₁ → 1⁻`
    have hftc : ∀ ρ r₁ : ℝ, 0 < ρ → ρ < r₁ → r₁ < 1 →
        (M r₁ + (-Real.log r₁) * (r₁ * N r₁)) - (M ρ + (-Real.log ρ) * (ρ * N ρ)) =
          ∫ r in ρ..r₁, (-Real.log r) * r * L r := fun ρ r₁ hρ hρr hr1 ↦ by
      have hderiv : ∀ r ∈ uIcc ρ r₁,
          HasDerivAt (fun t ↦ M t + (-Real.log t) * (t * N t)) ((-Real.log r) * r * L r) r := by
        intro r hr
        rw [uIcc_of_le hρr.le] at hr
        have hrIoo : r ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hρ hr.1, lt_of_le_of_lt hr.2 hr1⟩
        have h1 := hM_deriv r hrIoo
        have h2 := ((Real.hasDerivAt_log hrIoo.1.ne').fun_neg).fun_mul (hrN_deriv r hrIoo)
        refine (h1.fun_add h2).congr_deriv ?_
        field_simp [hrIoo.1.ne']
        ring
      have hint : IntervalIntegrable (fun r ↦ (-Real.log r) * r * L r) volume ρ r₁ :=
        (hlogr_cont.mono (by
          rw [uIcc_of_le hρr.le]; exact Icc_subset_Icc hρ.le hr1.le)).intervalIntegrable
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
    -- First let r₁ → 1⁻ for fixed ρ ∈ (0, 1)
    have hhalf : ∀ ρ ∈ Ioo (0 : ℝ) 1,
        M 1 - (M ρ + (-Real.log ρ) * (ρ * N ρ)) = ∫ r in ρ..1, (-Real.log r) * r * L r := by
      intro ρ hρ
      have h_ev : ∀ᶠ r₁ in 𝓝[<] (1 : ℝ),
          (M r₁ + (-Real.log r₁) * (r₁ * N r₁)) - (M ρ + (-Real.log ρ) * (ρ * N ρ)) =
            ∫ r in ρ..r₁, (-Real.log r) * r * L r := by
        filter_upwards [Ioo_mem_nhdsLT hρ.2] with r₁ hr₁
        exact hftc ρ r₁ hρ.1 hr₁.1 hr₁.2
      have hlim_rhs : Tendsto (fun r₁ ↦ ∫ r in ρ..r₁, (-Real.log r) * r * L r)
          (𝓝[<] (1 : ℝ)) (𝓝 (∫ r in ρ..1, (-Real.log r) * r * L r)) := by
        have hint : IntegrableOn (fun r ↦ (-Real.log r) * r * L r) (uIcc ρ 1) volume := by
          rw [uIcc_of_le hρ.2.le]
          exact (hlogr_cont.mono (Icc_subset_Icc hρ.1.le le_rfl)).integrableOn_Icc
        have hcont_prim : ContinuousOn (fun r₁ ↦ ∫ r in ρ..r₁, (-Real.log r) * r * L r)
            (uIcc ρ 1) :=
          intervalIntegral.continuousOn_primitive_interval hint
        have h1mem : (1 : ℝ) ∈ uIcc ρ 1 := by rw [uIcc_of_le hρ.2.le]; exact ⟨hρ.2.le, le_rfl⟩
        exact (hcont_prim 1 h1mem).mono_left <| nhdsWithin_le_iff.mpr <| by
          filter_upwards [Ioo_mem_nhdsLT hρ.2] with x hx
          rw [uIcc_of_le hρ.2.le]; exact ⟨hx.1.le, hx.2.le⟩
      have hlim_M : Tendsto M (𝓝[<] (1 : ℝ)) (𝓝 (M 1)) :=
        (hM_cont 1 ⟨zero_le_one, le_rfl⟩).mono_left <| nhdsWithin_le_iff.mpr <| by
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx; exact ⟨hx.1.le, hx.2.le⟩
      have hlim_term : Tendsto (fun r₁ ↦ (-Real.log r₁) * (r₁ * N r₁)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        refine squeeze_zero_norm'
          (a := fun r₁ ↦ |(-Real.log r₁) * r₁| * (2 * π * (|M₁| + |M₂|))) ?_ ?_
        · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r₁ hr₁
          rw [Real.norm_eq_abs,
            show (-Real.log r₁) * (r₁ * N r₁) = ((-Real.log r₁) * r₁) * N r₁ by ring, abs_mul]
          exact mul_le_mul_of_nonneg_left (hN_bd r₁ ⟨hr₁.1.le, hr₁.2.le⟩) (abs_nonneg _)
        · have h0 : Tendsto (fun r₁ : ℝ ↦ |(-Real.log r₁) * r₁|) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
            have := ((Real.continuousAt_log one_ne_zero).neg.mul continuousAt_id).abs
            simpa using this.tendsto.mono_left nhdsWithin_le_nhds
          simpa using h0.mul_const (2 * π * (|M₁| + |M₂|))
      have hlim_lhs : Tendsto (fun r₁ ↦ (M r₁ + (-Real.log r₁) * (r₁ * N r₁)) -
          (M ρ + (-Real.log ρ) * (ρ * N ρ))) (𝓝[<] (1 : ℝ))
          (𝓝 (M 1 - (M ρ + (-Real.log ρ) * (ρ * N ρ)))) := by
        simpa using (hlim_M.add hlim_term).sub_const _
      exact tendsto_nhds_unique (hlim_lhs.congr' h_ev) hlim_rhs
    -- Next let ρ → 0⁺
    have h_ev0 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
        M 1 - (M ρ + (-Real.log ρ) * (ρ * N ρ)) = ∫ r in ρ..1, (-Real.log r) * r * L r := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ρ hρ; exact hhalf ρ hρ
    have hlim_M0 : Tendsto M (𝓝[>] (0 : ℝ)) (𝓝 (M 0)) :=
      (hM_cont 0 ⟨le_rfl, zero_le_one⟩).mono_left <| nhdsWithin_le_iff.mpr <| by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx; exact ⟨hx.1.le, hx.2.le⟩
    have hlim_term0 : Tendsto (fun ρ ↦ (-Real.log ρ) * (ρ * N ρ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun ρ ↦ |-(ρ * Real.log ρ)| * (2 * π * (|M₁| + |M₂|))) ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ρ hρ
        rw [Real.norm_eq_abs, show (-Real.log ρ) * (ρ * N ρ) = (-(ρ * Real.log ρ)) * N ρ by ring,
          abs_mul]
        exact mul_le_mul_of_nonneg_left (hN_bd ρ ⟨hρ.1.le, hρ.2.le⟩) (abs_nonneg _)
      · have h0 : Tendsto (fun ρ : ℝ ↦ |-(ρ * Real.log ρ)|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hc : Continuous (fun ρ : ℝ ↦ |-(ρ * Real.log ρ)|) :=
            Real.continuous_mul_log.neg.abs
          simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        simpa using h0.mul_const (2 * π * (|M₁| + |M₂|))
    have hlim_rhs0 : Tendsto (fun ρ ↦ ∫ r in ρ..1, (-Real.log r) * r * L r)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ r in (0 : ℝ)..1, (-Real.log r) * r * L r)) := by
      have hint01 : IntegrableOn (fun r ↦ (-Real.log r) * r * L r) (uIcc 0 1) volume := by
        rw [uIcc_of_le zero_le_one]; exact hlogr_cont.integrableOn_Icc
      have hcont_prim : ContinuousOn (fun ρ ↦ ∫ r in ρ..1, (-Real.log r) * r * L r) (uIcc 0 1) :=
        intervalIntegral.continuousOn_primitive_interval_left hint01
      have h0mem : (0 : ℝ) ∈ uIcc 0 1 := by
        rw [uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩
      exact (hcont_prim 0 h0mem).mono_left <| nhdsWithin_le_iff.mpr <| by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
        rw [uIcc_of_le zero_le_one]; exact ⟨hx.1.le, hx.2.le⟩
    have hmain : M 1 - M 0 = ∫ r in (0 : ℝ)..1, (-Real.log r) * r * L r := by
      have hlim_lhs0 : Tendsto (fun ρ ↦ M 1 - (M ρ + (-Real.log ρ) * (ρ * N ρ)))
          (𝓝[>] (0 : ℝ)) (𝓝 (M 1 - M 0)) := by
        simpa using tendsto_const_nhds.sub (hlim_M0.add hlim_term0)
      exact tendsto_nhds_unique (hlim_lhs0.congr' h_ev0) hlim_rhs0
    have hpi : (2 * π : ℝ) ≠ 0 := by positivity
    rw [hM1, hM0] at hmain
    have hmul := congrArg (fun x ↦ (2 * π)⁻¹ * x) hmain
    rw [mul_sub, inv_mul_cancel_left₀ hpi] at hmul
    exact hmul
  · -- Part 2: Circle-mean monotonicity for subharmonic `u`
    intro hlap_nn r hr
    have hL_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ L t := fun t ht ↦
      intervalIntegral.integral_nonneg (by positivity) fun θ _ ↦
        hlap_nn (polarPt t θ) (hpol_mem t θ ht.1 ht.2)
    have hN_nn : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ N t := fun t ht ↦ by
      have hmono : MonotoneOn (fun s ↦ s * N s) (Ioo 0 1) :=
        monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
          (fun s hs ↦ (hrN_deriv s hs).continuousAt.continuousWithinAt)
          (fun s hs ↦ by
            rw [interior_Ioo] at hs
            exact (hrN_deriv s hs).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            rw [interior_Ioo] at hs
            rw [(hrN_deriv s hs).deriv]
            exact mul_nonneg hs.1.le (hL_nn s ⟨hs.1.le, hs.2.le⟩))
      have htN : 0 ≤ t * N t := by
        have hlim : Tendsto (fun s ↦ s * N s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          refine squeeze_zero_norm' (a := fun s ↦ |s| * (2 * π * (|M₁| + |M₂|))) ?_ ?_
          · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left (hN_bd s ⟨hs.1.le, hs.2.le⟩) (abs_nonneg _)
          · simpa using ((continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left
              nhdsWithin_le_nhds).mul_const (2 * π * (|M₁| + |M₂|))
        exact le_of_tendsto hlim (by
          filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
          exact hmono ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2.le)
      exact nonneg_of_mul_nonneg_right htN ht.1
    have hM_mono : MonotoneOn M (Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hM_cont
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact (hM_deriv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          rw [(hM_deriv s hs).deriv]
          exact hN_nn s hs)
    simpa [hM1] using hM_mono hr ⟨zero_le_one, le_rfl⟩ hr.2

/-- Wolff radial integration by parts on the unit disc in polar coordinates:
`∫₀¹ r ∫₀²π H(r e^{iθ}) dθ dr = ∫₀¹ (-2 log r) r ∫₀²π (H + r e^{iθ} ∂_z H)(r e^{iθ}) dθ dr`. -/
public lemma disk_wolff_ibp {H : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hH : ContDiffOn ℝ 1 H (ball 0 R)) :
    ∫ r in (0 : ℝ)..1, (r : ℂ) * ∫ θ in (0 : ℝ)..(2 * π), H (polarPt r θ) =
      ∫ r in (0 : ℝ)..1, ((-2 * Real.log r * r : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * π), (H (polarPt r θ) + polarPt r θ * dz H (polarPt r θ)) := by
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 R := closedBall_subset_ball hR
  have hcont_H : ContinuousOn H (closedBall 0 1) := hH.continuousOn.mono hsub
  have hcont_fd : ContinuousOn (fderiv ℝ H) (closedBall 0 1) := fun z hz ↦
    ((hH.contDiffAt (isOpen_ball.mem_nhds (hsub hz))).fderiv_right (m := (0 : ℕ))
      (by norm_num)).continuousAt.continuousWithinAt
  have hcont_dx : ContinuousOn (dx H) (closedBall 0 1) :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp_continuousOn hcont_fd
  have hcont_dy : ContinuousOn (dy H) (closedBall 0 1) :=
    (ContinuousLinearMap.apply ℝ ℂ (I : ℂ)).continuous.comp_continuousOn hcont_fd
  have hcont_dz : ContinuousOn (dz H) (closedBall 0 1) :=
    (hcont_dx.sub (continuousOn_const.mul hcont_dy)).div_const 2
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont_H
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont_dx
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont_dy
  have hpol_mem : ∀ r θ, 0 ≤ r → r ≤ 1 → polarPt r θ ∈ closedBall (0 : ℂ) 1 := fun r θ hr0 hr1 ↦ by
    rw [mem_closedBall_zero_iff, polarPt_norm hr0]; exact hr1
  have hpol_ball : ∀ r θ, 0 ≤ r → r ≤ 1 → polarPt r θ ∈ ball (0 : ℂ) R := fun r θ hr0 hr1 ↦
    hsub (hpol_mem r θ hr0 hr1)
  let J : ℝ → ℂ := fun r ↦ ∫ θ in (0 : ℝ)..(2 * π), H (polarPt r θ)
  let K : ℝ → ℂ := fun r ↦ ∫ θ in (0 : ℝ)..(2 * π),
    (H (polarPt r θ) + polarPt r θ * dz H (polarPt r θ))
  have hJ_cont : ContinuousOn J (Icc 0 1) := continuousOn_polar_circleMean hcont_H
  have hK_cont : ContinuousOn K (Icc 0 1) :=
    continuousOn_polar_circleMean (hcont_H.add (continuousOn_id.mul hcont_dz))
  have hr2J_deriv : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ ((t ^ 2 : ℝ) : ℂ) * J t) ((2 * r : ℂ) * K r) r := by
    intro r hr
    have hball : Ioo (0 : ℝ) 1 ∈ 𝓝 r := isOpen_Ioo.mem_nhds hr
    let F : ℝ → ℝ → ℂ := fun t θ ↦ ((t ^ 2 : ℝ) : ℂ) * H (polarPt t θ)
    let F' : ℝ → ℝ → ℂ := fun t θ ↦ (2 * (t : ℂ)) * H (polarPt t θ) +
      ((t ^ 2 : ℝ) : ℂ) * ((Real.cos θ : ℂ) * dx H (polarPt t θ) +
        (Real.sin θ : ℂ) * dy H (polarPt t θ))
    have hF_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ θ : ℝ, HasDerivAt (fun s ↦ F s θ) (F' t θ) t := by
      intro t ht θ
      have hdH : DifferentiableAt ℝ H (polarPt t θ) :=
        (hH.differentiableOn (by norm_num)).differentiableAt
          (isOpen_ball.mem_nhds (hpol_ball t θ ht.1.le ht.2.le))
      have hsq : HasDerivAt (fun s : ℝ ↦ ((s ^ 2 : ℝ) : ℂ)) (2 * (t : ℂ)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
        simpa [Function.comp_def, Complex.real_smul, Complex.ofReal_mul] using
          (Complex.ofRealCLM.hasDerivAt (x := t ^ 2)).scomp t h1
      have h1 := hsq.fun_mul (hasDerivAt_comp_polar_r (r := t) (θ := θ) hdH)
      refine h1.congr_deriv ?_
      simp only [F', Complex.real_smul]
    have hF'_bd : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ θ : ℝ, ‖F' t θ‖ ≤ 2 * |M₀| + |M₁| + |M₂| :=
      fun t ht θ ↦ by
        have hz := hpol_mem t θ ht.1.le ht.2.le
        have h0 := (hM₀ _ hz).trans (le_abs_self _)
        have h1 := (hM₁ _ hz).trans (le_abs_self _)
        have h2 := (hM₂ _ hz).trans (le_abs_self _)
        have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht.1.le]; exact ht.2.le
        have ht2 : |t ^ 2| ≤ 1 := by rw [abs_pow]; nlinarith [abs_nonneg t]
        have hcs : ‖(Real.cos θ : ℂ) * dx H (polarPt t θ) +
            (Real.sin θ : ℂ) * dy H (polarPt t θ)‖ ≤ |M₁| + |M₂| := by
          calc _ ≤ ‖(Real.cos θ : ℂ) * dx H (polarPt t θ)‖ +
                ‖(Real.sin θ : ℂ) * dy H (polarPt t θ)‖ := norm_add_le _ _
            _ ≤ 1 * |M₁| + 1 * |M₂| := by
                gcongr
                · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                  exact mul_le_mul (Real.abs_cos_le_one θ) h1 (norm_nonneg _) zero_le_one
                · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                  exact mul_le_mul (Real.abs_sin_le_one θ) h2 (norm_nonneg _) zero_le_one
            _ = |M₁| + |M₂| := by ring
        calc ‖F' t θ‖ ≤ ‖(2 * (t : ℂ)) * H (polarPt t θ)‖ +
              ‖((t ^ 2 : ℝ) : ℂ) * ((Real.cos θ : ℂ) * dx H (polarPt t θ) +
                (Real.sin θ : ℂ) * dy H (polarPt t θ))‖ := norm_add_le _ _
          _ ≤ (2 * 1) * |M₀| + 1 * (|M₁| + |M₂|) := by
              gcongr
              · rw [norm_mul, norm_mul, norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
                exact mul_le_mul (mul_le_mul_of_nonneg_left ht1 zero_le_two) h0 (norm_nonneg _)
                  (by positivity)
              · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                exact mul_le_mul ht2 hcs (norm_nonneg _) zero_le_one
          _ = 2 * |M₀| + |M₁| + |M₂| := by ring
    have hF'_cont : Continuous (fun θ ↦ F' r θ) := by
      have hpol_c := continuous_polarPt_theta r
      have hHc := hcont_H.comp_continuous hpol_c fun θ ↦ hpol_mem r θ hr.1.le hr.2.le
      have hxc := hcont_dx.comp_continuous hpol_c fun θ ↦ hpol_mem r θ hr.1.le hr.2.le
      have hyc := hcont_dy.comp_continuous hpol_c fun θ ↦ hpol_mem r θ hr.1.le hr.2.le
      exact (continuous_const.mul hHc).add (continuous_const.mul
        (((Complex.continuous_ofReal.comp Real.continuous_cos).mul hxc).add
          ((Complex.continuous_ofReal.comp Real.continuous_sin).mul hyc)))
    have hderiv_F : HasDerivAt (fun t ↦ ∫ θ in (0 : ℝ)..(2 * π), F t θ)
        (∫ θ in (0 : ℝ)..(2 * π), F' r θ) r :=
      (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (a := 0) (b := 2 * π)
        (F := F) (F' := F') (bound := fun _ ↦ 2 * |M₀| + |M₁| + |M₂|) hball
        (Eventually.mono hball fun t ht ↦
          (continuous_const.mul (hcont_H.comp_continuous (continuous_polarPt_theta t)
            fun θ ↦ hpol_mem t θ ht.1.le ht.2.le)).aestronglyMeasurable)
        ((continuous_const.mul (hcont_H.comp_continuous (continuous_polarPt_theta r)
          fun θ ↦ hpol_mem r θ hr.1.le hr.2.le)).intervalIntegrable 0 (2 * π))
        hF'_cont.aestronglyMeasurable
        (.of_forall fun θ _ t ht ↦ hF'_bd t ht θ)
        intervalIntegrable_const
        (.of_forall fun θ _ t ht ↦ hF_deriv t ht θ)).2
    have hdiff_eq : ∀ θ : ℝ,
        (2 * (r : ℂ)) * (H (polarPt r θ) + polarPt r θ * dz H (polarPt r θ)) - F' r θ =
          (-I * (r : ℂ)) * deriv (fun s ↦ H (polarPt r s)) θ := fun θ ↦ by
      have hdH : DifferentiableAt ℝ H (polarPt r θ) :=
        (hH.differentiableOn (by norm_num)).differentiableAt
          (isOpen_ball.mem_nhds (hpol_ball r θ hr.1.le hr.2.le))
      rw [(hasDerivAt_comp_polar_theta hdH).deriv]
      simp only [F', dz]
      set v₀ := H (polarPt r θ)
      set vx := dx H (polarPt r θ)
      set vy := dy H (polarPt r θ)
      simp only [polarPt, eCircle_eq_cos_add_sin, Complex.real_smul,
        Complex.ofReal_neg, Complex.ofReal_pow]
      linear_combination -((r : ℂ) ^ 2 * (Real.sin θ : ℂ) * vy) * Complex.I_sq
    have hzero : ∫ θ in (0 : ℝ)..(2 * π), deriv (fun s ↦ H (polarPt r s)) θ = 0 := by
      have hdiff : ∀ s ∈ uIcc (0 : ℝ) (2 * π), DifferentiableAt ℝ (fun t ↦ H (polarPt r t)) s :=
        fun s _ ↦ (hasDerivAt_comp_polar_theta ((hH.differentiableOn (by norm_num)).differentiableAt
          (isOpen_ball.mem_nhds (hpol_ball r s hr.1.le hr.2.le)))).differentiableAt
      have hint : IntervalIntegrable (deriv (fun s ↦ H (polarPt r s))) volume 0 (2 * π) := by
        have hpol_c := continuous_polarPt_theta r
        have hxc := hcont_dx.comp_continuous hpol_c fun θ ↦ hpol_mem r θ hr.1.le hr.2.le
        have hyc := hcont_dy.comp_continuous hpol_c fun θ ↦ hpol_mem r θ hr.1.le hr.2.le
        have heq : deriv (fun s ↦ H (polarPt r s)) = fun θ ↦
            (r : ℂ) * (((-Real.sin θ : ℝ) : ℂ) * dx H (polarPt r θ) +
              (Real.cos θ : ℂ) * dy H (polarPt r θ)) := funext fun θ ↦ by
          rw [(hasDerivAt_comp_polar_theta ((hH.differentiableOn (by norm_num)).differentiableAt
            (isOpen_ball.mem_nhds (hpol_ball r θ hr.1.le hr.2.le)))).deriv]
          simp [Complex.real_smul]; ring
        rw [heq]
        exact (continuous_const.mul
          (((Complex.continuous_ofReal.comp Real.continuous_sin.neg).mul hxc).add
            ((Complex.continuous_ofReal.comp Real.continuous_cos).mul hyc))).intervalIntegrable
          0 (2 * π)
      rw [intervalIntegral.integral_deriv_eq_sub hdiff hint]
      simp [polarPt, eCircle_two_pi]
    have hint_eq : ∫ θ in (0 : ℝ)..(2 * π), F' r θ = (2 * (r : ℂ)) * K r := by
      have hpol_c := continuous_polarPt_theta r
      have hHc := hcont_H.comp_continuous hpol_c fun θ ↦ hpol_mem r θ hr.1.le hr.2.le
      have hdzc := hcont_dz.comp_continuous hpol_c fun θ ↦ hpol_mem r θ hr.1.le hr.2.le
      have hint1 : IntervalIntegrable (fun θ ↦ (2 * (r : ℂ)) *
          (H (polarPt r θ) + polarPt r θ * dz H (polarPt r θ))) volume 0 (2 * π) :=
        (continuous_const.mul (hHc.add (hpol_c.mul hdzc))).intervalIntegrable 0 (2 * π)
      have hsub_int : ∫ θ in (0 : ℝ)..(2 * π), ((2 * (r : ℂ)) *
          (H (polarPt r θ) + polarPt r θ * dz H (polarPt r θ)) - F' r θ) = 0 := by
        simp_rw [hdiff_eq, intervalIntegral.integral_const_mul, hzero, mul_zero]
      rw [intervalIntegral.integral_sub hint1 (hF'_cont.intervalIntegrable 0 (2 * π)),
        intervalIntegral.integral_const_mul] at hsub_int
      exact (sub_eq_zero.mp hsub_int).symm
    have hF_eq : (fun t : ℝ ↦ ((t ^ 2 : ℝ) : ℂ) * J t) =
        fun t ↦ ∫ θ in (0 : ℝ)..(2 * π), F t θ := funext fun t ↦ by
      simp [J, F, intervalIntegral.integral_const_mul]
    rw [hF_eq, ← hint_eq]; exact hderiv_F
  -- Apply FTC on `[0, 1]` to `t ↦ (-log t) * t^2 * J t` (continuous, vanishes at `0` and `1`)
  let P : ℝ → ℂ := fun t ↦ ((-(t * Real.log t) : ℝ) : ℂ) * ((t : ℂ) * J t)
  have hP_cont : ContinuousOn P (Icc 0 1) :=
    (Complex.continuous_ofReal.comp Real.continuous_mul_log.neg).continuousOn.mul
      (Complex.continuous_ofReal.continuousOn.mul hJ_cont)
  have hP0 : P 0 = 0 := by simp [P]
  have hP1 : P 1 = 0 := by simp [P]
  have hP_deriv : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt P (((-2 * Real.log r * r : ℝ) : ℂ) * K r - (r : ℂ) * J r) r := fun r hr ↦ by
    have hP_eq : P =ᶠ[𝓝 r] fun t ↦ ((-Real.log t : ℝ) : ℂ) * (((t ^ 2 : ℝ) : ℂ) * J t) := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t _
      simp only [P]; push_cast; ring
    have hlog : HasDerivAt (fun t : ℝ ↦ ((-Real.log t : ℝ) : ℂ)) (((-r⁻¹ : ℝ) : ℂ)) r := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -Real.log t) (-r⁻¹) r :=
        (Real.hasDerivAt_log hr.1.ne').fun_neg
      simpa [Function.comp_def, Complex.real_smul] using
        (Complex.ofRealCLM.hasDerivAt (x := -Real.log r)).scomp r h1
    have hmul := hlog.fun_mul (hr2J_deriv r hr)
    refine (hmul.congr_of_eventuallyEq hP_eq).congr_deriv ?_
    have hrne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
    push_cast
    field_simp [hrne]
    ring
  have hint_rhs : IntervalIntegrable (fun r : ℝ ↦ ((-2 * Real.log r * r : ℝ) : ℂ) * K r)
      volume 0 1 := by
    have hc : ContinuousOn (fun r : ℝ ↦ ((-2 * Real.log r * r : ℝ) : ℂ) * K r) (Icc 0 1) := by
      have h1 : ContinuousOn (fun r : ℝ ↦ ((-2 * (r * Real.log r) : ℝ) : ℂ)) (Icc 0 1) :=
        (Complex.continuous_ofReal.comp (continuous_const.mul Real.continuous_mul_log)).continuousOn
      exact (h1.mul hK_cont).congr fun r _ ↦ by dsimp only [Pi.mul_apply]; push_cast; ring
    exact hc.intervalIntegrable_of_Icc zero_le_one
  have hint_lhs : IntervalIntegrable (fun r : ℝ ↦ (r : ℂ) * J r) volume 0 1 :=
    (Complex.continuous_ofReal.continuousOn.mul hJ_cont).intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hP_cont hP_deriv
    (hint_rhs.sub hint_lhs)
  rw [hP1, hP0, sub_self, intervalIntegral.integral_sub hint_rhs hint_lhs] at hftc
  exact (sub_eq_zero.mp hftc).symm

/-- Boundary $\bar\partial$ Green identity on the unit disc in polar coordinates:
`(2π)⁻¹ ∫₀²π e^{iθ} u(e^{iθ}) dθ = π⁻¹ ∫₀¹ r ∫₀²π (∂_z̄ u)(r e^{iθ}) dθ dr`. -/
public lemma disk_dbar_boundary {u : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hu : ContDiffOn ℝ 1 u (ball 0 R)) :
    ((2 * π : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), eCircle θ * u (eCircle θ) =
      (π : ℂ)⁻¹ * ∫ r in (0 : ℝ)..1, (r : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * π), dzbar u (polarPt r θ) := by
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 R := closedBall_subset_ball hR
  have hcont_u : ContinuousOn u (closedBall 0 1) := hu.continuousOn.mono hsub
  have hcont_fd : ContinuousOn (fderiv ℝ u) (closedBall 0 1) := fun z hz ↦
    ((hu.contDiffAt (isOpen_ball.mem_nhds (hsub hz))).fderiv_right (m := (0 : ℕ))
      (by norm_num)).continuousAt.continuousWithinAt
  have hcont_dx : ContinuousOn (dx u) (closedBall 0 1) :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp_continuousOn hcont_fd
  have hcont_dy : ContinuousOn (dy u) (closedBall 0 1) :=
    (ContinuousLinearMap.apply ℝ ℂ (I : ℂ)).continuous.comp_continuousOn hcont_fd
  have hcont_dbar : ContinuousOn (dzbar u) (closedBall 0 1) :=
    (hcont_dx.add (continuousOn_const.mul hcont_dy)).div_const 2
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont_u
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont_dx
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont_dy
  have hpol_mem : ∀ r θ, 0 ≤ r → r ≤ 1 → polarPt r θ ∈ closedBall (0 : ℂ) 1 := fun r θ hr0 hr1 ↦ by
    rw [mem_closedBall_zero_iff, polarPt_norm hr0]; exact hr1
  have hpol_ball : ∀ r θ, 0 ≤ r → r ≤ 1 → polarPt r θ ∈ ball (0 : ℂ) R := fun r θ hr0 hr1 ↦
    hsub (hpol_mem r θ hr0 hr1)
  let K : ℝ → ℂ := fun r ↦ ∫ θ in (0 : ℝ)..(2 * π), polarPt r θ * u (polarPt r θ)
  let D : ℝ → ℂ := fun r ↦ ∫ θ in (0 : ℝ)..(2 * π), dzbar u (polarPt r θ)
  have hK_cont : ContinuousOn K (Icc 0 1) :=
    continuousOn_polar_circleMean (continuousOn_id.mul hcont_u)
  have hD_cont : ContinuousOn D (Icc 0 1) := continuousOn_polar_circleMean hcont_dbar
  have hK_deriv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt K ((2 * (r : ℂ)) * D r) r := by
    intro r hr
    have hball : Ioo (0 : ℝ) 1 ∈ 𝓝 r := isOpen_Ioo.mem_nhds hr
    let F : ℝ → ℝ → ℂ := fun t θ ↦ polarPt t θ * u (polarPt t θ)
    let F' : ℝ → ℝ → ℂ := fun t θ ↦ eCircle θ * u (polarPt t θ) +
      polarPt t θ * ((Real.cos θ : ℂ) * dx u (polarPt t θ) +
        (Real.sin θ : ℂ) * dy u (polarPt t θ))
    have hF_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ θ : ℝ, HasDerivAt (fun s ↦ F s θ) (F' t θ) t := by
      intro t ht θ
      have hdu : DifferentiableAt ℝ u (polarPt t θ) :=
        (hu.differentiableOn (by norm_num)).differentiableAt
          (isOpen_ball.mem_nhds (hpol_ball t θ ht.1.le ht.2.le))
      have h1 := (hasDerivAt_polarPt_r t θ).fun_mul (hasDerivAt_comp_polar_r (r := t) (θ := θ) hdu)
      refine h1.congr_deriv ?_
      simp only [F', Complex.real_smul]
    have hF'_bd : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ θ : ℝ, ‖F' t θ‖ ≤ |M₀| + |M₁| + |M₂| := fun t ht θ ↦ by
      have hz := hpol_mem t θ ht.1.le ht.2.le
      have h0 := (hM₀ _ hz).trans (le_abs_self _)
      have h1 := (hM₁ _ hz).trans (le_abs_self _)
      have h2 := (hM₂ _ hz).trans (le_abs_self _)
      have hcs : ‖(Real.cos θ : ℂ) * dx u (polarPt t θ) +
          (Real.sin θ : ℂ) * dy u (polarPt t θ)‖ ≤ |M₁| + |M₂| := by
        calc _ ≤ ‖(Real.cos θ : ℂ) * dx u (polarPt t θ)‖ +
              ‖(Real.sin θ : ℂ) * dy u (polarPt t θ)‖ := norm_add_le _ _
          _ ≤ 1 * |M₁| + 1 * |M₂| := by
              gcongr
              · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                exact mul_le_mul (Real.abs_cos_le_one θ) h1 (norm_nonneg _) zero_le_one
              · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                exact mul_le_mul (Real.abs_sin_le_one θ) h2 (norm_nonneg _) zero_le_one
          _ = |M₁| + |M₂| := by ring
      calc ‖F' t θ‖ ≤ ‖eCircle θ * u (polarPt t θ)‖ +
            ‖polarPt t θ * ((Real.cos θ : ℂ) * dx u (polarPt t θ) +
              (Real.sin θ : ℂ) * dy u (polarPt t θ))‖ := norm_add_le _ _
        _ ≤ 1 * |M₀| + 1 * (|M₁| + |M₂|) := by
            gcongr
            · rw [norm_mul, eCircle_norm]
              exact mul_le_mul_of_nonneg_left h0 zero_le_one
            · rw [norm_mul, polarPt_norm ht.1.le]
              exact mul_le_mul ht.2.le hcs (norm_nonneg _) zero_le_one
        _ = |M₀| + |M₁| + |M₂| := by ring
    have hF'_cont : Continuous (fun θ ↦ F' r θ) := by
      have hpol_c := continuous_polarPt_theta r
      have huc := hcont_u.comp_continuous hpol_c fun θ ↦ hpol_mem r θ hr.1.le hr.2.le
      have hxc := hcont_dx.comp_continuous hpol_c fun θ ↦ hpol_mem r θ hr.1.le hr.2.le
      have hyc := hcont_dy.comp_continuous hpol_c fun θ ↦ hpol_mem r θ hr.1.le hr.2.le
      exact (continuous_eCircle.mul huc).add (hpol_c.mul
        (((Complex.continuous_ofReal.comp Real.continuous_cos).mul hxc).add
          ((Complex.continuous_ofReal.comp Real.continuous_sin).mul hyc)))
    have hderiv_F : HasDerivAt K (∫ θ in (0 : ℝ)..(2 * π), F' r θ) r :=
      (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (a := 0) (b := 2 * π)
        (F := F) (F' := F') (bound := fun _ ↦ |M₀| + |M₁| + |M₂|) hball
        (Eventually.mono hball fun t ht ↦
          ((continuous_polarPt_theta t).mul (hcont_u.comp_continuous (continuous_polarPt_theta t)
            fun θ ↦ hpol_mem t θ ht.1.le ht.2.le)).aestronglyMeasurable)
        (((continuous_polarPt_theta r).mul (hcont_u.comp_continuous (continuous_polarPt_theta r)
          fun θ ↦ hpol_mem r θ hr.1.le hr.2.le)).intervalIntegrable 0 (2 * π))
        hF'_cont.aestronglyMeasurable
        (.of_forall fun θ _ t ht ↦ hF'_bd t ht θ)
        intervalIntegrable_const
        (.of_forall fun θ _ t ht ↦ hF_deriv t ht θ)).2
    have hdiff_eq : ∀ θ : ℝ,
        (2 * (r : ℂ)) * dzbar u (polarPt r θ) - F' r θ =
          I * deriv (fun s ↦ eCircle s * u (polarPt r s)) θ := fun θ ↦ by
      have hdu : DifferentiableAt ℝ u (polarPt r θ) :=
        (hu.differentiableOn (by norm_num)).differentiableAt
          (isOpen_ball.mem_nhds (hpol_ball r θ hr.1.le hr.2.le))
      have hd := (hasDerivAt_eCircle θ).fun_mul (hasDerivAt_comp_polar_theta (r := r) (θ := θ) hdu)
      rw [hd.deriv]
      simp only [F', dzbar]
      set v₀ := u (polarPt r θ)
      set vx := dx u (polarPt r θ)
      set vy := dy u (polarPt r θ)
      simp only [polarPt, eCircle_eq_cos_add_sin, Complex.real_smul, Complex.ofReal_neg]
      have hsc : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq θ
      linear_combination (-((Real.cos θ : ℂ) + I * (Real.sin θ : ℂ)) * v₀ +
        (r : ℂ) * (Real.sin θ : ℂ) ^ 2 * vx -
        (r : ℂ) * (Real.cos θ : ℂ) * (Real.sin θ : ℂ) * vy) * Complex.I_sq -
        (r : ℂ) * (vx + I * vy) * hsc
    have hzero : ∫ θ in (0 : ℝ)..(2 * π), deriv (fun s ↦ eCircle s * u (polarPt r s)) θ = 0 := by
      have hdiff : ∀ s ∈ uIcc (0 : ℝ) (2 * π),
          DifferentiableAt ℝ (fun t ↦ eCircle t * u (polarPt r t)) s := fun s _ ↦
        ((hasDerivAt_eCircle s).fun_mul (hasDerivAt_comp_polar_theta
          ((hu.differentiableOn (by norm_num)).differentiableAt
            (isOpen_ball.mem_nhds (hpol_ball r s hr.1.le hr.2.le))))).differentiableAt
      have hint : IntervalIntegrable (deriv (fun s ↦ eCircle s * u (polarPt r s)))
          volume 0 (2 * π) := by
        have heq : deriv (fun s ↦ eCircle s * u (polarPt r s)) = fun θ ↦
            (-I) * ((2 * (r : ℂ)) * dzbar u (polarPt r θ) - F' r θ) := funext fun θ ↦ by
          rw [hdiff_eq θ]
          linear_combination deriv (fun s ↦ eCircle s * u (polarPt r s)) θ * Complex.I_sq
        rw [heq]
        have hpol_c := continuous_polarPt_theta r
        have hdc := hcont_dbar.comp_continuous hpol_c fun θ ↦ hpol_mem r θ hr.1.le hr.2.le
        exact (continuous_const.mul ((continuous_const.mul hdc).sub hF'_cont)).intervalIntegrable
          0 (2 * π)
      rw [intervalIntegral.integral_deriv_eq_sub hdiff hint]
      simp [polarPt, eCircle_two_pi]
    have hint_eq : ∫ θ in (0 : ℝ)..(2 * π), F' r θ = (2 * (r : ℂ)) * D r := by
      have hpol_c := continuous_polarPt_theta r
      have hdc := hcont_dbar.comp_continuous hpol_c fun θ ↦ hpol_mem r θ hr.1.le hr.2.le
      have hint1 : IntervalIntegrable (fun θ ↦ (2 * (r : ℂ)) * dzbar u (polarPt r θ))
          volume 0 (2 * π) := (continuous_const.mul hdc).intervalIntegrable 0 (2 * π)
      have hsub_int : ∫ θ in (0 : ℝ)..(2 * π),
          ((2 * (r : ℂ)) * dzbar u (polarPt r θ) - F' r θ) = 0 := by
        simp_rw [hdiff_eq, intervalIntegral.integral_const_mul, hzero, mul_zero]
      rw [intervalIntegral.integral_sub hint1 (hF'_cont.intervalIntegrable 0 (2 * π)),
        intervalIntegral.integral_const_mul] at hsub_int
      exact (sub_eq_zero.mp hsub_int).symm
    rwa [hint_eq] at hderiv_F
  have hint_2rD : IntervalIntegrable (fun r : ℝ ↦ (2 * (r : ℂ)) * D r) volume 0 1 :=
    ((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul
      hD_cont).intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hK_cont hK_deriv
    hint_2rD
  have hK0 : K 0 = 0 := by simp [K, polarPt]
  have hK1 : K 1 = ∫ θ in (0 : ℝ)..(2 * π), eCircle θ * u (eCircle θ) := by simp [K, polarPt]
  rw [hK1, hK0, sub_zero] at hftc
  have hmul : ∫ r in (0 : ℝ)..1, (2 * (r : ℂ)) * D r =
      2 * ∫ r in (0 : ℝ)..1, (r : ℂ) * D r := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext r; ring
  rw [hmul] at hftc
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [← hftc]; dsimp only [D]; push_cast; field_simp [hpi]

end DiskPolar

end Complex

