module

public import PaperLib.Probability.Diffusion.LangevinFokkerPlanck.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.InnerProductSpace.Laplacian.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral

/-!
# Stationary and Parabolic Uniqueness for Overdamped Langevin Fokker–Planck Equations

Elliptic uniqueness of stationary densities, parabolic $L^1(\mathbb{R}^d)$ uniqueness of classical
evolutions, stationarity-versus-constancy equivalence, and sharpness benchmarks for
$\mathcal{L}_{-\nabla\Psi, v}(p) = \nabla \cdot (p\,\nabla\Psi) + \frac{v}{2}\,\Delta p$ on
`EuclideanSpace ℝ (Fin d)` under linear gradient growth $\|\nabla\Psi(x)\| \le K(1 + \|x\|)$.

## Main declarations

* `ProbabilityTheory.langevinFokkerPlanck_mul_sq`: Fokker–Planck carré du champ identity.
* `ProbabilityTheory.eq_mul_of_langevinFokkerPlanck_eq_zero`,
  `ProbabilityTheory.eq_of_langevinFokkerPlanck_eq_zero_of_integral_eq`,
  `ProbabilityTheory.eq_gibbs_of_langevinFokkerPlanck_eq_zero`:
  proportionality, equal-mass uniqueness, and Gibbs characterization of stationary densities.
* `ProbabilityTheory.eq_zero_of_langevinFokkerPlanck_evolution_zero_init`,
  `ProbabilityTheory.eq_of_langevinFokkerPlanck_evolution`,
  `ProbabilityTheory.eq_of_langevinFokkerPlanck_evolution_of_nonneg`,
  `ProbabilityTheory.forall_eq_init_iff_langevinFokkerPlanck_init_eq_zero`:
  parabolic $L^1(\mathbb{R}^d)$ uniqueness of classical evolutions and stationarity equivalence.
* `ProbabilityTheory.exists_ne_langevinFokkerPlanck_zero_diffusivity_eq_zero`,
  `ProbabilityTheory.exists_signed_ne_zero_langevinFokkerPlanck_eq_zero`: sharpness benchmarks.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff Gradient NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Fokker–Planck Carré du Champ / Relative Quadratic Dissipation Identity -/

section CarreDuChamp

variable {d : ℕ}

private lemma differentiableAt_eucGrad_coord {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    DifferentiableAt ℝ (fun y ↦ eucGrad g y i) x := by
  rw [show (fun y ↦ eucGrad g y i) = eucPartial i g from funext fun y ↦ eucGrad_coord g y i]
  exact ((contDiff_one_eucPartial hg i).contDiffAt (x := x)).differentiableAt one_ne_zero

private lemma eucGrad_mul {u w : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) :
    eucGrad (fun y ↦ u y * w y) x = w x • eucGrad u x + u x • eucGrad w x := by
  ext i
  rw [eucGrad_coord, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    eucGrad_coord, eucGrad_coord, eucPartial_mul i hu hw]; ring

private lemma eucGrad_sq {r : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hr : DifferentiableAt ℝ r x) :
    eucGrad (fun y ↦ r y ^ 2) x = (2 * r x) • eucGrad r x := by
  rw [show (fun y ↦ r y ^ 2) = fun y ↦ r y * r y from funext fun y ↦ sq (r y),
    eucGrad_mul hr hr, ← add_smul, two_mul]

private lemma eucDiv_add {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ F y i) x)
    (hG : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ G y i) x) :
    eucDiv (fun y ↦ F y + G y) x = eucDiv F x + eucDiv G x := by
  rw [eucDiv_apply, eucDiv_apply, eucDiv_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ eucPartial_add i (hF i) (hG i)

private lemma eucLaplacian_mul {u w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 2 w) (x : EuclideanSpace ℝ (Fin d)) :
    eucLaplacian (fun y ↦ u y * w y) x =
      w x * eucLaplacian u x + 2 * ⟪eucGrad u x, eucGrad w x⟫_ℝ + u x * eucLaplacian w x := by
  have hgrad : eucGrad (fun y ↦ u y * w y) = fun y ↦ w y • eucGrad u y + u y • eucGrad w y :=
    funext fun y ↦ eucGrad_mul ((hu.contDiffAt (x := y)).differentiableAt (by norm_num))
      ((hw.contDiffAt (x := y)).differentiableAt (by norm_num))
  have hux : DifferentiableAt ℝ u x := (hu.contDiffAt (x := x)).differentiableAt (by norm_num)
  have hwx : DifferentiableAt ℝ w x := (hw.contDiffAt (x := x)).differentiableAt (by norm_num)
  rw [eucLaplacian_eq_eucDiv_eucGrad, hgrad,
    eucDiv_add (fun i ↦ hwx.mul (differentiableAt_eucGrad_coord hu x i))
      (fun i ↦ hux.mul (differentiableAt_eucGrad_coord hw x i)),
    eucDiv_smul hwx (differentiableAt_eucGrad_coord hu x),
    eucDiv_smul hux (differentiableAt_eucGrad_coord hw x),
    ← eucLaplacian_eq_eucDiv_eucGrad, ← eucLaplacian_eq_eucDiv_eucGrad,
    real_inner_comm (eucGrad w x)]; ring

private lemma eucLaplacian_sq {r : EuclideanSpace ℝ (Fin d) → ℝ}
    (hr : ContDiff ℝ 2 r) (x : EuclideanSpace ℝ (Fin d)) :
    eucLaplacian (fun y ↦ r y ^ 2) x = 2 * r x * eucLaplacian r x + 2 * ‖eucGrad r x‖ ^ 2 := by
  rw [show (fun y ↦ r y ^ 2) = fun y ↦ r y * r y from funext fun y ↦ sq (r y),
    eucLaplacian_mul hr hr x, real_inner_self_eq_norm_sq]; ring

/-- **Fokker–Planck carré du champ / relative quadratic dissipation identity.** For
$\Psi, p, r \in C^2(\mathbb{R}^d)$ and $v \in \mathbb{R}$,
$\mathcal{L}_{-\nabla\Psi, v}(p\,r^2) = 2\,r\,\mathcal{L}_{-\nabla\Psi, v}(p\,r)
  - r^2\,\mathcal{L}_{-\nabla\Psi, v}(p) + v\,p\,\|\nabla r\|^2$. -/
theorem langevinFokkerPlanck_mul_sq {Ψ p r : EuclideanSpace ℝ (Fin d) → ℝ} {v : ℝ}
    (hΨ : ContDiff ℝ 2 Ψ) (hp : ContDiff ℝ 2 p) (hr : ContDiff ℝ 2 r)
    (x : EuclideanSpace ℝ (Fin d)) :
    langevinFokkerPlanck Ψ v (fun y ↦ p y * r y ^ 2) x =
      2 * r x * langevinFokkerPlanck Ψ v (fun y ↦ p y * r y) x -
        r x ^ 2 * langevinFokkerPlanck Ψ v p x + v * p x * ‖eucGrad r x‖ ^ 2 := by
  have hpx : DifferentiableAt ℝ p x := (hp.contDiffAt (x := x)).differentiableAt (by norm_num)
  have hrx : DifferentiableAt ℝ r x := (hr.contDiffAt (x := x)).differentiableAt (by norm_num)
  have hr2 : ContDiff ℝ 2 (fun y ↦ r y ^ 2) := hr.pow 2
  have hr2x : DifferentiableAt ℝ (fun y ↦ r y ^ 2) x :=
    (hr2.contDiffAt (x := x)).differentiableAt (by norm_num)
  rw [langevinFokkerPlanck_eq_inner_add hΨ (hpx.fun_mul hr2x),
    langevinFokkerPlanck_eq_inner_add hΨ (hpx.fun_mul hrx),
    langevinFokkerPlanck_eq_inner_add hΨ hpx, eucGrad_mul hpx hr2x, eucGrad_mul hpx hrx,
    eucLaplacian_mul hp hr2 x, eucLaplacian_sq hr x, eucLaplacian_mul hp hr x, eucGrad_sq hrx]
  simp only [inner_add_left, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring

end CarreDuChamp

/-! ### 2. Elliptic Uniqueness of Stationary Densities Under Linear Gradient Growth -/

section CutoffEstimates

variable {d : ℕ}

private lemma hasCompactSupport_eucGrad {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφc : HasCompactSupport φ) : HasCompactSupport (eucGrad φ) := by
  rw [eucGrad_def]
  exact (hφc.fderiv ℝ).comp_left
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.map_zero

private lemma hasCompactSupport_eucLaplacian {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) : HasCompactSupport (eucLaplacian g) := by
  rw [funext (eucLaplacian_eq_laplacian hg)]; exact hgc.laplacian

private def cutoffWeight (Ψ χ : EuclideanSpace ℝ (Fin d) → ℝ) (v : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  |⟪eucGrad χ x, eucGrad Ψ x⟫_ℝ| + (v / 2) * |eucLaplacian χ x|

private lemma cutoffWeight_nonneg {Ψ χ : EuclideanSpace ℝ (Fin d) → ℝ} {v : ℝ}
    (hv : 0 ≤ v) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ cutoffWeight Ψ χ v x := by
  dsimp [cutoffWeight]; positivity

private lemma continuous_cutoffWeight {Ψ χ : EuclideanSpace ℝ (Fin d) → ℝ} {v : ℝ}
    (hΨ : ContDiff ℝ 1 Ψ) (hχ : ContDiff ℝ 2 χ) : Continuous (cutoffWeight Ψ χ v) :=
  (((continuous_eucGrad (hχ.of_le (by norm_num))).inner (continuous_eucGrad hΨ)).abs).add
    (continuous_const.mul (continuous_eucLaplacian hχ).abs)

private lemma hasCompactSupport_cutoffWeight {Ψ χ : EuclideanSpace ℝ (Fin d) → ℝ} {v : ℝ}
    (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ) : HasCompactSupport (cutoffWeight Ψ χ v) :=
  (((hasCompactSupport_eucGrad hχc).mono fun _ hx h0 ↦ hx (by rw [h0, inner_zero_left])).abs).add
    (HasCompactSupport.mul_left (hasCompactSupport_eucLaplacian hχ hχc).abs)

private lemma abs_langevinGenerator_le_cutoffWeight {Ψ χ : EuclideanSpace ℝ (Fin d) → ℝ} {v : ℝ}
    (hv : 0 ≤ v) (x : EuclideanSpace ℝ (Fin d)) :
    |langevinGenerator Ψ v χ x| ≤ cutoffWeight Ψ χ v x := by
  rw [langevinGenerator_apply]
  have hv2 : 0 ≤ v / 2 := by positivity
  refine (abs_add_le _ _).trans_eq ?_
  dsimp [cutoffWeight]; rw [abs_neg, real_inner_comm, abs_mul, abs_of_nonneg hv2]

private lemma cutoffWeight_eq_zero_of_eventuallyEq_const
    {Ψ χ : EuclideanSpace ℝ (Fin d) → ℝ} {v c : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hχ : ContDiff ℝ 2 χ) (h : χ =ᶠ[𝓝 x] fun _ ↦ c) : cutoffWeight Ψ χ v x = 0 := by
  have hgrad : eucGrad χ x = 0 := by
    apply ext_inner_right ℝ; intro w; rw [inner_eucGrad, h.fderiv_eq]; simp
  have hlap : eucLaplacian χ x = 0 := by
    rw [eucLaplacian_eq_laplacian hχ x, (laplacian_congr_nhds h).eq_of_nhds, laplacian_const,
      Pi.zero_apply]
  dsimp [cutoffWeight]; rw [hgrad, hlap, inner_zero_left, abs_zero, mul_zero, add_zero]

private lemma cutoffWeight_le_of_cutoff {Ψ χ : EuclideanSpace ℝ (Fin d) → ℝ} {v K C C' R : ℝ}
    (hv : 0 ≤ v) (hK : 0 ≤ K) (hC : C ≤ C') (hC0 : 0 ≤ C') (hR1 : 1 ≤ R)
    (hgrowth : ∀ y, ‖eucGrad Ψ y‖ ≤ K * (1 + ‖y‖)) (hχ : ContDiff ℝ 2 χ)
    (hχ1 : ∀ y, ‖y‖ < R → χ =ᶠ[𝓝 y] fun _ ↦ 1) (hχ0 : ∀ y, 2 * R < ‖y‖ → χ =ᶠ[𝓝 y] fun _ ↦ 0)
    (hfderiv : ∀ y, ‖fderiv ℝ χ y‖ ≤ C / R) (hlap : ∀ y, ‖Δ χ y‖ ≤ C / R ^ 2)
    (x : EuclideanSpace ℝ (Fin d)) : cutoffWeight Ψ χ v x ≤ 3 * C' * K + (v / 2) * C' := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  have hbound_nn : 0 ≤ 3 * C' * K + (v / 2) * C' := by positivity
  by_cases hx1 : ‖x‖ < R
  · rw [cutoffWeight_eq_zero_of_eventuallyEq_const hχ (hχ1 x hx1)]; exact hbound_nn
  by_cases hx2 : 2 * R < ‖x‖
  · rw [cutoffWeight_eq_zero_of_eventuallyEq_const hχ (hχ0 x hx2)]; exact hbound_nn
  push Not at hx1 hx2
  have hgrad_χ : ‖eucGrad χ x‖ ≤ C' / R := by
    rw [norm_eucGrad]; exact (hfderiv x).trans (div_le_div_of_nonneg_right hC hR0.le)
  have hgrad_Ψ : ‖eucGrad Ψ x‖ ≤ 3 * K * R :=
    (hgrowth x).trans ((by gcongr : K * (1 + ‖x‖) ≤ K * (R + 2 * R)).trans_eq (by ring))
  have hinner : |⟪eucGrad χ x, eucGrad Ψ x⟫_ℝ| ≤ 3 * C' * K :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul hgrad_χ hgrad_Ψ (norm_nonneg _)
      (by positivity)).trans_eq (by field_simp [hR0.ne']))
  have hlap_χ : |eucLaplacian χ x| ≤ C' := by
    rw [eucLaplacian_eq_laplacian hχ x, ← Real.norm_eq_abs]
    exact (hlap x).trans ((div_le_div_of_nonneg_right hC (by positivity)).trans
      (div_le_self hC0 (one_le_pow₀ hR1)))
  dsimp [cutoffWeight]; exact add_le_add hinner (mul_le_mul_of_nonneg_left hlap_χ (by positivity))

private lemma tendsto_integral_abs_mul_cutoffWeight
    {Ψ g : EuclideanSpace ℝ (Fin d) → ℝ} {χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {v C₀ : ℝ}
    (hv : 0 ≤ v) (hΨ1 : ContDiff ℝ 1 Ψ) (hg_cont : Continuous g) (hg_int : Integrable g volume)
    (hχ2 : ∀ n, ContDiff ℝ 2 (χ n))
    (hχ_one : ∀ (n : ℕ) x, ‖x‖ < (n : ℝ) + 1 → χ n =ᶠ[𝓝 x] fun _ ↦ 1)
    (hW : ∀ n x, cutoffWeight Ψ (χ n) v x ≤ C₀) :
    Tendsto (fun n : ℕ ↦ ∫ x, |g x| * cutoffWeight Ψ (χ n) v x) atTop (𝓝 0) := by
  have hmeas : ∀ n : ℕ,
      AEStronglyMeasurable (fun x ↦ |g x| * cutoffWeight Ψ (χ n) v x) volume := fun n ↦
    (hg_cont.abs.mul (continuous_cutoffWeight hΨ1 (hχ2 n))).aestronglyMeasurable
  have hle : ∀ n : ℕ, ∀ᵐ x ∂volume, ‖|g x| * cutoffWeight Ψ (χ n) v x‖ ≤ |g x| * C₀ :=
    fun n ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (cutoffWeight_nonneg hv x))]
      exact mul_le_mul_of_nonneg_left (hW n x) (abs_nonneg _)
  have hlim : ∀ᵐ x ∂volume,
      Tendsto (fun n : ℕ ↦ |g x| * cutoffWeight Ψ (χ n) v x) atTop (𝓝 0) :=
    Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' <| by
      obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [cutoffWeight_eq_zero_of_eventuallyEq_const (hχ2 n)
        (hχ_one n x (hN.trans_le ((Nat.cast_le.mpr hn).trans (by linarith)))), mul_zero]
  simpa using tendsto_integral_of_dominated_convergence (fun x ↦ |g x| * C₀)
    hmeas (hg_int.abs.mul_const C₀) hle hlim

private lemma eq_zero_of_tendsto_cutoff_integral
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {A : ℕ → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    (hχ_cont : ∀ n, Continuous (χ n)) (hχ_cpt : ∀ n, HasCompactSupport (χ n))
    (hχ_one : ∀ (n : ℕ) x, ‖x‖ < (n : ℝ) + 1 → χ n =ᶠ[𝓝 x] fun _ ↦ 1)
    (hχ_nn : ∀ n x, 0 ≤ χ n x) (hle : ∀ n, ∫ x, χ n x * f x ≤ A n)
    (hlim : Tendsto A atTop (𝓝 0)) (x₀ : EuclideanSpace ℝ (Fin d)) : f x₀ = 0 := by
  set M : ℝ := ‖x₀‖ + 1
  have hf_ball : IntegrableOn f (ball 0 M) volume :=
    (hf_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 M)).mono_set
      ball_subset_closedBall
  have hball_le : ∀ᶠ n : ℕ in atTop, ∫ x in ball 0 M, f x ≤ A n := by
    obtain ⟨N, hN⟩ := exists_nat_gt M
    filter_upwards [eventually_ge_atTop N] with n hn
    refine (?_ : ∫ x in ball 0 M, f x ≤ ∫ x, χ n x * f x).trans (hle n)
    rw [← integral_indicator measurableSet_ball]
    refine integral_mono (hf_ball.integrable_indicator measurableSet_ball)
      (((hχ_cont n).mul hf_cont).integrable_of_hasCompactSupport (hχ_cpt n).mul_right) fun x ↦ ?_
    by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) M
    · have hxR : ‖x‖ < (n : ℝ) + 1 :=
        (mem_ball_zero_iff.mp hx).trans (hN.trans_le ((Nat.cast_le.mpr hn).trans (by linarith)))
      simp [Set.indicator_of_mem hx, (hχ_one n x hxR).eq_of_nhds]
    · simp only [Set.indicator_of_notMem hx]; exact mul_nonneg (hχ_nn n x) (hf_nn x)
  have hball_zero : ∫ x in ball 0 M, f x = 0 :=
    le_antisymm (ge_of_tendsto hlim hball_le)
      (setIntegral_nonneg measurableSet_ball fun x _ ↦ hf_nn x)
  exact Measure.eqOn_open_of_ae_eq ((integral_eq_zero_iff_of_nonneg hf_nn hf_ball).mp hball_zero)
    isOpen_ball hf_cont.continuousOn continuousOn_const
    (by rw [mem_ball_zero_iff]; dsimp [M]; linarith)

end CutoffEstimates

section StationaryUniqueness

variable {d : ℕ}

/-- **Proportionality of nonnegative integrable stationary Fokker–Planck solutions.** If $v > 0$,
$\Psi \in C^2(\mathbb{R}^d)$ satisfies $\|\nabla\Psi(x)\| \le K(1 + \|x\|)$ ($K \ge 0$), and
$p_1, p_2 \in C^2(\mathbb{R}^d) \cap L^1(\mathbb{R}^d)$ are nonnegative solutions of
$\mathcal{L}_{-\nabla\Psi, v}(p_i) \equiv 0$, then
$\bigl(\int p_2\bigr)\,p_1(x) = \bigl(\int p_1\bigr)\,p_2(x)$ for all $x \in \mathbb{R}^d$. -/
theorem eq_mul_of_langevinFokkerPlanck_eq_zero
    {Ψ p₁ p₂ : EuclideanSpace ℝ (Fin d) → ℝ} {v K : ℝ}
    (hv : 0 < v) (hΨ : ContDiff ℝ 2 Ψ) (hK : 0 ≤ K)
    (hgrowth : ∀ x, ‖eucGrad Ψ x‖ ≤ K * (1 + ‖x‖))
    (hp₁ : ContDiff ℝ 2 p₁) (hp₂ : ContDiff ℝ 2 p₂)
    (hp₁_nn : ∀ x, 0 ≤ p₁ x) (hp₂_nn : ∀ x, 0 ≤ p₂ x)
    (hp₁_int : Integrable p₁ volume) (hp₂_int : Integrable p₂ volume)
    (hstat₁ : ∀ x, langevinFokkerPlanck Ψ v p₁ x = 0)
    (hstat₂ : ∀ x, langevinFokkerPlanck Ψ v p₂ x = 0) :
    ∀ x, (∫ y, p₂ y) * p₁ x = (∫ y, p₁ y) * p₂ x := by
  set p : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ p₁ x + p₂ x
  have hp : ContDiff ℝ 2 p := hp₁.add hp₂
  have hp_nn : ∀ x, 0 ≤ p x := fun x ↦ add_nonneg (hp₁_nn x) (hp₂_nn x)
  have hp_int : Integrable p volume := hp₁_int.add hp₂_int
  have hstat_p : ∀ x, langevinFokkerPlanck Ψ v p x = 0 := fun x ↦ by
    rw [langevinFokkerPlanck_add hΨ hp₁ hp₂ x, hstat₁ x, hstat₂ x, add_zero]
  by_cases hpos_ex : ∃ x₀, 0 < p x₀
  · have hp_pos : ∀ x, 0 < p x := fun x ↦
      pos_of_langevinFokkerPlanck_evolution (p := fun y _ ↦ p y) hv zero_lt_one hΨ
        (hp.continuous.comp continuous_fst).continuousOn (fun _ _ ↦ hp)
        (fun y t _ ↦ by rw [hstat_p y]; exact hasDerivWithinAt_const t (Icc 0 1) (p y))
        (fun y _ _ ↦ hp_nn y) hpos_ex x 1 ⟨zero_lt_one, le_rfl⟩
    set r : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ p₁ x / p x
    have hr : ContDiff ℝ 2 r := hp₁.div hp fun x ↦ (hp_pos x).ne'
    have hr_nn : ∀ x, 0 ≤ r x := fun x ↦ div_nonneg (hp₁_nn x) (hp_pos x).le
    have hr_le : ∀ x, r x ≤ 1 := fun x ↦
      (div_le_one (hp_pos x)).mpr (by dsimp [p]; linarith [hp₂_nn x])
    have hpr : (fun y ↦ p y * r y) = p₁ := funext fun y ↦ mul_div_cancel₀ (p₁ y) (hp_pos y).ne'
    set g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ p x * r x ^ 2
    have hg : ContDiff ℝ 2 g := hp.mul (hr.pow 2)
    have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ mul_nonneg (hp_pos x).le (sq_nonneg _)
    have hg_le : ∀ x, g x ≤ p x := fun x ↦ by
      have hr2 : r x ^ 2 ≤ 1 := by nlinarith [hr_nn x, hr_le x]
      nlinarith [hp_pos x]
    have hfp_g : ∀ x, langevinFokkerPlanck Ψ v g x = v * p x * ‖eucGrad r x‖ ^ 2 := fun x ↦ by
      have h := langevinFokkerPlanck_mul_sq (v := v) hΨ hp hr x
      change langevinFokkerPlanck Ψ v g x = _ at h; rw [hpr, hstat₁ x, hstat_p x] at h; linarith
    obtain ⟨C, hcutoff⟩ :=
      TauCeti.exists_forall_contDiff_cutoff_ball_norm_laplacian_le (E := EuclideanSpace ℝ (Fin d))
    set C' : ℝ := max C 0
    choose χ hχ_smooth hχ_cpt hχ_one hχ_zero hχ_fderiv hχ_lap hχ_Icc using
      fun n : ℕ ↦ hcutoff ((n : ℝ) + 1) (by positivity)
    have hχ2 : ∀ n, ContDiff ℝ 2 (χ n) := fun n ↦ (hχ_smooth n).of_le (by simp)
    have hW_le : ∀ n x, cutoffWeight Ψ (χ n) v x ≤ 3 * C' * K + (v / 2) * C' := fun n x ↦
      cutoffWeight_le_of_cutoff hv.le hK (le_max_left C 0) (le_max_right C 0)
        (by linarith [Nat.cast_nonneg (α := ℝ) n]) hgrowth (hχ2 n)
        (hχ_one n) (hχ_zero n) (hχ_fderiv n) (hχ_lap n) x
    set q : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ v * p x * ‖eucGrad r x‖ ^ 2
    have hq_cont : Continuous q := (continuous_const.mul hp.continuous).mul
      ((continuous_eucGrad (hr.of_le (by norm_num))).norm.pow 2)
    have hq_le : ∀ n : ℕ, ∫ x, χ n x * q x ≤ ∫ x, |p x| * cutoffWeight Ψ (χ n) v x := fun n ↦ by
      have hibp : ∫ x, χ n x * q x = ∫ x, langevinGenerator Ψ v (χ n) x * g x := by
        simpa only [hfp_g, q] using
          (integral_langevinGenerator_mul_eq_integral_mul_langevinFokkerPlanck (v := v) hΨ hg
            (hχ2 n) (hχ_cpt n)).symm
      have hint_W : Integrable (fun x ↦ |p x| * cutoffWeight Ψ (χ n) v x) volume :=
        (hp.continuous.abs.mul (continuous_cutoffWeight (hΨ.of_le (by norm_num))
          (hχ2 n))).integrable_of_hasCompactSupport
          (hasCompactSupport_cutoffWeight (hχ2 n) (hχ_cpt n)).mul_left
      have hpt : ∀ x, ‖langevinGenerator Ψ v (χ n) x * g x‖ ≤
          |p x| * cutoffWeight Ψ (χ n) v x := fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn x), abs_of_nonneg (hp_nn x), mul_comm]
        exact mul_le_mul (hg_le x) (abs_langevinGenerator_le_cutoffWeight hv.le x) (abs_nonneg _)
          (hp_nn x)
      rw [hibp]
      exact integral_mono (hint_W.mono' (((continuous_langevinGenerator (hΨ.of_le (by norm_num))
        (hχ2 n)).mul hg.continuous).aestronglyMeasurable) (Eventually.of_forall hpt)) hint_W
        fun x ↦ (le_abs_self _).trans (hpt x)
    have htendsto := tendsto_integral_abs_mul_cutoffWeight hv.le (hΨ.of_le (by norm_num))
      hp.continuous hp_int hχ2 hχ_one hW_le
    have hgrad_r_zero : ∀ x₀, eucGrad r x₀ = 0 := fun x₀ ↦ by
      have hqx₀ : q x₀ = 0 := eq_zero_of_tendsto_cutoff_integral hq_cont
        (fun x ↦ by dsimp [q]; positivity [hp_nn x]) (fun n ↦ (hχ_smooth n).continuous) hχ_cpt
        hχ_one (fun n x ↦ (hχ_Icc n x).1) hq_le htendsto x₀
      dsimp [q] at hqx₀
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp hqx₀).resolve_left (mul_pos hv (hp_pos x₀)).ne'))
    have hr_const : ∀ x, r x = r 0 := fun x ↦
      is_const_of_fderiv_eq_zero (hr.differentiable (by norm_num))
        (fun y ↦ by ext w; rw [← inner_eucGrad, hgrad_r_zero y, inner_zero_left, zero_apply]) x 0
    have hp₁_eq : p₁ = fun y ↦ r 0 * p y := by
      ext y; rw [← congrFun hpr y, hr_const y, mul_comm]
    have hp₂_eq : p₂ = fun y ↦ (1 - r 0) * p y := by
      ext y; have hy : p₁ y = r 0 * p y := congrFun hp₁_eq y; dsimp [p] at hy ⊢; linarith
    intro x; rw [hp₁_eq, hp₂_eq, integral_const_mul, integral_const_mul]; ring
  · push Not at hpos_ex
    have hp₁_zero : p₁ = fun _ ↦ 0 := funext fun x ↦
      le_antisymm (by have hp0 := hpos_ex x; dsimp [p] at hp0; linarith [hp₂_nn x]) (hp₁_nn x)
    have hp₂_zero : p₂ = fun _ ↦ 0 := funext fun x ↦
      le_antisymm (by have hp0 := hpos_ex x; dsimp [p] at hp0; linarith [hp₁_nn x]) (hp₂_nn x)
    intro x; simp [hp₁_zero, hp₂_zero]

/-- **Uniqueness of stationary Fokker–Planck solutions with prescribed total mass.** If $v > 0$,
$\Psi \in C^2(\mathbb{R}^d)$ satisfies $\|\nabla\Psi(x)\| \le K(1 + \|x\|)$ ($K \ge 0$), and
$p_1, p_2 \in C^2(\mathbb{R}^d) \cap L^1(\mathbb{R}^d)$ are nonnegative solutions of
$\mathcal{L}_{-\nabla\Psi, v}(p_i) \equiv 0$ with $\int p_1 = \int p_2$, then $p_1 = p_2$. -/
theorem eq_of_langevinFokkerPlanck_eq_zero_of_integral_eq
    {Ψ p₁ p₂ : EuclideanSpace ℝ (Fin d) → ℝ} {v K : ℝ}
    (hv : 0 < v) (hΨ : ContDiff ℝ 2 Ψ) (hK : 0 ≤ K)
    (hgrowth : ∀ x, ‖eucGrad Ψ x‖ ≤ K * (1 + ‖x‖))
    (hp₁ : ContDiff ℝ 2 p₁) (hp₂ : ContDiff ℝ 2 p₂)
    (hp₁_nn : ∀ x, 0 ≤ p₁ x) (hp₂_nn : ∀ x, 0 ≤ p₂ x)
    (hp₁_int : Integrable p₁ volume) (hp₂_int : Integrable p₂ volume)
    (hstat₁ : ∀ x, langevinFokkerPlanck Ψ v p₁ x = 0)
    (hstat₂ : ∀ x, langevinFokkerPlanck Ψ v p₂ x = 0)
    (hmass : ∫ y, p₁ y = ∫ y, p₂ y) : ∀ x, p₁ x = p₂ x := by
  by_cases hI : ∫ y, p₁ y = 0
  · have hae₁ : p₁ =ᵐ[volume.restrict Set.univ] 0 := by
      rw [Measure.restrict_univ]; exact (integral_eq_zero_iff_of_nonneg hp₁_nn hp₁_int).mp hI
    have hae₂ : p₂ =ᵐ[volume.restrict Set.univ] 0 := by
      rw [Measure.restrict_univ]
      exact (integral_eq_zero_iff_of_nonneg hp₂_nn hp₂_int).mp (hmass.symm.trans hI)
    exact fun x ↦ (Measure.eqOn_open_of_ae_eq hae₁ isOpen_univ hp₁.continuous.continuousOn
      continuousOn_const (mem_univ x)).trans
      (Measure.eqOn_open_of_ae_eq hae₂ isOpen_univ hp₂.continuous.continuousOn
        continuousOn_const (mem_univ x)).symm
  · have hprop := eq_mul_of_langevinFokkerPlanck_eq_zero hv hΨ hK hgrowth hp₁ hp₂ hp₁_nn hp₂_nn
      hp₁_int hp₂_int hstat₁ hstat₂
    exact fun x ↦ mul_left_cancel₀ hI (by have hx := hprop x; rwa [← hmass] at hx)

/-- **Gibbs uniqueness of stationary probability densities.** If $v > 0$,
$\Psi \in C^2(\mathbb{R}^d)$ satisfies $\|\nabla\Psi(x)\| \le K(1 + \|x\|)$ ($K \ge 0$) with
$e^{-2\Psi/v} \in L^1(\mathbb{R}^d)$, and $p \in C^2(\mathbb{R}^d) \cap L^1(\mathbb{R}^d)$ is a
nonnegative probability density ($\int p = 1$) solving $\mathcal{L}_{-\nabla\Psi, v}(p) \equiv 0$,
then $p(x) = \bigl(\int e^{-2\Psi/v}\bigr)^{-1} e^{-2\Psi(x)/v}$ for all $x \in \mathbb{R}^d$. -/
theorem eq_gibbs_of_langevinFokkerPlanck_eq_zero
    {Ψ p : EuclideanSpace ℝ (Fin d) → ℝ} {v K : ℝ}
    (hv : 0 < v) (hΨ : ContDiff ℝ 2 Ψ) (hK : 0 ≤ K)
    (hgrowth : ∀ x, ‖eucGrad Ψ x‖ ≤ K * (1 + ‖x‖))
    (hZ_int : Integrable (fun x ↦ Real.exp (-2 * Ψ x / v)) volume)
    (hp : ContDiff ℝ 2 p) (hp_nn : ∀ x, 0 ≤ p x) (hp_int : Integrable p volume)
    (hp_mass : ∫ x, p x = 1) (hstat : ∀ x, langevinFokkerPlanck Ψ v p x = 0) :
    ∀ x, p x = (∫ y, Real.exp (-2 * Ψ y / v))⁻¹ * Real.exp (-2 * Ψ x / v) := by
  set w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (-2 * Ψ x / v)
  set Z : ℝ := ∫ y, w y
  have hw_cont : Continuous w :=
    Real.continuous_exp.comp ((continuous_const.mul hΨ.continuous).div_const v)
  have hw_nn : ∀ x, 0 ≤ w x := fun x ↦ (Real.exp_pos _).le
  have hZ_pos : 0 < Z := by
    rcases eq_or_lt_of_le (integral_nonneg (Pi.le_def.mpr hw_nn)) with hZ0 | hpos
    · exfalso
      have hae : w =ᵐ[volume.restrict Set.univ] 0 := by
        rw [Measure.restrict_univ]; exact (integral_eq_zero_iff_of_nonneg hw_nn hZ_int).mp hZ0.symm
      exact (Real.exp_pos (-2 * Ψ 0 / v)).ne'
        (Measure.eqOn_open_of_ae_eq hae isOpen_univ hw_cont.continuousOn continuousOn_const
          (mem_univ 0))
    · exact hpos
  set p_gibbs : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Z⁻¹ * w x
  have hgibbs_cd : ContDiff ℝ 2 p_gibbs :=
    contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_const.mul hΨ).div_const v))
  have hgibbs_mass : ∫ y, p y = ∫ y, p_gibbs y := by
    rw [hp_mass, show (∫ y, p_gibbs y) = Z⁻¹ * Z from integral_const_mul Z⁻¹ w,
      inv_mul_cancel₀ hZ_pos.ne']
  exact eq_of_langevinFokkerPlanck_eq_zero_of_integral_eq hv hΨ hK hgrowth hp hgibbs_cd hp_nn
    (fun x ↦ mul_nonneg (inv_nonneg.mpr hZ_pos.le) (hw_nn x)) hp_int (hZ_int.const_mul Z⁻¹)
    hstat (langevinFokkerPlanck_gibbs_eq_zero hv.ne' hΨ Z⁻¹) hgibbs_mass

end StationaryUniqueness

/-! ### 3. Parabolic $L^1(\mathbb{R}^d)$ Uniqueness of Classical Fokker–Planck Evolutions -/

section ParabolicUniqueness

variable {d : ℕ}

private def katoSqrt (ε s : ℝ) : ℝ := √(s ^ 2 + ε ^ 2) - ε

private def katoSign (ε s : ℝ) : ℝ := s / √(s ^ 2 + ε ^ 2)

private lemma kato_denom_pos {ε : ℝ} (hε : 0 < ε) (s : ℝ) : 0 < √(s ^ 2 + ε ^ 2) :=
  Real.sqrt_pos.mpr (by positivity)

private lemma eps_le_kato_denom (ε s : ℝ) : ε ≤ √(s ^ 2 + ε ^ 2) :=
  Real.le_sqrt_of_sq_le (by linarith [sq_nonneg s])

private lemma katoSqrt_zero {ε : ℝ} (hε : 0 < ε) : katoSqrt ε 0 = 0 := by
  dsimp [katoSqrt]; rw [sq, zero_mul, zero_add, Real.sqrt_sq hε.le, sub_self]

private lemma katoSqrt_nonneg (ε s : ℝ) : 0 ≤ katoSqrt ε s :=
  sub_nonneg.mpr (eps_le_kato_denom ε s)

private lemma katoSqrt_le_abs {ε : ℝ} (hε : 0 < ε) (s : ℝ) : katoSqrt ε s ≤ |s| := by
  dsimp [katoSqrt]
  linarith [Real.sqrt_le_iff.mpr ⟨by positivity,
    show s ^ 2 + ε ^ 2 ≤ (|s| + ε) ^ 2 by rw [add_sq, sq_abs]; nlinarith [abs_nonneg s]⟩]

private lemma abs_sub_le_katoSqrt (ε s : ℝ) : |s| - ε ≤ katoSqrt ε s := by
  dsimp [katoSqrt]
  have habs : |s| ≤ √(s ^ 2 + ε ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  linarith

private lemma mul_katoSign_sub_katoSqrt_bounds {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    0 ≤ s * katoSign ε s - katoSqrt ε s ∧ s * katoSign ε s - katoSqrt ε s ≤ ε := by
  set D : ℝ := √(s ^ 2 + ε ^ 2)
  have hD_pos : 0 < D := kato_denom_pos hε s
  have hD_sq : D ^ 2 = s ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hid : s * katoSign ε s - katoSqrt ε s = ε - ε ^ 2 / D := by
    change s * (s / D) - (D - ε) = ε - ε ^ 2 / D; field_simp [hD_pos.ne']; nlinarith [hD_sq]
  rw [hid]
  have hdiv_pos : 0 < ε ^ 2 / D := by positivity
  have hdiv_le : ε ^ 2 / D ≤ ε := by
    rw [div_le_iff₀ hD_pos, sq]; exact mul_le_mul_of_nonneg_left (eps_le_kato_denom ε s) hε.le
  exact ⟨by linarith, by linarith⟩

private lemma hasDerivAt_kato_denom {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ √(r ^ 2 + ε ^ 2)) (katoSign ε s) s := by
  have hquad : HasDerivAt (fun r : ℝ ↦ r ^ 2 + ε ^ 2) (2 * s) s := by
    simpa using ((hasDerivAt_id s).pow 2).add_const (ε ^ 2)
  refine (hquad.sqrt (by positivity : s ^ 2 + ε ^ 2 ≠ 0)).congr_deriv ?_
  dsimp [katoSign]; field_simp [(kato_denom_pos hε s).ne']

private lemma hasDerivAt_katoSqrt {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (katoSqrt ε) (katoSign ε s) s :=
  (hasDerivAt_kato_denom hε s).sub_const ε

private lemma hasDerivAt_katoSign {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (katoSign ε) (ε ^ 2 / ((s ^ 2 + ε ^ 2) * √(s ^ 2 + ε ^ 2))) s := by
  set D : ℝ := √(s ^ 2 + ε ^ 2)
  have hD_pos : 0 < D := kato_denom_pos hε s
  have hD_sq : D ^ 2 = s ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  refine ((hasDerivAt_id s).div (hasDerivAt_kato_denom hε s) hD_pos.ne').congr_deriv ?_
  change (1 * D - s * (s / D)) / D ^ 2 = ε ^ 2 / ((s ^ 2 + ε ^ 2) * D)
  field_simp [hD_pos.ne', (by positivity : s ^ 2 + ε ^ 2 ≠ 0)]; nlinarith [hD_sq]

private lemma contDiff_one_katoSqrt {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 1 (katoSqrt ε) :=
  (((contDiff_id.pow 2).add contDiff_const).sqrt fun _ ↦ by positivity).sub contDiff_const

private lemma contDiff_one_katoSign {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 1 (katoSign ε) :=
  contDiff_id.div (((contDiff_id.pow 2).add contDiff_const).sqrt fun _ ↦ by positivity)
    fun s ↦ (kato_denom_pos hε s).ne'

private lemma integral_eucDiv_eq_zero_of_hasCompactSupport
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ∀ i : Fin d, ContDiff ℝ 1 (fun x ↦ F x i))
    (hFc : ∀ i : Fin d, HasCompactSupport (fun x ↦ F x i)) : ∫ x, eucDiv F x = 0 := by
  simp_rw [eucDiv_apply]
  rw [integral_finsetSum _ fun i _ ↦ ?_]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp_rw [eucPartial_apply]
    exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hF i) (hFc i)
      (EuclideanSpace.single i 1)
  · rw [eucPartial_def]
    exact TauCeti.integrable_fderiv_apply_of_hasCompactSupport (hF i) (hFc i)
      (EuclideanSpace.single i 1)

private lemma integral_mul_eucLaplacian_eq_neg_integral_inner_eucGrad
    {φ g : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ) (hg : ContDiff ℝ 2 g)
    (hsupp : HasCompactSupport φ ∨ HasCompactSupport g) :
    ∫ x, φ x * eucLaplacian g x = -∫ x, ⟪eucGrad φ x, eucGrad g x⟫_ℝ := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hdiv : ∫ x, eucDiv (fun y ↦ φ y • eucGrad g y) x = 0 := by
    refine integral_eucDiv_eq_zero_of_hasCompactSupport (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [show (fun x ↦ (φ x • eucGrad g x) i) = fun x ↦ φ x * eucPartial i g x from
        funext fun x ↦ by simp only [PiLp.smul_apply, smul_eq_mul, eucGrad_coord]]
      exact hφ.mul (contDiff_one_eucPartial hg i)
    · rw [show (fun x ↦ (φ x • eucGrad g x) i) =
          fun x ↦ φ x * fderiv ℝ g x (EuclideanSpace.single i 1) from
        funext fun x ↦ by simp only [PiLp.smul_apply, smul_eq_mul, eucGrad_coord, eucPartial_apply]]
      exact hsupp.elim (fun h ↦ h.mul_right)
        (fun h ↦ (h.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)).mul_left)
  have hpt : (fun x ↦ eucDiv (fun y ↦ φ y • eucGrad g y) x) =
      fun x ↦ ⟪eucGrad φ x, eucGrad g x⟫_ℝ + φ x * eucLaplacian g x := by
    ext x; rw [eucDiv_smul ((hφ.contDiffAt (x := x)).differentiableAt one_ne_zero)
      (differentiableAt_eucGrad_coord hg x), ← eucLaplacian_eq_eucDiv_eucGrad]
  have hi1 : Integrable (fun x ↦ ⟪eucGrad φ x, eucGrad g x⟫_ℝ) volume :=
    ((continuous_eucGrad hφ).inner (continuous_eucGrad hg1)).integrable_of_hasCompactSupport
      (hsupp.elim
        (fun h ↦ (hasCompactSupport_eucGrad h).mono fun _ hx h0 ↦
          hx (by dsimp only; rw [h0, inner_zero_left]))
        (fun h ↦ (hasCompactSupport_eucGrad h).mono fun _ hx h0 ↦
          hx (by dsimp only; rw [h0, inner_zero_right])))
  have hi2 : Integrable (fun x ↦ φ x * eucLaplacian g x) volume :=
    (hφ.continuous.mul (continuous_eucLaplacian hg)).integrable_of_hasCompactSupport
      (hsupp.elim (fun h ↦ h.mul_right) (fun h ↦ (hasCompactSupport_eucLaplacian hg h).mul_left))
  rw [hpt, integral_add hi1 hi2] at hdiv; linarith

private lemma integrable_mul_of_cpt_left {φ g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hg : Continuous g) :
    Integrable (fun x ↦ φ x * g x) volume :=
  (hφ.mul hg).integrable_of_hasCompactSupport hφc.mul_right

private lemma integrable_fun_add {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x + g x) μ :=
  (hf.add hg).congr (Eventually.of_forall fun _ ↦ Pi.add_apply _ _ _)

private lemma integrable_fun_neg {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Integrable f μ) : Integrable (fun x ↦ -f x) μ :=
  hf.neg.congr (Eventually.of_forall fun _ ↦ Pi.neg_apply _ _)

private lemma integral_katoSign_mul_langevinFokkerPlanck_le
    {Ψ w χ : EuclideanSpace ℝ (Fin d) → ℝ} {v ε : ℝ}
    (hv : 0 ≤ v) (hε : 0 < ε) (hΨ : ContDiff ℝ 2 Ψ) (hw : ContDiff ℝ 2 w)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχ_nn : ∀ x, 0 ≤ χ x) :
    ∫ x, χ x * katoSign ε (w x) * langevinFokkerPlanck Ψ v w x ≤
      (∫ x, |w x| * cutoffWeight Ψ χ v x) + ε * ∫ x, χ x * |eucLaplacian Ψ x| := by
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hΨ1 : ContDiff ℝ 1 Ψ := hΨ.of_le (by norm_num)
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hSw1 : ContDiff ℝ 1 (fun x ↦ katoSqrt ε (w x)) := (contDiff_one_katoSqrt hε).comp hw1
  have hσw1 : ContDiff ℝ 1 (fun x ↦ katoSign ε (w x)) := (contDiff_one_katoSign hε).comp hw1
  have hgrad_χ_cs := hasCompactSupport_eucGrad hχc
  have hgreen1 := integral_mul_eucLaplacian_eq_neg_integral_inner_eucGrad
    (hχ1.mul hSw1) hΨ (Or.inl hχc.mul_right)
  have hg1_rhs : (fun x ↦ ⟪eucGrad (fun y ↦ χ y * katoSqrt ε (w y)) x, eucGrad Ψ x⟫_ℝ) =
      fun x ↦ katoSqrt ε (w x) * ⟪eucGrad χ x, eucGrad Ψ x⟫_ℝ +
        χ x * (katoSign ε (w x) * ⟪eucGrad w x, eucGrad Ψ x⟫_ℝ) := by
    ext x
    have hχx := (hχ1.contDiffAt (x := x)).differentiableAt one_ne_zero
    have hwx := (hw1.contDiffAt (x := x)).differentiableAt one_ne_zero
    have hSx := hasDerivAt_katoSqrt hε (w x)
    have hSwx : DifferentiableAt ℝ (fun y ↦ katoSqrt ε (w y)) x := hSx.differentiableAt.comp x hwx
    rw [eucGrad_mul hχx hSwx, eucGrad_comp_scalar hSx.differentiableAt hwx, hSx.deriv]
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
  have hi_d1 : Integrable (fun x ↦ katoSqrt ε (w x) * ⟪eucGrad χ x, eucGrad Ψ x⟫_ℝ) volume :=
    (hSw1.continuous.mul ((continuous_eucGrad hχ1).inner
      (continuous_eucGrad hΨ1))).integrable_of_hasCompactSupport
      ((hgrad_χ_cs.mono fun _ hx h0 ↦ hx (by rw [h0, inner_zero_left])).mul_left)
  have hi_d2 : Integrable
      (fun x ↦ χ x * (katoSign ε (w x) * ⟪eucGrad w x, eucGrad Ψ x⟫_ℝ)) volume :=
    integrable_mul_of_cpt_left hχ.continuous hχc
      (hσw1.continuous.fun_mul ((continuous_eucGrad hw1).inner (continuous_eucGrad hΨ1)))
  have hi_d3 : Integrable (fun x ↦ χ x * (w x * katoSign ε (w x) * eucLaplacian Ψ x)) volume :=
    integrable_mul_of_cpt_left hχ.continuous hχc
      ((hw.continuous.fun_mul hσw1.continuous).fun_mul (continuous_eucLaplacian hΨ))
  have hi_d4 : Integrable (fun x ↦ χ x * (katoSqrt ε (w x) * eucLaplacian Ψ x)) volume :=
    integrable_mul_of_cpt_left hχ.continuous hχc
      (hSw1.continuous.fun_mul (continuous_eucLaplacian hΨ))
  have hgreen1' : (∫ x, χ x * (katoSqrt ε (w x) * eucLaplacian Ψ x)) =
      -((∫ x, katoSqrt ε (w x) * ⟪eucGrad χ x, eucGrad Ψ x⟫_ℝ) +
        ∫ x, χ x * (katoSign ε (w x) * ⟪eucGrad w x, eucGrad Ψ x⟫_ℝ)) := by
    rw [show (fun x ↦ (χ x * katoSqrt ε (w x)) * eucLaplacian Ψ x) =
      fun x ↦ χ x * (katoSqrt ε (w x) * eucLaplacian Ψ x) from funext fun _ ↦ mul_assoc _ _ _,
      hg1_rhs, integral_add hi_d1 hi_d2] at hgreen1
    exact hgreen1
  have hgreen2 := integral_mul_eucLaplacian_eq_neg_integral_inner_eucGrad
    (hχ1.mul hσw1) hw (Or.inl hχc.mul_right)
  have hgreen3 := integral_mul_eucLaplacian_eq_neg_integral_inner_eucGrad hSw1 hχ2 (Or.inr hχc)
  set diss : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    χ x * ((ε ^ 2 / ((w x ^ 2 + ε ^ 2) * √(w x ^ 2 + ε ^ 2))) * ‖eucGrad w x‖ ^ 2)
  have hg2_rhs : (fun x ↦ ⟪eucGrad (fun y ↦ χ y * katoSign ε (w y)) x, eucGrad w x⟫_ℝ) =
      fun x ↦ katoSign ε (w x) * ⟪eucGrad χ x, eucGrad w x⟫_ℝ + diss x := by
    ext x
    have hχx := (hχ1.contDiffAt (x := x)).differentiableAt one_ne_zero
    have hwx := (hw1.contDiffAt (x := x)).differentiableAt one_ne_zero
    have hσx := hasDerivAt_katoSign hε (w x)
    have hσwx : DifferentiableAt ℝ (fun y ↦ katoSign ε (w y)) x := hσx.differentiableAt.comp x hwx
    rw [eucGrad_mul hχx hσwx, eucGrad_comp_scalar hσx.differentiableAt hwx, hσx.deriv]
    simp only [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
    rfl
  have hg3_rhs : (fun x ↦ ⟪eucGrad (fun y ↦ katoSqrt ε (w y)) x, eucGrad χ x⟫_ℝ) =
      fun x ↦ katoSign ε (w x) * ⟪eucGrad χ x, eucGrad w x⟫_ℝ := by
    ext x
    have hwx := (hw1.contDiffAt (x := x)).differentiableAt one_ne_zero
    have hSx := hasDerivAt_katoSqrt hε (w x)
    rw [eucGrad_comp_scalar hSx.differentiableAt hwx, hSx.deriv, inner_smul_left,
      RCLike.conj_to_real, real_inner_comm (eucGrad w x)]
  have hi_xw : Integrable (fun x ↦ katoSign ε (w x) * ⟪eucGrad χ x, eucGrad w x⟫_ℝ) volume :=
    (hσw1.continuous.mul ((continuous_eucGrad hχ1).inner
      (continuous_eucGrad hw1))).integrable_of_hasCompactSupport
      ((hgrad_χ_cs.mono fun _ hx h0 ↦ hx (by rw [h0, inner_zero_left])).mul_left)
  have hint_diss : Integrable diss volume := by
    have hcont_den : Continuous (fun x ↦ (w x ^ 2 + ε ^ 2) * √(w x ^ 2 + ε ^ 2)) :=
      ((hw.continuous.fun_pow 2).fun_add continuous_const).fun_mul
        (((hw.continuous.fun_pow 2).fun_add continuous_const).sqrt)
    exact integrable_mul_of_cpt_left hχ.continuous hχc
      ((continuous_const.div hcont_den
        fun x ↦ mul_ne_zero (by positivity) (kato_denom_pos hε (w x)).ne').fun_mul
        ((continuous_eucGrad hw1).norm.fun_pow 2))
  have hlap_le : ∫ x, χ x * (katoSign ε (w x) * eucLaplacian w x) ≤
      ∫ x, katoSqrt ε (w x) * eucLaplacian χ x := by
    rw [show (fun x ↦ (χ x * katoSign ε (w x)) * eucLaplacian w x) =
      fun x ↦ χ x * (katoSign ε (w x) * eucLaplacian w x) from funext fun _ ↦ mul_assoc _ _ _,
      hg2_rhs, integral_add hi_xw hint_diss] at hgreen2
    rw [hg3_rhs] at hgreen3
    have hdiss_nn : 0 ≤ ∫ x, diss x := integral_nonneg (Pi.le_def.mpr fun x ↦ by
      dsimp [diss]; have := kato_denom_pos hε (w x); positivity [hχ_nn x])
    linarith
  have hi_lap_w : Integrable (fun x ↦ χ x * (katoSign ε (w x) * eucLaplacian w x)) volume :=
    integrable_mul_of_cpt_left hχ.continuous hχc
      (hσw1.continuous.fun_mul (continuous_eucLaplacian hw))
  have hi_lap_χ : Integrable (fun x ↦ katoSqrt ε (w x) * eucLaplacian χ x) volume :=
    (hSw1.continuous.mul (continuous_eucLaplacian hχ2)).integrable_of_hasCompactSupport
      (hasCompactSupport_eucLaplacian hχ2 hχc).mul_left
  have hfp_split : (fun x ↦ χ x * katoSign ε (w x) * langevinFokkerPlanck Ψ v w x) =
      fun x ↦ (χ x * (katoSign ε (w x) * ⟪eucGrad w x, eucGrad Ψ x⟫_ℝ) +
        χ x * (w x * katoSign ε (w x) * eucLaplacian Ψ x)) +
        (v / 2) * (χ x * (katoSign ε (w x) * eucLaplacian w x)) := by
    ext x
    rw [langevinFokkerPlanck_eq_inner_add hΨ
      ((hw1.contDiffAt (x := x)).differentiableAt one_ne_zero)]; ring
  have hint_W : Integrable (fun x ↦ |w x| * cutoffWeight Ψ χ v x) volume :=
    (hw.continuous.abs.mul (continuous_cutoffWeight hΨ1 hχ2)).integrable_of_hasCompactSupport
      (hasCompactSupport_cutoffWeight hχ2 hχc).mul_left
  have hint_eps : Integrable (fun x ↦ χ x * |eucLaplacian Ψ x|) volume :=
    integrable_mul_of_cpt_left hχ.continuous hχc (continuous_eucLaplacian hΨ).abs
  have hv2 : 0 ≤ v / 2 := by positivity
  have hbound_W : -(∫ x, katoSqrt ε (w x) * ⟪eucGrad χ x, eucGrad Ψ x⟫_ℝ) +
      (v / 2) * (∫ x, katoSqrt ε (w x) * eucLaplacian χ x) ≤
      ∫ x, |w x| * cutoffWeight Ψ χ v x := by
    have hi_neg := integrable_fun_neg hi_d1
    rw [← integral_neg, ← integral_const_mul, ← integral_add hi_neg (hi_lap_χ.const_mul (v / 2))]
    refine integral_mono (integrable_fun_add hi_neg (hi_lap_χ.const_mul (v / 2))) hint_W fun x ↦ ?_
    have hS0 : 0 ≤ katoSqrt ε (w x) := katoSqrt_nonneg ε (w x)
    have hSle : katoSqrt ε (w x) ≤ |w x| := katoSqrt_le_abs hε (w x)
    have h1 : -(katoSqrt ε (w x) * ⟪eucGrad χ x, eucGrad Ψ x⟫_ℝ) ≤
        |w x| * |⟪eucGrad χ x, eucGrad Ψ x⟫_ℝ| :=
      (by linarith [mul_le_mul_of_nonneg_left (neg_le_abs ⟪eucGrad χ x, eucGrad Ψ x⟫_ℝ) hS0] :
        -(katoSqrt ε (w x) * ⟪eucGrad χ x, eucGrad Ψ x⟫_ℝ) ≤
          katoSqrt ε (w x) * |⟪eucGrad χ x, eucGrad Ψ x⟫_ℝ|).trans
        (mul_le_mul_of_nonneg_right hSle (abs_nonneg _))
    have h2 : (v / 2) * (katoSqrt ε (w x) * eucLaplacian χ x) ≤
        |w x| * ((v / 2) * |eucLaplacian χ x|) := by
      calc (v / 2) * (katoSqrt ε (w x) * eucLaplacian χ x)
          = katoSqrt ε (w x) * ((v / 2) * eucLaplacian χ x) := by ring
        _ ≤ katoSqrt ε (w x) * ((v / 2) * |eucLaplacian χ x|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self _) hv2) hS0
        _ ≤ |w x| * ((v / 2) * |eucLaplacian χ x|) :=
            mul_le_mul_of_nonneg_right hSle (mul_nonneg hv2 (abs_nonneg _))
    dsimp [cutoffWeight]; linarith
  have hbound_eps : (∫ x, χ x * (w x * katoSign ε (w x) * eucLaplacian Ψ x)) -
      (∫ x, χ x * (katoSqrt ε (w x) * eucLaplacian Ψ x)) ≤
      ε * ∫ x, χ x * |eucLaplacian Ψ x| := by
    rw [← integral_sub hi_d3 hi_d4, ← integral_const_mul]
    refine integral_mono (hi_d3.sub hi_d4) (hint_eps.const_mul ε) fun x ↦ ?_
    obtain ⟨hrem0, hrem_le⟩ := mul_katoSign_sub_katoSqrt_bounds hε (w x)
    calc χ x * (w x * katoSign ε (w x) * eucLaplacian Ψ x) -
          χ x * (katoSqrt ε (w x) * eucLaplacian Ψ x)
        = χ x * (w x * katoSign ε (w x) - katoSqrt ε (w x)) * eucLaplacian Ψ x := by ring
      _ ≤ χ x * (w x * katoSign ε (w x) - katoSqrt ε (w x)) * |eucLaplacian Ψ x| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (hχ_nn x) hrem0)
      _ ≤ ε * (χ x * |eucLaplacian Ψ x|) := by
          linarith [mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrem_le (hχ_nn x)) (abs_nonneg (eucLaplacian Ψ x))]
  rw [hfp_split, integral_add (integrable_fun_add hi_d2 hi_d3) (hi_lap_w.const_mul (v / 2)),
    integral_add hi_d2 hi_d3, integral_const_mul]
  linarith [mul_le_mul_of_nonneg_left hlap_le hv2]

private lemma integrable_prod_of_compact_spatial_support
    {G : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} {K : Set (EuclideanSpace ℝ (Fin d))} {t₁ : ℝ}
    (hK : IsCompact K) (hG_cont : ContinuousOn G (Set.univ ×ˢ Set.Icc 0 t₁))
    (hG_supp : ∀ x ∉ K, ∀ t ∈ Set.Icc 0 t₁, G (x, t) = 0) :
    Integrable G (volume.prod (volume.restrict (Set.Icc 0 t₁))) := by
  have hmeas_prod : (volume : Measure (EuclideanSpace ℝ (Fin d))).prod
      (volume.restrict (Set.Icc 0 t₁)) =
      (volume.prod volume).restrict (Set.univ ×ˢ Set.Icc 0 t₁) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hmeas_prod, ← IntegrableOn, show (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Set.Icc 0 t₁ =
    (K ×ˢ Set.Icc 0 t₁) ∪ (Kᶜ ×ˢ Set.Icc 0 t₁) by rw [← Set.union_prod, Set.union_compl_self]]
  exact IntegrableOn.union
    ((hG_cont.mono (Set.prod_mono (Set.subset_univ K) Subset.rfl)).integrableOn_compact
      (hK.prod isCompact_Icc))
    (integrableOn_zero.congr_fun (fun xt hxt ↦ (hG_supp xt.1 hxt.1 xt.2 hxt.2).symm)
      (hK.isClosed.isOpen_compl.measurableSet.prod measurableSet_Icc))

/-- **Parabolic $L^1(\mathbb{R}^d)$ uniqueness of classical Fokker–Planck evolutions with zero
initial data.** If $v \ge 0$, $\Psi \in C^2(\mathbb{R}^d)$ satisfies
$\|\nabla\Psi(x)\| \le K(1 + \|x\|)$ ($K \ge 0$), and $u \colon \mathbb{R}^d \times [0, T] \to
\mathbb{R}$ is a uniformly $L^1$-bounded classical solution of
$\partial_t u = \mathcal{L}_{-\nabla\Psi, v} u$ with $u(\cdot, 0) \equiv 0$, then $u \equiv 0$. -/
theorem eq_zero_of_langevinFokkerPlanck_evolution_zero_init
    {Ψ : EuclideanSpace ℝ (Fin d) → ℝ} {v T K : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hv : 0 ≤ v) (hΨ : ContDiff ℝ 2 Ψ) (hK : 0 ≤ K)
    (hgrowth : ∀ x, ‖eucGrad Ψ x‖ ≤ K * (1 + ‖x‖))
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 T))
    (hu_fp_cont : ContinuousOn (fun xt : EuclideanSpace ℝ (Fin d) × ℝ ↦
      langevinFokkerPlanck Ψ v (fun y ↦ u y xt.2) xt.1) (Set.univ ×ˢ Set.Icc 0 T))
    (hu_x : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x ↦ u x t))
    (hu_t : ∀ x, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (u x) (langevinFokkerPlanck Ψ v (fun y ↦ u y t) x) (Set.Icc 0 T) t)
    (hu_int : ∀ t ∈ Set.Icc 0 T, Integrable (fun x ↦ u x t) volume)
    (hu_l1 : ∃ M ≥ 0, ∀ t ∈ Set.Icc 0 T, ∫ x, |u x t| ≤ M)
    (hu_zero : ∀ x, u x 0 = 0) : ∀ x, ∀ t ∈ Set.Icc 0 T, u x t = 0 := by
  obtain ⟨M, _, hM⟩ := hu_l1
  obtain ⟨C, hcutoff⟩ :=
    TauCeti.exists_forall_contDiff_cutoff_ball_norm_laplacian_le (E := EuclideanSpace ℝ (Fin d))
  set C' : ℝ := max C 0
  set C₀ : ℝ := 3 * C' * K + (v / 2) * C'
  have hC₀_nn : 0 ≤ C₀ := by have := le_max_right C 0; dsimp [C₀]; positivity
  choose χ hχ_smooth hχ_cpt hχ_one hχ_zero hχ_fderiv hχ_lap hχ_Icc using
    fun n : ℕ ↦ hcutoff ((n : ℝ) + 1) (by positivity)
  have hχ2 : ∀ n, ContDiff ℝ 2 (χ n) := fun n ↦ (hχ_smooth n).of_le (by simp)
  intro x₀ t₁ ⟨ht₁0, ht₁T⟩
  rcases eq_or_lt_of_le ht₁0 with rfl | ht₁_pos
  · exact hu_zero x₀
  have hsub_t₁ : (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Set.Icc 0 t₁ ⊆
      Set.univ ×ˢ Set.Icc 0 T := Set.prod_mono Subset.rfl (Icc_subset_Icc_right ht₁T)
  let F_err (n : ℕ) (t : ℝ) : ℝ := ∫ x, |u x t| * cutoffWeight Ψ (χ n) v x
  have hF_err_int : ∀ n : ℕ, IntegrableOn (F_err n) (Set.Icc 0 t₁) volume := fun n ↦
    (integrable_prod_of_compact_spatial_support (K := tsupport (χ n)) (hχ_cpt n)
      (((hu_cont.mono hsub_t₁).abs).fun_mul
        ((continuous_cutoffWeight (hΨ.of_le (by norm_num)) (hχ2 n)).comp
          continuous_fst).continuousOn) fun x hx _ _ ↦ by
        simp only [Function.uncurry_apply_pair, Function.comp_apply,
          cutoffWeight_eq_zero_of_eventuallyEq_const (hχ2 n)
            (notMem_tsupport_iff_eventuallyEq.mp hx), mul_zero]).swap.integral_prod_left
  have hcutoff_l1 : ∀ n : ℕ, ∫ x, χ n x * |u x t₁| ≤ ∫ t in Set.Icc 0 t₁, F_err n t := by
    intro n
    set A : ℝ := ∫ x, χ n x * |u x t₁|
    set B : ℝ := ∫ t in Set.Icc 0 t₁, F_err n t
    set D : ℝ := (∫ x, χ n x) + t₁ * ∫ x, χ n x * |eucLaplacian Ψ x|
    have hχ_int : Integrable (χ n) volume :=
      (hχ_smooth n).continuous.integrable_of_hasCompactSupport (hχ_cpt n)
    have hχ_u1_int : Integrable (fun x ↦ χ n x * |u x t₁|) volume :=
      integrable_mul_of_cpt_left (hχ_smooth n).continuous (hχ_cpt n)
        (hu_x t₁ ⟨ht₁0, ht₁T⟩).continuous.abs
    have hD_nn : 0 ≤ D := add_nonneg (integral_nonneg fun x ↦ (hχ_Icc n x).1)
      (mul_nonneg ht₁_pos.le
        (integral_nonneg fun x ↦ mul_nonneg (hχ_Icc n x).1 (abs_nonneg _)))
    have heps_bound : ∀ ε : ℝ, 0 < ε → A ≤ B + ε * D := by
      intro ε hε
      let H : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun xt ↦
        χ n xt.1 * katoSign ε (u xt.1 xt.2) * langevinFokkerPlanck Ψ v (fun y ↦ u y xt.2) xt.1
      have hH_cont : ContinuousOn H (Set.univ ×ˢ Set.Icc 0 t₁) :=
        ((((hχ_smooth n).continuous.comp continuous_fst).continuousOn).mul
          ((contDiff_one_katoSign hε).continuous.comp_continuousOn (hu_cont.mono hsub_t₁))).mul
          (hu_fp_cont.mono hsub_t₁)
      have hH_prod : Integrable H (volume.prod (volume.restrict (Set.Icc 0 t₁))) :=
        integrable_prod_of_compact_spatial_support (K := tsupport (χ n)) (hχ_cpt n) hH_cont
          fun x hx _ _ ↦ by dsimp [H]; rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
      have hftc : ∀ x, ∫ t in Set.Icc 0 t₁, H (x, t) = χ n x * katoSqrt ε (u x t₁) := by
        intro x
        let g : ℝ → ℝ := fun t ↦ χ n x * katoSqrt ε (u x t)
        have hsec : Continuous (fun t : ℝ ↦ (x, t)) := continuous_const.prodMk continuous_id
        have hg_cont : ContinuousOn g (Set.Icc 0 t₁) :=
          continuousOn_const.mul ((contDiff_one_katoSqrt hε).continuous.comp_continuousOn
            ((hu_cont.mono hsub_t₁).comp hsec.continuousOn fun _ ht ↦ ⟨trivial, ht⟩))
        have hg_deriv : ∀ t ∈ Set.Ioo 0 t₁, HasDerivAt g (H (x, t)) t := fun t ht ↦
          (((hasDerivAt_katoSqrt hε (u x t)).comp t
            ((hu_t x t ⟨ht.1.le, ht.2.le.trans ht₁T⟩).hasDerivAt
              (Icc_mem_nhds ht.1 (ht.2.trans_le ht₁T)))).const_mul (χ n x)).congr_deriv
            (by dsimp [H]; ring)
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le ht₁_pos.le,
          intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁_pos.le hg_cont hg_deriv
            ((hH_cont.comp hsec.continuousOn
              fun _ ht ↦ ⟨trivial, ht⟩).intervalIntegrable_of_Icc ht₁_pos.le)]
        dsimp [g]; rw [hu_zero x, katoSqrt_zero hε, mul_zero, sub_zero]
      have hfubini : ∫ x, χ n x * katoSqrt ε (u x t₁) = ∫ t in Set.Icc 0 t₁, ∫ x, H (x, t) := by
        simp_rw [← hftc]; exact integral_integral_swap hH_prod
      set K_const : ℝ := ε * ∫ x, χ n x * |eucLaplacian Ψ x|
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ K_const) (Set.Icc 0 t₁) volume :=
        integrableOn_const measure_Icc_lt_top.ne
      have htime_le : (∫ t in Set.Icc 0 t₁, ∫ x, H (x, t)) ≤ B + t₁ * K_const := by
        have hmono := setIntegral_mono_on hH_prod.swap.integral_prod_left
          (integrable_fun_add (hF_err_int n) hconst_int) measurableSet_Icc fun t ht ↦
            integral_katoSign_mul_langevinFokkerPlanck_le hv hε hΨ (hu_x t ⟨ht.1, ht.2.trans ht₁T⟩)
              (hχ_smooth n) (hχ_cpt n) (fun x ↦ (hχ_Icc n x).1)
        rwa [integral_add (hF_err_int n) hconst_int, setIntegral_const,
          Real.volume_real_Icc_of_le ht₁_pos.le, sub_zero, smul_eq_mul] at hmono
      have hχ_Sw_int : Integrable (fun x ↦ χ n x * katoSqrt ε (u x t₁)) volume :=
        integrable_mul_of_cpt_left (hχ_smooth n).continuous (hχ_cpt n)
          ((contDiff_one_katoSqrt hε).continuous.comp (hu_x t₁ ⟨ht₁0, ht₁T⟩).continuous)
      have hlower : A - ε * ∫ x, χ n x ≤ ∫ x, χ n x * katoSqrt ε (u x t₁) := by
        rw [← integral_const_mul, ← integral_sub hχ_u1_int (hχ_int.const_mul ε)]
        exact integral_mono (hχ_u1_int.sub (hχ_int.const_mul ε)) hχ_Sw_int fun x ↦ by
          linarith [mul_le_mul_of_nonneg_left (abs_sub_le_katoSqrt ε (u x t₁)) (hχ_Icc n x).1]
      dsimp [D, K_const] at htime_le ⊢; linarith
    by_contra hlt; push Not at hlt
    have hspec := heps_bound ((A - B) / (2 * (D + 1))) (by positivity)
    have hcalc : ((A - B) / (2 * (D + 1))) * (D + 1) = (A - B) / 2 := by
      field_simp [(by positivity : 2 * (D + 1) ≠ 0)]
    nlinarith
  have hW_bound : ∀ n x, cutoffWeight Ψ (χ n) v x ≤ C₀ := fun n x ↦
    cutoffWeight_le_of_cutoff hv hK (le_max_left C 0) (le_max_right C 0)
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) hgrowth (hχ2 n)
      (hχ_one n) (hχ_zero n) (hχ_fderiv n) (hχ_lap n) x
  have hF_err_le : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 t₁, F_err n t ≤ C₀ * M := fun n t ht ↦ by
    have htT : t ∈ Set.Icc 0 T := ⟨ht.1, ht.2.trans ht₁T⟩
    have hint_lhs : Integrable (fun x ↦ |u x t| * cutoffWeight Ψ (χ n) v x) volume :=
      ((hu_x t htT).continuous.abs.mul
        (continuous_cutoffWeight (hΨ.of_le (by norm_num)) (hχ2 n))).integrable_of_hasCompactSupport
        (hasCompactSupport_cutoffWeight (hχ2 n) (hχ_cpt n)).mul_left
    exact (integral_mono hint_lhs ((hu_int t htT).abs.mul_const C₀) fun x ↦
      mul_le_mul_of_nonneg_left (hW_bound n x) (abs_nonneg _)).trans
      ((integral_mul_const C₀ _).le.trans
        (by linarith [mul_le_mul_of_nonneg_right (hM t htT) hC₀_nn]))
  have hB_tendsto : Tendsto (fun n : ℕ ↦ ∫ t in Set.Icc 0 t₁, F_err n t) atTop (𝓝 0) := by
    have hle_t : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Set.Icc 0 t₁), ‖F_err n t‖ ≤ C₀ * M := fun n ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg
        (integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (cutoffWeight_nonneg hv x))]
      exact hF_err_le n t ht
    have hlim_t : ∀ᵐ t ∂volume.restrict (Set.Icc 0 t₁),
        Tendsto (fun n : ℕ ↦ F_err n t) atTop (𝓝 0) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact tendsto_integral_abs_mul_cutoffWeight hv (hΨ.of_le (by norm_num))
        (hu_x t ⟨ht.1, ht.2.trans ht₁T⟩).continuous (hu_int t ⟨ht.1, ht.2.trans ht₁T⟩)
        hχ2 hχ_one hW_bound
    simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ C₀ * M)
      (fun n ↦ (hF_err_int n).aestronglyMeasurable) (integrableOn_const measure_Icc_lt_top.ne)
      hle_t hlim_t
  exact abs_eq_zero.mp <| eq_zero_of_tendsto_cutoff_integral
    (hu_x t₁ ⟨ht₁0, ht₁T⟩).continuous.abs (fun _ ↦ abs_nonneg _)
    (fun n ↦ (hχ_smooth n).continuous) hχ_cpt hχ_one (fun n x ↦ (hχ_Icc n x).1)
    hcutoff_l1 hB_tendsto x₀

/-- **Parabolic $L^1(\mathbb{R}^d)$ uniqueness of classical Fokker–Planck evolutions.** Two
uniformly $L^1$-bounded classical solutions $p_1, p_2$ of
$\partial_t p_i = \mathcal{L}_{-\nabla\Psi, v} p_i$ on $\mathbb{R}^d \times [0, T]$ ($v \ge 0$,
$\|\nabla\Psi(x)\| \le K(1 + \|x\|)$) with $p_1(\cdot, 0) = p_2(\cdot, 0)$ coincide everywhere. -/
theorem eq_of_langevinFokkerPlanck_evolution
    {Ψ : EuclideanSpace ℝ (Fin d) → ℝ} {v T K : ℝ} {p₁ p₂ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hv : 0 ≤ v) (hΨ : ContDiff ℝ 2 Ψ) (hK : 0 ≤ K)
    (hgrowth : ∀ x, ‖eucGrad Ψ x‖ ≤ K * (1 + ‖x‖))
    (hp₁_cont : ContinuousOn (Function.uncurry p₁) (Set.univ ×ˢ Set.Icc 0 T))
    (hp₂_cont : ContinuousOn (Function.uncurry p₂) (Set.univ ×ˢ Set.Icc 0 T))
    (hp₁_fp_cont : ContinuousOn (fun xt : EuclideanSpace ℝ (Fin d) × ℝ ↦
      langevinFokkerPlanck Ψ v (fun y ↦ p₁ y xt.2) xt.1) (Set.univ ×ˢ Set.Icc 0 T))
    (hp₂_fp_cont : ContinuousOn (fun xt : EuclideanSpace ℝ (Fin d) × ℝ ↦
      langevinFokkerPlanck Ψ v (fun y ↦ p₂ y xt.2) xt.1) (Set.univ ×ˢ Set.Icc 0 T))
    (hp₁_x : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x ↦ p₁ x t))
    (hp₂_x : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x ↦ p₂ x t))
    (hp₁_t : ∀ x, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (p₁ x) (langevinFokkerPlanck Ψ v (fun y ↦ p₁ y t) x) (Set.Icc 0 T) t)
    (hp₂_t : ∀ x, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (p₂ x) (langevinFokkerPlanck Ψ v (fun y ↦ p₂ y t) x) (Set.Icc 0 T) t)
    (hp₁_int : ∀ t ∈ Set.Icc 0 T, Integrable (fun x ↦ p₁ x t) volume)
    (hp₂_int : ∀ t ∈ Set.Icc 0 T, Integrable (fun x ↦ p₂ x t) volume)
    (hp₁_l1 : ∃ M₁ ≥ 0, ∀ t ∈ Set.Icc 0 T, ∫ x, |p₁ x t| ≤ M₁)
    (hp₂_l1 : ∃ M₂ ≥ 0, ∀ t ∈ Set.Icc 0 T, ∫ x, |p₂ x t| ≤ M₂)
    (hinit : ∀ x, p₁ x 0 = p₂ x 0) : ∀ x, ∀ t ∈ Set.Icc 0 T, p₁ x t = p₂ x t := by
  obtain ⟨M₁, hM₁0, hM₁⟩ := hp₁_l1; obtain ⟨M₂, hM₂0, hM₂⟩ := hp₂_l1
  set u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x t ↦ p₁ x t - p₂ x t
  have hu_fp_cont : ContinuousOn (fun xt : EuclideanSpace ℝ (Fin d) × ℝ ↦
      langevinFokkerPlanck Ψ v (fun y ↦ u y xt.2) xt.1) (Set.univ ×ˢ Set.Icc 0 T) :=
    (hp₁_fp_cont.sub hp₂_fp_cont).congr fun xt hxt ↦
      langevinFokkerPlanck_sub hΨ (hp₁_x xt.2 hxt.2) (hp₂_x xt.2 hxt.2) xt.1
  have hu_t : ∀ x, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (u x) (langevinFokkerPlanck Ψ v (fun y ↦ u y t) x) (Set.Icc 0 T) t :=
    fun x t ht ↦ by
      rw [langevinFokkerPlanck_sub hΨ (hp₁_x t ht) (hp₂_x t ht) x]
      exact (hp₁_t x t ht).sub (hp₂_t x t ht)
  have hu_l1 : ∃ M ≥ 0, ∀ t ∈ Set.Icc 0 T, ∫ x, |u x t| ≤ M :=
    ⟨M₁ + M₂, add_nonneg hM₁0 hM₂0, fun t ht ↦
      (integral_mono ((hp₁_int t ht).sub (hp₂_int t ht)).abs
        ((hp₁_int t ht).abs.add (hp₂_int t ht).abs) fun _ ↦ abs_sub _ _).trans
        ((integral_add (hp₁_int t ht).abs (hp₂_int t ht).abs).le.trans
          (add_le_add (hM₁ t ht) (hM₂ t ht)))⟩
  have hu_cont : ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 T) :=
    hp₁_cont.fun_sub hp₂_cont
  have hu0 := eq_zero_of_langevinFokkerPlanck_evolution_zero_init hv hΨ hK hgrowth
    hu_cont hu_fp_cont (fun t ht ↦ (hp₁_x t ht).sub (hp₂_x t ht)) hu_t
    (fun t ht ↦ (hp₁_int t ht).sub (hp₂_int t ht)) hu_l1 (fun x ↦ sub_eq_zero.mpr (hinit x))
  exact fun x t ht ↦ sub_eq_zero.mp (hu0 x t ht)

/-- Specialization of `ProbabilityTheory.eq_of_langevinFokkerPlanck_evolution` to nonnegative
classical probability-density evolutions ($\int p_i(x, t)\,\mathrm{d}x = 1$). -/
theorem eq_of_langevinFokkerPlanck_evolution_of_nonneg
    {Ψ : EuclideanSpace ℝ (Fin d) → ℝ} {v T K : ℝ} {p₁ p₂ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hv : 0 ≤ v) (hΨ : ContDiff ℝ 2 Ψ) (hK : 0 ≤ K)
    (hgrowth : ∀ x, ‖eucGrad Ψ x‖ ≤ K * (1 + ‖x‖))
    (hp₁_cont : ContinuousOn (Function.uncurry p₁) (Set.univ ×ˢ Set.Icc 0 T))
    (hp₂_cont : ContinuousOn (Function.uncurry p₂) (Set.univ ×ˢ Set.Icc 0 T))
    (hp₁_fp_cont : ContinuousOn (fun xt : EuclideanSpace ℝ (Fin d) × ℝ ↦
      langevinFokkerPlanck Ψ v (fun y ↦ p₁ y xt.2) xt.1) (Set.univ ×ˢ Set.Icc 0 T))
    (hp₂_fp_cont : ContinuousOn (fun xt : EuclideanSpace ℝ (Fin d) × ℝ ↦
      langevinFokkerPlanck Ψ v (fun y ↦ p₂ y xt.2) xt.1) (Set.univ ×ˢ Set.Icc 0 T))
    (hp₁_x : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x ↦ p₁ x t))
    (hp₂_x : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x ↦ p₂ x t))
    (hp₁_t : ∀ x, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (p₁ x) (langevinFokkerPlanck Ψ v (fun y ↦ p₁ y t) x) (Set.Icc 0 T) t)
    (hp₂_t : ∀ x, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (p₂ x) (langevinFokkerPlanck Ψ v (fun y ↦ p₂ y t) x) (Set.Icc 0 T) t)
    (hp₁_nn : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ p₁ x t) (hp₂_nn : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ p₂ x t)
    (hp₁_int : ∀ t ∈ Set.Icc 0 T, Integrable (fun x ↦ p₁ x t) volume)
    (hp₂_int : ∀ t ∈ Set.Icc 0 T, Integrable (fun x ↦ p₂ x t) volume)
    (hp₁_mass : ∀ t ∈ Set.Icc 0 T, ∫ x, p₁ x t = 1)
    (hp₂_mass : ∀ t ∈ Set.Icc 0 T, ∫ x, p₂ x t = 1)
    (hinit : ∀ x, p₁ x 0 = p₂ x 0) : ∀ x, ∀ t ∈ Set.Icc 0 T, p₁ x t = p₂ x t :=
  eq_of_langevinFokkerPlanck_evolution hv hΨ hK hgrowth hp₁_cont hp₂_cont hp₁_fp_cont hp₂_fp_cont
    hp₁_x hp₂_x hp₁_t hp₂_t hp₁_int hp₂_int
    ⟨1, zero_le_one, fun t ht ↦ by
      rw [show (fun x ↦ |p₁ x t|) = fun x ↦ p₁ x t from
        funext fun x ↦ abs_of_nonneg (hp₁_nn x t ht), hp₁_mass t ht]⟩
    ⟨1, zero_le_one, fun t ht ↦ by
      rw [show (fun x ↦ |p₂ x t|) = fun x ↦ p₂ x t from
        funext fun x ↦ abs_of_nonneg (hp₂_nn x t ht), hp₂_mass t ht]⟩
    hinit

/-- **Equivalence between time-invariance and initial stationarity.** A uniformly $L^1$-bounded
classical Fokker–Planck evolution $p$ on $\mathbb{R}^d \times [0, T]$ ($v \ge 0$, $T > 0$,
$\|\nabla\Psi(x)\| \le K(1 + \|x\|)$) is constant in time if and only if its initial slice
$p(\cdot, 0)$ satisfies $\mathcal{L}_{-\nabla\Psi, v}(p(\cdot, 0)) \equiv 0$. -/
theorem forall_eq_init_iff_langevinFokkerPlanck_init_eq_zero
    {Ψ : EuclideanSpace ℝ (Fin d) → ℝ} {v T K : ℝ} {p : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hv : 0 ≤ v) (hT : 0 < T) (hΨ : ContDiff ℝ 2 Ψ) (hK : 0 ≤ K)
    (hgrowth : ∀ x, ‖eucGrad Ψ x‖ ≤ K * (1 + ‖x‖))
    (hp_cont : ContinuousOn (Function.uncurry p) (Set.univ ×ˢ Set.Icc 0 T))
    (hp_fp_cont : ContinuousOn (fun xt : EuclideanSpace ℝ (Fin d) × ℝ ↦
      langevinFokkerPlanck Ψ v (fun y ↦ p y xt.2) xt.1) (Set.univ ×ˢ Set.Icc 0 T))
    (hp_x : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x ↦ p x t))
    (hp_t : ∀ x, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (p x) (langevinFokkerPlanck Ψ v (fun y ↦ p y t) x) (Set.Icc 0 T) t)
    (hp_int : ∀ t ∈ Set.Icc 0 T, Integrable (fun x ↦ p x t) volume)
    (hp_l1 : ∃ M ≥ 0, ∀ t ∈ Set.Icc 0 T, ∫ x, |p x t| ≤ M) :
    (∀ x, ∀ t ∈ Set.Icc 0 T, p x t = p x 0) ↔
      ∀ x, langevinFokkerPlanck Ψ v (fun y ↦ p y 0) x = 0 := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  constructor
  · intro hconst x
    exact UniqueDiffWithinAt.eq_deriv _ ((uniqueDiffOn_Icc hT) 0 h0_mem) (hp_t x 0 h0_mem)
      ((hasDerivWithinAt_const 0 (Set.Icc 0 T) (p x 0)).congr
        (fun t ht ↦ hconst x t ht) (hconst x 0 h0_mem))
  · intro hstat0
    obtain ⟨M, hM0, hM⟩ := hp_l1
    let q : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x _ ↦ p x 0
    have hq_cont : ContinuousOn (Function.uncurry q) (Set.univ ×ˢ Set.Icc 0 T) :=
      ((hp_x 0 h0_mem).continuous.comp continuous_fst).continuousOn
    have hq_fp_zero : (fun xt : EuclideanSpace ℝ (Fin d) × ℝ ↦
        langevinFokkerPlanck Ψ v (fun y ↦ q y xt.2) xt.1) = fun _ ↦ 0 := funext fun xt ↦ hstat0 xt.1
    exact eq_of_langevinFokkerPlanck_evolution hv hΨ hK hgrowth hp_cont hq_cont hp_fp_cont
      (by rw [hq_fp_zero]; exact continuousOn_const) hp_x (fun _ _ ↦ hp_x 0 h0_mem) hp_t
      (fun x t _ ↦ by rw [hstat0 x]; exact hasDerivWithinAt_const t (Set.Icc 0 T) _)
      hp_int (fun _ _ ↦ hp_int 0 h0_mem) ⟨M, hM0, hM⟩ ⟨M, hM0, fun _ _ ↦ hM 0 h0_mem⟩ (fun _ ↦ rfl)

end ParabolicUniqueness

/-! ### 4. Sharpness and Non-Vacuity Benchmarks -/

section SharpnessBenchmarks

private def euclideanFinOneEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun s := EuclideanSpace.single 0 s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by ext i; fin_cases i; simp
  right_inv s := by simp
  norm_map' x := by
    change |x 0| = ‖x‖
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

@[simp]
private lemma euclideanFinOneEquiv_apply (x : EuclideanSpace ℝ (Fin 1)) :
    euclideanFinOneEquiv x = x 0 := rfl

/-- **Sharpness of positive diffusivity (`0 < v`) in stationary uniqueness.** At zero diffusivity
$v = 0$ with potential $\Psi \equiv 0$ on `EuclideanSpace ℝ (Fin 1)`, there exist two distinct
smooth nonnegative probability densities $p_1 \ne p_2$ ($\int p_i = 1$) that both satisfy
$\mathcal{L}_{0, 0}(p_i) \equiv 0$. -/
theorem exists_ne_langevinFokkerPlanck_zero_diffusivity_eq_zero :
    ∃ p₁ p₂ : EuclideanSpace ℝ (Fin 1) → ℝ,
      ContDiff ℝ ∞ p₁ ∧ ContDiff ℝ ∞ p₂ ∧ (∀ x, 0 ≤ p₁ x) ∧ (∀ x, 0 ≤ p₂ x) ∧
      Integrable p₁ volume ∧ Integrable p₂ volume ∧ (∫ x, p₁ x = 1) ∧ (∫ x, p₂ x = 1) ∧
      (∀ x, langevinFokkerPlanck (fun _ ↦ 0) 0 p₁ x = 0) ∧
      (∀ x, langevinFokkerPlanck (fun _ ↦ 0) 0 p₂ x = 0) ∧ p₁ ≠ p₂ := by
  let e := euclideanFinOneEquiv
  let p₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ gaussianPDFReal 0 1 (e x)
  let p₂ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ gaussianPDFReal 1 1 (e x)
  have hcd_gauss : ∀ μ : ℝ, ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 1) ↦
      gaussianPDFReal μ 1 (e x)) := fun μ ↦ by
    rw [show (fun x : EuclideanSpace ℝ (Fin 1) ↦ gaussianPDFReal μ 1 (e x)) =
        fun x ↦ (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ * Real.exp (-(e x - μ) ^ 2 / (2 * (1 : ℝ≥0)))
      from funext fun _ ↦ by rw [gaussianPDFReal_def]]
    exact contDiff_const.mul (Real.contDiff_exp.comp
      ((((e.toContinuousLinearEquiv.contDiff.sub contDiff_const).pow 2).neg).div_const _))
  have hfp_zero : ∀ f : EuclideanSpace ℝ (Fin 1) → ℝ, ∀ x,
      langevinFokkerPlanck (fun _ ↦ 0) 0 f x = 0 := fun f x ↦ by
    have hvec : (fun y : EuclideanSpace ℝ (Fin 1) ↦ f y • eucGrad (fun _ ↦ (0 : ℝ)) y) =
        fun _ ↦ 0 := by ext y i; simp
    rw [langevinFokkerPlanck_apply, hvec, zero_div, zero_mul, add_zero, eucDiv_apply]
    simp [eucPartial_apply]
  have hne : p₁ ≠ p₂ := fun heq ↦ by
    have h0 : p₁ 0 = p₂ 0 := congrFun heq 0
    simp only [p₁, p₂, e, euclideanFinOneEquiv_apply, PiLp.zero_apply, gaussianPDFReal_def] at h0
    have hpos : (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ ≠ 0 :=
      inv_ne_zero (Real.sqrt_pos.mpr (by positivity [Real.pi_pos])).ne'
    have harg := Real.exp_injective (mul_left_cancel₀ hpos h0); norm_num at harg
  exact ⟨p₁, p₂, hcd_gauss 0, hcd_gauss 1,
    fun x ↦ gaussianPDFReal_nonneg 0 1 (e x), fun x ↦ gaussianPDFReal_nonneg 1 1 (e x),
    (MeasureTheory.integrable_comp e (gaussianPDFReal 0 1)).mpr (integrable_gaussianPDFReal 0 1),
    (MeasureTheory.integrable_comp e (gaussianPDFReal 1 1)).mpr (integrable_gaussianPDFReal 1 1),
    (MeasureTheory.integral_comp e (gaussianPDFReal 0 1)).trans
      (integral_gaussianPDFReal_eq_one 0 one_ne_zero),
    (MeasureTheory.integral_comp e (gaussianPDFReal 1 1)).trans
      (integral_gaussianPDFReal_eq_one 1 one_ne_zero),
    hfp_zero p₁, hfp_zero p₂, hne⟩

/-- **Sharpness of integrability and nonnegativity in stationary uniqueness.** On
`EuclideanSpace ℝ (Fin 1)` with $\Psi \equiv 0$ and $v = 2$, the smooth non-integrable linear
function $u(x) = x_0$ satisfies $\mathcal{L}_{0, 2}(u) \equiv 0$ with $u \ne 0$. -/
theorem exists_signed_ne_zero_langevinFokkerPlanck_eq_zero :
    ∃ u : EuclideanSpace ℝ (Fin 1) → ℝ,
      ContDiff ℝ ∞ u ∧ u ≠ 0 ∧ ¬ Integrable u volume ∧
      ∀ x, langevinFokkerPlanck (fun _ ↦ 0) 2 u x = 0 := by
  let e := euclideanFinOneEquiv
  let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ e x
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have h1 : u (EuclideanSpace.single 0 1) = 0 := congrFun h0 _; simp [u, e] at h1
  have hu_not_int : ¬ Integrable u volume := by
    rw [show u = id ∘ e from rfl, MeasureTheory.integrable_comp e id]; intro hid
    have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi 1) volume := by
      refine hid.integrableOn.mono' measurable_const.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
      rw [id_eq, Real.norm_eq_abs, abs_one]; exact hs.le
    have hfin := hconst.2; simp [HasFiniteIntegral, Real.volume_Ioi] at hfin
  have hu_fp : ∀ x, langevinFokkerPlanck (fun _ ↦ 0) 2 u x = 0 := fun x ↦ by
    have hvec : (fun y : EuclideanSpace ℝ (Fin 1) ↦ u y • eucGrad (fun _ ↦ (0 : ℝ)) y) =
        fun _ ↦ 0 := by ext y i; simp
    have hpart : eucPartial 0 u = fun _ ↦ 1 := by
      ext y; rw [eucPartial_apply]
      change fderiv ℝ (e.toContinuousLinearMap : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) y
        (EuclideanSpace.single 0 1) = 1
      rw [ContinuousLinearMap.fderiv]; simp [e]
    rw [langevinFokkerPlanck_apply, hvec, eucDiv_apply, eucLaplacian_apply, Fin.sum_univ_one,
      Fin.sum_univ_one, eucHessian_apply, hpart]
    simp [eucPartial_apply]
  exact ⟨u, e.toContinuousLinearEquiv.contDiff, hu_ne, hu_not_int, hu_fp⟩

end SharpnessBenchmarks

end ProbabilityTheory
