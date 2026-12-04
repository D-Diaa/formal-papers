module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelSawtooth
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Localized Green Energy Bounds and Harmonic-Measure Control

This module proves the potential-theoretic estimates used in the good-$\lambda$ comparison between
the Lusin area integral and the nontangential maximal function on any `SmoothStarDomain`:

1. **Localized Green energy estimate** (`exists_local_green_energy_bound`): for any harmonic `u`
   bounded by `A` on `W ∩ ball Q₀ (2 * R)` (`R ≤ c_rad`),
   $\int_{W \cap B(Q_0, R)} G_W(0, y) \|\nabla u(y)\|^2\,dy \le
   C_{\mathrm{loc}} A^2 \omega_W^0(B(Q_0, R))$.
2. **Interior Green lower bound** (`exists_green_zero_lower_of_infDist_ge`) and
   **harmonic-measure control by Green's function** (`exists_harmonicMeasure_cone_le_green`):
   $\omega_W^0(B(y, \beta' \delta_W(y))) \le C_{\omega G} \delta_W(y) G_W(0, y)$ uniformly in
   $(r_{\min}, r_{\max}, M)$.
-/

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Laplacian NNReal RealInnerProductSpace

noncomputable section

namespace MeasureTheory

public section

/-! ### Part 3: Localized Green Energy Estimate and Harmonic-Measure-by-Green Bound -/

/-- Exact pointwise formula for `Δ ((η y)² * (u y)²)` when `u` is harmonic and `η` is `C²`. -/
private lemma laplacian_sq_mul_sq {η u : Euclid3 → ℝ} {H : Euclid3 → Euclid3} {y : Euclid3}
    (hη : ContDiffAt ℝ 2 η y) (hu : HarmonicAt u y) (hH : gradReal u y = H y) :
    Δ (fun z ↦ η z ^ 2 * u z ^ 2) y =
      2 * η y ^ 2 * ‖H y‖ ^ 2 + 8 * η y * u y * ⟪gradReal η y, H y⟫_ℝ +
        (2 * ‖gradReal η y‖ ^ 2 + 2 * η y * Δ η y) * u y ^ 2 := by
  have hη_d : DifferentiableAt ℝ η y := hη.differentiableAt (by norm_num)
  have hu_d : DifferentiableAt ℝ u y := hu.1.differentiableAt (by norm_num)
  have hη2_eq : (fun z ↦ η z ^ 2) = fun z ↦ η z * η z := funext fun z ↦ sq (η z)
  have hu2_eq : (fun z ↦ u z ^ 2) = fun z ↦ u z * u z := funext fun z ↦ sq (u z)
  have hη2_cd : ContDiffAt ℝ 2 (fun z ↦ η z ^ 2) y := hη.pow 2
  have hu2_cd : ContDiffAt ℝ 2 (fun z ↦ u z ^ 2) y := hu.1.pow 2
  have hgη2 : gradReal (fun z ↦ η z ^ 2) y = (2 * η y) • gradReal η y := by
    rw [hη2_eq, gradReal_mul_at hη_d hη_d]; module
  have hgu2 : gradReal (fun z ↦ u z ^ 2) y = (2 * u y) • H y := by
    rw [hu2_eq, gradReal_mul_at hu_d hu_d, hH]; module
  have hΔη2 : Δ (fun z ↦ η z ^ 2) y = 2 * ‖gradReal η y‖ ^ 2 + 2 * η y * Δ η y := by
    rw [hη2_eq, laplacian_mul_at hη hη, real_inner_self_eq_norm_sq]; ring
  have hΔu2 : Δ (fun z ↦ u z ^ 2) y = 2 * ‖H y‖ ^ 2 := by
    rw [hu2_eq, laplacian_mul_at hu.1 hu.1, hu.2.self_of_nhds, Pi.zero_apply, hH,
      real_inner_self_eq_norm_sq]; ring
  rw [laplacian_mul_at hη2_cd hu2_cd, hgη2, hgu2, hΔη2, hΔu2,
    inner_smul_left, inner_smul_right, conj_trivial]
  ring

/-- **Localized Green energy estimate**: for every `SmoothStarDomain` `W` with parameters
`(rMin, rMax, M)`, every boundary point `Q₀ ∈ ∂W`, every `0 < R ≤ c_rad`, and every harmonic
function `u` on `W` bounded by `A` on `W ∩ ball Q₀ (2 * R)` with `u, ∇u` continuous up to
`closure W`,
$$\int_{W \cap B(Q_0, R)} G_W(0, y) \|\nabla u(y)\|^2 \, dy \le
  C_{\mathrm{loc}} A^2 \omega_W^0(B(Q_0, R)).$$ -/
theorem exists_local_green_energy_bound {rMin rMax M : ℝ}
    (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) (hM : 0 ≤ M) :
    ∃ c_rad > 0, ∃ C_loc > 0,
      ∀ (W : SmoothStarDomain), W.rMin = rMin → W.rMax = rMax → W.M = M →
      ∀ {Q₀ : Euclid3}, Q₀ ∈ frontier W.openSet →
      ∀ {R : ℝ}, 0 < R → R ≤ c_rad →
      ∀ {u : Euclid3 → ℝ} {H : Euclid3 → Euclid3},
        HarmonicOnNhd u W.openSet →
        ContinuousOn u (closure W.openSet) →
        ContinuousOn H (closure W.openSet) →
        EqOn (gradReal u) H W.openSet →
      ∀ {A : ℝ}, 0 ≤ A →
        (∀ y ∈ W.openSet ∩ ball Q₀ (2 * R), |u y| ≤ A) →
        ∫ y in W.openSet ∩ ball Q₀ R, W.green 0 y * ‖H y‖ ^ 2 ≤
          C_loc * A ^ 2 * (W.harmonicMeasure 0 (ball Q₀ R)).toReal := by
  have hrMax : 0 < rMax := hrMin.trans_le hrMinMax
  obtain ⟨C₁, hC₁, C₂, hC₂, hcut_bnds⟩ := exists_radialCutoff_deriv_bounds
  obtain ⟨C_carl, hC_carl, hcarl⟩ := exists_carleson_estimate hrMin hrMinMax hM
  obtain ⟨C_lo, hC_lo, hlo⟩ := exists_green_le_harmonicMeasure_ball hrMin hrMinMax
  obtain ⟨C_db, hC_db, hdb⟩ := exists_harmonicMeasure_doubling hrMin hrMinMax hM
  set κ : ℝ := 4 * (1 + (2 * M + 2 * rMax) / rMin)
  have hκ_ge4 : 4 ≤ κ := by
    have h0 : 0 ≤ (2 * M + 2 * rMax) / rMin := by positivity
    linarith only [h0]
  set c_rad : ℝ := rMin / (16 * κ)
  have hcrad_pos : 0 < c_rad := by positivity
  set ω₃ : ℝ := (volume (ball (0 : Euclid3) 1)).toReal
  have hω₃_pos : 0 < ω₃ :=
    ENNReal.toReal_pos (isOpen_ball.measure_ne_zero volume ⟨0, mem_ball_self zero_lt_one⟩)
      measure_ball_lt_top.ne
  set C_err : ℝ := 14 * C₁ ^ 2 + 2 * C₂
  have hCerr_pos : 0 < C_err := by positivity
  set C_loc : ℝ := (1 + 4 * ω₃ * C_err * C_carl * C_lo) * C_db
  have hCloc_pos : 0 < C_loc := by positivity
  refine ⟨c_rad, hcrad_pos, C_loc, hCloc_pos,
    fun W hWmin hWmax hWM {Q₀} hQ₀ {R} hR hR_le {u H} hu hu_c hH_c hH_eq {A} hA hA_bnd ↦ ?_⟩
  have hκ_eq : W.harnackScaleFactor = κ := by
    rw [W.harnackScaleFactor_def, hWmin, hWmax, hWM]
  have h8κR : 8 * W.harnackScaleFactor * R ≤ rMin / 2 := by
    rw [hκ_eq]
    have h1 : R * (16 * κ) ≤ rMin := (le_div_iff₀ (by positivity)).mp hR_le
    linarith only [h1]
  have hR_small : 2 * R ≤ rMin / 32 := by nlinarith only [hκ_ge4, hκ_eq, h8κR, hR]
  have hQ₀_norm : rMin ≤ ‖Q₀‖ := hWmin ▸ W.norm_ge_rMin_of_mem_frontier hQ₀
  have h0_not_8κ : (0 : Euclid3) ∉ closedBall Q₀ (8 * W.harnackScaleFactor * R) := by
    intro hmem
    have h1 : ‖Q₀‖ ≤ 8 * W.harnackScaleFactor * R := by
      simpa [mem_closedBall, dist_eq_norm, norm_neg] using hmem
    linarith only [hQ₀_norm, h8κR, h1, hrMin]
  have h0_not_2R : (0 : Euclid3) ∉ ball Q₀ (2 * R) := fun hmem ↦
    h0_not_8κ (ball_subset_closedBall
      (ball_subset_ball (by nlinarith only [hκ_ge4, hκ_eq, hR]) hmem))
  have hcl_ne0 : closure (W.openSet ∩ ball Q₀ (2 * R)) ⊆ closure W.openSet \ {(0 : Euclid3)} := by
    refine subset_sdiff.mpr ⟨closure_mono inter_subset_left, ?_⟩
    rw [Set.disjoint_singleton_right]
    intro h0cl
    have hcb : closure (W.openSet ∩ ball Q₀ (2 * R)) ⊆ closedBall Q₀ (2 * R) :=
      closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall
    have h1 : ‖Q₀‖ ≤ 2 * R := by simpa [mem_closedBall, dist_eq_norm, norm_neg] using hcb h0cl
    linarith only [hQ₀_norm, hR_small, h1, hrMin]
  -- Cutoff `η = radialCutoff Q₀ R` and test function `v = η² * u²`
  let η : Euclid3 → ℝ := radialCutoff Q₀ R
  have hη_cd : ContDiff ℝ 2 η := (contDiff_radialCutoff Q₀ R).of_le (by simp)
  have hη_grad_c : Continuous (gradReal η) :=
    (contDiff_gradReal_of_le (m := 1) hη_cd (by norm_num)).continuous
  have hΔη_cont : Continuous (Δ η) := by
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    have hlap : Δ η = fun y ↦ ∑ i : Fin 3, fderiv ℝ (fun z ↦ fderiv ℝ η z (b i)) y (b i) :=
      funext fun y ↦ TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
        ((hη_cd.fderiv_right (by norm_num)).differentiable one_ne_zero y)
    have hc : ∀ i : Fin 3, Continuous (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ η z (b i)) y (b i)) :=
      fun i ↦ (((hη_cd.fderiv_right (by norm_num)).clm_apply contDiff_const).continuous_fderiv
        one_ne_zero).clm_apply continuous_const
    rw [hlap]
    simp only [Fin.sum_univ_three]
    exact ((hc 0).add (hc 1)).add (hc 2)
  let v : Euclid3 → ℝ := fun y ↦ η y ^ 2 * u y ^ 2
  let Gv : Euclid3 → Euclid3 := fun y ↦
    (2 * η y * u y ^ 2) • gradReal η y + (2 * η y ^ 2 * u y) • H y
  have hv_cd : ContDiffOn ℝ 2 v W.openSet := fun y hy ↦
    ((hη_cd.contDiffAt.pow 2).mul ((hu y hy).1.pow 2)).contDiffWithinAt
  have hv_c : ContinuousOn v (closure W.openSet) :=
    (hη_cd.continuous.continuousOn.pow 2).mul (hu_c.pow 2)
  have hGv_c : ContinuousOn Gv (closure W.openSet) :=
    ((continuousOn_const.mul hη_cd.continuous.continuousOn).mul (hu_c.pow 2)).smul
      hη_grad_c.continuousOn |>.add
      (((continuousOn_const.mul (hη_cd.continuous.continuousOn.pow 2)).mul hu_c).smul hH_c)
  have hGv_eq : EqOn (gradReal v) Gv W.openSet := fun y hy ↦ by
    have hη_d : DifferentiableAt ℝ η y := hη_cd.differentiable (by norm_num) y
    have hu_d : DifferentiableAt ℝ u y := (hu y hy).1.differentiableAt (by norm_num)
    have hη2_d : DifferentiableAt ℝ (fun z ↦ η z ^ 2) y := hη_d.pow 2
    have hu2_d : DifferentiableAt ℝ (fun z ↦ u z ^ 2) y := hu_d.pow 2
    have hgη2 : gradReal (fun z ↦ η z ^ 2) y = (2 * η y) • gradReal η y := by
      rw [show (fun z ↦ η z ^ 2) = fun z ↦ η z * η z from funext fun z ↦ sq (η z),
        gradReal_mul_at hη_d hη_d]; module
    have hgu2 : gradReal (fun z ↦ u z ^ 2) y = (2 * u y) • H y := by
      rw [show (fun z ↦ u z ^ 2) = fun z ↦ u z * u z from funext fun z ↦ sq (u z),
        gradReal_mul_at hu_d hu_d, hH_eq hy]; module
    rw [show v = fun z ↦ η z ^ 2 * u z ^ 2 from rfl, gradReal_mul_at hη2_d hu2_d, hgη2, hgu2]
    dsimp only [Gv]; module
  let F_Δ : Euclid3 → ℝ := fun y ↦
    2 * η y ^ 2 * ‖H y‖ ^ 2 + 8 * η y * u y * ⟪gradReal η y, H y⟫_ℝ +
      (2 * ‖gradReal η y‖ ^ 2 + 2 * η y * Δ η y) * u y ^ 2
  have hFΔ_c : ContinuousOn F_Δ (closure W.openSet) :=
    (((continuousOn_const.mul (hη_cd.continuous.continuousOn.pow 2)).mul (hH_c.norm.pow 2)).add
      (((continuousOn_const.mul hη_cd.continuous.continuousOn).mul hu_c).mul
        (hη_grad_c.continuousOn.inner hH_c))).add
      (((continuousOn_const.mul (hη_grad_c.continuousOn.norm.pow 2)).add
        ((continuousOn_const.mul hη_cd.continuous.continuousOn).mul hΔη_cont.continuousOn)).mul
        (hu_c.pow 2))
  have hΔv_eq : EqOn (Δ v) F_Δ W.openSet := fun y hy ↦
    laplacian_sq_mul_sq hη_cd.contDiffAt (hu y hy) (hH_eq hy)
  have hΔv_int : IntegrableOn (Δ v) W.openSet volume :=
    ((hFΔ_c.integrableOn_compact W.isCompact_closure_openSet).mono_set subset_closure).congr_fun
      hΔv_eq.symm W.isOpen_openSet.measurableSet
  -- Apply `W.green_representation W.zero_mem_openSet` to `v` (where `v 0 = 0`)
  have hrep := W.green_representation W.zero_mem_openSet hv_cd hv_c hGv_c hGv_eq hΔv_int
  have hv0 : v 0 = 0 := by
    simp only [v, η, radialCutoff_eq_zero_of_not_mem_ball hR h0_not_2R, zero_pow two_ne_zero,
      zero_mul]
  rw [hv0] at hrep
  -- Pointwise lower bound on `Δ v`
  let mainFn : Euclid3 → ℝ := fun y ↦ η y ^ 2 * ‖H y‖ ^ 2
  let errFn : Euclid3 → ℝ := fun y ↦ (14 * ‖gradReal η y‖ ^ 2 + 2 * |η y| * |Δ η y|) * u y ^ 2
  have hpt_Δ : ∀ y ∈ W.openSet, mainFn y ≤ Δ v y + errFn y := fun y hy ↦ by
    rw [hΔv_eq hy]
    have hcs : |⟪gradReal η y, H y⟫_ℝ| ≤ ‖gradReal η y‖ * ‖H y‖ := abs_real_inner_le_norm _ _
    have hcross : -8 * η y * u y * ⟪gradReal η y, H y⟫_ℝ ≤
        η y ^ 2 * ‖H y‖ ^ 2 + 16 * ‖gradReal η y‖ ^ 2 * u y ^ 2 := by
      have h1 : -8 * η y * u y * ⟪gradReal η y, H y⟫_ℝ ≤
          8 * |η y| * |u y| * |⟪gradReal η y, H y⟫_ℝ| := by
        calc -8 * η y * u y * ⟪gradReal η y, H y⟫_ℝ
            ≤ |-8 * η y * u y * ⟪gradReal η y, H y⟫_ℝ| := le_abs_self _
          _ = 8 * |η y| * |u y| * |⟪gradReal η y, H y⟫_ℝ| := by
              simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      have h2 : 8 * |η y| * |u y| * |⟪gradReal η y, H y⟫_ℝ| ≤
          8 * (|η y| * ‖H y‖) * (|u y| * ‖gradReal η y‖) := by
        calc 8 * |η y| * |u y| * |⟪gradReal η y, H y⟫_ℝ|
            ≤ 8 * |η y| * |u y| * (‖gradReal η y‖ * ‖H y‖) := by gcongr
          _ = 8 * (|η y| * ‖H y‖) * (|u y| * ‖gradReal η y‖) := by ring
      have h3 : 0 ≤ (|η y| * ‖H y‖ - 4 * (|u y| * ‖gradReal η y‖)) ^ 2 := sq_nonneg _
      nlinarith only [h1, h2, h3, sq_abs (η y), sq_abs (u y)]
    have hlap_term : -(2 * η y * Δ η y) * u y ^ 2 ≤ (2 * |η y| * |Δ η y|) * u y ^ 2 := by
      have h1 : -(2 * η y * Δ η y) ≤ 2 * |η y| * |Δ η y| := by
        calc -(2 * η y * Δ η y) ≤ |-(2 * η y * Δ η y)| := le_abs_self _
          _ = 2 * |η y| * |Δ η y| := by simp [abs_mul]
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    dsimp only [mainFn, F_Δ, errFn]
    linarith only [hcross, hlap_term]
  -- All three `W.green 0 * _` integrands vanish outside `ball Q₀ (2 * R)` and are continuous on
  -- `closure (W.openSet ∩ ball Q₀ (2 * R))`, hence integrable on `W.openSet`.
  have hcomp2 : IsCompact (closure (W.openSet ∩ ball Q₀ (2 * R))) :=
    (isCompact_closedBall Q₀ (2 * R)).of_isClosed_subset isClosed_closure
      (closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall)
  have hmeas2 : MeasurableSet (W.openSet ∩ ball Q₀ (2 * R)) :=
    W.isOpen_openSet.measurableSet.inter isOpen_ball.measurableSet
  have hint_supp : ∀ {f : Euclid3 → ℝ}, ContinuousOn f (closure W.openSet) →
      (∀ y, y ∉ ball Q₀ (2 * R) → f y = 0) →
      IntegrableOn (fun y ↦ W.green 0 y * f y) W.openSet volume ∧
      ∫ y in W.openSet, W.green 0 y * f y =
        ∫ y in W.openSet ∩ ball Q₀ (2 * R), W.green 0 y * f y := fun {f} hf_c hf_out ↦ by
    have hcont : ContinuousOn (fun y ↦ W.green 0 y * f y)
        (closure (W.openSet ∩ ball Q₀ (2 * R))) :=
      ((W.green_continuousOn W.zero_mem_openSet).mono hcl_ne0).mul
        (hf_c.mono (closure_mono inter_subset_left))
    have hint2 : IntegrableOn (fun y ↦ W.green 0 y * f y) (W.openSet ∩ ball Q₀ (2 * R)) volume :=
      (hcont.integrableOn_compact hcomp2).mono_set subset_closure
    have heq_ind : W.openSet.indicator (fun y ↦ W.green 0 y * f y) =
        (W.openSet ∩ ball Q₀ (2 * R)).indicator (fun y ↦ W.green 0 y * f y) := by
      ext y
      by_cases hyW : y ∈ W.openSet
      · by_cases hyB : y ∈ ball Q₀ (2 * R)
        · simp [hyW, hyB]
        · simp [hyW, hyB, hf_out y hyB]
      · simp [hyW]
    refine ⟨?_, ?_⟩
    · rw [← integrable_indicator_iff W.isOpen_openSet.measurableSet, heq_ind,
        integrable_indicator_iff hmeas2]
      exact hint2
    · rw [← integral_indicator W.isOpen_openSet.measurableSet, heq_ind,
        integral_indicator hmeas2]
  have hmain_out : ∀ y, y ∉ ball Q₀ (2 * R) → mainFn y = 0 := fun y hy ↦ by
    dsimp only [mainFn, η]
    rw [radialCutoff_eq_zero_of_not_mem_ball hR hy]
    ring
  have herr_out : ∀ y, y ∉ ball Q₀ (2 * R) → errFn y = 0 := fun y hy ↦ by
    have hb := (hcut_bnds Q₀ hR y).2.2 hy
    dsimp only [errFn, η]
    rw [radialCutoff_eq_zero_of_not_mem_ball hR hy, hb.1, hb.2]
    simp
  have hFΔ_out : ∀ y, y ∉ ball Q₀ (2 * R) → F_Δ y = 0 := fun y hy ↦ by
    have hb := (hcut_bnds Q₀ hR y).2.2 hy
    dsimp only [F_Δ, η]
    rw [radialCutoff_eq_zero_of_not_mem_ball hR hy, hb.1, hb.2]
    simp
  have hmain_c : ContinuousOn mainFn (closure W.openSet) :=
    (hη_cd.continuous.continuousOn.pow 2).mul (hH_c.norm.pow 2)
  have herr_c : ContinuousOn errFn (closure W.openSet) :=
    ((continuousOn_const.mul (hη_grad_c.continuousOn.norm.pow 2)).add
      ((continuousOn_const.mul hη_cd.continuous.continuousOn.abs).mul
        hΔη_cont.continuousOn.abs)).mul (hu_c.pow 2)
  obtain ⟨hint_main, _⟩ := hint_supp hmain_c hmain_out
  obtain ⟨hint_err, herr_int_eq⟩ := hint_supp herr_c herr_out
  obtain ⟨hint_FΔ, _⟩ := hint_supp hFΔ_c hFΔ_out
  have hint_Δv : IntegrableOn (fun y ↦ W.green 0 y * Δ v y) W.openSet volume :=
    hint_FΔ.congr_fun (fun y hy ↦ by dsimp only; rw [hΔv_eq hy]) W.isOpen_openSet.measurableSet
  -- Integrate the pointwise inequality over `W.openSet`
  have hmain_le_sum : ∫ y in W.openSet, W.green 0 y * mainFn y ≤
      (∫ Q, W.poissonKernel 0 Q * v Q ∂W.surfaceMeasure) +
        ∫ y in W.openSet, W.green 0 y * errFn y := by
    have hmono : ∫ y in W.openSet, W.green 0 y * mainFn y ≤
        ∫ y in W.openSet, (W.green 0 y * Δ v y + W.green 0 y * errFn y) := by
      refine setIntegral_mono_on hint_main (hint_Δv.add hint_err)
        W.isOpen_openSet.measurableSet fun y hy ↦ ?_
      by_cases hy0 : y = 0
      · subst hy0; simp [mainFn, errFn, hmain_out 0 h0_not_2R, herr_out 0 h0_not_2R,
          hΔv_eq hy, hFΔ_out 0 h0_not_2R]
      · have hGnn : 0 ≤ W.green 0 y := W.green_nonneg W.zero_mem_openSet (subset_closure hy) hy0
        have h1 := mul_le_mul_of_nonneg_left (hpt_Δ y hy) hGnn
        linarith only [h1]
    rw [integral_add hint_Δv hint_err] at hmono
    linarith only [hmono, hrep]
  -- Step A: Boundary integral bound `≤ A² * ω_W^0(ball Q₀ (2 * R))`
  have hu_cl_bnd : ∀ z ∈ frontier W.openSet ∩ ball Q₀ (2 * R), |u z| ≤ A := fun z ⟨hzfr, hzB⟩ ↦ by
    have hzcl : z ∈ closure (W.openSet ∩ ball Q₀ (2 * R)) := by
      rw [Metric.mem_closure_iff]
      intro δ hδ
      obtain ⟨r', hr', hbr'⟩ := Metric.isOpen_iff.mp isOpen_ball z hzB
      have hmin_pos : 0 < min δ r' := lt_min hδ hr'
      obtain ⟨w, hwW, hwd⟩ := Metric.mem_closure_iff.mp hzfr.1 (min δ r') hmin_pos
      have hwB : w ∈ ball Q₀ (2 * R) := hbr' (mem_ball.mpr (by
        rw [dist_comm]; exact lt_of_lt_of_le hwd (min_le_right _ _)))
      exact ⟨w, ⟨hwW, hwB⟩, lt_of_lt_of_le hwd (min_le_left _ _)⟩
    have hclosed : IsClosed (closure (W.openSet ∩ ball Q₀ (2 * R)) ∩ u ⁻¹' Icc (-A) A) :=
      ContinuousOn.preimage_isClosed_of_isClosed (hu_c.mono (closure_mono inter_subset_left))
        isClosed_closure isClosed_Icc
    have hsub_in : W.openSet ∩ ball Q₀ (2 * R) ⊆
        closure (W.openSet ∩ ball Q₀ (2 * R)) ∩ u ⁻¹' Icc (-A) A :=
      fun w hw ↦ ⟨subset_closure hw, abs_le.mp (hA_bnd w hw)⟩
    exact abs_le.mpr (closure_minimal hsub_in hclosed hzcl).2
  have hbdry_le : ∫ Q, W.poissonKernel 0 Q * v Q ∂W.surfaceMeasure ≤
      A ^ 2 * (W.harmonicMeasure 0 (ball Q₀ (2 * R))).toReal := by
    rw [W.harmonicMeasure_real_apply W.zero_mem_openSet isOpen_ball.measurableSet,
      ← integral_const_mul, ← integral_indicator isOpen_ball.measurableSet,
      ← W.setIntegral_frontier_eq_integral_surfaceMeasure,
      ← W.setIntegral_frontier_eq_integral_surfaceMeasure]
    have hint1 : IntegrableOn (fun Q ↦ W.poissonKernel 0 Q * v Q) (frontier W.openSet)
        W.surfaceMeasure :=
      (W.integrable_surfaceMeasure_of_continuousOn
        ((W.poissonKernel_continuousOn W.zero_mem_openSet).mul
          (hv_c.mono frontier_subset_closure))).integrableOn
    have hint2 : IntegrableOn ((ball Q₀ (2 * R)).indicator fun Q ↦ A ^ 2 * W.poissonKernel 0 Q)
        (frontier W.openSet) W.surfaceMeasure := by
      have h1 : Integrable (fun Q ↦ A ^ 2 * W.poissonKernel 0 Q) W.surfaceMeasure :=
        (W.integrable_surfaceMeasure_of_continuousOn
          (W.poissonKernel_continuousOn W.zero_mem_openSet)).const_mul (A ^ 2)
      exact (h1.indicator isOpen_ball.measurableSet).integrableOn
    refine setIntegral_mono_on hint1 hint2 isClosed_frontier.measurableSet fun Q hQ ↦ ?_
    have hk_nn : 0 ≤ W.poissonKernel 0 Q := W.poissonKernel_nonneg W.zero_mem_openSet hQ
    by_cases hQB : Q ∈ ball Q₀ (2 * R)
    · rw [indicator_of_mem hQB]
      have hη1 : η Q ^ 2 ≤ 1 := by
        have h1 := radialCutoff_nonneg Q₀ R Q
        have h2 := radialCutoff_le_one Q₀ R Q
        nlinarith only [h1, h2]
      have huA : u Q ^ 2 ≤ A ^ 2 := by
        rw [← sq_abs (u Q)]; exact pow_le_pow_left₀ (abs_nonneg _) (hu_cl_bnd Q ⟨hQ, hQB⟩) 2
      have hvA : v Q ≤ A ^ 2 := by
        dsimp only [v]; nlinarith only [hη1, huA, sq_nonneg (u Q), sq_nonneg (η Q)]
      nlinarith only [hk_nn, hvA]
    · rw [indicator_of_notMem hQB]
      dsimp only [v, η]
      rw [radialCutoff_eq_zero_of_not_mem_ball hR hQB]
      simp
  -- Step B: Interior error integral bound via Carleson + `exists_green_le_harmonicMeasure_ball`
  have herr_le : ∫ y in W.openSet, W.green 0 y * errFn y ≤
      4 * ω₃ * C_err * C_carl * C_lo * A ^ 2 * (W.harmonicMeasure 0 (ball Q₀ (2 * R))).toReal := by
    rw [herr_int_eq]
    have hsub_open : W.openSet ∩ ball Q₀ (2 * W.harnackScaleFactor * (2 * R)) ⊆
        W.openSet \ {(0 : Euclid3)} := fun y hy ↦
      ⟨hy.1, fun h0 ↦ h0_not_8κ (h0 ▸ ball_subset_closedBall
        (ball_subset_ball (by nlinarith only [hκ_ge4, hκ_eq, hR]) hy.2))⟩
    have hsub_cl : closure (W.openSet ∩ ball Q₀ (2 * W.harnackScaleFactor * (2 * R))) ⊆
        closure W.openSet \ {(0 : Euclid3)} := by
      refine subset_sdiff.mpr ⟨closure_mono inter_subset_left, ?_⟩
      rw [Set.disjoint_singleton_right]
      intro h0cl
      have hcb : closure (W.openSet ∩ ball Q₀ (2 * W.harnackScaleFactor * (2 * R))) ⊆
          closedBall Q₀ (2 * W.harnackScaleFactor * (2 * R)) :=
        closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall
      exact h0_not_8κ
        (closedBall_subset_closedBall (by nlinarith only [hκ_ge4, hκ_eq, hR]) (hcb h0cl))
    have hG_carl : ∀ y ∈ W.openSet ∩ ball Q₀ (2 * R),
        W.green 0 y ≤ C_carl * W.green 0 (W.corkscrew Q₀ (2 * R)) := fun y hy ↦
      hcarl W hWmin hWmax hWM hQ₀ (by positivity : 0 < 2 * R)
        (by nlinarith only [h8κR, hκ_eq, hκ_ge4, hR])
        ((W.green_harmonicOnNhd W.zero_mem_openSet).mono hsub_open)
        ((W.green_continuousOn W.zero_mem_openSet).mono hsub_cl)
        (fun z hz ↦ W.green_nonneg W.zero_mem_openSet (subset_closure (hsub_open hz).1)
          (hsub_open hz).2)
        (fun Q hQ ↦ W.green_eq_zero_frontier W.zero_mem_openSet hQ.1) y hy
    have h0_not_cork : (0 : Euclid3) ∉
        closedBall (W.corkscrew Q₀ (2 * R)) (W.corkRadiusFactor * (2 * R) / 8) := by
      intro hmem
      have h1 : ‖W.corkscrew Q₀ (2 * R)‖ ≤ W.corkRadiusFactor * (2 * R) / 8 := by
        simpa [mem_closedBall, dist_eq_norm, norm_neg] using hmem
      have h2 : ‖W.corkscrew Q₀ (2 * R) - Q₀‖ ≤ R / 2 := by
        have h2' := W.dist_corkscrew_le hQ₀ (by positivity : 0 ≤ 2 * R)
        linarith only [h2']
      have h3 : W.corkRadiusFactor * (2 * R) / 8 ≤ R / 16 := by
        have h3' := mul_le_mul_of_nonneg_right W.corkRadiusFactor_le_quarter
          (by positivity : 0 ≤ 2 * R)
        linarith only [h3']
      have htri : ‖Q₀‖ ≤ ‖W.corkscrew Q₀ (2 * R)‖ + ‖W.corkscrew Q₀ (2 * R) - Q₀‖ := by
        have h := norm_add_le (W.corkscrew Q₀ (2 * R)) (Q₀ - W.corkscrew Q₀ (2 * R))
        rw [add_sub_cancel, norm_sub_rev] at h
        exact h
      linarith only [h1, h2, h3, htri, hQ₀_norm, hR_small, hrMin]
    have hG_lo : (2 * R) * W.green 0 (W.corkscrew Q₀ (2 * R)) ≤
        C_lo * (W.harmonicMeasure 0 (ball Q₀ (2 * R))).toReal :=
      hlo W hWmin hWmax hWM hQ₀ (by positivity) (by linarith only [hR_small, hrMin, hrMinMax]) 0
        ⟨W.zero_mem_openSet, h0_not_cork⟩
    set M_err : ℝ := C_carl * W.green 0 (W.corkscrew Q₀ (2 * R)) * (C_err / R ^ 2 * A ^ 2)
    have hG_cork_nn : 0 ≤ W.green 0 (W.corkscrew Q₀ (2 * R)) :=
      W.green_nonneg W.zero_mem_openSet
        (subset_closure (W.corkscrew_mem_openSet hQ₀ (by positivity)
          (by rw [hWmax]; linarith only [hR_small, hrMin, hrMinMax])))
        (fun h0 ↦ h0_not_cork (h0 ▸ mem_closedBall_self (by positivity [W.corkRadiusFactor_pos])))
    have hMerr_nn : 0 ≤ M_err := by positivity
    have hpt_err : ∀ y ∈ W.openSet ∩ ball Q₀ (2 * R), W.green 0 y * errFn y ≤ M_err :=
      fun y hy ↦ by
        have hy0 : y ≠ 0 := fun h0 ↦ h0_not_2R (h0 ▸ hy.2)
        have hGnn : 0 ≤ W.green 0 y := W.green_nonneg W.zero_mem_openSet (subset_closure hy.1) hy0
        have hb := hcut_bnds Q₀ hR y
        have hη1 : |η y| ≤ 1 := abs_le.mpr
          ⟨by linarith only [radialCutoff_nonneg Q₀ R y], radialCutoff_le_one Q₀ R y⟩
        have h1 : 14 * ‖gradReal η y‖ ^ 2 + 2 * |η y| * |Δ η y| ≤ C_err / R ^ 2 := by
          have hsq1 : ‖gradReal η y‖ ^ 2 ≤ (C₁ / R) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hb.1 2
          have h2 : |η y| * |Δ η y| ≤ 1 * (C₂ / R ^ 2) :=
            mul_le_mul hη1 hb.2.1 (abs_nonneg _) zero_le_one
          dsimp only [C_err]
          have heq : 14 * (C₁ / R) ^ 2 + 2 * (1 * (C₂ / R ^ 2)) =
              (14 * C₁ ^ 2 + 2 * C₂) / R ^ 2 := by
            field_simp [hR.ne']
          linarith only [hsq1, h2, heq]
        have huA : u y ^ 2 ≤ A ^ 2 := by
          rw [← sq_abs (u y)]; exact pow_le_pow_left₀ (abs_nonneg _) (hA_bnd y hy) 2
        have herr_le_pt : errFn y ≤ C_err / R ^ 2 * A ^ 2 :=
          mul_le_mul h1 huA (sq_nonneg _) (by positivity)
        have herr_nn : 0 ≤ errFn y := by dsimp only [errFn]; positivity
        exact mul_le_mul (hG_carl y hy) herr_le_pt herr_nn (by positivity)
    have hint_lhs : IntegrableOn (fun y ↦ W.green 0 y * errFn y)
        (W.openSet ∩ ball Q₀ (2 * R)) volume :=
      hint_err.mono_set inter_subset_left
    have hmeas_lt : volume (W.openSet ∩ ball Q₀ (2 * R)) < ⊤ :=
      (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
    have hvol_eq : (volume (ball Q₀ (2 * R))).toReal = 8 * ω₃ * R ^ 3 := by
      have h := Measure.addHaar_ball (volume : Measure Euclid3) Q₀ (by positivity : 0 ≤ 2 * R)
      rw [finrank_euclideanSpace_fin] at h
      rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      dsimp only [ω₃]; ring
    calc ∫ y in W.openSet ∩ ball Q₀ (2 * R), W.green 0 y * errFn y
        ≤ ∫ _ in W.openSet ∩ ball Q₀ (2 * R), M_err :=
          setIntegral_mono_on hint_lhs (integrableOn_const hmeas_lt.ne) hmeas2 hpt_err
      _ = (volume (W.openSet ∩ ball Q₀ (2 * R))).toReal * M_err := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def]
      _ ≤ (volume (ball Q₀ (2 * R))).toReal * M_err :=
          mul_le_mul_of_nonneg_right
            (ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono inter_subset_right)) hMerr_nn
      _ = 4 * ω₃ * C_err * C_carl * A ^ 2 *
            ((2 * R) * W.green 0 (W.corkscrew Q₀ (2 * R))) := by
          rw [hvol_eq]; dsimp only [M_err]; field_simp [hR.ne']; ring
      _ ≤ 4 * ω₃ * C_err * C_carl * A ^ 2 *
            (C_lo * (W.harmonicMeasure 0 (ball Q₀ (2 * R))).toReal) :=
          mul_le_mul_of_nonneg_left hG_lo (by positivity)
      _ = 4 * ω₃ * C_err * C_carl * C_lo * A ^ 2 *
            (W.harmonicMeasure 0 (ball Q₀ (2 * R))).toReal := by ring
  -- Step C: Restrict left-hand side to `W.openSet ∩ ball Q₀ R` where `η = 1`, and double `ω_W^0`
  have hlhs_le : ∫ y in W.openSet ∩ ball Q₀ R, W.green 0 y * ‖H y‖ ^ 2 ≤
      ∫ y in W.openSet, W.green 0 y * mainFn y := by
    have hsub1 : W.openSet ∩ ball Q₀ R ⊆ W.openSet := inter_subset_left
    have hmeas1 : MeasurableSet (W.openSet ∩ ball Q₀ R) :=
      W.isOpen_openSet.measurableSet.inter isOpen_ball.measurableSet
    have heq_on : EqOn (fun y ↦ W.green 0 y * ‖H y‖ ^ 2)
        (fun y ↦ W.green 0 y * mainFn y) (W.openSet ∩ ball Q₀ R) := fun y hy ↦ by
      simp only [mainFn, η, radialCutoff_eq_one_of_mem_closedBall hR (ball_subset_closedBall hy.2),
        one_pow, one_mul]
    rw [setIntegral_congr_fun hmeas1 heq_on]
    refine setIntegral_mono_set hint_main ?_ hsub1.eventuallySubset
    filter_upwards [ae_restrict_mem W.isOpen_openSet.measurableSet] with y hy
    by_cases hy0 : y = 0
    · subst hy0; simp [mainFn, hmain_out 0 h0_not_2R]
    · exact mul_nonneg (W.green_nonneg W.zero_mem_openSet (subset_closure hy) hy0)
        (by dsimp only [mainFn]; positivity)
  have hdoub : (W.harmonicMeasure 0 (ball Q₀ (2 * R))).toReal ≤
      C_db * (W.harmonicMeasure 0 (ball Q₀ R)).toReal :=
    hdb W hWmin hWmax hWM hQ₀ hR h8κR 0 ⟨W.zero_mem_openSet, h0_not_8κ⟩
  calc ∫ y in W.openSet ∩ ball Q₀ R, W.green 0 y * ‖H y‖ ^ 2
      ≤ (1 + 4 * ω₃ * C_err * C_carl * C_lo) * A ^ 2 *
          (W.harmonicMeasure 0 (ball Q₀ (2 * R))).toReal := by
        linarith only [hlhs_le, hmain_le_sum, hbdry_le, herr_le]
    _ ≤ (1 + 4 * ω₃ * C_err * C_carl * C_lo) * A ^ 2 *
          (C_db * (W.harmonicMeasure 0 (ball Q₀ R)).toReal) :=
        mul_le_mul_of_nonneg_left hdoub (by positivity)
    _ = C_loc * A ^ 2 * (W.harmonicMeasure 0 (ball Q₀ R)).toReal := by
        dsimp only [C_loc]; ring

/-- Uniform interior Green lower bound for points with `Metric.infDist y W.openSetᶜ ≥ r_thresh`. -/
private lemma exists_green_zero_lower_of_infDist_ge {rMin rMax M r_thresh : ℝ}
    (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) (hr_th : 0 < r_thresh) :
    ∃ c_G > 0,
      ∀ (W : SmoothStarDomain), W.rMin = rMin → W.rMax = rMax → W.M = M →
      ∀ {y : Euclid3}, y ∈ W.openSet → y ≠ 0 → r_thresh ≤ Metric.infDist y W.openSetᶜ →
        c_G ≤ W.green 0 y := by
  have hrMax : 0 < rMax := hrMin.trans_le hrMinMax
  set L_W : ℝ := Real.sqrt (rMin ^ 2 + M ^ 2) / rMin ^ 2
  have hLW_pos : 0 < L_W := div_pos (Real.sqrt_pos.mpr (by positivity)) (sq_pos_of_pos hrMin)
  set ρ_seg : ℝ := min (rMin / 8) (r_thresh / (4 * rMax * L_W))
  have hρ_pos : 0 < ρ_seg := lt_min (by positivity) (by positivity)
  set N_seg : ℕ := Nat.floor (rMax / (ρ_seg / 2)) + 1
  set c_G : ℝ := (4 * Real.pi * rMin)⁻¹ / (27 : ℝ) ^ N_seg
  have hcG_pos : 0 < c_G := by positivity [Real.pi_pos]
  refine ⟨c_G, hcG_pos, fun W hWmin hWmax hWM {y} hyW hy0 hδ_ge ↦ ?_⟩
  have hLW_eq : W.gaugeLipConst = L_W := by rw [W.gaugeLipConst_def, hWmin, hWM]
  have hball_0 : ball (0 : Euclid3) rMin ⊆ W.openSet := fun z hz ↦ by
    rw [W.mem_openSet_iff]
    have h1 : ‖z‖ < rMin := by simpa [mem_ball_zero_iff] using hz
    have h2 : W.gauge z ≤ ‖z‖ / rMin := hWmin ▸ W.gauge_le_div_rMin z
    have h3 : ‖z‖ / rMin < 1 := (div_lt_one hrMin).mpr h1
    linarith
  have hnear := (W.green_ge_near_pole W.zero_mem_openSet hrMin hball_0).2
  by_cases hyn : ‖y‖ ≤ rMin / 2
  · have h1 := hnear y (subset_closure hyW) hy0 (by simpa using hyn)
    have h2 : (4 * Real.pi * rMin)⁻¹ ≤ (8 * Real.pi * ‖y - 0‖)⁻¹ := by
      rw [sub_zero]
      exact inv_anti₀ (by positivity [Real.pi_pos, norm_pos_iff.mpr hy0])
        (by nlinarith [Real.pi_pos])
    have h27 : (1 : ℝ) ≤ (27 : ℝ) ^ N_seg := one_le_pow₀ (by norm_num)
    calc c_G ≤ (4 * Real.pi * rMin)⁻¹ := div_le_self (by positivity [Real.pi_pos]) h27
      _ ≤ W.green 0 y := h2.trans h1
  · push Not at hyn
    have hyn_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let s₀ : ℝ := rMin / (2 * ‖y‖)
    have hs₀_pos : 0 < s₀ := by positivity
    have hs₀_lt1 : s₀ < 1 := (div_lt_one (by positivity)).mpr (by linarith only [hyn])
    let a : Euclid3 := s₀ • y
    have ha_norm : ‖a‖ = rMin / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hs₀_pos.le]
      dsimp only [s₀]; field_simp [hyn_pos.ne']
    have ha0 : a ≠ 0 := norm_pos_iff.mp (by rw [ha_norm]; positivity)
    have ha_in : a ∈ W.openSet :=
      hball_0 (by rw [mem_ball_zero_iff, ha_norm]; linarith only [hrMin])
    have hGa : (4 * Real.pi * rMin)⁻¹ ≤ W.green 0 a := by
      have h1 := hnear a (subset_closure ha_in) ha0 (by simp [ha_norm])
      simpa [sub_zero, ha_norm, show 8 * Real.pi * (rMin / 2) = 4 * Real.pi * rMin by ring] using h1
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
        ball ((1 - t) • a + t • y) (4 * ρ_seg) ⊆ W.openSet \ {(0 : Euclid3)} := fun t ht z hz ↦ by
      set c_t : ℝ := (1 - t) * s₀ + t
      have hct_ge : s₀ ≤ c_t := by dsimp only [c_t]; nlinarith only [ht.1, ht.2, hs₀_lt1]
      have hct_le : c_t ≤ 1 := by dsimp only [c_t]; nlinarith only [ht.1, ht.2, hs₀_lt1]
      have hct_pos : 0 < c_t := hs₀_pos.trans_le hct_ge
      have hzt_eq : (1 - t) • a + t • y = c_t • y := by
        dsimp only [a, c_t]; module
      rw [hzt_eq, mem_ball, dist_eq_norm] at hz
      have h4ρ_rMin : 4 * ρ_seg ≤ rMin / 2 := by
        have h1 : ρ_seg ≤ rMin / 8 := min_le_left _ _
        linarith only [h1]
      have h4ρ_gap : 4 * ρ_seg ≤ r_thresh / (rMax * L_W) := by
        have h1 : ρ_seg ≤ r_thresh / (4 * rMax * L_W) := min_le_right _ _
        have heq : 4 * (r_thresh / (4 * rMax * L_W)) = r_thresh / (rMax * L_W) := by
          field_simp [hrMax.ne', hLW_pos.ne']
        linarith only [h1, heq]
      have h1mg : r_thresh / rMax ≤ 1 - W.gauge y := by
        have h1 := hWmax ▸ W.infDist_compl_le hyW
        rw [div_le_iff₀ hrMax]; linarith only [h1, hδ_ge]
      have hgt : W.gauge (c_t • y) ≤ W.gauge y := by
        rw [W.gauge_smul hct_pos]; nlinarith only [hct_le, W.gauge_nonneg y]
      have hz_in : z ∈ W.openSet := by
        refine W.ball_gauge_subset_openSet (c_t • y) ?_
        rw [mem_ball, dist_eq_norm]
        have hrad : r_thresh / (rMax * L_W) ≤ (1 - W.gauge (c_t • y)) / W.gaugeLipConst := by
          rw [hLW_eq, div_le_div_iff₀ (mul_pos hrMax hLW_pos) hLW_pos]
          have h2 : r_thresh ≤ (1 - W.gauge y) * rMax := (div_le_iff₀ hrMax).mp h1mg
          have h3 : r_thresh ≤ (1 - W.gauge (c_t • y)) * rMax := by nlinarith only [h2, hgt, hrMax]
          nlinarith only [h3, hLW_pos]
        linarith only [hz, h4ρ_gap, hrad]
      have hz_ne0 : z ≠ 0 := by
        intro h0; subst h0
        have hnorm_ct : rMin / 2 ≤ ‖c_t • y‖ := by
          rw [norm_smul, Real.norm_of_nonneg hct_pos.le]
          have h1 : s₀ * ‖y‖ = rMin / 2 := by dsimp only [s₀]; field_simp [hyn_pos.ne']
          nlinarith only [hct_ge, hyn_pos, h1]
        rw [zero_sub, norm_neg] at hz
        linarith only [hz, h4ρ_rMin, hnorm_ct]
      exact ⟨hz_in, hz_ne0⟩
    have hhar := harnack_segment (W.green_harmonicOnNhd W.zero_mem_openSet)
      (fun z hz ↦ W.green_nonneg W.zero_mem_openSet (subset_closure hz.1) hz.2) hρ_pos hseg
    have hdist_le : ‖y - a‖ ≤ rMax := by
      have hsub : y - a = (1 - s₀) • y := by dsimp only [a]; module
      rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith)]
      have hy_rMax : ‖y‖ ≤ rMax := by
        have h1 : ‖y‖ = W.gauge y * W.ρ y := by
          rw [W.gauge_apply, div_mul_cancel₀ _ (W.ρ_ne_zero hy0)]
        have h2 : W.gauge y < 1 := W.mem_openSet_iff.mp hyW
        have h3 : W.ρ y ≤ rMax := hWmax ▸ W.hρ_hi y hy0
        nlinarith [W.ρ_pos hy0]
      nlinarith [hs₀_pos]
    have hfl_le : Nat.floor (‖y - a‖ / (ρ_seg / 2)) + 1 ≤ N_seg :=
      Nat.add_le_add_right (Nat.floor_mono (div_le_div_of_nonneg_right hdist_le (by positivity))) 1
    have hpow_le : (27 : ℝ) ^ (Nat.floor (‖y - a‖ / (ρ_seg / 2)) + 1) ≤ (27 : ℝ) ^ N_seg :=
      pow_le_pow_right₀ (by norm_num) hfl_le
    have hGy_nn : 0 ≤ W.green 0 y := W.green_nonneg W.zero_mem_openSet (subset_closure hyW) hy0
    have hcomb : (4 * Real.pi * rMin)⁻¹ ≤ (27 : ℝ) ^ N_seg * W.green 0 y :=
      hGa.trans (hhar.trans (mul_le_mul_of_nonneg_right hpow_le hGy_nn))
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)

/-- **Harmonic measure of a boundary cone cap controlled by Green's function**: for every
`SmoothStarDomain` `W` with parameters `(rMin, rMax, M)` and aperture `β' ≥ 1`, there exists
`C_ωG > 0` depending only on `(rMin, rMax, M, β')` such that for every `y ∈ W.openSet \ {0}`,
$$\omega_W^0(B(y, \beta' \delta_W(y))) \le C_{\omega G} \delta_W(y) G_W(0, y).$$ -/
theorem exists_harmonicMeasure_cone_le_green {rMin rMax M β' : ℝ}
    (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) (hM : 0 ≤ M) (hβ' : 1 ≤ β') :
    ∃ C_ωG > 0,
      ∀ (W : SmoothStarDomain), W.rMin = rMin → W.rMax = rMax → W.M = M →
      ∀ {y : Euclid3}, y ∈ W.openSet → y ≠ 0 →
        W.harmonicMeasure 0 (ball y (β' * Metric.infDist y W.openSetᶜ)) ≤
          ENNReal.ofReal (C_ωG * Metric.infDist y W.openSetᶜ * W.green 0 y) := by
  have hrMax : 0 < rMax := hrMin.trans_le hrMinMax
  obtain ⟨C_hi, hC_hi, hhi⟩ := exists_harmonicMeasure_ball_le_green hrMin hrMinMax hM
  obtain ⟨C_d, _, hdoub0⟩ := exists_isDoublingMeasureWith_harmonicMeasure_zero hrMin hrMinMax hM
  set κ : ℝ := 4 * (1 + (2 * M + 2 * rMax) / rMin)
  have hκ_ge4 : 4 ≤ κ := by
    have h0 : 0 ≤ (2 * M + 2 * rMax) / rMin := by positivity
    linarith only [h0]
  set r_thresh : ℝ := rMin / (16 * κ)
  have hrth_pos : 0 < r_thresh := by positivity
  obtain ⟨c_G, hc_G, hG_int⟩ := exists_green_zero_lower_of_infDist_ge hrMin hrMinMax hrth_pos
  set L_W : ℝ := Real.sqrt (rMin ^ 2 + M ^ 2) / rMin ^ 2
  have hLW_pos : 0 < L_W := div_pos (Real.sqrt_pos.mpr (by positivity)) (sq_pos_of_pos hrMin)
  set L_g : ℝ := L_W * rMax
  have hLg_pos : 0 < L_g := mul_pos hLW_pos hrMax
  set c_cork : ℝ := 1 / (4 * rMax * L_W)
  have hccork_pos : 0 < c_cork := by positivity
  set C_d_r : ℝ := max (C_d : ℝ) 1
  have hCdr_ge1 : 1 ≤ C_d_r := le_max_right _ _
  set K_b : ℕ := Nat.ceil (Real.logb 2 (β' + L_g)) + 1
  set N_b : ℕ := Nat.floor (8 * (L_g + 1 / 4) / c_cork) + 1
  set C_macro : ℝ := (r_thresh * c_G)⁻¹
  set C_bdry : ℝ := C_d_r ^ (K_b + 1) * C_hi * (27 : ℝ) ^ N_b
  set C_ωG : ℝ := max C_macro C_bdry
  have hCωG_pos : 0 < C_ωG := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_ωG, hCωG_pos, fun W hWmin hWmax hWM {y} hyW hy0 ↦ ?_⟩
  have : IsProbabilityMeasure (W.harmonicMeasure 0) :=
    W.isProbabilityMeasure_harmonicMeasure W.zero_mem_openSet
  have hκ_eq : W.harnackScaleFactor = κ := by rw [W.harnackScaleFactor_def, hWmin, hWmax, hWM]
  have hLW_eq : W.gaugeLipConst = L_W := by rw [W.gaugeLipConst_def, hWmin, hWM]
  have hccork_eq : W.corkRadiusFactor = c_cork := by
    rw [W.corkRadiusFactor_def, hWmax, hLW_eq]
  set δ : ℝ := Metric.infDist y W.openSetᶜ
  have hδ_pos : 0 < δ :=
    lt_of_lt_of_le
      (div_pos (by linarith only [W.mem_openSet_iff.mp hyW]) W.gaugeLipConst_pos)
      (W.infDist_compl_ge y)
  have hGy_nn : 0 ≤ W.green 0 y := W.green_nonneg W.zero_mem_openSet (subset_closure hyW) hy0
  by_cases hδ_big : r_thresh ≤ δ
  · have hG_ge : c_G ≤ W.green 0 y := hG_int W hWmin hWmax hWM hyW hy0 hδ_big
    have h1_le : (1 : ℝ) ≤ C_ωG * δ * W.green 0 y := by
      have hC_ge : C_macro ≤ C_ωG := le_max_left _ _
      calc (1 : ℝ) = C_macro * r_thresh * c_G := by
            dsimp only [C_macro]; field_simp [hrth_pos.ne', hc_G.ne']
        _ ≤ C_ωG * δ * W.green 0 y := by gcongr
    calc W.harmonicMeasure 0 (ball y (β' * δ))
        ≤ W.harmonicMeasure 0 univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal 1 := by rw [measure_univ, ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal (C_ωG * δ * W.green 0 y) := ENNReal.ofReal_le_ofReal h1_le
  · push Not at hδ_big
    -- Boundary layer `δ < r_thresh`: project radially to `Q_y ∈ ∂W`
    have hgy_pos : 0 < W.gauge y := by
      rw [W.gauge_apply]; exact div_pos (norm_pos_iff.mpr hy0) (W.ρ_pos hy0)
    let Q_y : Euclid3 := (W.gauge y)⁻¹ • y
    have hQy_fr : Q_y ∈ frontier W.openSet := by
      rw [W.frontier_openSet_eq]
      change W.gauge ((W.gauge y)⁻¹ • y) = 1
      rw [W.gauge_smul (inv_pos.mpr hgy_pos), inv_mul_cancel₀ hgy_pos.ne']
    have hQy_norm : rMin ≤ ‖Q_y‖ := hWmin ▸ W.norm_ge_rMin_of_mem_frontier hQy_fr
    have h1mg_le : 1 - W.gauge y ≤ L_W * δ := by
      have h1 := W.infDist_compl_ge y
      rw [hLW_eq, div_le_iff₀ hLW_pos] at h1
      linarith only [h1]
    have hyQy : ‖y - Q_y‖ ≤ L_g * δ := by
      have hsub : y - Q_y = (-(1 - W.gauge y) / W.gauge y) • y := by
        dsimp only [Q_y]
        rw [show y - (W.gauge y)⁻¹ • y = (1 - (W.gauge y)⁻¹) • y by rw [sub_smul, one_smul]]
        congr 1; field_simp [hgy_pos.ne']; ring
      have hynorm : ‖y‖ = W.gauge y * W.ρ y := by
        rw [W.gauge_apply, div_mul_cancel₀ _ (W.ρ_ne_zero hy0)]
      have h1mg_pos : 0 < 1 - W.gauge y := by linarith only [W.mem_openSet_iff.mp hyW]
      rw [hsub, norm_smul, Real.norm_eq_abs, neg_div, abs_neg,
        abs_of_nonneg (div_nonneg h1mg_pos.le hgy_pos.le), hynorm, ← mul_assoc,
        div_mul_cancel₀ _ hgy_pos.ne']
      calc (1 - W.gauge y) * W.ρ y ≤ (L_W * δ) * rMax :=
            mul_le_mul h1mg_le (hWmax ▸ W.hρ_hi y hy0) (W.ρ_pos hy0).le (by positivity)
        _ = L_g * δ := by dsimp only [L_g]; ring
    -- Ball inclusion `ball y (β' * δ) ⊆ closedBall Q_y ((β' + L_g) * δ)`
    have hball_sub : ball y (β' * δ) ⊆ closedBall Q_y ((β' + L_g) * δ) := fun z hz ↦ by
      rw [mem_ball, dist_eq_norm] at hz
      rw [mem_closedBall, dist_eq_norm]
      have htri : ‖z - Q_y‖ ≤ ‖z - y‖ + ‖y - Q_y‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (z - y) (y - Q_y)
      linarith only [hz, hyQy, htri]
    -- Scale harmonic measure via global doubling from `ball Q_y δ`
    have hKb_ge : (β' + L_g) * δ ≤ (2 : ℝ) ^ K_b * δ := by
      have hlog : Real.logb 2 (β' + L_g) ≤ (K_b : ℝ) := by
        have h1 := Nat.le_ceil (Real.logb 2 (β' + L_g))
        dsimp only [K_b]; push_cast; linarith only [h1]
      have h2pow : β' + L_g ≤ (2 : ℝ) ^ K_b := by
        calc β' + L_g = (2 : ℝ) ^ Real.logb 2 (β' + L_g) :=
              (Real.rpow_logb two_pos one_lt_two.ne' (by positivity)).symm
          _ ≤ (2 : ℝ) ^ (K_b : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hlog
          _ = (2 : ℝ) ^ K_b := Real.rpow_natCast 2 K_b
      exact mul_le_mul_of_nonneg_right h2pow hδ_pos.le
    have hdoub_app := hdoub0 W hWmin hWmax hWM
    have hhm_step : ∀ (K : ℕ) {r₁ : ℝ}, 0 < r₁ →
        W.harmonicMeasure 0 (closedBall Q_y ((2 : ℝ) ^ K * r₁)) ≤
          ENNReal.ofReal (C_d_r ^ K) * W.harmonicMeasure 0 (closedBall Q_y r₁) := by
      intro K
      induction K with
      | zero => intro r₁ _; simp
      | succ K ih =>
        intro r₁ hr₁
        have hpow : (2 : ℝ) ^ (K + 1) * r₁ = 2 * ((2 : ℝ) ^ K * r₁) := by ring
        rw [hpow, pow_succ', ENNReal.ofReal_mul (by positivity)]
        have hd1 := hdoub_app ⟨Q_y, hQy_fr⟩ (by positivity : 0 < (2 : ℝ) ^ K * r₁)
        rw [W.harmonicMeasureBoundary_closedBall 0 ⟨Q_y, hQy_fr⟩,
          W.harmonicMeasureBoundary_closedBall 0 ⟨Q_y, hQy_fr⟩] at hd1
        have hCd_le : (C_d : ℝ≥0∞) ≤ ENNReal.ofReal C_d_r := by
          rw [ENNReal.ofReal_eq_coe_nnreal (by linarith only [hCdr_ge1])]
          exact_mod_cast le_max_left (C_d : ℝ) 1
        calc W.harmonicMeasure 0 (closedBall Q_y (2 * ((2 : ℝ) ^ K * r₁)))
            ≤ (C_d : ℝ≥0∞) * W.harmonicMeasure 0 (closedBall Q_y ((2 : ℝ) ^ K * r₁)) := hd1
          _ ≤ ENNReal.ofReal C_d_r *
                (ENNReal.ofReal (C_d_r ^ K) * W.harmonicMeasure 0 (closedBall Q_y r₁)) :=
              mul_le_mul' hCd_le (ih hr₁)
          _ = ENNReal.ofReal C_d_r * ENNReal.ofReal (C_d_r ^ K) *
                W.harmonicMeasure 0 (closedBall Q_y r₁) := (mul_assoc ..).symm
    have hhm_scale : W.harmonicMeasure 0 (closedBall Q_y ((β' + L_g) * δ)) ≤
        ENNReal.ofReal (C_d_r ^ (K_b + 1)) * W.harmonicMeasure 0 (ball Q_y δ) := by
      have hcb_in : closedBall Q_y (δ / 2) ⊆ ball Q_y δ :=
        closedBall_subset_ball (by linarith only [hδ_pos])
      have hrad : (β' + L_g) * δ ≤ (2 : ℝ) ^ (K_b + 1) * (δ / 2) := by
        calc (β' + L_g) * δ ≤ (2 : ℝ) ^ K_b * δ := hKb_ge
          _ = (2 : ℝ) ^ (K_b + 1) * (δ / 2) := by ring
      calc W.harmonicMeasure 0 (closedBall Q_y ((β' + L_g) * δ))
          ≤ W.harmonicMeasure 0 (closedBall Q_y ((2 : ℝ) ^ (K_b + 1) * (δ / 2))) :=
            measure_mono (closedBall_subset_closedBall hrad)
        _ ≤ ENNReal.ofReal (C_d_r ^ (K_b + 1)) * W.harmonicMeasure 0 (closedBall Q_y (δ / 2)) :=
            hhm_step (K_b + 1) (by positivity)
        _ ≤ ENNReal.ofReal (C_d_r ^ (K_b + 1)) * W.harmonicMeasure 0 (ball Q_y δ) :=
            mul_le_mul_of_nonneg_left (measure_mono hcb_in) zero_le
    -- Apply `exists_harmonicMeasure_ball_le_green` at `(Q_y, δ)`
    have h4κδ : 4 * W.harnackScaleFactor * δ ≤ rMin / 2 := by
      rw [hκ_eq]
      have h1 : 16 * κ * r_thresh = rMin := by
        dsimp only [r_thresh]; field_simp [show κ ≠ 0 by linarith only [hκ_ge4]]
      nlinarith only [hδ_big, hκ_ge4, h1, hrMin]
    have h0_not_4κ : (0 : Euclid3) ∉ closedBall Q_y (4 * W.harnackScaleFactor * δ) := by
      intro hmem
      have h1 : ‖Q_y‖ ≤ 4 * W.harnackScaleFactor * δ := by
        simpa [mem_closedBall, dist_eq_norm, norm_neg] using hmem
      linarith only [hQy_norm, h4κδ, h1, hrMin]
    have hhm_green : (W.harmonicMeasure 0 (ball Q_y δ)).toReal ≤
        C_hi * δ * W.green 0 (W.corkscrew Q_y δ) :=
      hhi W hWmin hWmax hWM hQy_fr hδ_pos h4κδ 0 ⟨W.zero_mem_openSet, h0_not_4κ⟩
    -- Radial Harnack chain from `a = W.corkscrew Q_y δ` to `y`
    let a : Euclid3 := W.corkscrew Q_y δ
    set ρ_b : ℝ := c_cork * δ / 4
    have hρb_pos : 0 < ρ_b := by positivity
    have hδ_le_rMin64 : δ ≤ rMin / 64 := by
      have h1 : r_thresh ≤ rMin / 64 := by
        dsimp only [r_thresh]
        exact div_le_div_of_nonneg_left hrMin.le (by norm_num) (by linarith only [hκ_ge4])
      linarith only [h1, hδ_big]
    have hy_norm_ge : rMin / 2 ≤ ‖y‖ := by
      have hball_0 : ball (0 : Euclid3) rMin ⊆ W.openSet := fun z hz ↦ by
        rw [W.mem_openSet_iff]
        have h1 : ‖z‖ < rMin := by simpa [mem_ball_zero_iff] using hz
        have h2 : W.gauge z ≤ ‖z‖ / rMin := hWmin ▸ W.gauge_le_div_rMin z
        have h3 : ‖z‖ / rMin < 1 := (div_lt_one hrMin).mpr h1
        linarith only [h2, h3]
      have hrMin_le : rMin ≤ ‖y‖ + δ := by
        by_contra! hlt
        obtain ⟨z, hz_compl, hdz⟩ := (Metric.infDist_lt_iff
          ⟨Q_y, (W.isOpen_openSet.frontier_eq ▸ hQy_fr).2⟩).mp
          (show Metric.infDist y W.openSetᶜ < rMin - ‖y‖ by linarith only [hlt])
        have hz_norm : ‖z‖ < rMin := by
          have htri : ‖z‖ ≤ ‖y‖ + ‖z - y‖ := by
            simpa [sub_add_cancel] using (norm_add_le (z - y) y).trans_eq (add_comm _ _)
          rw [dist_comm, dist_eq_norm] at hdz; linarith only [htri, hdz, hlt]
        exact hz_compl (hball_0 (by simpa [mem_ball_zero_iff] using hz_norm))
      linarith only [hrMin_le, hδ_le_rMin64, hrMin]
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
        ball ((1 - t) • a + t • y) (4 * ρ_b) ⊆ W.openSet \ {(0 : Euclid3)} := fun t ht z hz ↦ by
      set s_a : ℝ := 1 - δ / (4 * rMax)
      set s_y : ℝ := W.gauge y
      set s_t : ℝ := (1 - t) * s_a + t * s_y
      have hsa_ge : 1 / 2 ≤ s_a := by
        have h1 : δ / (4 * rMax) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith only [hδ_le_rMin64, hrMin, hrMinMax]
        linarith only [h1]
      have hsy_pos : 0 < s_y := hgy_pos
      have hst_pos : 0 < s_t := by
        have h1 : 0 ≤ (1 - t) * s_a :=
          mul_nonneg (by linarith only [ht.2]) (by linarith only [hsa_ge])
        rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
        · simp [s_t]; linarith only [hsa_ge]
        · linarith only [h1, mul_pos ht_pos hsy_pos]
      have ha_eq : a = s_a • Q_y := by simp [a, s_a, hWmax]
      have hy_eq : y = s_y • Q_y := by
        simp only [Q_y, s_y, smul_smul, mul_inv_cancel₀ hgy_pos.ne', one_smul]
      have hzt_eq : (1 - t) • a + t • y = s_t • Q_y := by
        rw [ha_eq, hy_eq]; dsimp only [s_t]; module
      have h1msy : δ / rMax ≤ 1 - s_y := by
        have h1 := hWmax ▸ W.infDist_compl_le hyW
        rw [div_le_iff₀ hrMax]; linarith only [h1]
      have h1mst : δ / (4 * rMax) ≤ 1 - s_t := by
        have h1 : 1 - s_t = (1 - t) * (1 - s_a) + t * (1 - s_y) := by dsimp only [s_t]; ring
        have h2 : 1 - s_a = δ / (4 * rMax) := by dsimp only [s_a]; ring
        have h3 : δ / (4 * rMax) ≤ 1 - s_y := by
          have h3' : δ / (4 * rMax) ≤ δ / rMax :=
            div_le_div_of_nonneg_left hδ_pos.le hrMax (by linarith only [hrMax])
          linarith only [h3', h1msy]
        nlinarith only [ht.1, ht.2, h1, h2, h3]
      have hg_zt : W.gauge (s_t • Q_y) = s_t := by
        have hQg : W.gauge Q_y = 1 := by rwa [W.frontier_openSet_eq] at hQy_fr
        rw [W.gauge_smul hst_pos, hQg, mul_one]
      rw [hzt_eq, mem_ball, dist_eq_norm] at hz
      have hz_in : z ∈ W.openSet := by
        refine W.ball_gauge_subset_openSet (s_t • Q_y) ?_
        rw [mem_ball, dist_eq_norm, hg_zt, hLW_eq]
        have hrad : 4 * ρ_b ≤ (1 - s_t) / L_W := by
          have h1 : 4 * ρ_b = (δ / (4 * rMax)) / L_W := by
            dsimp only [ρ_b, c_cork]; field_simp [hrMax.ne', hLW_pos.ne']
          rw [h1]; exact div_le_div_of_nonneg_right h1mst hLW_pos.le
        linarith only [hz, hrad]
      have hz_ne0 : z ≠ 0 := by
        intro h0; subst h0
        have h1 : ‖a‖ = s_a * ‖Q_y‖ :=
          (congrArg norm ha_eq).trans ((norm_smul s_a Q_y).trans
            (by rw [Real.norm_of_nonneg (by linarith only [hsa_ge])]))
        have h2 : ‖y‖ = s_y * ‖Q_y‖ :=
          (congrArg norm hy_eq).trans ((norm_smul s_y Q_y).trans
            (by rw [Real.norm_of_nonneg hsy_pos.le]))
        have ha_norm : rMin / 2 ≤ ‖a‖ := by nlinarith only [h1, hsa_ge, hQy_norm, hrMin]
        have hst_norm : rMin / 2 ≤ ‖s_t • Q_y‖ := by
          rw [norm_smul, Real.norm_of_nonneg hst_pos.le]
          dsimp only [s_t]
          nlinarith only [ht.1, ht.2, h1, h2, ha_norm, hy_norm_ge]
        have h4ρ_le : 4 * ρ_b ≤ rMin / 4 := by
          have h1 : c_cork ≤ 1 / 4 := hccork_eq ▸ W.corkRadiusFactor_le_quarter
          have h2 : 4 * ρ_b = c_cork * δ := by dsimp only [ρ_b]; ring
          nlinarith only [h1, h2, hδ_le_rMin64, hδ_pos, hrMin]
        rw [zero_sub, norm_neg] at hz
        linarith only [hz, hst_norm, h4ρ_le, hrMin]
      exact ⟨hz_in, hz_ne0⟩
    have hhar := harnack_segment (W.green_harmonicOnNhd W.zero_mem_openSet)
      (fun z hz ↦ W.green_nonneg W.zero_mem_openSet (subset_closure hz.1) hz.2) hρb_pos hseg
    have hdist_ay : ‖y - a‖ ≤ (L_g + 1 / 4) * δ := by
      have htri : ‖y - a‖ ≤ ‖y - Q_y‖ + ‖Q_y - a‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (y - Q_y) (Q_y - a)
      have haQ : ‖Q_y - a‖ ≤ δ / 4 := by
        rw [norm_sub_rev]; exact W.dist_corkscrew_le hQy_fr hδ_pos.le
      linarith only [htri, hyQy, haQ]
    have hfl_le : Nat.floor (‖y - a‖ / (ρ_b / 2)) + 1 ≤ N_b := by
      refine Nat.add_le_add_right (Nat.floor_mono ?_) 1
      calc ‖y - a‖ / (ρ_b / 2) ≤ ((L_g + 1 / 4) * δ) / (ρ_b / 2) :=
            div_le_div_of_nonneg_right hdist_ay (by positivity)
        _ = 8 * (L_g + 1 / 4) / c_cork := by
            dsimp only [ρ_b]; field_simp [hccork_pos.ne', hδ_pos.ne']; ring
    have hG_ay : W.green 0 a ≤ (27 : ℝ) ^ N_b * W.green 0 y :=
      hhar.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hfl_le) hGy_nn)
    have hC_ge : C_bdry ≤ C_ωG := le_max_right _ _
    have hhm_real : W.harmonicMeasure 0 (ball Q_y δ) =
        ENNReal.ofReal (W.harmonicMeasure 0 (ball Q_y δ)).toReal :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    calc W.harmonicMeasure 0 (ball y (β' * δ))
        ≤ W.harmonicMeasure 0 (closedBall Q_y ((β' + L_g) * δ)) := measure_mono hball_sub
      _ ≤ ENNReal.ofReal (C_d_r ^ (K_b + 1)) * W.harmonicMeasure 0 (ball Q_y δ) := hhm_scale
      _ = ENNReal.ofReal (C_d_r ^ (K_b + 1) * (W.harmonicMeasure 0 (ball Q_y δ)).toReal) := by
          conv_lhs => rw [hhm_real]
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (C_ωG * δ * W.green 0 y) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc C_d_r ^ (K_b + 1) * (W.harmonicMeasure 0 (ball Q_y δ)).toReal
              ≤ C_d_r ^ (K_b + 1) * (C_hi * δ * W.green 0 a) :=
                mul_le_mul_of_nonneg_left hhm_green (by positivity)
            _ ≤ C_d_r ^ (K_b + 1) * (C_hi * δ * ((27 : ℝ) ^ N_b * W.green 0 y)) := by
                gcongr
            _ = C_bdry * δ * W.green 0 y := by dsimp only [C_bdry]; ring
            _ ≤ C_ωG * δ * W.green 0 y := by gcongr

end

end MeasureTheory
