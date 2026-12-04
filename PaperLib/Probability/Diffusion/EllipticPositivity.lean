module

public import PaperLib.Probability.Diffusion.Generator
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.Probability.HypoellipticDiffusion.SobolevBootstrap
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Local Hypoelliptic Smooth Densities, Hopf Strong Positivity, and Bounded-Ratio Uniqueness

Reusable PDE and ergodic infrastructure for hypoelliptic and locally elliptic diffusions:
1. **Ball-localized Hörmander regularity** (`exists_local_smooth_density_of_ball_invariant`):
   local $C^\infty$ nonnegative Lebesgue density on `Metric.ball x₀ r`.
2. **Coordinate-directional elliptic operators and Hopf strong positivity** (`ellipticOp`,
   `pos_of_elliptic_supersolution`): global positivity $\rho > 0$ of nonnegative $C^2$
   supersolutions $\mathcal{E}_{a, B, c}\rho \le 0$ ($a > 0$) with $\rho(x_1) > 0$.
3. **Classical Fokker–Planck adjoint PDE** (`ellipticOp_eq_zero_of_ball_invariant_density`):
   pointwise formal-adjoint PDE on balls.
4. **Bakry–Émery carré du champ calculus and bounded-ratio uniqueness**
   (`bilinearCarreDuChamp_mul_of_isDiffusionOperatorOn`, `neg_half_sq_add_mul_diffusion_eq`,
   `integral_carreDuChamp_eq_zero_of_withDensity_cutoff`).
5. **Non-vacuity witnesses and sharpness counterexamples** (`ellipticOp_gaussian_fin_one_eq_zero`,
   `exists_nonneg_supersolution_not_pos_of_zero_diffusion`,
   `exists_sign_changing_supersolution_not_pos`).

## Main declarations
* `ProbabilityTheory.exists_local_smooth_density_of_ball_invariant`, `ProbabilityTheory.ellipticOp`,
  `ProbabilityTheory.ellipticOp_def`, `ProbabilityTheory.ellipticOp_apply`
* `ProbabilityTheory.pos_of_elliptic_supersolution`,
  `ProbabilityTheory.ellipticOp_eq_zero_of_ball_invariant_density`
* `ProbabilityTheory.bilinearCarreDuChamp_mul_of_isDiffusionOperatorOn`,
  `ProbabilityTheory.neg_half_sq_add_mul_diffusion_eq`,
  `ProbabilityTheory.integral_carreDuChamp_eq_zero_of_withDensity_cutoff`
* `ProbabilityTheory.ellipticOp_gaussian_fin_one_eq_zero`,
  `ProbabilityTheory.exists_nonneg_supersolution_not_pos_of_zero_diffusion`,
  `ProbabilityTheory.exists_sign_changing_supersolution_not_pos`
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real Set
open scoped ContDiff ENNReal SchwartzMap LineDeriv BesselPotentialSpace InnerProductSpace

namespace ProbabilityTheory

private abbrev coordD {n : ℕ} (i : Fin n) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := lineDeriv ℝ u x (EuclideanSpace.single i 1)

section LocalSmoothDensity

private lemma continuous_sum_univ {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {f : ι → α → ℝ} (hf : ∀ i, Continuous (f i)) : Continuous fun x ↦ ∑ i : ι, f i x := by
  classical
  refine Finset.induction_on (Finset.univ : Finset ι) continuous_const fun a s ha ih ↦ ?_
  simpa only [Finset.sum_insert ha] using (hf a).fun_add ih

private lemma nonneg_of_nonneg_integral_ball {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Continuous f) {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hint : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) → tsupport φ ⊆ Metric.ball x₀ r → 0 ≤ ∫ x, φ x * f x) :
    ∀ y ∈ Metric.ball x₀ r, 0 ≤ f y := fun y hy ↦ by
  by_contra hlt; push Not at hlt
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp <|
    Filter.inter_mem (Metric.isOpen_ball.mem_nhds hy)
      ((isOpen_Iio.preimage hf).mem_nhds (show f y < f y / 2 by linarith))
  let φ := ballCutoff y (δ / 4) (δ / 2) (by positivity) (by linarith)
  have hφ_sub : tsupport (φ : _ → ℝ) ⊆ Metric.ball x₀ r := by
    rw [tsupport_ballCutoff_eq]
    exact (Metric.closedBall_subset_ball (by linarith)).trans (hδ_sub.trans inter_subset_left)
  have hnonneg : 0 ≤ ∫ x, φ x * f x :=
    hint φ φ.smooth' (hasCompactSupport_ballCutoff _ _) (ballCutoff_nonneg _ _) hφ_sub
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ -(φ x * f x)
  have hg_supp : HasCompactSupport g := ((hasCompactSupport_ballCutoff (x₀ := y)
    (rIn := δ / 4) (rOut := δ / 2) (by positivity) (by linarith)).mul_right).neg
  have hg_int : Integrable g := ((φ.smooth'.continuous.mul hf).neg).integrable_of_hasCompactSupport
    hg_supp
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by
    dsimp only [g]
    by_cases hx : x ∈ Metric.closedBall y (δ / 2)
    · have hfx : f x < f y / 2 := (hδ_sub (Metric.closedBall_subset_ball (by linarith) hx)).2
      nlinarith [ballCutoff_nonneg (x₀ := y) (rIn := δ / 4) (rOut := δ / 2)
        (by positivity) (by linarith) x]
    · rw [image_eq_zero_of_notMem_tsupport (f := (φ : _ → ℝ)) (by rwa [tsupport_ballCutoff_eq]),
        zero_mul, neg_zero]
  set s := Metric.ball y (δ / 4)
  have hs_pos : 0 < (volume s).toReal := ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume
    ⟨y, Metric.mem_ball_self (by positivity)⟩).ne' measure_ball_lt_top.ne
  have hconst_le : ∫ _ in s, (-f y / 2) ≤ ∫ x in s, g x := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
      hg_int.integrableOn Metric.isOpen_ball.measurableSet fun x hx ↦ ?_
    have hφ1 := ballCutoff_apply_of_mem_closedBall (rIn := δ / 4) (rOut := δ / 2)
      (by positivity) (by linarith) (Metric.ball_subset_closedBall hx)
    have hfx : f x < f y / 2 := (hδ_sub (Metric.ball_subset_ball (by linarith) hx)).2
    dsimp only [g]; rw [hφ1, one_mul]; linarith
  have h1 : 0 < ∫ _ in s, (-f y / 2) := by
    rw [setIntegral_const, Measure.real, smul_eq_mul]; exact mul_pos hs_pos (by linarith)
  have hpos_int := h1.trans_le (hconst_le.trans (setIntegral_le_integral hg_int (.of_forall hg_nn)))
  have hneg_eq : ∫ x, g x = -(∫ x, φ x * f x) := integral_neg (fun x ↦ φ x * f x)
  linarith

private lemma contDiff_matrix_det {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, ContDiff ℝ ∞ fun x ↦ A x i j) :
    ContDiff ℝ ∞ fun x ↦ (A x).det := by
  have hdet : (fun x ↦ (A x).det) = fun x ↦ ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, A x (σ i) i := by
    ext x; rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  exact ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun i _ ↦ hA (σ i) i)

private lemma contDiff_matrix_adjugate {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, ContDiff ℝ ∞ fun x ↦ A x i j)
    (i j : Fin n) : ContDiff ℝ ∞ fun x ↦ (A x).adjugate i j := by
  rw [show (fun x ↦ (A x).adjugate i j) =
    fun x ↦ ((A x).updateRow j (Pi.single i (1 : ℝ))).det from
      funext fun _ ↦ Matrix.adjugate_apply _ _ _]
  refine contDiff_matrix_det fun k l ↦ ?_
  by_cases hkj : k = j
  · subst hkj; simpa [Matrix.updateRow_self] using contDiff_const
  · simpa [Matrix.updateRow_ne hkj] using hA k l

private lemma exists_min_pos_le_one {ι : Type*} (s : Finset ι) (ε : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 < ε i) (h1 : ∀ i ∈ s, ε i ≤ 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ i ∈ s, ε₀ ≤ ε i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, le_rfl, fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
  | insert a s ha ih =>
    obtain ⟨ε₁, hε₁0, hε₁1, hle⟩ := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    refine ⟨min (ε a) ε₁, lt_min (h0 a (Finset.mem_insert_self a s)) hε₁0,
      (min_le_right _ _).trans hε₁1, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hle i hi')

private def coordField {n : ℕ} (χ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (j : Fin n) :
    SchwartzVecField n := ⟨fun l ↦ if l = j then χ else 0⟩

private lemma coordField_actCLM_apply {n : ℕ} (χ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (j : Fin n)
    (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (coordField χ j).actCLM u =
      SchwartzMap.smulLeftCLM ℂ (realToComplex χ : _ → ℂ)
        (∂_{EuclideanSpace.single j (1 : ℝ)} u) := by
  ext x; rw [SchwartzVecField.actCLM_apply, sum_apply, Finset.sum_eq_single j]
  · simp [coordField]
  · intro l _ hlj
    have hz : (0 : EuclideanSpace ℝ (Fin n) → ℂ).HasTemperateGrowth := .const 0
    simp only [coordField, hlj, ↓reduceIte, realToComplex_zero, FunLike.coe_zero,
      SchwartzMap.smulLeftCLM_apply_apply hz, Pi.zero_apply, zero_smul]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma integral_stratonovichAdjCLM_eq_zero_ball {n : ℕ} {κ : Type*} [Fintype κ]
    {V₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : κ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hV₀ : ContDiff ℝ ∞ V₀) (hV : ∀ k, ContDiff ℝ ∞ (V k))
    {θ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)} (hθ : HasCompactSupport (θ : _ → ℝ))
    {x₀ : EuclideanSpace ℝ (Fin n)} {r_cut R_in : ℝ} (hr_le : r_cut ≤ R_in)
    (hθ_ball : ∀ x ∈ Metric.ball x₀ r_cut, θ x = 1)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (hμ : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball x₀ R_in → ∫ x, stratonovichDiffusionOp V₀ V φ x ∂μ = 0)
    {w : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} (hw_supp : HasCompactSupport (w : _ → ℂ))
    (hw_sub : tsupport (w : _ → ℂ) ⊆ Metric.ball x₀ r_cut) :
    ∫ x, stratonovichAdjCLM (fun k ↦ localizeVecField θ (V k) (hV k) hθ)
        (localizeVecField θ V₀ hV₀ hθ) w x ∂μ = 0 := by
  let X : κ → SchwartzVecField n := fun k ↦ localizeVecField θ (V k) (hV k) hθ
  let X₀_raw : SchwartzVecField n := localizeVecField θ V₀ hV₀ hθ
  have hint_C : ∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), Integrable f μ := fun f ↦
    Integrable.of_bound f.continuous.aestronglyMeasurable (SchwartzMap.seminorm ℝ 0 0 f)
      (.of_forall (SchwartzMap.norm_le_seminorm ℝ f))
  have hint_R : ∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ), Integrable f μ := fun f ↦
    Integrable.of_bound f.continuous.aestronglyMeasurable (SchwartzMap.seminorm ℝ 0 0 f)
      (.of_forall (SchwartzMap.norm_le_seminorm ℝ f))
  have hreal_zero : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ),
      HasCompactSupport (φ : _ → ℝ) → tsupport (φ : _ → ℝ) ⊆ Metric.ball x₀ r_cut →
      ∫ x, stratonovichAdjCLM X X₀_raw (realToComplex φ) x ∂μ = 0 := fun φ hφ_supp hφ_sub ↦ by
    have hpt : ∀ x, stratonovichAdjCLM X X₀_raw (realToComplex φ) x =
        Complex.ofRealCLM (-2 * stratonovichDiffusionOp V₀ V φ x) := fun x ↦
      stratonovichAdjCLM_realToComplex_eq hV₀ hV hθ Metric.isOpen_ball hθ_ball hφ_sub x
    have hre_eq : (fun x ↦ -2 * stratonovichDiffusionOp V₀ V φ x) =
        (complexRe (stratonovichAdjCLM X X₀_raw (realToComplex φ)) : _ → ℝ) := by
      ext x; rw [complexRe_apply, hpt x]; rfl
    rw [funext hpt, Complex.ofRealCLM.integral_comp_comm (hre_eq ▸ hint_R _), integral_const_mul,
      hμ φ φ.smooth' hφ_supp (hφ_sub.trans (Metric.ball_subset_ball hr_le)), mul_zero, map_zero]
  have hsplit : stratonovichAdjCLM X X₀_raw w =
      stratonovichAdjCLM X X₀_raw (realToComplex (complexRe w)) +
        Complex.I • stratonovichAdjCLM X X₀_raw (realToComplex (complexIm w)) := by
    conv_lhs => rw [eq_realToComplex_re_add_I_smul_im w]
    rw [map_add, map_smul]
  have hpt : (fun x ↦ stratonovichAdjCLM X X₀_raw w x) =
      fun x ↦ stratonovichAdjCLM X X₀_raw (realToComplex (complexRe w)) x +
        Complex.I * stratonovichAdjCLM X X₀_raw (realToComplex (complexIm w)) x := by
    ext x; rw [hsplit]; simp [smul_eq_mul]
  rw [hpt, integral_add (hint_C _) ((hint_C _).const_mul _), integral_const_mul,
    hreal_zero (complexRe w) (hasCompactSupport_complexRe hw_supp)
      ((tsupport_complexRe_subset w).trans hw_sub),
    hreal_zero (complexIm w) (hasCompactSupport_complexIm hw_supp)
      ((tsupport_complexIm_subset w).trans hw_sub), mul_zero, add_zero]

private lemma exists_local_subelliptic_ball_invariant {n : ℕ} {κ : Type*} [Fintype κ]
    {V₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : κ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    [hDiff : IsHormanderDiffusion V₀ V] {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (x₀ : EuclideanSpace ℝ (Fin n)) {R_in : ℝ} (hR_in : 0 < R_in)
    (hμ : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball x₀ R_in → ∫ x, stratonovichDiffusionOp V₀ V φ x ∂μ = 0) :
    ∃ (X : κ → SchwartzVecField n) (X₀_raw : SchwartzVecField n) (R ε : ℝ),
      0 < R ∧ R ≤ R_in ∧ 0 < ε ∧ ε ≤ 1 ∧
      (∀ w : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), HasCompactSupport (w : _ → ℂ) →
        tsupport (w : _ → ℂ) ⊆ Metric.ball x₀ R → ∫ x, stratonovichAdjCLM X X₀_raw w x ∂μ = 0) ∧
      (∀ χ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ), HasCompactSupport (χ : _ → ℝ) →
        tsupport (χ : _ → ℝ) ⊆ Metric.ball x₀ R →
        ∃ C, 0 ≤ C ∧ ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
          ‖SchwartzMap.toBesselPotentialSpaceCLM ε 2
              (SchwartzMap.smulLeftCLM ℂ (realToComplex χ : _ → ℂ) u)‖ ≤
            C * opEnergy (sumOfSquaresOp X (driftOfStratonovich X X₀_raw)
              (driftOfStratonovich X X₀_raw).div) u) := by
  let r_cut : ℝ := min (R_in / 2) 2
  have hr_cut_pos : 0 < r_cut := lt_min (half_pos hR_in) zero_lt_two
  have hr_cut_le_Rin : r_cut ≤ R_in := (min_le_left _ _).trans (half_le_self hR_in.le)
  let θ := ballCutoff x₀ r_cut (2 * r_cut) hr_cut_pos (lt_two_mul_self hr_cut_pos)
  have hθ_supp : HasCompactSupport (θ : _ → ℝ) := hasCompactSupport_ballCutoff _ _
  have hθ_ball : ∀ x ∈ Metric.ball x₀ r_cut, θ x = 1 := fun x hx ↦
    ballCutoff_apply_of_mem_closedBall _ _ (Metric.ball_subset_closedBall hx)
  let X : κ → SchwartzVecField n :=
    fun k ↦ localizeVecField θ (V k) (hDiff.contDiff_diffusion k) hθ_supp
  let X₀_raw : SchwartzVecField n := localizeVecField θ V₀ hDiff.contDiff_drift hθ_supp
  let P := sumOfSquaresOp X (driftOfStratonovich X X₀_raw) (driftOfStratonovich X X₀_raw).div
  obtain ⟨r_b, hr_b⟩ := hDiff.hormander x₀
  have hframe : ∀ i : Fin n, ∃ (Z : SchwartzVecField n) (ε : ℝ),
      KohnSubelliptic P Z ε ∧ Z.toVecField x₀ = EuclideanSpace.single i (1 : ℝ) := fun i ↦ by
    have hmem : EuclideanSpace.single i (1 : ℝ) ∈
        Submodule.span ℝ ((fun W : _ → _ ↦ W x₀) '' iteratedBracketSet V₀ V r_b) := by
      rw [← iteratedBracketSpanAt_apply, hr_b]; trivial
    rw [Finsupp.mem_span_image_iff_linearCombination] at hmem
    obtain ⟨c, hc_supp, hc_eq⟩ := hmem
    choose Yf εf hYf hYfeq using fun W : c.support ↦
      exists_kohnSubelliptic_of_mem_iteratedBracketSet hDiff.contDiff_drift
        hDiff.contDiff_diffusion hθ_supp Metric.isOpen_ball hθ_ball r_b (hc_supp W.2)
    obtain ⟨ε₀, hε₀0, hε₀1, hε₀le⟩ := exists_min_pos_le_one (Finset.univ : Finset c.support) εf
      (fun W _ ↦ (hYf W).1) (fun W _ ↦ (hYf W).2.1)
    let Z := SchwartzVecField.sum (Finset.univ : Finset c.support) fun W ↦ (Yf W).scale (c W.1)
    refine ⟨Z, ε₀, kohnSubelliptic_sum Finset.univ _ hε₀0 hε₀1 fun W _ ↦
      kohnSubelliptic_scale (c W.1) (kohnSubelliptic_mono hε₀0 (hε₀le W (Finset.mem_univ _))
        (hYf W)), ?_⟩
    rw [← hc_eq, Finsupp.linearCombination_apply, Finsupp.sum]; ext l
    change (Z.toVecField x₀) l =
      (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (∑ a ∈ c.support, c a • a x₀)
    rw [map_sum]
    have hproj : ∀ v : EuclideanSpace ℝ (Fin n),
        (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) v = v l := fun _ ↦ rfl
    simp only [Z, SchwartzVecField.toVecField_apply_coord, SchwartzVecField.sum_comp,
      SchwartzVecField.scale_comp, sum_apply, smul_apply, smul_eq_mul, hproj]
    have hpt : ∀ W : c.support, (Yf W).comp l x₀ = W.1 x₀ l := fun W ↦
      congrArg (fun v : _ ↦ v l) (hYfeq W x₀ (Metric.mem_ball_self hr_cut_pos))
    simp_rw [hpt]; exact Finset.sum_attach (s := c.support) (f := fun W ↦ c W * W x₀ l)
  choose Z εZ hZ hZx₀ using hframe
  obtain ⟨ε, hε0, hε1, hεle⟩ := exists_min_pos_le_one (Finset.univ : Finset (Fin n)) εZ
    (fun i _ ↦ (hZ i).1) (fun i _ ↦ (hZ i).2.1)
  have hZε : ∀ i : Fin n, KohnSubelliptic P (Z i) ε := fun i ↦
    kohnSubelliptic_mono hε0 (hεle i (Finset.mem_univ i)) (hZ i)
  let M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun x i j ↦ (Z i).comp j x
  have hMx₀ : M x₀ = 1 := by
    ext i j; change (Z i).toVecField x₀ j = (1 : Matrix (Fin n) (Fin n) ℝ) i j
    rw [hZx₀ i, Matrix.one_apply]; by_cases hij : i = j <;> simp [hij, Ne.symm]
  have hM_smooth : ∀ i j, ContDiff ℝ ∞ fun x ↦ M x i j := fun i j ↦ (Z i).comp j |>.smooth'
  obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ := Metric.isOpen_iff.mp
    (isOpen_ne_fun (contDiff_matrix_det hM_smooth).continuous continuous_const) x₀
    (show (M x₀).det ≠ 0 by rw [hMx₀, Matrix.det_one]; exact one_ne_zero)
  let R : ℝ := min R₀ r_cut
  have hR_pos : 0 < R := lt_min hR₀_pos hr_cut_pos
  have hR_le_cut : R ≤ r_cut := min_le_right _ _
  have hR_det : ∀ x ∈ Metric.ball x₀ R, (M x).det ≠ 0 := fun x hx ↦
    hR₀_sub (Metric.ball_subset_ball (min_le_left _ _) hx)
  refine ⟨X, X₀_raw, R, ε, hR_pos, hR_le_cut.trans hr_cut_le_Rin, hε0, hε1,
    fun w hw_supp hw_sub ↦ integral_stratonovichAdjCLM_eq_zero_ball hDiff.contDiff_drift
      hDiff.contDiff_diffusion hθ_supp hr_cut_le_Rin hθ_ball hμ hw_supp
      (hw_sub.trans (Metric.ball_subset_ball hR_le_cut)), fun χ hχ_supp hχ_sub ↦ ?_⟩
  have hcoord_kohn : ∀ j : Fin n, KohnSubelliptic P (coordField χ j) ε := fun j ↦ by
    let g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i x ↦ χ x * (M x).adjugate j i / (M x).det
    have hg_smooth : ∀ i : Fin n, ContDiff ℝ ∞ (g i) := fun i ↦ by
      rw [contDiff_iff_contDiffAt]; intro x
      by_cases hx : x ∈ Metric.ball x₀ R
      · exact ((χ.smooth'.contDiffAt.mul (contDiff_matrix_adjugate hM_smooth j i).contDiffAt).div
          (contDiff_matrix_det hM_smooth).contDiffAt (hR_det x hx))
      · have h0 : g i =ᶠ[𝓝 x] (0 : EuclideanSpace ℝ (Fin n) → ℝ) := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds
            (fun h ↦ hx (hχ_sub h))] with y hy
          simp [g, image_eq_zero_of_notMem_tsupport hy]
        exact contDiffAt_const.congr_of_eventuallyEq h0
    let a : Fin n → 𝓢(EuclideanSpace ℝ (Fin n), ℝ) := fun i ↦
      (hχ_supp.mono fun x hx h0 ↦ hx (by simp [g, h0])).toSchwartzMap (hg_smooth i)
    have hcoord_eq : coordField χ j =
        SchwartzVecField.sum Finset.univ fun i ↦ (Z i).smul (a i) := by
      ext l x; simp only [coordField, SchwartzVecField.sum_comp, SchwartzVecField.smul_comp,
        sum_apply, SchwartzMap.smulLeftCLM_apply_apply (a _).hasTemperateGrowth, smul_eq_mul]
      by_cases hx : x ∈ Metric.ball x₀ R
      · have hmul : ∑ i : Fin n, (M x).adjugate j i * M x i l =
            (M x).det * (if j = l then (1 : ℝ) else 0) := by
          simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using
            congrFun (congrFun (Matrix.adjugate_mul (M x)) j) l
        have hsum_eq : ∑ i : Fin n, a i x * (Z i).comp l x =
            χ x / (M x).det * ∑ i : Fin n, (M x).adjugate j i * M x i l := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          change (χ x * (M x).adjugate j i / (M x).det) * M x i l = _; ring
        rw [hsum_eq, hmul]
        by_cases hlj : l = j
        · subst hlj; simp [div_mul_cancel₀ _ (hR_det x hx)]
        · simp [hlj, Ne.symm hlj]
      · have hx0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχ_sub h)
        have hterm0 : ∀ i : Fin n, a i x * (Z i).comp l x = 0 := fun i ↦ by
          change (χ x * (M x).adjugate j i / (M x).det) * (Z i).comp l x = 0
          rw [hx0, zero_mul, zero_div, zero_mul]
        simp only [hterm0, Finset.sum_const_zero]; split_ifs <;> simp [hx0]
    rw [hcoord_eq]
    exact kohnSubelliptic_sum Finset.univ _ hε0 hε1 fun i _ ↦ kohnSubelliptic_smul (a i) (hZε i)
  choose Ccoord _ hCcoord using fun j : Fin n ↦ (hcoord_kohn j).2.2
  choose Cdχ hCdχ0 hCdχ using fun j : Fin n ↦ exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le
    (ε - 1) (realToComplex (∂_{EuclideanSpace.single j (1 : ℝ)} χ))
  obtain ⟨Cχ, hCχ0, hCχ⟩ := exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (ε - 1)
    (realToComplex χ)
  let K : ℝ := Cχ ^ 2 + (2 * π) ^ (-2 : ℤ) * ∑ j : Fin n, (Ccoord j + Cdχ j) ^ 2
  have hK0 : 0 ≤ K := by positivity
  refine ⟨√K, Real.sqrt_nonneg _, fun u ↦ ?_⟩
  have hR0 := opEnergy_nonneg P u
  have hnu : ‖SchwartzMap.toBesselPotentialSpaceCLM (ε - 1) 2 u‖ ≤ opEnergy P u :=
    (norm_toBesselPotentialSpaceCLM_mono (by linarith) u).trans (norm_zero_le_opEnergy P u)
  have h0sq : ‖SchwartzMap.toBesselPotentialSpaceCLM (ε - 1) 2
      (SchwartzMap.smulLeftCLM ℂ (realToComplex χ : _ → ℂ) u)‖ ^ 2 ≤ Cχ ^ 2 * opEnergy P u ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hCχ u).trans (mul_le_mul_of_nonneg_left hnu hCχ0)) 2
  have hjsq : ∑ j : Fin n, ‖SchwartzMap.toBesselPotentialSpaceCLM (ε - 1) 2
        (∂_{EuclideanSpace.single j (1 : ℝ)}
          (SchwartzMap.smulLeftCLM ℂ (realToComplex χ : _ → ℂ) u))‖ ^ 2 ≤
      (∑ j : Fin n, (Ccoord j + Cdχ j) ^ 2) * opEnergy P u ^ 2 := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← mul_pow]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [lineDerivOp_smulLeftCLM_schwartz, lineDerivOp_realToComplex,
      ← coordField_actCLM_apply χ j u, map_add, add_mul]
    refine (norm_add_le _ _).trans ?_
    rw [add_comm]
    exact add_le_add (hCcoord j u) ((hCdχ j u).trans (mul_le_mul_of_nonneg_left hnu (hCdχ0 j)))
  have hsq : ‖SchwartzMap.toBesselPotentialSpaceCLM ε 2
      (SchwartzMap.smulLeftCLM ℂ (realToComplex χ : _ → ℂ) u)‖ ^ 2 ≤ K * opEnergy P u ^ 2 := by
    rw [norm_toBesselPotentialSpaceCLM_sq_eq_sum_lineDerivOp ε]
    exact (add_le_add h0sq (mul_le_mul_of_nonneg_left hjsq (by positivity))).trans_eq
      (by dsimp only [K]; ring)
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hK0, Real.sqrt_sq hR0] at hrt

private lemma locallyInSobolev_step_ball {n : ℕ} {κ : Type*} [Fintype κ]
    (X : κ → SchwartzVecField n) (X₀_raw : SchwartzVecField n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    {R ε : ℝ} (hε1 : ε ≤ 1)
    (hinv : ∀ w : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), HasCompactSupport (w : _ → ℂ) →
      tsupport (w : _ → ℂ) ⊆ Metric.ball x₀ R → ∫ x, stratonovichAdjCLM X X₀_raw w x ∂μ = 0)
    (hsub : ∀ χ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ), HasCompactSupport (χ : _ → ℝ) →
      tsupport (χ : _ → ℝ) ⊆ Metric.ball x₀ R →
      ∃ C, 0 ≤ C ∧ ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        ‖SchwartzMap.toBesselPotentialSpaceCLM ε 2
            (SchwartzMap.smulLeftCLM ℂ (realToComplex χ : _ → ℂ) u)‖ ≤
          C * opEnergy (sumOfSquaresOp X (driftOfStratonovich X X₀_raw)
            (driftOfStratonovich X X₀_raw).div) u)
    {r₁ r₂ s : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂R : r₂ ≤ R)
    (hloc : LocallyInSobolev μ x₀ r₂ s) : LocallyInSobolev μ x₀ r₁ (s + ε) := by
  obtain ⟨u, hu⟩ := hloc
  let d : ℝ := (r₂ - r₁) / 10
  have hd : 0 < d := by dsimp only [d]; linarith
  let a : ℕ → ℝ := fun j ↦ r₁ + (j : ℝ) * d
  have ha_pos : ∀ j : ℕ, 0 < a j := fun j ↦ by dsimp only [a]; positivity
  have ha_lt : ∀ {i j : ℕ}, i < j → a i < a j := fun hij ↦ by
    dsimp only [a]; nlinarith [Nat.cast_lt (α := ℝ).mpr hij]
  have ha9_lt : a 9 < r₂ := by dsimp only [a, d]; push_cast; linarith
  let η := ballCutoff x₀ (a 6) (a 7) (ha_pos 6) (ha_lt (by decide))
  let ψ₀ := ballCutoff x₀ (a 7) (a 8) (ha_pos 7) (ha_lt (by decide))
  let ψ₁ := ballCutoff x₀ (a 8) (a 9) (ha_pos 8) (ha_lt (by decide))
  have hη₀ : ∀ x, η x * ψ₀ x = η x := mul_ballCutoff_eq_of_tsupport_subset
    (ha_pos 7) (ha_lt (by decide)) (by rw [tsupport_ballCutoff_eq])
  have hη₁ : ∀ x, η x * ψ₁ x = η x := mul_ballCutoff_eq_of_tsupport_subset (ha_pos 8)
    (ha_lt (by decide)) (by rw [tsupport_ballCutoff_eq]; exact
      Metric.closedBall_subset_closedBall (ha_lt (by decide)).le)
  have h₀₁ : ∀ x, ψ₀ x * ψ₁ x = ψ₀ x := mul_ballCutoff_eq_of_tsupport_subset
    (ha_pos 8) (ha_lt (by decide)) (by rw [tsupport_ballCutoff_eq])
  have hψ₁_sub : tsupport (ψ₁ : _ → ℝ) ⊆ Metric.ball x₀ r₂ := by
    rw [tsupport_ballCutoff_eq]; exact Metric.closedBall_subset_ball ha9_lt
  obtain ⟨g, hg⟩ := exists_weak_actCLM_in_sobolev X X₀_raw hη₀ hη₁ h₀₁
    (hasCompactSupport_ballCutoff _ _) hψ₁_sub fun w hw_supp hw_sub ↦ by
      rw [hu _ (hasCompactSupport_stratonovichAdjCLM X X₀_raw hw_supp)
        ((tsupport_stratonovichAdjCLM_subset X X₀_raw w).trans hw_sub)]
      exact hinv w hw_supp (hw_sub.trans (Metric.ball_subset_ball hr₂R))
  let Mη := SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ)
  let w : H^{s}(EuclideanSpace ℝ (Fin n), ℂ) := extendSobolev Mη s s u
  obtain ⟨CMη, _, hCMη⟩ := exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le s (realToComplex η)
  have hw_eq_μ : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), HasCompactSupport (φ : _ → ℂ) →
      tsupport (φ : _ → ℂ) ⊆ Metric.ball x₀ (a 6) →
      sobolevPairing s w (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 φ) = ∫ x, φ x ∂μ :=
    fun φ hφ_supp hφ_sub ↦ by
      rw [sobolevPairing_extendSobolev_schwartz ⟨CMη, hCMη⟩
        (integral_mul_smulLeftCLM (realToComplex η)) u φ,
        smulLeftCLM_eq_self_of_tsupport_subset
          (fun x hx ↦ ballCutoff_apply_of_mem_closedBall _ _ (Metric.ball_subset_closedBall hx))
          hφ_sub]
      exact hu φ hφ_supp (hφ_sub.trans (Metric.ball_subset_ball
        ((ha_lt (by decide : 6 < 9)).trans ha9_lt).le))
  let χ := ballCutoff x₀ r₁ (a 1) hr₁ (by dsimp only [a]; push_cast; linarith)
  let η' := ballCutoff x₀ (a 1) (a 2) (ha_pos 1) (ha_lt (by decide))
  let ψ₀' := ballCutoff x₀ (a 2) (a 3) (ha_pos 2) (ha_lt (by decide))
  let ψ₁' := ballCutoff x₀ (a 3) (a 4) (ha_pos 3) (ha_lt (by decide))
  have hχη' : ∀ x, χ x * η' x = χ x := mul_ballCutoff_eq_of_tsupport_subset
    (ha_pos 1) (ha_lt (by decide)) (by rw [tsupport_ballCutoff_eq])
  have hη'₀ : ∀ x, η' x * ψ₀' x = η' x := mul_ballCutoff_eq_of_tsupport_subset
    (ha_pos 2) (ha_lt (by decide)) (by rw [tsupport_ballCutoff_eq])
  have hη'₁ : ∀ x, η' x * ψ₁' x = η' x := mul_ballCutoff_eq_of_tsupport_subset (ha_pos 3)
    (ha_lt (by decide)) (by rw [tsupport_ballCutoff_eq]; exact
      Metric.closedBall_subset_closedBall (ha_lt (by decide)).le)
  have h₀₁' : ∀ x, ψ₀' x * ψ₁' x = ψ₀' x := mul_ballCutoff_eq_of_tsupport_subset
    (ha_pos 3) (ha_lt (by decide)) (by rw [tsupport_ballCutoff_eq])
  have hχ_sub : tsupport (χ : _ → ℝ) ⊆ Metric.ball x₀ R := by
    rw [tsupport_ballCutoff_eq]
    exact Metric.closedBall_subset_ball (((ha_lt (by decide : 1 < 9)).trans ha9_lt).trans_le hr₂R)
  have hψ₁'_sub : tsupport (ψ₁' : _ → ℝ) ⊆ Metric.ball x₀ (a 6) := by
    rw [tsupport_ballCutoff_eq]; exact Metric.closedBall_subset_ball (ha_lt (by decide : 4 < 6))
  obtain ⟨Csub, hCsub_nn, hCsub⟩ := hsub χ (hasCompactSupport_ballCutoff _ _) hχ_sub
  obtain ⟨u', hu'⟩ := exists_sobolev_gain_of_weak_actCLM X X₀_raw hχη' hη'₀ hη'₁ h₀₁'
    (hasCompactSupport_ballCutoff _ _) hψ₁'_sub hε1 hCsub_nn hCsub g hg fun φ hφ_supp hφ_sub ↦ by
      rw [hw_eq_μ _ (hasCompactSupport_stratonovichAdjCLM X X₀_raw hφ_supp)
        ((tsupport_stratonovichAdjCLM_subset X X₀_raw φ).trans hφ_sub)]
      exact hinv φ hφ_supp (hφ_sub.trans (Metric.ball_subset_ball
        (((ha_lt (by decide : 6 < 9)).trans ha9_lt).le.trans hr₂R)))
  refine ⟨u', fun φ hφ_supp hφ_sub ↦ ?_⟩
  rw [hu' φ, smulLeftCLM_eq_self_of_tsupport_subset
    (fun x hx ↦ ballCutoff_apply_of_mem_closedBall _ _ (Metric.ball_subset_closedBall hx)) hφ_sub]
  exact hw_eq_μ φ hφ_supp
    (hφ_sub.trans (Metric.ball_subset_ball (by dsimp only [a]; push_cast; linarith)))

/-- **Local smooth nonnegative Lebesgue density from ball-localized generator invariance.**
For a smooth Hörmander diffusion $(V_0, V)$ on `EuclideanSpace ℝ (Fin n)` and a finite Borel measure
$\mu$ that annihilates `stratonovichDiffusionOp V₀ V φ` for every compactly supported smooth test
function $\varphi$ supported in `Metric.ball x₀ R_in` ($R_{\mathrm{in}} > 0$), there exist a radius
$r \in (0, R_{\mathrm{in}}]$ and a globally $C^\infty$ function $\rho_0$ that is nonnegative on
`Metric.ball x₀ r` and represents $\mu$ against all $C_c^\infty$ test functions supported in
`Metric.ball x₀ r`. -/
theorem exists_local_smooth_density_of_ball_invariant {n : ℕ} {κ : Type*} [Fintype κ]
    (V₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : κ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) [IsHormanderDiffusion V₀ V]
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (x₀ : EuclideanSpace ℝ (Fin n)) {R_in : ℝ} (hR_in : 0 < R_in)
    (hμ : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball x₀ R_in → ∫ x, stratonovichDiffusionOp V₀ V φ x ∂μ = 0) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R_in ∧ ∃ ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ρ₀ ∧
      (∀ y ∈ Metric.ball x₀ r, 0 ≤ ρ₀ y) ∧
      ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Metric.ball x₀ r → ∫ x, φ x ∂μ = ∫ x, φ x * ρ₀ x := by
  obtain ⟨X, X₀_raw, R, ε, hR_pos, hR_le_Rin, hε_pos, hε_le1, hinv, hsub⟩ :=
    exists_local_subelliptic_ball_invariant x₀ hR_in hμ
  let s₀ : ℝ := -((n : ℝ) / 2 + 1)
  let rad : ℕ → ℝ := fun m ↦ R / 2 + R / (2 * ((m : ℝ) + 1))
  have hrad_pos : ∀ m : ℕ, 0 < rad m := fun m ↦ by dsimp only [rad]; positivity
  have hrad_le_R : ∀ m : ℕ, rad m ≤ R := fun m ↦ by
    dsimp only [rad]
    linarith [div_le_div_of_nonneg_left hR_pos.le (by positivity)
      (show (2 : ℝ) ≤ 2 * ((m : ℝ) + 1) by linarith [Nat.cast_nonneg (α := ℝ) m])]
  have hrad_dec : ∀ m : ℕ, rad (m + 1) < rad m := fun m ↦ by
    dsimp only [rad]
    linarith [div_lt_div_of_pos_left hR_pos (by positivity)
      (show 2 * ((m : ℝ) + 1) < 2 * (((m + 1 : ℕ) : ℝ) + 1) by push_cast; linarith)]
  have hboot : ∀ m : ℕ, LocallyInSobolev μ x₀ (rad m) (s₀ + (m : ℝ) * ε) := fun m ↦ by
    induction m with
    | zero =>
      rw [show s₀ + ((0 : ℕ) : ℝ) * ε = s₀ by simp]
      obtain ⟨u₀, hu₀⟩ := exists_sobolev_of_measure μ
      exact ⟨u₀, fun φ _ _ ↦ hu₀ φ⟩
    | succ m ih =>
      have hstep := locallyInSobolev_step_ball X X₀_raw hε_le1 hinv hsub
        (hrad_pos (m + 1)) (hrad_dec m) (hrad_le_R m) ih
      rwa [show s₀ + (m : ℝ) * ε + ε = s₀ + ((m + 1 : ℕ) : ℝ) * ε by push_cast; ring] at hstep
  have hboot_half : ∀ m : ℕ, LocallyInSobolev μ x₀ (R / 2) (s₀ + (m : ℝ) * ε) := fun m ↦ by
    obtain ⟨u, hu⟩ := hboot m
    have hpos : (0 : ℝ) < R / (2 * ((m : ℝ) + 1)) := by positivity
    exact ⟨u, fun φ hsupp hsub ↦ hu φ hsupp
      (hsub.trans (Metric.ball_subset_ball (by dsimp only [rad]; linarith)))⟩
  let χ₀ := ballCutoff x₀ (R / 4) (R / 3) (by positivity) (by linarith)
  have hχ₀_one : ∀ x ∈ Metric.ball x₀ (R / 4), χ₀ x = 1 := fun x hx ↦
    ballCutoff_apply_of_mem_closedBall _ _ (Metric.ball_subset_closedBall hx)
  have hχ₀_supp : HasCompactSupport (χ₀ : _ → ℝ) := hasCompactSupport_ballCutoff _ _
  have hχ₀_sub : tsupport (χ₀ : _ → ℝ) ⊆ Metric.ball x₀ (R / 2) := by
    rw [tsupport_ballCutoff_eq]; exact Metric.closedBall_subset_ball (by linarith)
  have hsob_all : ∀ s : ℝ, ∃ u : H^{s}(EuclideanSpace ℝ (Fin n), ℂ),
      ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        sobolevPairing s u (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 φ) =
          ∫ x, realToComplex χ₀ x * φ x ∂μ := fun s ↦ by
    obtain ⟨m, hm⟩ := exists_nat_gt ((s - s₀) / ε)
    have hsm : s ≤ s₀ + (m : ℝ) * ε := by linarith [(div_lt_iff₀ hε_pos).mp hm]
    obtain ⟨um, hum⟩ := hboot_half m
    let Mχ₀ := SchwartzMap.smulLeftCLM ℂ (realToComplex χ₀ : _ → ℂ)
    obtain ⟨C₀, hC₀_nn, hC₀⟩ :=
      exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le s (realToComplex χ₀)
    have hCχ₀ : ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (Mχ₀ u)‖ ≤
          C₀ * ‖SchwartzMap.toBesselPotentialSpaceCLM (s₀ + (m : ℝ) * ε) 2 u‖ := fun u ↦
      (hC₀ u).trans (mul_le_mul_of_nonneg_left (norm_toBesselPotentialSpaceCLM_mono hsm u) hC₀_nn)
    refine ⟨extendSobolev Mχ₀ (s₀ + (m : ℝ) * ε) s um, fun φ ↦ ?_⟩
    rw [sobolevPairing_extendSobolev_schwartz ⟨C₀, hCχ₀⟩
      (integral_mul_smulLeftCLM (realToComplex χ₀)) um φ,
      hum (Mχ₀ φ)
        (hasCompactSupport_smulLeftCLM_left (hasCompactSupport_realToComplex hχ₀_supp) φ)
        ((tsupport_smulLeftCLM_subset_left _ _).trans
          ((tsupport_realToComplex_subset χ₀).trans hχ₀_sub))]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [Mχ₀]
    rw [SchwartzMap.smulLeftCLM_apply_apply (realToComplex χ₀).hasTemperateGrowth, smul_eq_mul]
  obtain ⟨ρ₀, hρ₀_smooth, hρ₀_int⟩ :=
    exists_contDiff_of_forall_sobolev μ x₀ χ₀ hχ₀_one hsob_all
  refine ⟨R / 4, by positivity, by linarith, ρ₀, hρ₀_smooth, ?_, hρ₀_int⟩
  refine nonneg_of_nonneg_integral_ball hρ₀_smooth.continuous fun φ hφ_sm hφ_supp hφ_nn hφ_sub ↦ ?_
  rw [← hρ₀_int φ hφ_sm hφ_supp hφ_sub]; exact integral_nonneg hφ_nn

end LocalSmoothDensity

/-! ### Section 2: Second-order elliptic operators and Hopf strong minimum principle -/

section EllipticHopfPositivity

/-- Second-order isotropic-principal-part elliptic differential operator on
`EuclideanSpace ℝ (Fin n)`:
$(\mathcal{E}_{a, B, c} u)(x) = \frac{1}{2} a(x) \sum_{i=1}^n \partial_i^2 u(x) +
\sum_{i=1}^n B_i(x) \partial_i u(x) + c(x) u(x)$, where $\partial_i u(x)$ is the coordinate
directional derivative `lineDeriv ℝ u x (EuclideanSpace.single i 1)`. -/
def ellipticOp {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (c u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * a x * (∑ i : Fin n,
      lineDeriv ℝ (fun y ↦ lineDeriv ℝ u y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1)) +
    (∑ i : Fin n, B i x * lineDeriv ℝ u x (EuclideanSpace.single i 1)) + c x * u x

/-- Function-level definitional equation for `ProbabilityTheory.ellipticOp`. -/
lemma ellipticOp_def {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (c u : EuclideanSpace ℝ (Fin n) → ℝ) :
    ellipticOp a B c u = fun x ↦
      (1 / 2 : ℝ) * a x * (∑ i : Fin n,
          lineDeriv ℝ (fun y ↦ lineDeriv ℝ u y (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single i 1)) +
        (∑ i : Fin n, B i x * lineDeriv ℝ u x (EuclideanSpace.single i 1)) + c x * u x := rfl

/-- Pointwise evaluation of `ProbabilityTheory.ellipticOp`. -/
@[simp, grind =]
lemma ellipticOp_apply {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (c u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ellipticOp a B c u x =
      (1 / 2 : ℝ) * a x * (∑ i : Fin n,
          lineDeriv ℝ (fun y ↦ lineDeriv ℝ u y (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single i 1)) +
        (∑ i : Fin n, B i x * lineDeriv ℝ u x (EuclideanSpace.single i 1)) + c x * u x := rfl

/-- `ProbabilityTheory.ellipticOp` maps the zero function to `0`. -/
@[simp]
lemma ellipticOp_zero_right {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → ℝ) :
    ellipticOp a B c 0 = 0 := by ext x; simp [ellipticOp_apply, lineDeriv]

/-- Evaluation of `ProbabilityTheory.ellipticOp` on a constant function `x ↦ k`. -/
lemma ellipticOp_const {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ellipticOp a B c (fun _ ↦ k) x = c x * k := by
  simp [ellipticOp_apply, lineDeriv]

/-- Scalar homogeneity of `ProbabilityTheory.ellipticOp`. -/
lemma ellipticOp_smul {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ellipticOp a B c (r • u) x = r * ellipticOp a B c u x := by
  have hd1 : ∀ (i : Fin n) (g : EuclideanSpace ℝ (Fin n) → ℝ) (y : _),
      coordD i (r • g) y = r * coordD i g y := fun _ _ _ ↦ deriv_const_mul_field r
  simp only [ellipticOp_apply, Pi.smul_apply, smul_eq_mul]
  have hs1 : (∑ i : Fin n, coordD i (coordD i (r • u)) x) =
      r * ∑ i : Fin n, coordD i (coordD i u) x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show coordD i (r • u) = r • coordD i u from funext fun y ↦ hd1 i u y, hd1]
  have hs2 : (∑ i : Fin n, B i x * coordD i (r • u) x) =
      r * ∑ i : Fin n, B i x * coordD i u x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hd1]; ring
  change (1 / 2 : ℝ) * a x * (∑ i : Fin n, coordD i (coordD i (r • u)) x) +
      (∑ i : Fin n, B i x * coordD i (r • u) x) + c x * (r * u x) = _
  rw [hs1, hs2]; ring

/-- Linearity of `ProbabilityTheory.ellipticOp` under subtraction of $C^2$ functions. -/
lemma ellipticOp_sub_of_contDiff {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → ℝ)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (x : EuclideanSpace ℝ (Fin n)) :
    ellipticOp a B c (u - v) x = ellipticOp a B c u x - ellipticOp a B c v x := by
  have hd1 : ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ 2 g → ∀ i : Fin n,
      ContDiff ℝ 1 (coordD i g) := fun {g} hg i ↦ by
    rw [show coordD i g = fun y ↦ fderiv ℝ g y (EuclideanSpace.single i 1) from
      funext fun y ↦ (hg.differentiable two_ne_zero y).lineDeriv_eq_fderiv]
    exact (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hsub1 : ∀ (i : Fin n) (y : _), coordD i (u - v) y = coordD i u y - coordD i v y :=
    fun i y ↦ deriv_fun_sub (hu.differentiable two_ne_zero y).lineDifferentiableAt
      (hv.differentiable two_ne_zero y).lineDifferentiableAt
  have hsub2 : ∀ i : Fin n, coordD i (coordD i (u - v)) x =
      coordD i (coordD i u) x - coordD i (coordD i v) x := fun i ↦ by
    rw [show coordD i (u - v) = coordD i u - coordD i v from funext (hsub1 i)]
    exact deriv_fun_sub ((hd1 hu i).differentiable one_ne_zero x).lineDifferentiableAt
      ((hd1 hv i).differentiable one_ne_zero x).lineDifferentiableAt
  change (1 / 2 : ℝ) * a x * (∑ i : Fin n, coordD i (coordD i (u - v)) x) +
      (∑ i : Fin n, B i x * coordD i (u - v) x) + c x * (u - v) x = _
  simp_rw [hsub2, hsub1]
  simp only [ellipticOp_apply, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]; ring

private lemma euclidean_norm_sq_eq {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    ‖z‖ ^ 2 = ∑ i : Fin n, (z i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma euclidean_norm_add_single_sq {n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    (i : Fin n) (t : ℝ) :
    ‖z + t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = ‖z‖ ^ 2 + 2 * z i * t + t ^ 2 := by
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have h1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
  have h2 : inner ℝ z (t • EuclideanSpace.single i (1 : ℝ)) = t * z i := by
    rw [inner_smul_right, EuclideanSpace.inner_single_right]; simp
  rw [h1, h2]; ring

private def hopfBarrier {n : ℕ} (y₀ : EuclideanSpace ℝ (Fin n)) (α R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-α * ‖x - y₀‖ ^ 2) - Real.exp (-α * R ^ 2)

private lemma contDiff_hopfBarrier {n : ℕ} (y₀ : EuclideanSpace ℝ (Fin n)) (α R : ℝ) :
    ContDiff ℝ ∞ (hopfBarrier y₀ α R) := by
  have hnsq : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - y₀‖ ^ 2) = fun x ↦ ∑ i : Fin n,
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x - y₀ i) ^ 2 := by
    ext x; rw [euclidean_norm_sq_eq]; rfl
  have h1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - y₀‖ ^ 2) := by
    rw [hnsq]; exact ContDiff.sum fun i _ ↦
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.sub
        contDiff_const).pow 2
  exact (Real.contDiff_exp.comp (contDiff_const.mul h1)).sub contDiff_const

private lemma ellipticOp_hopfBarrier_eq {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ) (y₀ : EuclideanSpace ℝ (Fin n))
    (α R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ellipticOp a B (fun _ ↦ -γ) (hopfBarrier y₀ α R) x =
      Real.exp (-α * ‖x - y₀‖ ^ 2) *
        (2 * a x * ‖x - y₀‖ ^ 2 * α ^ 2 - a x * (n : ℝ) * α -
          2 * α * ∑ i : Fin n, B i x * (x i - y₀ i)) -
      γ * hopfBarrier y₀ α R x := by
  have hd1 : ∀ (i : Fin n) (y : _),
      coordD i (hopfBarrier y₀ α R) y = -2 * α * (y i - y₀ i) * Real.exp (-α * ‖y - y₀‖ ^ 2) :=
    fun i y ↦ by
      have hfun : (fun t : ℝ ↦ hopfBarrier y₀ α R (y + t • EuclideanSpace.single i 1)) =
          fun t ↦ Real.exp (-α * (‖y - y₀‖ ^ 2 + 2 * (y i - y₀ i) * t + t ^ 2)) -
            Real.exp (-α * R ^ 2) := by
        ext t; dsimp only [hopfBarrier]
        rw [show y + t • EuclideanSpace.single i (1 : ℝ) - y₀ =
            (y - y₀) + t • EuclideanSpace.single i (1 : ℝ) by abel,
          euclidean_norm_add_single_sq, PiLp.sub_apply]
      have hp : HasDerivAt (fun t : ℝ ↦ ‖y - y₀‖ ^ 2 + 2 * (y i - y₀ i) * t + t ^ 2)
          (0 + 2 * (y i - y₀ i) * 1 + 2 * (0 : ℝ) ^ (2 - 1) * 1) 0 :=
        ((hasDerivAt_const 0 _).add ((hasDerivAt_id 0).const_mul _)).add ((hasDerivAt_id 0).pow 2)
      have hq : HasDerivAt (fun t : ℝ ↦ -α * (‖y - y₀‖ ^ 2 + 2 * (y i - y₀ i) * t + t ^ 2))
          (-2 * α * (y i - y₀ i)) 0 := (hp.const_mul (-α)).congr_deriv (by ring)
      have hexp := hq.exp.fun_sub (hasDerivAt_const (0 : ℝ) (Real.exp (-α * R ^ 2)))
      rw [coordD, lineDeriv, hfun, hexp.deriv]
      simp only [mul_zero, add_zero, zero_pow two_ne_zero]; ring
  have hd2 : ∀ i : Fin n, coordD i (coordD i (hopfBarrier y₀ α R)) x =
      (4 * α ^ 2 * (x i - y₀ i) ^ 2 - 2 * α) * Real.exp (-α * ‖x - y₀‖ ^ 2) := fun i ↦ by
    have hfun : (fun t : ℝ ↦ coordD i (hopfBarrier y₀ α R) (x + t • EuclideanSpace.single i 1)) =
        fun t ↦ (-2 * α * ((x i - y₀ i) + t)) *
          Real.exp (-α * (‖x - y₀‖ ^ 2 + 2 * (x i - y₀ i) * t + t ^ 2)) := by
      ext t; rw [hd1 i]
      have hc : (x + t • EuclideanSpace.single i (1 : ℝ)) i - y₀ i = (x i - y₀ i) + t := by
        simp; ring
      rw [hc, show x + t • EuclideanSpace.single i (1 : ℝ) - y₀ =
          (x - y₀) + t • EuclideanSpace.single i (1 : ℝ) by abel,
        euclidean_norm_add_single_sq, PiLp.sub_apply]
    have hlin : HasDerivAt (fun t : ℝ ↦ -2 * α * ((x i - y₀ i) + t)) (-2 * α) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x i - y₀ i)).const_mul (-2 * α)
    have hp : HasDerivAt (fun t : ℝ ↦ ‖x - y₀‖ ^ 2 + 2 * (x i - y₀ i) * t + t ^ 2)
        (0 + 2 * (x i - y₀ i) * 1 + 2 * (0 : ℝ) ^ (2 - 1) * 1) 0 :=
      ((hasDerivAt_const 0 _).add ((hasDerivAt_id 0).const_mul _)).add ((hasDerivAt_id 0).pow 2)
    have hq : HasDerivAt (fun t : ℝ ↦ -α * (‖x - y₀‖ ^ 2 + 2 * (x i - y₀ i) * t + t ^ 2))
        (-2 * α * (x i - y₀ i)) 0 := (hp.const_mul (-α)).congr_deriv (by ring)
    have hprod := hlin.fun_mul hq.exp
    rw [coordD, lineDeriv, hfun, hprod.deriv]
    simp only [add_zero, mul_zero, zero_pow two_ne_zero]; ring
  change (1 / 2 : ℝ) * a x * (∑ i : Fin n, coordD i (coordD i (hopfBarrier y₀ α R)) x) +
      (∑ i : Fin n, B i x * coordD i (hopfBarrier y₀ α R) x) + (-γ) * hopfBarrier y₀ α R x = _
  simp_rw [hd2, hd1 _ x]
  have hsq : ∑ i : Fin n, (x i - y₀ i) ^ 2 = ‖x - y₀‖ ^ 2 := by
    simpa only [PiLp.sub_apply] using (euclidean_norm_sq_eq (x - y₀)).symm
  have hs1 : (∑ i : Fin n, (4 * α ^ 2 * (x i - y₀ i) ^ 2 - 2 * α) * Real.exp (-α * ‖x - y₀‖ ^ 2)) =
      (4 * α ^ 2 * ‖x - y₀‖ ^ 2 - 2 * (n : ℝ) * α) * Real.exp (-α * ‖x - y₀‖ ^ 2) := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsq]; ring
  have hs2 : (∑ i : Fin n, B i x * (-2 * α * (x i - y₀ i) * Real.exp (-α * ‖x - y₀‖ ^ 2))) =
      -2 * α * Real.exp (-α * ‖x - y₀‖ ^ 2) * ∑ i : Fin n, B i x * (x i - y₀ i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hs1, hs2]; ring

private lemma ellipticOp_pos_of_isLocalMin_neg {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → ℝ}
    (B : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) {γ : ℝ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (ha : 0 ≤ a x₀) (hγ : 0 < γ) (hw : ContDiff ℝ 2 w)
    (hmin : IsLocalMin w x₀) (hw_neg : w x₀ < 0) :
    0 < ellipticOp a B (fun _ ↦ -γ) w x₀ := by
  have hd_dir : ∀ i : Fin n, coordD i w x₀ = 0 ∧ 0 ≤ coordD i (coordD i w) x₀ := fun i ↦ by
    let ϕ : ℝ → ℝ := fun t ↦ w (x₀ + t • EuclideanSpace.single i (1 : ℝ))
    have hϕ_cd : ContDiff ℝ 2 ϕ := hw.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hϕ_min : IsLocalMin ϕ 0 := by
      have hcont : Continuous (fun t : ℝ ↦ x₀ + t • EuclideanSpace.single i (1 : ℝ)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have htend : Tendsto (fun t : ℝ ↦ x₀ + t • EuclideanSpace.single i (1 : ℝ)) (𝓝 0) (𝓝 x₀) := by
        simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
      simpa [IsLocalMin, IsMinFilter, ϕ] using (htend.eventually hmin : ∀ᶠ t : ℝ in 𝓝 0, w x₀ ≤ ϕ t)
    have hfun : (fun t : ℝ ↦ coordD i w (x₀ + t • EuclideanSpace.single i 1)) = deriv ϕ := by
      ext t; rw [coordD, lineDeriv]
      have hshift : (fun s : ℝ ↦ w (x₀ + t • EuclideanSpace.single i 1 +
            s • EuclideanSpace.single i 1)) = fun s ↦ ϕ (t + s) := by
        ext s; dsimp only [ϕ]; rw [add_smul, add_assoc]
      rw [hshift, deriv_comp_const_add ϕ t 0, add_zero]
    refine ⟨hϕ_min.deriv_eq_zero, ?_⟩
    rw [coordD, lineDeriv, hfun]
    simpa [diffusionGenerator_apply] using diffusionGenerator_nonneg_of_isLocalMin_of_contDiff 0
      (a := fun _ ↦ 2) hϕ_cd hϕ_min zero_le_two
  change 0 < (1 / 2 : ℝ) * a x₀ * (∑ i : Fin n, coordD i (coordD i w) x₀) +
      (∑ i : Fin n, B i x₀ * coordD i w x₀) + (-γ) * w x₀
  have hs1 : 0 ≤ ∑ i : Fin n, coordD i (coordD i w) x₀ := Finset.sum_nonneg fun i _ ↦ (hd_dir i).2
  have hs2 : (∑ i : Fin n, B i x₀ * coordD i w x₀) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [(hd_dir i).1, mul_zero]
  rw [hs2, add_zero]
  have hp1 : 0 ≤ (1 / 2 : ℝ) * a x₀ * ∑ i : Fin n, coordD i (coordD i w) x₀ := by positivity
  nlinarith

private lemma exists_interior_ball_zero_boundary {n : ℕ}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cont : Continuous ρ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_pos_ex : ∃ x₁, 0 < ρ x₁) (hz_ex : ∃ z, ρ z = 0) :
    ∃ (y₀ z₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R ∧ ‖z₀ - y₀‖ = R ∧ ρ z₀ = 0 ∧
      ∀ x ∈ Metric.closedBall y₀ R, x ≠ z₀ → 0 < ρ x := by
  obtain ⟨x₁, hx₁⟩ := hρ_pos_ex; obtain ⟨z_bad, hz_bad⟩ := hz_ex
  let P : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 < ρ x}
  let Z : Set (EuclideanSpace ℝ (Fin n)) := {x | ρ x = 0}
  have hP_open : IsOpen P := isOpen_lt continuous_const hρ_cont
  have hZ_closed : IsClosed Z := isClosed_eq hρ_cont continuous_const
  have hPZ_compl : Pᶜ = Z := by
    ext x; change (¬ 0 < ρ x) ↔ ρ x = 0; rw [not_lt]
    exact ⟨fun h ↦ le_antisymm h (hρ_nn x), fun h ↦ h.le⟩
  have hcl_inter : (closure P ∩ Z).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hcl_sub : closure P ⊆ P := fun x hx ↦ by
      by_contra hxP; exact hempty.subset ⟨hx, hPZ_compl ▸ hxP⟩
    rcases isClopen_iff.mp
        ⟨closure_eq_iff_isClosed.mp (Subset.antisymm hcl_sub subset_closure), hP_open⟩
      with hP_emp | hP_univ
    · exact Set.notMem_empty x₁ (hP_emp ▸ hx₁)
    · have hzP : z_bad ∈ P := by rw [hP_univ]; trivial
      change 0 < ρ z_bad at hzP; linarith
  obtain ⟨z_near, hz_cl, hz_near_Z⟩ := hcl_inter
  obtain ⟨y₁, hy₁_P, hy₁_dist⟩ := Metric.mem_closure_iff.mp hz_cl 1 zero_lt_one
  obtain ⟨z₀, ⟨hz₀_Z, hz₀_cb⟩, hz₀_min⟩ :=
    ((isCompact_closedBall y₁ 1).inter_left hZ_closed).exists_isMinOn
      ⟨z_near, hz_near_Z, Metric.mem_closedBall.mpr (dist_comm y₁ z_near ▸ hy₁_dist.le)⟩
      (continuous_const.dist continuous_id).continuousOn
  have hz₀_global : ∀ z ∈ Z, dist y₁ z₀ ≤ dist y₁ z := fun z hz ↦ by
    by_cases hcb : z ∈ Metric.closedBall y₁ 1
    · exact hz₀_min ⟨hz, hcb⟩
    · have hgt : 1 < dist z y₁ := not_le.mp (Metric.mem_closedBall.not.mp hcb)
      have hle : dist y₁ z₀ ≤ 1 := dist_comm z₀ y₁ ▸ Metric.mem_closedBall.mp hz₀_cb
      rw [dist_comm y₁ z]; linarith
  have hy₁_ne_z₀ : y₁ ≠ z₀ := fun heq ↦ by
    have : 0 < ρ y₁ := hy₁_P; rw [heq, show ρ z₀ = 0 from hz₀_Z] at this; linarith
  let R₀ : ℝ := dist y₁ z₀; have hR₀_pos : 0 < R₀ := dist_pos.mpr hy₁_ne_z₀
  let y₀ : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • (y₁ + z₀); let R : ℝ := R₀ / 2
  have hy₁_sub : y₁ - y₀ = (1 / 2 : ℝ) • (y₁ - z₀) := by dsimp only [y₀]; module
  have hz₀_sub : z₀ - y₀ = -(1 / 2 : ℝ) • (y₁ - z₀) := by dsimp only [y₀]; module
  have hnorm_u : ‖y₁ - y₀‖ = R := by
    rw [hy₁_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), ← dist_eq_norm]; ring
  have hnorm_z₀ : ‖z₀ - y₀‖ = R := by
    rw [hz₀_sub, norm_smul, Real.norm_eq_abs, abs_of_neg (by norm_num), ← dist_eq_norm]; ring
  refine ⟨y₀, z₀, R, half_pos hR₀_pos, hnorm_z₀, hz₀_Z, fun x hx_cb hx_ne ↦ ?_⟩
  let u := y₁ - y₀; let v := y₀ - x
  have huv_add : u + v = y₁ - x := by dsimp only [u, v]; abel
  have huv_sub : u - v = x - z₀ := by dsimp only [u, v, y₀]; module
  have hpar : ‖y₁ - x‖ ^ 2 + ‖x - z₀‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    have hp1 := norm_add_sq_real u v; have hp2 := norm_sub_sq_real u v
    rw [huv_add] at hp1; rw [huv_sub] at hp2; linarith
  have hv_le : ‖v‖ ≤ R := by
    rw [show v = -(x - y₀) by dsimp only [v]; abel, norm_neg, ← dist_eq_norm]
    exact Metric.mem_closedBall.mp hx_cb
  have hv_sq : ‖v‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_le 2
  have hxz_pos : 0 < ‖x - z₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne))
  have hu_sq : ‖u‖ ^ 2 = R ^ 2 := by rw [hnorm_u]
  have hyx_sq : ‖y₁ - x‖ ^ 2 < R₀ ^ 2 := by
    have hR0_sq : R₀ ^ 2 = 4 * R ^ 2 := by dsimp only [R]; ring
    linarith [hpar, hu_sq, hv_sq, hxz_pos, hR0_sq]
  have hdist_lt : dist y₁ x < R₀ := by
    rw [dist_eq_norm]; have hrt := Real.sqrt_lt_sqrt (sq_nonneg _) hyx_sq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hR₀_pos.le] at hrt
  by_contra hnot_pos; linarith [hz₀_global x (hPZ_compl ▸ hnot_pos)]

private lemma false_of_annular_hopf_lower_bound {n : ℕ}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {y₀ z₀ : EuclideanSpace ℝ (Fin n)} {R α ε : ℝ}
    (hρ_smooth : ContDiff ℝ 2 ρ) (hρ_nn : ∀ x, 0 ≤ ρ x) (hz₀_zero : ρ z₀ = 0)
    (hR_pos : 0 < R) (hz₀_norm : ‖z₀ - y₀‖ = R) (hα_pos : 0 < α) (hε_pos : 0 < ε)
    (hw_nn : ∀ x, R / 2 ≤ ‖x - y₀‖ ∧ ‖x - y₀‖ ≤ R → 0 ≤ ρ x - ε * hopfBarrier y₀ α R x) :
    False := by
  let γ_ray : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ z₀ + t • (y₀ - z₀)
  have hρ_ray_diff : Differentiable ℝ (ρ ∘ γ_ray) := (hρ_smooth.differentiable two_ne_zero).comp
    (differentiable_const _ |>.add (differentiable_id.smul_const _))
  have hρ_ray_min : IsLocalMin (ρ ∘ γ_ray) 0 := .of_forall fun t ↦ by
    change ρ (γ_ray 0) ≤ ρ (γ_ray t); simp only [γ_ray, zero_smul, add_zero, hz₀_zero]
    exact hρ_nn _
  have hd_ρ : HasDerivAt (ρ ∘ γ_ray) 0 0 := by
    have h := (hρ_ray_diff 0).hasDerivAt; rwa [hρ_ray_min.deriv_eq_zero] at h
  have hv_ray_eq : (hopfBarrier y₀ α R ∘ γ_ray) =
      fun t : ℝ ↦ Real.exp (-α * ((1 - t) ^ 2 * R ^ 2)) - Real.exp (-α * R ^ 2) := by
    ext t; dsimp only [Function.comp_apply, hopfBarrier, γ_ray]
    rw [show z₀ + t • (y₀ - z₀) - y₀ = (1 - t) • (z₀ - y₀) by module,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hz₀_norm]
  let d_v : ℝ := 2 * α * R ^ 2 * Real.exp (-α * R ^ 2)
  have hdv_pos : 0 < d_v := by dsimp only [d_v]; positivity
  have hd_v : HasDerivAt (hopfBarrier y₀ α R ∘ γ_ray) d_v 0 := by
    rw [hv_ray_eq]
    have hp : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (2 * (1 - (0 : ℝ)) ^ (2 - 1) * (0 - 1)) 0 :=
      ((hasDerivAt_const (0 : ℝ) 1).fun_sub (hasDerivAt_id 0)).pow 2
    have h1 : HasDerivAt (fun t : ℝ ↦ -α * ((1 - t) ^ 2 * R ^ 2)) (2 * α * R ^ 2) 0 :=
      ((hp.mul_const (R ^ 2)).const_mul (-α)).congr_deriv (by ring)
    exact (h1.exp.fun_sub (hasDerivAt_const (0 : ℝ) (Real.exp (-α * R ^ 2)))).congr_deriv
      (by dsimp only [d_v]; simp only [sub_zero, one_pow, one_mul]; ring)
  let ϕ_w : ℝ → ℝ := fun t ↦ ρ (γ_ray t) - ε * hopfBarrier y₀ α R (γ_ray t)
  have hd_w : HasDerivAt ϕ_w (-ε * d_v) 0 :=
    (hd_ρ.fun_sub (hd_v.const_mul ε)).congr_deriv (by ring)
  have hw0 : ϕ_w 0 = 0 := by simp [ϕ_w, γ_ray, hz₀_zero, hopfBarrier, hz₀_norm]
  have hslope_nn : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ t⁻¹ • (ϕ_w (0 + t) - ϕ_w 0) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    have hn : ‖γ_ray t - y₀‖ = (1 - t) * R := by
      rw [show γ_ray t - y₀ = (1 - t) • (z₀ - y₀) by dsimp only [γ_ray]; module,
        norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [ht.2]), hz₀_norm]
    rw [zero_add, hw0, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht.1.le) (hw_nn (γ_ray t)
      ⟨by rw [hn]; nlinarith [ht.2, hR_pos], by rw [hn]; nlinarith [ht.1, hR_pos]⟩)
  nlinarith [ge_of_tendsto hd_w.tendsto_slope_zero_right hslope_nn, mul_pos hε_pos hdv_pos]

/-- **Hopf Strong Minimum Principle on `EuclideanSpace ℝ (Fin n)`.**
If $a$, $B_i$, and $c$ are continuous on `EuclideanSpace ℝ (Fin n)` with $a(x) > 0$ everywhere,
and $\rho \in C^2$ satisfies $\rho \ge 0$ everywhere, $\rho(x_1) > 0$ at at least one point $x_1$,
and the elliptic supersolution inequality $\mathcal{E}_{a, B, c} \rho(x) \le 0$ everywhere, then
$\rho(x) > 0$ for every $x \in \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)$. -/
theorem pos_of_elliptic_supersolution {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ} {B : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {c ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_cont : Continuous a) (hB_cont : ∀ i, Continuous (B i)) (hc_cont : Continuous c)
    (ha_pos : ∀ x, 0 < a x) (hρ_smooth : ContDiff ℝ 2 ρ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_pos_ex : ∃ x₁, 0 < ρ x₁)
    (h_super : ∀ x, ellipticOp a B c ρ x ≤ 0) :
    ∀ x, 0 < ρ x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · obtain ⟨x₁, hx₁⟩ := hρ_pos_ex; intro x; exact Subsingleton.elim x x₁ ▸ hx₁
  · by_contra hnot; push Not at hnot; obtain ⟨z_bad, hz_bad⟩ := hnot
    obtain ⟨y₀, z₀, R, hR_pos, hz₀_norm, hz₀_zero, hball_pos⟩ :=
      exists_interior_ball_zero_boundary hρ_smooth.continuous hρ_nn hρ_pos_ex
        ⟨z_bad, le_antisymm hz_bad (hρ_nn z_bad)⟩
    let B_bar := Metric.closedBall y₀ R
    have hB_comp : IsCompact B_bar := isCompact_closedBall y₀ R
    have hB_ne : B_bar.Nonempty := ⟨y₀, Metric.mem_closedBall_self hR_pos.le⟩
    have hS_ne : (Metric.sphere y₀ (R / 2)).Nonempty := by
      refine ⟨y₀ + (R / 2) • EuclideanSpace.single ⟨0, hn_pos⟩ (1 : ℝ), ?_⟩
      have h1 : ‖EuclideanSpace.single (⟨0, hn_pos⟩ : Fin n) (1 : ℝ)‖ = 1 := by simp
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hR_pos), h1, mul_one]
    obtain ⟨x_in, hx_in_S, hx_in_min⟩ :=
      (isCompact_sphere y₀ (R / 2)).exists_isMinOn hS_ne hρ_smooth.continuous.continuousOn
    let m : ℝ := ρ x_in
    have hm_pos : 0 < m := hball_pos x_in
      (Metric.closedBall_subset_closedBall (by linarith) (Metric.sphere_subset_closedBall hx_in_S))
      fun heq ↦ by
        have h1 : ‖x_in - y₀‖ = R / 2 := Metric.mem_sphere.mp hx_in_S
        rw [heq, hz₀_norm] at h1; linarith
    obtain ⟨x_c, _, hx_c_min⟩ := hB_comp.exists_isMinOn hB_ne hc_cont.continuousOn
    let γ : ℝ := max 1 (1 - c x_c)
    have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hρ_shift : ∀ x ∈ B_bar, ellipticOp a B (fun _ ↦ -γ) ρ x ≤ 0 := fun x hx ↦ by
      have h1 : c x_c ≤ c x := hx_c_min hx
      have hc_ge : 0 ≤ γ + c x := by linarith [le_max_right 1 (1 - c x_c)]
      rw [show ellipticOp a B (fun _ ↦ -γ) ρ x = ellipticOp a B c ρ x - (γ + c x) * ρ x by
        simp only [ellipticOp_apply]; ring]
      linarith [h_super x, mul_nonneg hc_ge (hρ_nn x)]
    obtain ⟨x_amin, _, hx_amin⟩ := hB_comp.exists_isMinOn hB_ne ha_cont.continuousOn
    obtain ⟨x_amax, _, hx_amax⟩ := hB_comp.exists_isMaxOn hB_ne ha_cont.continuousOn
    let driftAbs : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ |∑ i : Fin n, B i x * (x i - y₀ i)|
    have hdrift_cont : Continuous driftAbs := continuous_abs.comp <| continuous_sum_univ fun i ↦
      (hB_cont i).mul (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous).sub
        continuous_const)
    obtain ⟨x_bmax, _, hx_bmax⟩ := hB_comp.exists_isMaxOn hB_ne hdrift_cont.continuousOn
    let c₂ : ℝ := a x_amin * R ^ 2 / 2
    have hc₂_pos : 0 < c₂ := by have := ha_pos x_amin; positivity
    let c₁ : ℝ := a x_amax * (n : ℝ) + 2 * driftAbs x_bmax
    let α : ℝ := max 1 ((c₁ + γ + 1) / c₂)
    have hα_pos : 0 < α := zero_lt_one.trans_le (le_max_left _ _)
    let A := {x : EuclideanSpace ℝ (Fin n) | R / 2 ≤ ‖x - y₀‖ ∧ ‖x - y₀‖ ≤ R}
    have hA_sub_B : A ⊆ B_bar := fun x hx ↦ Metric.mem_closedBall.mpr (dist_eq_norm x y₀ ▸ hx.2)
    let v := hopfBarrier y₀ α R
    have hv_pos_op : ∀ x ∈ A, 0 < ellipticOp a B (fun _ ↦ -γ) v x := fun x hx ↦ by
      have hx_cb : x ∈ B_bar := hA_sub_B hx
      have hnorm_sq_lo : R ^ 2 / 4 ≤ ‖x - y₀‖ ^ 2 := by
        linarith [pow_le_pow_left₀ (by positivity) hx.1 2]
      have hv_le_exp : v x ≤ Real.exp (-α * ‖x - y₀‖ ^ 2) := by
        dsimp only [v, hopfBarrier]; linarith [Real.exp_pos (-α * R ^ 2)]
      have ht1 : c₂ * α ^ 2 ≤ 2 * a x * ‖x - y₀‖ ^ 2 * α ^ 2 := by
        dsimp only [c₂]
        nlinarith [mul_le_mul (hx_amin hx_cb) hnorm_sq_lo (by positivity) (ha_pos x).le,
          sq_nonneg α]
      have ht2 : a x * (n : ℝ) * α ≤ a x_amax * (n : ℝ) * α := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hx_amax hx_cb) (Nat.cast_nonneg n)) hα_pos.le
      have ht3 : 2 * α * ∑ i : Fin n, B i x * (x i - y₀ i) ≤ 2 * α * driftAbs x_bmax :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hx_bmax hx_cb)) (by positivity)
      have hbr_ge1 : 1 ≤ c₂ * α ^ 2 - c₁ * α - γ := by
        have hdiv : (c₁ + γ + 1) / c₂ ≤ α := le_max_right _ _
        rw [div_le_iff₀ hc₂_pos] at hdiv; nlinarith [le_max_left 1 ((c₁ + γ + 1) / c₂)]
      rw [ellipticOp_hopfBarrier_eq]; dsimp only [c₁] at hbr_ge1
      nlinarith [Real.exp_pos (-α * ‖x - y₀‖ ^ 2)]
    let V_in : ℝ := Real.exp (-α * (R / 2) ^ 2) - Real.exp (-α * R ^ 2)
    have hVin_pos : 0 < V_in := by
      dsimp only [V_in]; rw [sub_pos, Real.exp_lt_exp]; nlinarith [sq_pos_of_pos hR_pos, hα_pos]
    let ε : ℝ := m / (2 * V_in); have hε_pos : 0 < ε := div_pos hm_pos (by positivity)
    let w : EuclideanSpace ℝ (Fin n) → ℝ := ρ - ε • v
    have hw_cd : ContDiff ℝ 2 w :=
      hρ_smooth.sub (((contDiff_hopfBarrier y₀ α R).of_le (by simp)).const_smul ε)
    have hA_comp : IsCompact A := by
      rw [show A = B_bar ∩ {x | R / 2 ≤ ‖x - y₀‖} by
        ext x; simp [A, B_bar, Metric.mem_closedBall, dist_eq_norm, and_comm]]
      exact hB_comp.inter_right
        (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
    obtain ⟨xStar, hxStar_A, hxStar_min⟩ := hA_comp.exists_isMinOn
      ⟨z₀, by rw [hz₀_norm]; linarith, by rw [hz₀_norm]⟩ hw_cd.continuous.continuousOn
    refine false_of_annular_hopf_lower_bound hρ_smooth hρ_nn hz₀_zero hR_pos hz₀_norm
      hα_pos hε_pos fun x hx ↦ ?_
    change 0 ≤ w x; suffices h0 : 0 ≤ w xStar from h0.trans (hxStar_min hx)
    by_contra hneg; push Not at hneg
    have hne_R : ‖xStar - y₀‖ ≠ R := fun hR_eq ↦ by
      have hw_eq : w xStar = ρ xStar := by simp [w, v, hopfBarrier, hR_eq]
      linarith [hρ_nn xStar]
    have hne_in : ‖xStar - y₀‖ ≠ R / 2 := fun hin_eq ↦ by
      have hρ_ge : m ≤ ρ xStar := hx_in_min (by rw [Metric.mem_sphere, dist_eq_norm]; exact hin_eq)
      have hv_eq : v xStar = V_in := by simp [v, hopfBarrier, hin_eq, V_in]
      have heps : ε * V_in = m / 2 := by dsimp only [ε]; field_simp [hVin_pos.ne']
      have hw_ge : m / 2 ≤ w xStar := by
        change m / 2 ≤ ρ xStar - ε * v xStar; rw [hv_eq, heps]; linarith
      linarith
    have hopen_U : IsOpen {x : EuclideanSpace ℝ (Fin n) | R / 2 < ‖x - y₀‖ ∧ ‖x - y₀‖ < R} :=
      (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
        (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
    have hloc_min : IsLocalMin w xStar := by
      filter_upwards [hopen_U.mem_nhds ⟨lt_of_le_of_ne hxStar_A.1 hne_in.symm,
        lt_of_le_of_ne hxStar_A.2 hne_R⟩] with x hx
      exact hxStar_min ⟨hx.1.le, hx.2.le⟩
    have hpos_w := ellipticOp_pos_of_isLocalMin_neg B (ha_pos xStar).le hγ_pos hw_cd hloc_min hneg
    have hεv : ContDiff ℝ 2 (ε • v) :=
      ((contDiff_hopfBarrier y₀ α R).of_le (by simp)).const_smul ε
    have hneg_w : ellipticOp a B (fun _ ↦ -γ) w xStar < 0 := by
      dsimp only [w]; rw [ellipticOp_sub_of_contDiff a B _ hρ_smooth hεv xStar, ellipticOp_smul]
      linarith [hρ_shift xStar (hA_sub_B hxStar_A), mul_pos hε_pos (hv_pos_op xStar hxStar_A)]
    linarith

end EllipticHopfPositivity

/-! ### Section 3: Classical adjoint PDE from ball-localized smooth density -/

section AdjointPDE

private lemma contDiff_one_coordD {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (i : Fin n) : ContDiff ℝ 1 (coordD i f) := by
  rw [show coordD i f = fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1) from
    funext fun x ↦ (hf.differentiable two_ne_zero x).lineDeriv_eq_fderiv]
  exact (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private lemma contDiff_infty_coordD {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ ∞ f) (i : Fin n) : ContDiff ℝ ∞ (coordD i f) := by
  rw [show coordD i f = fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1) from
    funext fun x ↦ (hf.differentiable (by simp) x).lineDeriv_eq_fderiv]
  exact (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

private lemma coordD_add {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordD i (fun z ↦ f z + g z) x = coordD i f x + coordD i g x :=
  deriv_fun_add (hf.differentiable one_ne_zero x).lineDifferentiableAt
    (hg.differentiable one_ne_zero x).lineDifferentiableAt

private lemma coordD_sub {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordD i (fun z ↦ f z - g z) x = coordD i f x - coordD i g x :=
  deriv_fun_sub (hf.differentiable one_ne_zero x).lineDifferentiableAt
    (hg.differentiable one_ne_zero x).lineDifferentiableAt

private lemma coordD_mul {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordD i (fun z ↦ f z * g z) x = coordD i f x * g x + f x * coordD i g x := by
  simpa only [coordD, lineDeriv, zero_smul, add_zero] using
    deriv_fun_mul (hf.differentiable one_ne_zero x).lineDifferentiableAt
      (hg.differentiable one_ne_zero x).lineDifferentiableAt

private lemma integral_coordD_eq_zero {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g) (i : Fin n) :
    ∫ x, coordD i g x = 0 := by
  let v := EuclideanSpace.single i (1 : ℝ)
  rw [show coordD i g = fun x ↦ fderiv ℝ g x v from
    funext fun x ↦ (hg.differentiable one_ne_zero x).lineDeriv_eq_fderiv]
  simpa using integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
    (f := fun _ ↦ (1 : ℝ)) (g := g) (v := v) (by simp)
    (by simpa using ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      |>.integrable_of_hasCompactSupport (hsupp.fderiv_apply (𝕜 := ℝ) v))
    (by simpa using hg.continuous.integrable_of_hasCompactSupport hsupp)
    (fun _ _ ↦ differentiableAt_const _)
    (fun _ _ ↦ (hg.differentiable one_ne_zero).differentiableAt)

/-- **Classical Fokker–Planck adjoint PDE on a ball for a smooth local invariant density.**
Let $b_i \in C^2$ and $\sigma^2 \in C^2$ on `EuclideanSpace ℝ (Fin n)`. If $\rho_0 \in C^2$
satisfies $\int \mathcal{E}_{\sigma^2, b, 0} \varphi(x) \, \rho_0(x) \, dx = 0$ for every test
function $\varphi \in C_c^\infty$ supported in `Metric.ball x₀ r`, then $\rho_0$ satisfies the
classical formal-adjoint PDE $\mathcal{E}_{\sigma^2, B_{\mathrm{adj}}, c_{\mathrm{adj}}} \rho_0(y)
= 0$ pointwise at every $y \in \mathrm{Metric.ball}\,x_0\,r$. -/
theorem ellipticOp_eq_zero_of_ball_invariant_density {n : ℕ}
    {σ_sq : EuclideanSpace ℝ (Fin n) → ℝ} {b : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ : ContDiff ℝ 2 σ_sq) (hb : ∀ i, ContDiff ℝ 2 (b i)) (hρ₀ : ContDiff ℝ 2 ρ₀)
    {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hinv : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball x₀ r → ∫ x, ellipticOp σ_sq b 0 φ x * ρ₀ x = 0) :
    ∀ y ∈ Metric.ball x₀ r,
      ellipticOp σ_sq
        (fun i x ↦ lineDeriv ℝ σ_sq x (EuclideanSpace.single i 1) - b i x)
        (fun x ↦ (1 / 2 : ℝ) *
          (∑ i : Fin n,
            lineDeriv ℝ (fun z ↦ lineDeriv ℝ σ_sq z (EuclideanSpace.single i 1)) x
              (EuclideanSpace.single i 1)) -
          ∑ i : Fin n, lineDeriv ℝ (b i) x (EuclideanSpace.single i 1))
        ρ₀ y = 0 := by
  let B_adj : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i x ↦ coordD i σ_sq x - b i x
  let c_adj : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    (1 / 2 : ℝ) * (∑ i : Fin n, coordD i (coordD i σ_sq) x) - ∑ i : Fin n, coordD i (b i) x
  have hσ1 : ContDiff ℝ 1 σ_sq := hσ.of_le (by norm_num)
  have hb1 : ∀ i, ContDiff ℝ 1 (b i) := fun i ↦ (hb i).of_le (by norm_num)
  have hρ1 : ContDiff ℝ 1 ρ₀ := hρ₀.of_le (by norm_num)
  let w := σ_sq * ρ₀; have hw2 : ContDiff ℝ 2 w := hσ.mul hρ₀
  have hw1 : ContDiff ℝ 1 w := hw2.of_le (by norm_num)
  have hd2_cont : ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ 2 g → ∀ i : Fin n,
      Continuous (coordD i (coordD i g)) := fun {g} hg i ↦ by
    have h1 := contDiff_one_coordD hg i
    rw [show coordD i (coordD i g) = fun x ↦ fderiv ℝ (coordD i g) x (EuclideanSpace.single i 1)
      from funext fun x ↦ (h1.differentiable one_ne_zero x).lineDeriv_eq_fderiv]
    exact (h1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hF_cont : Continuous (ellipticOp σ_sq B_adj c_adj ρ₀) := by
    rw [ellipticOp_def]
    have hc_adj : Continuous c_adj :=
      (continuous_const.mul (continuous_sum_univ fun i ↦ hd2_cont hσ i)).sub
        (continuous_sum_univ fun i ↦ (contDiff_one_coordD (hb i) i).continuous)
    exact (((continuous_const.mul hσ.continuous).mul (continuous_sum_univ fun i ↦ hd2_cont hρ₀ i)
      ).add (continuous_sum_univ fun i ↦
        (((contDiff_one_coordD hσ i).continuous.sub (hb i).continuous).mul
          (contDiff_one_coordD hρ₀ i).continuous))).add (hc_adj.mul hρ₀.continuous)
  have hint_adj : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball x₀ r → ∫ x, φ x * ellipticOp σ_sq B_adj c_adj ρ₀ x = 0 := by
    intro φ hφ_sm hφ_supp hφ_sub
    have hφ1 : ContDiff ℝ 1 φ := hφ_sm.of_le (by simp)
    have hdφ1 : ∀ i, ContDiff ℝ 1 (coordD i φ) :=
      fun i ↦ (contDiff_infty_coordD hφ_sm i).of_le (by simp)
    let J : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i z ↦
      (1 / 2 : ℝ) * w z * coordD i φ z - (1 / 2 : ℝ) * φ z * coordD i w z + b i z * ρ₀ z * φ z
    have hJ_cd : ∀ i, ContDiff ℝ 1 (J i) := fun i ↦
      (((contDiff_const.mul hw1).mul (hdφ1 i)).sub
        ((contDiff_const.mul hφ1).mul (contDiff_one_coordD hw2 i))).add (((hb1 i).mul hρ1).mul hφ1)
    have hJ_supp : ∀ i, HasCompactSupport (J i) := fun i ↦
      hφ_supp.of_isClosed_subset (isClosed_tsupport _) <| closure_minimal (fun z hz ↦ by
        by_contra hnot
        have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport hnot
        have hd0 : coordD i φ z = 0 := by
          rw [coordD, (notMem_tsupport_iff_eventuallyEq.mp hnot).lineDeriv_eq]; simp [lineDeriv]
        exact hz (by simp [J, h0, hd0])) (isClosed_tsupport _)
    have hdiv_pt : ∀ x, ellipticOp σ_sq b 0 φ x * ρ₀ x -
        φ x * ellipticOp σ_sq B_adj c_adj ρ₀ x = ∑ i : Fin n, coordD i (J i) x := fun x ↦ by
      have hw_d2 : ∀ i, coordD i (coordD i w) x =
          coordD i (coordD i σ_sq) x * ρ₀ x + 2 * coordD i σ_sq x * coordD i ρ₀ x +
            σ_sq x * coordD i (coordD i ρ₀) x := fun i ↦ by
        rw [show coordD i w = fun y ↦ coordD i σ_sq y * ρ₀ y + σ_sq y * coordD i ρ₀ y from
          funext fun y ↦ coordD_mul hσ1 hρ1 i y, coordD_add ((contDiff_one_coordD hσ i).mul hρ1)
            (hσ1.mul (contDiff_one_coordD hρ₀ i)) i x,
          coordD_mul (contDiff_one_coordD hσ i) hρ1,
          coordD_mul hσ1 (contDiff_one_coordD hρ₀ i)]; ring
      have hJ_d1 : ∀ i, coordD i (J i) x =
          ((1 / 2 : ℝ) * σ_sq x * coordD i (coordD i φ) x + b i x * coordD i φ x) * ρ₀ x -
          φ x * ((1 / 2 : ℝ) * σ_sq x * coordD i (coordD i ρ₀) x + B_adj i x * coordD i ρ₀ x +
            ((1 / 2 : ℝ) * coordD i (coordD i σ_sq) x - coordD i (b i) x) * ρ₀ x) := fun i ↦ by
        have ht1 : ContDiff ℝ 1 (fun z ↦ (1 / 2 : ℝ) * w z * coordD i φ z) :=
          (contDiff_const.mul hw1).mul (hdφ1 i)
        have ht2 : ContDiff ℝ 1 (fun z ↦ (1 / 2 : ℝ) * φ z * coordD i w z) :=
          (contDiff_const.mul hφ1).mul (contDiff_one_coordD hw2 i)
        have ht3 : ContDiff ℝ 1 (fun z ↦ (b i z * ρ₀ z) * φ z) := ((hb1 i).mul hρ1).mul hφ1
        dsimp only [J]
        rw [coordD_add (ht1.sub ht2) ht3 i x, coordD_sub ht1 ht2 i x,
          coordD_mul (contDiff_const.mul hw1) (hdφ1 i),
          coordD_mul (contDiff_const.mul hφ1) (contDiff_one_coordD hw2 i),
          coordD_mul ((hb1 i).mul hρ1) hφ1, coordD_mul (hb1 i) hρ1,
          coordD_mul contDiff_const hw1, coordD_mul contDiff_const hφ1, hw_d2 i,
          show coordD i (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ)) x = 0 by
            simp [coordD, lineDeriv]]
        dsimp only [w, Pi.mul_apply, B_adj]; ring
      simp_rw [hJ_d1]
      change ((1 / 2 : ℝ) * σ_sq x * (∑ i : Fin n, coordD i (coordD i φ) x) +
          (∑ i : Fin n, b i x * coordD i φ x) + 0 * φ x) * ρ₀ x -
        φ x * ((1 / 2 : ℝ) * σ_sq x * (∑ i : Fin n, coordD i (coordD i ρ₀) x) +
          (∑ i : Fin n, B_adj i x * coordD i ρ₀ x) + c_adj x * ρ₀ x) = _
      simp only [zero_mul, add_zero, c_adj, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum]
    have h1 : Continuous (ellipticOp σ_sq b 0 φ) := by
      rw [show ellipticOp σ_sq b 0 φ = fun x ↦ (1 / 2 : ℝ) * σ_sq x *
          (∑ i : Fin n, coordD i (coordD i φ) x) + ∑ i : Fin n, b i x * coordD i φ x by
        ext x; simp [ellipticOp_apply, coordD]]
      exact ((continuous_const.mul hσ.continuous).mul (continuous_sum_univ fun i ↦
        (contDiff_infty_coordD (contDiff_infty_coordD hφ_sm i) i).continuous)).add
        (continuous_sum_univ fun i ↦ (hb i).continuous.mul
          (contDiff_infty_coordD hφ_sm i).continuous)
    have hL_supp : HasCompactSupport (fun x ↦ ellipticOp σ_sq b 0 φ x * ρ₀ x) :=
      hφ_supp.of_isClosed_subset (isClosed_tsupport _) <| closure_minimal (fun z hz ↦ by
        by_contra hnot
        have hd1 : ∀ i, coordD i φ z = 0 := fun i ↦ by
          rw [coordD, (notMem_tsupport_iff_eventuallyEq.mp hnot).lineDeriv_eq]; simp [lineDeriv]
        have hd2 : ∀ i, coordD i (coordD i φ) z = 0 := fun i ↦ by
          have hev : coordD i φ =ᶠ[𝓝 z] 0 := by
            filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
            rw [coordD, (notMem_tsupport_iff_eventuallyEq.mp hy).lineDeriv_eq]; simp [lineDeriv]
          rw [coordD, hev.lineDeriv_eq]; simp [lineDeriv]
        exact hz (by
          change ((1 / 2 : ℝ) * σ_sq z * (∑ i : Fin n, coordD i (coordD i φ) z) +
            (∑ i : Fin n, b i z * coordD i φ z) + 0 * φ z) * ρ₀ z = 0
          simp [hd1, hd2])) (isClosed_tsupport _)
    have hint1 : Integrable (fun x ↦ ellipticOp σ_sq b 0 φ x * ρ₀ x) :=
      (h1.mul hρ₀.continuous).integrable_of_hasCompactSupport hL_supp
    have hint2 : Integrable (fun x ↦ φ x * ellipticOp σ_sq B_adj c_adj ρ₀ x) :=
      (hφ_sm.continuous.mul hF_cont).integrable_of_hasCompactSupport hφ_supp.mul_right
    have hintJ : ∀ i ∈ (Finset.univ : Finset (Fin n)), Integrable (coordD i (J i)) := fun i _ ↦ by
      let v := EuclideanSpace.single i (1 : ℝ)
      rw [show coordD i (J i) = fun x ↦ fderiv ℝ (J i) x v from
        funext fun x ↦ ((hJ_cd i).differentiable one_ne_zero x).lineDeriv_eq_fderiv]
      exact (((hJ_cd i).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).integrable_of_hasCompactSupport ((hJ_supp i).fderiv_apply (𝕜 := ℝ) v)
    have hdiff_int : (∫ x, ellipticOp σ_sq b 0 φ x * ρ₀ x) -
        (∫ x, φ x * ellipticOp σ_sq B_adj c_adj ρ₀ x) = 0 := by
      rw [← integral_sub hint1 hint2, funext hdiv_pt, integral_finsetSum _ hintJ]
      exact Finset.sum_eq_zero fun i _ ↦ integral_coordD_eq_zero (hJ_cd i) (hJ_supp i) i
    linarith [hinv φ hφ_sm hφ_supp hφ_sub]
  intro y hy
  have hge0 : 0 ≤ ellipticOp σ_sq B_adj c_adj ρ₀ y := nonneg_of_nonneg_integral_ball hF_cont
    (fun φ hφ_sm hφ_supp _ hφ_sub ↦ (hint_adj φ hφ_sm hφ_supp hφ_sub).ge) y hy
  have hle0 : 0 ≤ -(ellipticOp σ_sq B_adj c_adj ρ₀ y) :=
    nonneg_of_nonneg_integral_ball hF_cont.neg (fun φ hφ_sm hφ_supp _ hφ_sub ↦ by
      rw [show (fun x ↦ φ x * (-ellipticOp σ_sq B_adj c_adj ρ₀) x) =
          fun x ↦ -(φ x * ellipticOp σ_sq B_adj c_adj ρ₀ x) from funext fun _ ↦ mul_neg _ _,
        integral_neg, hint_adj φ hφ_sm hφ_supp hφ_sub, neg_zero]) y hy
  linarith

end AdjointPDE

/-! ### Section 4: Bakry–Émery carré du champ calculus and bounded-ratio uniqueness -/

section BoundedRatioUniqueness

/-- **Bakry–Émery carré du champ Leibniz derivation rule.**
If $L$ satisfies `ProbabilityTheory.IsDiffusionOperatorOn` on a ring-closed observable class
$\mathcal{A} \subseteq (E \to \mathbb{R})$ and is additive on $\mathcal{A}$ at $x$, then
$\Gamma_L(u v, w)(x) = u(x)\,\Gamma_L(v, w)(x) + v(x)\,\Gamma_L(u, w)(x)$ for all $u, v, w \in
\mathcal{A}$. -/
theorem bilinearCarreDuChamp_mul_of_isDiffusionOperatorOn {E : Type*}
    {L : (E → ℝ) → E → ℝ} {𝒜 : Set (E → ℝ)} {u v w : E → ℝ} {x : E}
    (hL : IsDiffusionOperatorOn L 𝒜)
    (h_add_mem : ∀ ⦃g₁ g₂⦄, g₁ ∈ 𝒜 → g₂ ∈ 𝒜 → g₁ + g₂ ∈ 𝒜)
    (h_neg_mem : ∀ ⦃g⦄, g ∈ 𝒜 → -g ∈ 𝒜)
    (h_mul_mem : ∀ ⦃g₁ g₂⦄, g₁ ∈ 𝒜 → g₂ ∈ 𝒜 → g₁ * g₂ ∈ 𝒜)
    (hL_add : ∀ ⦃g₁ g₂⦄, g₁ ∈ 𝒜 → g₂ ∈ 𝒜 → L (g₁ + g₂) x = L g₁ x + L g₂ x)
    (hu : u ∈ 𝒜) (hv : v ∈ 𝒜) (hw : w ∈ 𝒜) :
    bilinearCarreDuChamp L (u * v) w x =
      u x * bilinearCarreDuChamp L v w x + v x * bilinearCarreDuChamp L u w x := by
  let Γ : (E → ℝ) → (E → ℝ) → ℝ := fun a b ↦ bilinearCarreDuChamp L a b x
  have hΓ_symm : ∀ a b, Γ a b = Γ b a := fun a b ↦ bilinearCarreDuChamp_symm L a b x
  have h_sub_mem : ∀ ⦃g₁ g₂⦄, g₁ ∈ 𝒜 → g₂ ∈ 𝒜 → g₁ - g₂ ∈ 𝒜 := fun g₁ g₂ h₁ h₂ ↦
    sub_eq_add_neg g₁ g₂ ▸ h_add_mem h₁ (h_neg_mem h₂)
  have hL_mul : ∀ a b : E → ℝ, L (a * b) x = a x * L b x + b x * L a x + 2 * Γ a b := fun a b ↦ by
    dsimp only [Γ]; rw [bilinearCarreDuChamp_apply]; ring
  have hL_neg : ∀ ⦃g⦄, g ∈ 𝒜 → L (-g) x = -L g x := fun g hg ↦ by
    let Φ : ℝ → ℝ := fun t ↦ -t
    have h : L (Φ ∘ g) x = deriv Φ (g x) * L g x + deriv (deriv Φ) (g x) * Γ g g :=
      hL hg contDiff_id.neg x
    have hd1 : deriv Φ = fun _ ↦ -1 := funext fun t ↦ (hasDerivAt_id t).neg.deriv
    have hd2 : deriv (deriv Φ) = 0 := by rw [hd1]; exact funext fun _ ↦ deriv_const _ _
    change L (-g) x = _ at h; rw [h, hd2, hd1]; simp
  have hΓ_add : ∀ ⦃g₁ g₂ h⦄, g₁ ∈ 𝒜 → g₂ ∈ 𝒜 → h ∈ 𝒜 → Γ (g₁ + g₂) h = Γ g₁ h + Γ g₂ h :=
    fun g₁ g₂ h hg₁ hg₂ hh ↦ by
      dsimp only [Γ]; rw [bilinearCarreDuChamp_apply, bilinearCarreDuChamp_apply,
        bilinearCarreDuChamp_apply, add_mul, hL_add (h_mul_mem hg₁ hh) (h_mul_mem hg₂ hh),
        hL_add hg₁ hg₂, Pi.add_apply]; ring
  have hΓ_neg : ∀ ⦃g h⦄, g ∈ 𝒜 → h ∈ 𝒜 → Γ (-g) h = -Γ g h := fun g h hg hh ↦ by
    dsimp only [Γ]; rw [bilinearCarreDuChamp_apply, bilinearCarreDuChamp_apply, neg_mul,
      hL_neg (h_mul_mem hg hh), hL_neg hg, Pi.neg_apply]; ring
  have hΓ_sub : ∀ ⦃g₁ g₂ h⦄, g₁ ∈ 𝒜 → g₂ ∈ 𝒜 → h ∈ 𝒜 → Γ (g₁ - g₂) h = Γ g₁ h - Γ g₂ h :=
    fun g₁ g₂ h hg₁ hg₂ hh ↦ by
      rw [sub_eq_add_neg, hΓ_add hg₁ (h_neg_mem hg₂) hh, hΓ_neg hg₂ hh, sub_eq_add_neg]
  have h_cube : ∀ ⦃g⦄, g ∈ 𝒜 → Γ g (g * g) = 2 * g x * Γ g g := fun g hg ↦ by
    let Φ : ℝ → ℝ := fun t ↦ t ^ 3
    have hchain : L (Φ ∘ g) x = deriv Φ (g x) * L g x + deriv (deriv Φ) (g x) * Γ g g :=
      hL hg (contDiff_id.pow 3) x
    have hcomp : Φ ∘ g = g * (g * g) := by ext y; change (g y) ^ 3 = g y * (g y * g y); ring
    have hd1 : deriv Φ = fun t : ℝ ↦ 3 * t ^ 2 := funext fun t ↦ by
      rw [show Φ = fun s : ℝ ↦ s ^ 3 from rfl, (hasDerivAt_pow 3 t).deriv]; ring
    have hd2 : deriv (deriv Φ) = fun t : ℝ ↦ 6 * t := funext fun t ↦ by
      rw [hd1, ((hasDerivAt_pow 2 t).const_mul 3).deriv]; ring
    rw [hcomp, hd2, hd1, hL_mul g (g * g), hL_mul g g] at hchain
    simp only [Pi.mul_apply] at hchain; linarith
  have h_assoc : ∀ a b : E → ℝ, Γ a (a * b) - Γ b (a * a) = b x * Γ a a - a x * Γ a b :=
    fun a b ↦ by
      have hm : L ((a * a) * b) x = L (a * (a * b)) x := by rw [mul_assoc]
      rw [hL_mul (a * a) b, hL_mul a a, hL_mul a (a * b), hL_mul a b, hΓ_symm (a * a) b] at hm
      simp only [Pi.mul_apply] at hm; linarith
  have h_sq : ∀ ⦃a b⦄, a ∈ 𝒜 → b ∈ 𝒜 → Γ b (a * a) = 2 * a x * Γ a b := fun a b ha hb ↦ by
    have hc_add := h_cube (h_add_mem ha hb)
    have hc_sub := h_cube (h_sub_mem ha hb)
    let s := a * a + b * b; let p := a * b + a * b
    have hs : s ∈ 𝒜 := h_add_mem (h_mul_mem ha ha) (h_mul_mem hb hb)
    have hp : p ∈ 𝒜 := h_add_mem (h_mul_mem ha hb) (h_mul_mem ha hb)
    have hsq_add : (a + b) * (a + b) = s + p := by ext y; simp [s, p]; ring
    have hsq_sub : (a - b) * (a - b) = s - p := by ext y; simp [s, p]; ring
    rw [hsq_add, hΓ_add ha hb (h_add_mem hs hp), hΓ_symm a (s + p), hΓ_add hs hp ha,
      hΓ_symm b (s + p), hΓ_add hs hp hb, hΓ_add ha hb (h_add_mem ha hb),
      hΓ_symm a (a + b), hΓ_add ha hb ha, hΓ_symm b (a + b), hΓ_add ha hb hb] at hc_add
    rw [hsq_sub, hΓ_sub ha hb (h_sub_mem hs hp), hΓ_symm a (s - p), hΓ_sub hs hp ha,
      hΓ_symm b (s - p), hΓ_sub hs hp hb, hΓ_sub ha hb (h_sub_mem ha hb),
      hΓ_symm a (a - b), hΓ_sub ha hb ha, hΓ_symm b (a - b), hΓ_sub ha hb hb] at hc_sub
    have hp_a : Γ p a = 2 * Γ a (a * b) := by
      rw [hΓ_add (h_mul_mem ha hb) (h_mul_mem ha hb) ha, hΓ_symm (a * b) a]; ring
    have hs_b : Γ s b = Γ b (a * a) + Γ b (b * b) := by
      rw [hΓ_add (h_mul_mem ha ha) (h_mul_mem hb hb) hb, hΓ_symm (a * a) b, hΓ_symm (b * b) b]
    simp only [Pi.add_apply, Pi.sub_apply] at hc_add hc_sub
    rw [hp_a, hs_b, hΓ_symm b a, h_cube hb] at hc_add hc_sub
    nlinarith [h_assoc a b]
  have h1 := h_sq (h_add_mem hu hv) hw
  have hsq_uv : (u + v) * (u + v) = (u * u + v * v) + (u * v + u * v) := by ext y; simp; ring
  rw [hsq_uv, hΓ_symm w _, hΓ_add (h_add_mem (h_mul_mem hu hu) (h_mul_mem hv hv))
      (h_add_mem (h_mul_mem hu hv) (h_mul_mem hu hv)) hw,
    hΓ_add (h_mul_mem hu hu) (h_mul_mem hv hv) hw, hΓ_add (h_mul_mem hu hv) (h_mul_mem hu hv) hw,
    hΓ_symm (u * u) w, hΓ_symm (v * v) w, hΓ_add hu hv hw, Pi.add_apply, h_sq hu hw,
    h_sq hv hw] at h1
  change Γ (u * v) w = u x * Γ v w + v x * Γ u w; nlinarith

/-- **Cutoff-squared diffusion identity for bounded-ratio carré du champ uniqueness.**
Under `ProbabilityTheory.IsDiffusionOperatorOn L 𝒜` and additivity of $L$ at $x$ on a ring-closed
observable class $\mathcal{A}$ containing $\chi$ and $f$,
$$-\frac{1}{2} L((\chi f)^2)(x) + f(x) L(\chi^2 f)(x)
  = -\chi(x)^2 \Gamma_L(f, f)(x) + f(x)^2 \bigl(\chi(x) L\chi(x) + \Gamma_L(\chi, \chi)(x)\bigr).$$
-/
theorem neg_half_sq_add_mul_diffusion_eq {E : Type*}
    {L : (E → ℝ) → E → ℝ} {𝒜 : Set (E → ℝ)} {χ f : E → ℝ} {x : E}
    (hL : IsDiffusionOperatorOn L 𝒜)
    (h_add_mem : ∀ ⦃g₁ g₂⦄, g₁ ∈ 𝒜 → g₂ ∈ 𝒜 → g₁ + g₂ ∈ 𝒜)
    (h_neg_mem : ∀ ⦃g⦄, g ∈ 𝒜 → -g ∈ 𝒜)
    (h_mul_mem : ∀ ⦃g₁ g₂⦄, g₁ ∈ 𝒜 → g₂ ∈ 𝒜 → g₁ * g₂ ∈ 𝒜)
    (hL_add : ∀ ⦃g₁ g₂⦄, g₁ ∈ 𝒜 → g₂ ∈ 𝒜 → L (g₁ + g₂) x = L g₁ x + L g₂ x)
    (hχ : χ ∈ 𝒜) (hf : f ∈ 𝒜) :
    -(1 / 2 : ℝ) * L ((χ * f) * (χ * f)) x + f x * L (χ * (χ * f)) x =
      -(χ x) ^ 2 * bilinearCarreDuChamp L f f x +
        (f x) ^ 2 * (χ x * L χ x + bilinearCarreDuChamp L χ χ x) := by
  have hmul_L : ∀ a b : E → ℝ,
      L (a * b) x = a x * L b x + b x * L a x + 2 * bilinearCarreDuChamp L a b x := fun a b ↦ by
    rw [bilinearCarreDuChamp_apply]; ring
  have hΓ1 : bilinearCarreDuChamp L χ (χ * f) x =
      χ x * bilinearCarreDuChamp L f χ x + f x * bilinearCarreDuChamp L χ χ x := by
    rw [bilinearCarreDuChamp_symm L χ (χ * f),
      bilinearCarreDuChamp_mul_of_isDiffusionOperatorOn hL h_add_mem h_neg_mem h_mul_mem
        hL_add hχ hf hχ]
  have hΓ2 : bilinearCarreDuChamp L (χ * f) (χ * f) x =
      (χ x) ^ 2 * bilinearCarreDuChamp L f f x + 2 * χ x * f x * bilinearCarreDuChamp L f χ x +
        (f x) ^ 2 * bilinearCarreDuChamp L χ χ x := by
    rw [bilinearCarreDuChamp_mul_of_isDiffusionOperatorOn hL h_add_mem h_neg_mem h_mul_mem
        hL_add hχ hf (h_mul_mem hχ hf), bilinearCarreDuChamp_symm L f (χ * f),
      bilinearCarreDuChamp_mul_of_isDiffusionOperatorOn hL h_add_mem h_neg_mem h_mul_mem
        hL_add hχ hf hf, hΓ1, bilinearCarreDuChamp_symm L χ f]; ring
  rw [hmul_L (χ * f) (χ * f), hmul_L χ (χ * f), hΓ1, hΓ2]; simp only [Pi.mul_apply]; ring

/-- **Abstract Bounded-Ratio Carré du Champ Uniqueness Theorem.**
Let $\bar{\mu}$ be a measure on $E$, let $f : E \to \mathbb{R}$ be measurable with
$0 \le f(x) \le M$ everywhere, and let $\mu_1 = \bar{\mu}.\mathrm{withDensity}(\mathrm{ofReal} \circ
f)$. If cutoffs $\chi_n : E \to [0, 1]$ converge pointwise to $1$, satisfy the cutoff-squared
diffusion identity, annihilate $L((\chi_n f)^2)$ under $\bar{\mu}$ and $L(\chi_n^2 f)$ under
$\mu_1$, and satisfy $\int |L\chi_n|\,\mathrm{d}\bar{\mu} \to 0$ and
$\int \Gamma_L(\chi_n, \chi_n)\,\mathrm{d}\bar{\mu} \to 0$ with $\Gamma_L(f, f) \ge 0$ and
$\Gamma_L(\chi_n, \chi_n) \ge 0$, then $\Gamma_L(f, f) \in L^1(\bar{\mu})$ and
$\int \Gamma_L(f, f)\,\mathrm{d}\bar{\mu} = 0$. -/
theorem integral_carreDuChamp_eq_zero_of_withDensity_cutoff {E : Type*} [MeasurableSpace E]
    {μ_bar : Measure E} {L : (E → ℝ) → E → ℝ} {f : E → ℝ} {M : ℝ} {χ : ℕ → E → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) (hf_le : ∀ x, f x ≤ M)
    (hχ_bounds : ∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1)
    (hχ_lim : ∀ x, Tendsto (fun n ↦ χ n x) atTop (𝓝 1))
    (h_ident : ∀ n x,
      -(1 / 2 : ℝ) * L ((χ n * f) * (χ n * f)) x + f x * L (χ n * (χ n * f)) x =
        -(χ n x) ^ 2 * bilinearCarreDuChamp L f f x +
          (f x) ^ 2 * (χ n x * L (χ n) x + bilinearCarreDuChamp L (χ n) (χ n) x))
    (h_int_sq : ∀ n, Integrable (L ((χ n * f) * (χ n * f))) μ_bar)
    (h_zero_sq : ∀ n, ∫ x, L ((χ n * f) * (χ n * f)) x ∂μ_bar = 0)
    (h_int_μ₁ : ∀ n, Integrable (L (χ n * (χ n * f)))
      (μ_bar.withDensity fun x ↦ ENNReal.ofReal (f x)))
    (h_zero_μ₁ : ∀ n, ∫ x, L (χ n * (χ n * f)) x
      ∂(μ_bar.withDensity fun x ↦ ENNReal.ofReal (f x)) = 0)
    (hLχ_int : ∀ n, Integrable (L (χ n)) μ_bar)
    (hΓχ_int : ∀ n, Integrable (bilinearCarreDuChamp L (χ n) (χ n)) μ_bar)
    (hΓf_nn : ∀ x, 0 ≤ bilinearCarreDuChamp L f f x)
    (hΓχ_nn : ∀ n x, 0 ≤ bilinearCarreDuChamp L (χ n) (χ n) x)
    (hΓf_meas : AEStronglyMeasurable (bilinearCarreDuChamp L f f) μ_bar)
    (hLχ_lim : Tendsto (fun n ↦ ∫ x, |L (χ n) x| ∂μ_bar) atTop (𝓝 0))
    (hΓχ_lim : Tendsto (fun n ↦ ∫ x, bilinearCarreDuChamp L (χ n) (χ n) x ∂μ_bar) atTop (𝓝 0)) :
    Integrable (bilinearCarreDuChamp L f f) μ_bar ∧
      ∫ x, bilinearCarreDuChamp L f f x ∂μ_bar = 0 := by
  have hw_meas : Measurable fun x ↦ ENNReal.ofReal (f x) := hf_meas.ennreal_ofReal
  have hw_lt : ∀ᵐ x ∂μ_bar, ENNReal.ofReal (f x) < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hfL_int : ∀ n, Integrable (fun x ↦ f x * L (χ n * (χ n * f)) x) μ_bar := fun n ↦
    ((integrable_withDensity_iff hw_meas hw_lt).mp (h_int_μ₁ n)).congr (ae_of_all _ fun x ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hf_nn x), mul_comm])
  have hfL_zero : ∀ n, ∫ x, f x * L (χ n * (χ n * f)) x ∂μ_bar = 0 := fun n ↦ by
    have h1 := h_zero_μ₁ n
    rw [integral_withDensity_eq_integral_toReal_smul hw_meas hw_lt] at h1; rw [← h1]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hf_nn x), smul_eq_mul])
  let lhs : ℕ → E → ℝ := fun n x ↦
    -(1 / 2 : ℝ) * L ((χ n * f) * (χ n * f)) x + f x * L (χ n * (χ n * f)) x
  have hlhs_int : ∀ n, Integrable (lhs n) μ_bar := fun n ↦
    ((h_int_sq n).const_mul _).fun_add (hfL_int n)
  have hlhs_zero : ∀ n, ∫ x, lhs n x ∂μ_bar = 0 := fun n ↦ by
    dsimp only [lhs]; rw [integral_add ((h_int_sq n).const_mul _) (hfL_int n),
      integral_const_mul, h_zero_sq n, hfL_zero n, mul_zero, add_zero]
  let U : ℕ → E → ℝ := fun n x ↦
    -lhs n x + M ^ 2 * |L (χ n) x| + M ^ 2 * bilinearCarreDuChamp L (χ n) (χ n) x
  have hU_le : ∀ n x, (χ n x) ^ 2 * bilinearCarreDuChamp L f f x ≤ U n x := fun n x ↦ by
    have hf2 : (f x) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (hf_nn x) (hf_le x) 2
    have h1 : χ n x * L (χ n) x ≤ |L (χ n) x| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (hχ_bounds n x).1).trans
        (by simpa using mul_le_mul_of_nonneg_right (hχ_bounds n x).2 (abs_nonneg _))
    have h2 := (mul_le_mul_of_nonneg_left h1 (sq_nonneg (f x))).trans
      (mul_le_mul_of_nonneg_right hf2 (abs_nonneg _))
    have h3 := mul_le_mul_of_nonneg_right hf2 (hΓχ_nn n x)
    have hid := h_ident n x; change lhs n x = _ at hid; dsimp only [U]; linarith
  have hU_nn : ∀ n x, 0 ≤ U n x := fun n x ↦
    (mul_nonneg (sq_nonneg _) (hΓf_nn x)).trans (hU_le n x)
  have hU_int : ∀ n, Integrable (U n) μ_bar := fun n ↦
    ((hlhs_int n).fun_neg.fun_add ((hLχ_int n).abs.const_mul (M ^ 2))).fun_add
      ((hΓχ_int n).const_mul (M ^ 2))
  have hU_int_lim : Tendsto (fun n ↦ ∫ x, U n x ∂μ_bar) atTop (𝓝 0) := by
    rw [show (fun n ↦ ∫ x, U n x ∂μ_bar) = fun n ↦ M ^ 2 * (∫ x, |L (χ n) x| ∂μ_bar) +
        M ^ 2 * ∫ x, bilinearCarreDuChamp L (χ n) (χ n) x ∂μ_bar by
      ext n; dsimp only [U]
      rw [integral_add ((hlhs_int n).fun_neg.fun_add ((hLχ_int n).abs.const_mul (M ^ 2)))
          ((hΓχ_int n).const_mul (M ^ 2)),
        integral_add (hlhs_int n).fun_neg ((hLχ_int n).abs.const_mul (M ^ 2)),
        integral_neg, hlhs_zero n, neg_zero, zero_add, integral_const_mul, integral_const_mul]]
    simpa using (hLχ_lim.const_mul (M ^ 2)).add (hΓχ_lim.const_mul (M ^ 2))
  have hU_lint_lim : Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (U n x) ∂μ_bar) atTop (𝓝 0) := by
    rw [show (fun n ↦ ∫⁻ x, ENNReal.ofReal (U n x) ∂μ_bar) =
      fun n ↦ ENNReal.ofReal (∫ x, U n x ∂μ_bar) from funext fun n ↦
        (ofReal_integral_eq_lintegral_ofReal (hU_int n) (ae_of_all _ (hU_nn n))).symm,
      ← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hU_int_lim
  have hpt_le : ∀ x, ENNReal.ofReal (bilinearCarreDuChamp L f f x) ≤
      liminf (fun n ↦ ENNReal.ofReal (U n x)) atTop := fun x ↦ by
    have h1 := ((hχ_lim x).pow 2).mul_const (bilinearCarreDuChamp L f f x)
    rw [one_pow, one_mul] at h1
    rw [← (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n ↦ ENNReal.ofReal_le_ofReal (hU_le n x))
  have hlint_zero : ∫⁻ x, ENNReal.ofReal (bilinearCarreDuChamp L f f x) ∂μ_bar = 0 :=
    nonpos_iff_eq_zero.mp <| (lintegral_mono hpt_le).trans <|
      (lintegral_liminf_le' fun n ↦ (hU_int n).aemeasurable.ennreal_ofReal).trans_eq
        hU_lint_lim.liminf_eq
  refine ⟨⟨hΓf_meas, ?_⟩, ?_⟩
  · rw [HasFiniteIntegral, show (fun x ↦ ‖bilinearCarreDuChamp L f f x‖ₑ) =
      fun x ↦ ENNReal.ofReal (bilinearCarreDuChamp L f f x) from
        funext fun x ↦ Real.eNorm_eq_ofReal (hΓf_nn x), hlint_zero]; exact ENNReal.zero_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hΓf_nn) hΓf_meas, hlint_zero,
      ENNReal.toReal_zero]

end BoundedRatioUniqueness

/-! ### Section 5: Non-vacuity witnesses and hypothesis-sharpness counterexamples -/

section WitnessesAndSharpness

/-- **Positive non-vacuity witness on `EuclideanSpace ℝ (Fin 1)` (`Nontrivial`).**
The Gaussian density $\rho(x) = \exp(-\|x\|^2 / 2)$ on `EuclideanSpace ℝ (Fin 1)` satisfies the
exact one-dimensional Ornstein–Uhlenbeck Fokker–Planck adjoint equation
$\mathcal{E}_{1, \frac{1}{2} x_0, \frac{1}{2}} \rho(x) = 0 \le 0$ together with $\rho(0) = 1 > 0$,
witnessing all hypotheses and the strict positivity conclusion of
`ProbabilityTheory.pos_of_elliptic_supersolution`. -/
theorem ellipticOp_gaussian_fin_one_eq_zero (x : EuclideanSpace ℝ (Fin 1)) :
    ellipticOp (fun _ ↦ 1) (fun _ y ↦ (1 / 2 : ℝ) * y 0) (fun _ ↦ (1 / 2 : ℝ))
      (fun y ↦ Real.exp (-‖y‖ ^ 2 / 2)) x = 0 := by
  let ρ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ Real.exp (-‖y‖ ^ 2 / 2)
  have hnorm1 : ∀ y : EuclideanSpace ℝ (Fin 1), ‖y‖ ^ 2 = (y 0) ^ 2 :=
    fun y ↦ by simpa using euclidean_norm_sq_eq y
  have hexp_d : ∀ z : ℝ, HasDerivAt (fun t : ℝ ↦ -((z + t) ^ 2) / 2) (-z) 0 := fun z ↦
    ((((hasDerivAt_id (0 : ℝ)).const_add z).pow 2).neg.div_const 2).congr_deriv (by dsimp; ring)
  have hd1 : ∀ y : EuclideanSpace ℝ (Fin 1), coordD 0 ρ y = -(y 0) * ρ y := fun y ↦ by
    have hfun : (fun t : ℝ ↦ ρ (y + t • EuclideanSpace.single 0 1)) =
        fun t ↦ Real.exp (-((y 0 + t) ^ 2) / 2) := by ext t; dsimp only [ρ]; rw [hnorm1]; simp
    rw [coordD, lineDeriv, hfun, (hexp_d (y 0)).exp.deriv]
    dsimp only [ρ]; rw [hnorm1, add_zero]; ring
  have hd2 : coordD 0 (coordD 0 ρ) x = ((x 0) ^ 2 - 1) * ρ x := by
    have hfun : (fun t : ℝ ↦ coordD 0 ρ (x + t • EuclideanSpace.single 0 1)) =
        fun t ↦ (-(x 0 + t)) * Real.exp (-((x 0 + t) ^ 2) / 2) := by
      ext t; rw [hd1]; dsimp only [ρ]; rw [hnorm1]; simp
    have hlin : HasDerivAt (fun t : ℝ ↦ -(x 0 + t)) (-1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x 0)).fun_neg
    rw [coordD, lineDeriv, hfun, (hlin.fun_mul (hexp_d (x 0)).exp).deriv]
    dsimp only [ρ]; rw [hnorm1, add_zero]; ring
  change (1 / 2 : ℝ) * 1 * (∑ i : Fin 1, coordD i (coordD i ρ) x) +
      (∑ i : Fin 1, ((1 / 2 : ℝ) * x 0) * coordD i ρ x) + (1 / 2 : ℝ) * ρ x = 0
  rw [Fin.sum_univ_one, Fin.sum_univ_one, hd2, hd1 x]; ring

/-- **Degenerate-ellipticity sharpness counterexample.**
When strict ellipticity `∀ x, 0 < a x` in `ProbabilityTheory.pos_of_elliptic_supersolution` is
relaxed to `0 ≤ a x` ($a \equiv 0$, $B \equiv 0$, $c \equiv -1$), there exists a compactly
supported smooth function $\rho$ on `EuclideanSpace ℝ (Fin 1)` satisfying `ContDiff ℝ 2 ρ`,
`∀ x, 0 ≤ ρ x`, `0 < ρ 0`, and `∀ x, ellipticOp 0 0 (-1) ρ x ≤ 0`, yet vanishing outside a ball
(`∃ y, ρ y = 0`, hence `¬ ∀ x, 0 < ρ x`). -/
theorem exists_nonneg_supersolution_not_pos_of_zero_diffusion :
    ∃ ρ : EuclideanSpace ℝ (Fin 1) → ℝ, ContDiff ℝ 2 ρ ∧ (∀ x, 0 ≤ ρ x) ∧ 0 < ρ 0 ∧
      (∀ x, ellipticOp (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ -1) ρ x ≤ 0) ∧
      (∃ y, ρ y = 0) ∧ ¬ ∀ x, 0 < ρ x := by
  let φ := ballCutoff (0 : EuclideanSpace ℝ (Fin 1)) 1 2 zero_lt_one one_lt_two
  let y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (2 : ℝ)
  have hy_zero : (φ : _ → ℝ) y = 0 := ballCutoff_apply_of_le_dist zero_lt_one one_lt_two
    (by rw [dist_zero_right]; simp [y])
  refine ⟨φ, φ.smooth'.of_le (by simp), ballCutoff_nonneg zero_lt_one one_lt_two,
    ballCutoff_pos_of_mem_ball zero_lt_one one_lt_two (Metric.mem_ball_self zero_lt_two),
    fun x ↦ ?_, ⟨y, hy_zero⟩, fun hall ↦ (hall y).ne' hy_zero⟩
  simp only [ellipticOp_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  linarith [ballCutoff_nonneg (x₀ := (0 : EuclideanSpace ℝ (Fin 1))) zero_lt_one one_lt_two x]

/-- **Nonnegativity sharpness counterexample.**
When global nonnegativity `∀ x, 0 ≤ ρ x` is omitted in
`ProbabilityTheory.pos_of_elliptic_supersolution`, $\rho(x) = 1 - \|x\|^2$ on
`EuclideanSpace ℝ (Fin 1)` satisfies `0 < ρ 0` and `ellipticOp (fun _ ↦ 2) 0 0 ρ x = -2 ≤ 0`
everywhere ($a(x) = 2 > 0$), yet vanishes on the unit sphere (`¬ ∀ x, 0 < ρ x`). -/
theorem exists_sign_changing_supersolution_not_pos :
    ∃ ρ : EuclideanSpace ℝ (Fin 1) → ℝ, ContDiff ℝ 2 ρ ∧ 0 < ρ 0 ∧
      (∀ x, ellipticOp (fun _ ↦ 2) (fun _ _ ↦ 0) (fun _ ↦ 0) ρ x ≤ 0) ∧ ¬ ∀ x, 0 < ρ x := by
  let ρ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 - (x 0) ^ 2
  have hcd : ContDiff ℝ 2 ρ := contDiff_const.sub
    (((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff).pow 2)
  have hd1 : ∀ y : EuclideanSpace ℝ (Fin 1), coordD 0 ρ y = -2 * y 0 := fun y ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ 1 - (y 0 + t) ^ 2)
        (0 - 2 * (y 0 + (0 : ℝ)) ^ (2 - 1) * 1) 0 :=
      (hasDerivAt_const 0 1).fun_sub (((hasDerivAt_id 0).const_add (y 0)).pow 2)
    rw [coordD, lineDeriv, show (fun t : ℝ ↦ ρ (y + t • EuclideanSpace.single 0 1)) =
      fun t ↦ 1 - (y 0 + t) ^ 2 by ext t; simp [ρ], hd.deriv]; ring
  have hd2 : ∀ x : EuclideanSpace ℝ (Fin 1), coordD 0 (coordD 0 ρ) x = -2 := fun x ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ -2 * (x 0 + t)) (-2 * 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add (x 0)).const_mul (-2)
    rw [coordD, lineDeriv, show (fun t : ℝ ↦ coordD 0 ρ (x + t • EuclideanSpace.single 0 1)) =
      fun t ↦ -2 * (x 0 + t) by ext t; rw [hd1]; simp, hd.deriv]; ring
  refine ⟨ρ, hcd, by simp [ρ], fun x ↦ ?_, fun hall ↦ ?_⟩
  · change (1 / 2 : ℝ) * 2 * (∑ i : Fin 1, coordD i (coordD i ρ) x) +
        (∑ i : Fin 1, 0 * coordD i ρ x) + 0 * ρ x ≤ 0
    rw [Fin.sum_univ_one, Fin.sum_univ_one, hd2 x]; norm_num
  · let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    have he₀ : e₀ 0 = 1 := by simp [e₀]
    have h := hall e₀; dsimp only [ρ] at h; rw [he₀] at h; norm_num at h

end WitnessesAndSharpness

end ProbabilityTheory
