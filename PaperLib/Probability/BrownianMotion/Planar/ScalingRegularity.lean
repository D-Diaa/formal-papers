module

public import PaperLib.Probability.BrownianMotion.Planar.GaussianOverlap
public import Mathlib.Topology.MetricSpace.Closeds

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.Probability.Moments.Covariance

/-!
# Planar Brownian Motion: Scaling, Time Reversal, Moments, and Path Regularity

Reusable Layer 3 API building on `PaperLib.Probability.BrownianMotion.Planar.GaussianOverlap`:

1. **Scaling & time-reversal invariance**: `isIndepBrownian_smul_shift`,
   `hasLaw_planarBMPathOnUnit_rescale`, `hasLaw_planarBMPathOnUnit_rescale_rev`.
2. **Running maximum `2q`-th moment bound**: `aemeasurable_sup_norm_continuousPlanarBM`,
   `integrable_sup_norm_continuousPlanarBM_rpow`, `exists_integral_sup_norm_rpow_le`.
3. **Path-space continuity**: `continuous_pushforwardProbMeasure`,
   `borel_measurable_pushforwardProbMeasure`, `lipschitzWith_imageNonemptyCompacts`,
   `continuous_imageNonemptyCompacts`, `borel_measurable_imageNonemptyCompacts`.
4. **Domain-authentic `[Nontrivial]` witness**: `exists_nontrivial_planarBM_witness`.

## Main declarations

- `ProbabilityTheory.isIndepBrownian_smul_shift`,
  `ProbabilityTheory.hasLaw_planarBMPathOnUnit_rescale`,
  `ProbabilityTheory.hasLaw_planarBMPathOnUnit_rescale_rev`.
- `ProbabilityTheory.aemeasurable_sup_norm_continuousPlanarBM`,
  `ProbabilityTheory.integrable_sup_norm_continuousPlanarBM_rpow`,
  `ProbabilityTheory.exists_integral_sup_norm_rpow_le`.
- `ProbabilityTheory.continuous_pushforwardProbMeasure`,
  `ProbabilityTheory.borel_measurable_pushforwardProbMeasure`,
  `ProbabilityTheory.lipschitzWith_imageNonemptyCompacts`,
  `ProbabilityTheory.continuous_imageNonemptyCompacts`,
  `ProbabilityTheory.borel_measurable_imageNonemptyCompacts`.
- `ProbabilityTheory.exists_nontrivial_planarBM_witness`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 4. Scaling and Time-Reversal Invariance -/

section ScalingAndReversal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}

/-- **Brownian scaling and shift invariance**: for any `a : ℝ≥0` and `c : ℝ≥0` with `c ≠ 0`,
if `IsIndepBrownian W P`, then `(t, ω) ↦ (√c)⁻¹ * (W i (a + c * t) ω - W i a ω)` is again an
`IsIndepBrownian` under `P`. -/
theorem isIndepBrownian_smul_shift (hW : IsIndepBrownian W P) (a : ℝ≥0) {c : ℝ≥0} (hc : c ≠ 0) :
    IsIndepBrownian (fun i t ω ↦ (Real.sqrt (c : ℝ))⁻¹ * (W i (a + c * t) ω - W i a ω)) P := by
  have hcoord : ∀ i : Fin 2,
      IsBrownianReal (fun t ω ↦ (Real.sqrt (c : ℝ))⁻¹ * (W i (a + c * t) ω - W i a ω)) P :=
    fun i ↦ ((hW.coord_isBrownianReal i).shift a).smul hc
  refine ⟨⟨hW.toIsIndepPreBrownian.isProbabilityMeasure, fun i ↦ (hcoord i).toIsPreBrownianReal,
      ?_⟩,
    fun i ↦ (hcoord i).cont⟩
  exact hW.toIsIndepPreBrownian.iIndepFun.comp
    (fun _ f t ↦ (Real.sqrt (c : ℝ))⁻¹ * (f (a + c * t) - f a))
    (fun _ ↦ Measurable.of_eval fun t ↦
      measurable_const.mul ((measurable_pi_apply _).sub (measurable_pi_apply _)))

private lemma hasGaussianLaw_evalFinset_of_isGaussianProcess
    {Y : Ω → C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2))}
    {J : Finset (Set.Icc (0 : ℝ) 1)} {Z : J → Ω → EuclideanSpace ℝ (Fin 2)}
    (hG : IsGaussianProcess Z P)
    (hae : ∀ᵐ ω ∂P, ∀ s : J, ContinuousMap.evalFinset J (Y ω) s = Z s ω) :
    HasGaussianLaw (ContinuousMap.evalFinset J ∘ Y) P := by
  refine ((hG.hasGaussianLaw Finset.univ).map
    { toFun x s := x ⟨s, Finset.mem_univ s⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }).congr ?_
  filter_upwards [hae] with ω hω
  ext s i; exact congrArg (fun v ↦ (v : EuclideanSpace ℝ (Fin 2)) i) (hω s).symm

private lemma eq_map_planarBMPathOnUnit_of_gaussian_cov
    (hW : IsIndepBrownian W P) {Y : Ω → C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2))}
    (hY_meas : AEMeasurable Y P)
    (hY_gauss : ∀ J : Finset (Set.Icc (0 : ℝ) 1),
      HasGaussianLaw (ContinuousMap.evalFinset J ∘ Y) P)
    (hY_mean : ∀ t : Set.Icc (0 : ℝ) 1, ∀ i : Fin 2, ∫ ω, Y ω t i ∂P = 0)
    (hY_cov : ∀ s t : Set.Icc (0 : ℝ) 1, ∀ i j : Fin 2,
      cov[fun ω ↦ Y ω s i, fun ω ↦ Y ω t j; P] = if i = j then min s.1 t.1 else 0) :
    HasLaw Y (P.map (planarBMPathOnUnit W)) P := by
  have := hW.toIsIndepPreBrownian.isProbabilityMeasure
  refine ⟨hY_meas, Measure.eq_iff_forall_finset_map_evalFinset_eq.mpr fun J ↦ ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable (ContinuousMap.measurable_evalFinset J).aemeasurable
      hY_meas,
    AEMeasurable.map_map_of_aemeasurable (ContinuousMap.measurable_evalFinset J).aemeasurable
      (aemeasurable_planarBMPathOnUnit hW)]
  let Φ : (J → EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (J × Fin 2) :=
    { toFun x := WithLp.toLp 2 (fun p : J × Fin 2 ↦ x p.1 p.2)
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  let Ψ : EuclideanSpace ℝ (J × Fin 2) →L[ℝ] (J → EuclideanSpace ℝ (Fin 2)) :=
    { toFun y s := WithLp.toLp 2 (fun i : Fin 2 ↦ y (s, i))
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  have hΨΦ : ∀ x, Ψ (Φ x) = x := fun x ↦ by ext s i; rfl
  have hX_gauss : HasGaussianLaw (ContinuousMap.evalFinset J ∘ planarBMPathOnUnit W) P :=
    hasGaussianLaw_evalFinset_of_isGaussianProcess
      (Z := fun s ω ↦ planarBM W (Real.toNNReal s.1.1) ω)
      ((isGaussianProcess_planarBM_linComb4 hW.toIsIndepPreBrownian
        (fun s : J ↦ Real.toNNReal s.1.1) 0 0 0 (fun _ ↦ 1) 0 0 0).congr
        fun _ ↦ Eventually.of_forall fun _ ↦ by simp)
      ((ae_continuousPlanarBM_eq_planarBM hW).mono fun ω hω s ↦ by
        simp [planarBMPathOnUnit_apply, hω (Real.toNNReal s.1.1)])
  have hY_emb := (hY_gauss J).map Φ
  have hX_emb := hX_gauss.map Φ
  have h_eq_emb : P.map (Φ ∘ ContinuousMap.evalFinset J ∘ Y) =
      P.map (Φ ∘ ContinuousMap.evalFinset J ∘ planarBMPathOnUnit W) := by
    have := hY_emb.isGaussian_map
    have := hX_emb.isGaussian_map
    have hY_mem (s : J) (i : Fin 2) :
        MemLp (fun ω ↦ (ContinuousMap.evalFinset J (Y ω) s) i) 2 P :=
      (((hY_gauss J).map (ContinuousLinearMap.proj (R := ℝ) s)).map
        (EuclideanSpace.proj i)).memLp_two
    have hX_mem (s : J) (i : Fin 2) :
        MemLp (fun ω ↦ (ContinuousMap.evalFinset J (planarBMPathOnUnit W ω) s) i) 2 P :=
      ((hX_gauss.map (ContinuousLinearMap.proj (R := ℝ) s)).map
        (EuclideanSpace.proj i)).memLp_two
    have hX_ae (s : J) (i : Fin 2) :
        (fun ω ↦ (ContinuousMap.evalFinset J (planarBMPathOnUnit W ω) s) i) =ᵐ[P]
          fun ω ↦ W i (Real.toNNReal s.1.1) ω :=
      (ae_continuousPlanarBM_eq_planarBM hW).mono fun ω hω ↦ by
        simp [planarBMPathOnUnit_apply, hω (Real.toNNReal s.1.1)]
    refine IsGaussian.ext ?_ ?_
    · rw [integral_map hY_emb.aemeasurable measurable_id.aestronglyMeasurable,
        integral_map hX_emb.aemeasurable measurable_id.aestronglyMeasurable]
      ext p
      have h1 := (EuclideanSpace.proj (𝕜 := ℝ) p).integral_comp_comm hY_emb.integrable
      have h2 := (EuclideanSpace.proj (𝕜 := ℝ) p).integral_comp_comm hX_emb.integrable
      dsimp only [Function.comp_def] at h1 h2
      change (EuclideanSpace.proj (𝕜 := ℝ) p) (∫ ω, Φ (ContinuousMap.evalFinset J (Y ω)) ∂P) =
        (EuclideanSpace.proj (𝕜 := ℝ) p)
          (∫ ω, Φ (ContinuousMap.evalFinset J (planarBMPathOnUnit W ω)) ∂P)
      rw [← h1, ← h2]
      have hXm : ∫ ω, (ContinuousMap.evalFinset J (planarBMPathOnUnit W ω) p.1) p.2 ∂P = 0 := by
        rw [integral_congr_ae (hX_ae p.1 p.2), (hW.toIsIndepPreBrownian.coord p.2).integral_eval]
      simpa [Φ, ContinuousMap.evalFinset_apply] using (hY_mean p.1.1 p.2).trans hXm.symm
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_of_isSymm isPosSemidef_covarianceBilin.isSymm
        isPosSemidef_covarianceBilin.isSymm fun x ↦ ?_
      simp only [ContinuousLinearMap.toBilinForm_apply]
      rw [covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
        covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
        covariance_map (by fun_prop) (by fun_prop) hY_emb.aemeasurable,
        covariance_map (by fun_prop) (by fun_prop) hX_emb.aemeasurable]
      have hx_Y : (fun ω ↦ ⟪x, Φ (ContinuousMap.evalFinset J (Y ω))⟫) =
          ∑ p : J × Fin 2, fun ω ↦ x p * (ContinuousMap.evalFinset J (Y ω) p.1) p.2 := by
        ext ω; rw [PiLp.inner_apply]; simp [Φ, mul_comm]
      have hx_X : (fun ω ↦ ⟪x, Φ (ContinuousMap.evalFinset J (planarBMPathOnUnit W ω))⟫) =
          ∑ p : J × Fin 2,
            fun ω ↦ x p * (ContinuousMap.evalFinset J (planarBMPathOnUnit W ω) p.1) p.2 := by
        ext ω; rw [PiLp.inner_apply]; simp [Φ, mul_comm]
      change cov[fun ω ↦ ⟪x, Φ (ContinuousMap.evalFinset J (Y ω))⟫,
          fun ω ↦ ⟪x, Φ (ContinuousMap.evalFinset J (Y ω))⟫; P] =
        cov[fun ω ↦ ⟪x, Φ (ContinuousMap.evalFinset J (planarBMPathOnUnit W ω))⟫,
          fun ω ↦ ⟪x, Φ (ContinuousMap.evalFinset J (planarBMPathOnUnit W ω))⟫; P]
      rw [hx_Y, hx_X,
        covariance_sum_sum (fun p : J × Fin 2 ↦ (hY_mem p.1 p.2).const_mul _)
          (fun p : J × Fin 2 ↦ (hY_mem p.1 p.2).const_mul _),
        covariance_sum_sum (fun p : J × Fin 2 ↦ (hX_mem p.1 p.2).const_mul _)
          (fun p : J × Fin 2 ↦ (hX_mem p.1 p.2).const_mul _)]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [covariance_const_mul_left, covariance_const_mul_right,
        covariance_const_mul_left, covariance_const_mul_right]
      congr 2
      have hXc : cov[fun ω ↦ (ContinuousMap.evalFinset J (planarBMPathOnUnit W ω) p.1) p.2,
          fun ω ↦ (ContinuousMap.evalFinset J (planarBMPathOnUnit W ω) q.1) q.2; P] =
          if p.2 = q.2 then min p.1.1.1 q.1.1.1 else 0 := by
        rw [TauCeti.covariance_congr_ae (hX_ae p.1 p.2) (hX_ae q.1 q.2)]
        rcases eq_or_ne p.2 q.2 with h2 | h2
        · rw [h2, (hW.toIsIndepPreBrownian.coord _).covariance_eval, NNReal.coe_min,
            Real.coe_toNNReal _ p.1.1.2.1, Real.coe_toNNReal _ q.1.1.2.1]; simp
        · rw [hW.toIsIndepPreBrownian.covariance_eval_of_ne h2]; simp [h2]
      simpa only [ContinuousMap.evalFinset_apply] using (hY_cov p.1.1 q.1.1 p.2 q.2).trans hXc.symm
  have hpush := congrArg (fun m : Measure (EuclideanSpace ℝ (J × Fin 2)) ↦ m.map Ψ) h_eq_emb
  rwa [AEMeasurable.map_map_of_aemeasurable
      Ψ.continuous.measurable.aemeasurable hY_emb.aemeasurable,
    AEMeasurable.map_map_of_aemeasurable Ψ.continuous.measurable.aemeasurable hX_emb.aemeasurable,
    show Ψ ∘ Φ ∘ ContinuousMap.evalFinset J ∘ Y = ContinuousMap.evalFinset J ∘ Y from
      funext fun _ ↦ hΨΦ _,
    show Ψ ∘ Φ ∘ ContinuousMap.evalFinset J ∘ planarBMPathOnUnit W =
      ContinuousMap.evalFinset J ∘ planarBMPathOnUnit W from funext fun _ ↦ hΨΦ _] at hpush

private lemma hasLaw_planarBMPathOnUnit_of_isIndepBrownian
    (hW : IsIndepBrownian W P) {W' : Fin 2 → ℝ≥0 → Ω → ℝ} (hW' : IsIndepBrownian W' P) :
    HasLaw (planarBMPathOnUnit W') (P.map (planarBMPathOnUnit W)) P := by
  have := hW'.toIsIndepPreBrownian.isProbabilityMeasure
  have hae (t : Set.Icc (0 : ℝ) 1) (i : Fin 2) :
      (fun ω ↦ planarBMPathOnUnit W' ω t i) =ᵐ[P] fun ω ↦ W' i (Real.toNNReal t.1) ω :=
    (ae_continuousPlanarBM_eq_planarBM hW').mono fun ω hω ↦ by
      simp [planarBMPathOnUnit_apply, hω (Real.toNNReal t.1)]
  refine eq_map_planarBMPathOnUnit_of_gaussian_cov hW (aemeasurable_planarBMPathOnUnit hW')
    (fun J ↦ hasGaussianLaw_evalFinset_of_isGaussianProcess
      (Z := fun s ω ↦ planarBM W' (Real.toNNReal s.1.1) ω)
      ((isGaussianProcess_planarBM_linComb4 hW'.toIsIndepPreBrownian
        (fun s : J ↦ Real.toNNReal s.1.1) 0 0 0 (fun _ ↦ 1) 0 0 0).congr
        fun _ ↦ Eventually.of_forall fun _ ↦ by simp)
      ((ae_continuousPlanarBM_eq_planarBM hW').mono fun ω hω s ↦ by
        simp [planarBMPathOnUnit_apply, hω (Real.toNNReal s.1.1)]))
    (fun t i ↦ by
      rw [integral_congr_ae (hae t i)]; exact (hW'.toIsIndepPreBrownian.coord i).integral_eval _)
    (fun s t i j ↦ ?_)
  rw [TauCeti.covariance_congr_ae (hae s i) (hae t j)]
  rcases eq_or_ne i j with rfl | hij
  · rw [(hW'.toIsIndepPreBrownian.coord i).covariance_eval, NNReal.coe_min,
      Real.coe_toNNReal _ s.2.1, Real.coe_toNNReal _ t.2.1]; simp
  · rw [hW'.toIsIndepPreBrownian.covariance_eval_of_ne hij]; simp [hij]

/-- **Planar Brownian path rescaling invariance (orientation-preserving)**: for `a < b`, the
rescaled path `t ↦ (√(b - a))⁻¹ • (continuousPlanarBM W (a + (b - a) * t) - continuousPlanarBM W a)`
on `C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2))` has the same law as `planarBMPathOnUnit W`. -/
theorem hasLaw_planarBMPathOnUnit_rescale (hW : IsIndepBrownian W P)
    {a b : ℝ≥0} (hab : a < b) :
    HasLaw (fun ω ↦
      (⟨fun t : Set.Icc (0 : ℝ) 1 ↦
          (Real.sqrt ((b : ℝ) - a))⁻¹ •
            (continuousPlanarBM W (a + (b - a) * Real.toNNReal t.1) ω -
              continuousPlanarBM W a ω),
        Continuous.smul (continuous_const (y := (Real.sqrt ((b : ℝ) - a))⁻¹))
          (((continuous_continuousPlanarBM W ω).comp (continuous_const.add
            (continuous_const.mul (continuous_real_toNNReal.comp continuous_subtype_val)))).sub
            continuous_const)⟩ :
        C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2))))
      (P.map (planarBMPathOnUnit W)) P := by
  let c : ℝ≥0 := b - a
  have hc_pos : 0 < c := tsub_pos_of_lt hab
  have hc_real : (c : ℝ) = (b : ℝ) - a := NNReal.coe_sub hab.le
  let W' : Fin 2 → ℝ≥0 → Ω → ℝ :=
    fun i t ω ↦ (Real.sqrt (c : ℝ))⁻¹ * (W i (a + c * t) ω - W i a ω)
  have hW' : IsIndepBrownian W' P := isIndepBrownian_smul_shift hW a hc_pos.ne'
  refine (hasLaw_planarBMPathOnUnit_of_isIndepBrownian hW hW').congr ?_
  filter_upwards [ae_continuous_planarBM hW, ae_continuous_planarBM hW'] with ω hω hω'
  ext t i
  dsimp only [ContinuousMap.coe_mk, planarBMPathOnUnit_apply]
  simp_rw [continuousPlanarBM_eq_planarBM_of_continuous hω,
    continuousPlanarBM_eq_planarBM_of_continuous hω']
  simp [planarBM_apply, W', hc_real, c]

/-- **Planar Brownian path rescaling invariance (time-reversed)**: for `a < b`, the time-reversed
rescaled path
`t ↦ (√(b - a))⁻¹ • (continuousPlanarBM W (b - (b - a) * t) - continuousPlanarBM W b)`
on `C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2))` has the same law as `planarBMPathOnUnit W`. -/
theorem hasLaw_planarBMPathOnUnit_rescale_rev (hW : IsIndepBrownian W P)
    {a b : ℝ≥0} (hab : a < b) :
    HasLaw (fun ω ↦
      (⟨fun t : Set.Icc (0 : ℝ) 1 ↦
          (Real.sqrt ((b : ℝ) - a))⁻¹ •
            (continuousPlanarBM W (b - (b - a) * Real.toNNReal t.1) ω -
              continuousPlanarBM W b ω),
        Continuous.smul (continuous_const (y := (Real.sqrt ((b : ℝ) - a))⁻¹))
          (((continuous_continuousPlanarBM W ω).comp (continuous_const.sub
            (continuous_const.mul (continuous_real_toNNReal.comp continuous_subtype_val)))).sub
            continuous_const)⟩ :
        C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2))))
      (P.map (planarBMPathOnUnit W)) P := by
  have := hW.toIsIndepPreBrownian.isProbabilityMeasure
  let c : ℝ≥0 := b - a
  have hc_pos : 0 < c := tsub_pos_of_lt hab
  have hc_real : (c : ℝ) = (b : ℝ) - a := NNReal.coe_sub hab.le
  let τ (t : Set.Icc (0 : ℝ) 1) : ℝ≥0 := b - c * Real.toNNReal t.1
  have hτ_le (t : Set.Icc (0 : ℝ) 1) : τ t ≤ b := tsub_le_self
  have hτ_coe (t : Set.Icc (0 : ℝ) 1) : (τ t : ℝ) = (b : ℝ) - (c : ℝ) * t.1 := by
    have hle : c * Real.toNNReal t.1 ≤ b :=
      (mul_le_of_le_one_right zero_le (Real.toNNReal_le_one.mpr t.2.2)).trans tsub_le_self
    dsimp only [τ]; rw [NNReal.coe_sub hle, NNReal.coe_mul, Real.coe_toNNReal _ t.2.1]
  let Y : Ω → C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2)) := fun ω ↦
    ⟨fun t ↦ (Real.sqrt ((b : ℝ) - a))⁻¹ •
        (continuousPlanarBM W (τ t) ω - continuousPlanarBM W b ω),
      Continuous.smul (continuous_const (y := (Real.sqrt ((b : ℝ) - a))⁻¹))
        (((continuous_continuousPlanarBM W ω).comp (continuous_const.sub
          (continuous_const.mul (continuous_real_toNNReal.comp continuous_subtype_val)))).sub
          continuous_const)⟩
  let Wrev : Fin 2 → Set.Icc (0 : ℝ) 1 → Ω → ℝ :=
    fun i t ω ↦ (Real.sqrt (c : ℝ))⁻¹ * (W i (τ t) ω - W i b ω)
  have hY_meas : AEMeasurable Y P :=
    (ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦
      ((aemeasurable_continuousPlanarBM hW (τ t)).sub
        (aemeasurable_continuousPlanarBM hW b)).const_smul _
  have hae_Y (t : Set.Icc (0 : ℝ) 1) (i : Fin 2) :
      (fun ω ↦ Y ω t i) =ᵐ[P] fun ω ↦ Wrev i t ω :=
    (ae_continuousPlanarBM_eq_planarBM hW).mono fun ω hω ↦ by
      simp [Y, Wrev, hω (τ t), hω b, hc_real]
  refine eq_map_planarBMPathOnUnit_of_gaussian_cov hW hY_meas (fun J ↦ ?_) (fun t i ↦ ?_)
    (fun s t i j ↦ ?_)
  · refine hasGaussianLaw_evalFinset_of_isGaussianProcess
      (Z := fun s ω ↦ (Real.sqrt (c : ℝ))⁻¹ • (planarBM W (τ s.1) ω - planarBM W b ω))
      ((isGaussianProcess_planarBM_linComb4 hW.toIsIndepPreBrownian
        (fun s : J ↦ τ s.1) (fun _ ↦ b) 0 0
        (fun _ ↦ (Real.sqrt (c : ℝ))⁻¹) (fun _ ↦ -(Real.sqrt (c : ℝ))⁻¹) 0 0).congr
        fun s ↦ Eventually.of_forall fun ω ↦ by ext i; simp [planarBM_apply, sub_eq_add_neg])
      ((ae_continuousPlanarBM_eq_planarBM hW).mono fun ω hω s ↦ by
        ext i; simp [τ, c, hω (b - (b - a) * Real.toNNReal s.1.1), hω b, hc_real])
  · rw [integral_congr_ae (hae_Y t i)]
    simp only [Wrev, integral_const_mul,
      integral_sub ((hW.toIsIndepPreBrownian.coord i).integrable_eval _)
        ((hW.toIsIndepPreBrownian.coord i).integrable_eval b),
      (hW.toIsIndepPreBrownian.coord i).integral_eval, sub_self, mul_zero]
  · rw [TauCeti.covariance_congr_ae (hae_Y s i) (hae_Y t j)]
    dsimp only [Wrev]
    rw [covariance_const_mul_left, covariance_const_mul_right]
    rcases eq_or_ne i j with rfl | hij
    · rw [cov_increment_eq_overlap hW.toIsIndepPreBrownian i (τ s) b (τ t) b,
        min_eq_left (NNReal.coe_le_coe.mpr (hτ_le s)),
        min_eq_right (NNReal.coe_le_coe.mpr (hτ_le t)), min_self,
        hτ_coe s, hτ_coe t, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt (NNReal.coe_nonneg c)]
      have hmin : min ((b : ℝ) - (c : ℝ) * s.1) ((b : ℝ) - (c : ℝ) * t.1) =
          (b : ℝ) - (c : ℝ) * max s.1 t.1 := by
        rcases le_total s.1 t.1 with h | h
        · rw [max_eq_right h, min_eq_right (by nlinarith [c.coe_nonneg])]
        · rw [max_eq_left h, min_eq_left (by nlinarith [c.coe_nonneg])]
      have hminmax : s.1 + t.1 - max s.1 t.1 = min s.1 t.1 := by
        rcases le_total s.1 t.1 with h | h <;> simp [h]
      rw [hmin, show (b : ℝ) - (c : ℝ) * max s.1 t.1 - ((b : ℝ) - (c : ℝ) * s.1) -
          ((b : ℝ) - (c : ℝ) * t.1) + (b : ℝ) = (c : ℝ) * (s.1 + t.1 - max s.1 t.1) by ring,
        hminmax, inv_mul_cancel_left₀ (NNReal.coe_pos.mpr hc_pos).ne']; simp
    · have hind_ij := ((hW.toIsIndepPreBrownian.iIndepFun.indepFun hij).comp
        ((measurable_pi_apply (τ s)).sub (measurable_pi_apply b))
        ((measurable_pi_apply (τ t)).sub (measurable_pi_apply b))).covariance_eq_zero
        (memLp_coord_sub hW.toIsIndepPreBrownian i (τ s) b)
        (memLp_coord_sub hW.toIsIndepPreBrownian j (τ t) b)
      simp only [Function.comp_def, Pi.sub_apply] at hind_ij
      rw [hind_ij, mul_zero, mul_zero, ite_eq_right hij]

end ScalingAndReversal

/-! ### 5. Running Maximum `2q`-th Moment Bound -/

section RunningMaxMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}

private lemma bddAbove_continuousPlanarBM_sub (W : Fin 2 → ℝ≥0 → Ω → ℝ)
    {a b : ℝ≥0} (hab : a ≤ b) (ω : Ω) :
    ∃ t_max ∈ Set.Icc a b,
      (∀ t ∈ Set.Icc a b,
        ‖continuousPlanarBM W t ω - continuousPlanarBM W a ω‖ ≤
          ‖continuousPlanarBM W t_max ω - continuousPlanarBM W a ω‖) ∧
      BddAbove (Set.range fun t : ℝ≥0 ↦ ⨆ (_ : t ∈ Set.Icc a b),
        ‖continuousPlanarBM W t ω - continuousPlanarBM W a ω‖) ∧
      BddAbove (Set.range fun t : ratGridIcc a b ↦
        ‖continuousPlanarBM W t.1 ω - continuousPlanarBM W a ω‖) := by
  obtain ⟨t_max, ht_mem, ht_max⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMaxOn
    ⟨a, left_mem_Icc.mpr hab⟩
    ((continuous_continuousPlanarBM W ω).sub continuous_const).norm.continuousOn
  refine ⟨t_max, ht_mem, ht_max,
    ⟨‖continuousPlanarBM W t_max ω - continuousPlanarBM W a ω‖, ?_⟩,
    ⟨‖continuousPlanarBM W t_max ω - continuousPlanarBM W a ω‖, ?_⟩⟩
  · rintro _ ⟨t, rfl⟩; by_cases ht : t ∈ Set.Icc a b
    · simpa [ht] using ht_max ht
    · simp [ht]
  · rintro _ ⟨t, rfl⟩; exact ht_max (mem_ratGridIcc_iff.mp t.2).2

private lemma runningMax_eq_iSup_ratGridIcc (W : Fin 2 → ℝ≥0 → Ω → ℝ)
    {a b : ℝ≥0} (hab : a ≤ b) (ω : Ω) :
    (⨆ t ∈ Set.Icc a b, ‖continuousPlanarBM W t ω - continuousPlanarBM W a ω‖) =
      ⨆ t : ratGridIcc a b, ‖continuousPlanarBM W t.1 ω - continuousPlanarBM W a ω‖ := by
  have : Nonempty (ratGridIcc a b) := ⟨⟨a, mem_ratGridIcc_iff.mpr ⟨Or.inl rfl, le_rfl, hab⟩⟩⟩
  let f : ℝ≥0 → ℝ := fun t ↦ ‖continuousPlanarBM W t ω - continuousPlanarBM W a ω‖
  have hf : Continuous f := ((continuous_continuousPlanarBM W ω).sub continuous_const).norm
  obtain ⟨_, _, _, hbd_all, hbd_grid⟩ := bddAbove_continuousPlanarBM_sub W hab ω
  refine le_antisymm (ciSup_le fun t ↦ ?_)
    (ciSup_le fun t ↦ le_ciSup_of_le hbd_all t.1 (by simp [(mem_ratGridIcc_iff.mp t.2).2]))
  by_cases ht : t ∈ Set.Icc a b
  · simp only [ciSup_pos ht]
    have hcls : t ∈ closure (ratGridIcc a b : Set ℝ≥0) := by
      rcases eq_or_lt_of_le ht.1 with rfl | hat
      · exact subset_closure (mem_ratGridIcc_iff.mpr ⟨Or.inl rfl, le_rfl, hab⟩)
      rcases eq_or_lt_of_le ht.2 with rfl | htb
      · exact subset_closure (mem_ratGridIcc_iff.mpr ⟨Or.inr (Or.inl rfl), hab, le_rfl⟩)
      rw [Metric.mem_closure_iff]; intro ε hε
      obtain ⟨q, hq1, hq2⟩ :=
        exists_rat_btwn (max_lt (NNReal.coe_lt_coe.mpr hat) (sub_lt_self (t : ℝ) hε))
      have hq_nn : 0 ≤ (q : ℝ) :=
        (NNReal.coe_nonneg a).trans (le_of_lt ((le_max_left _ _).trans_lt hq1))
      refine ⟨Real.toNNReal (q : ℝ), mem_ratGridIcc_iff.mpr ⟨Or.inr (Or.inr ⟨q, rfl⟩),
        by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq_nn]
           exact ((le_max_left _ _).trans_lt hq1).le,
        by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq_nn]; exact hq2.le.trans ht.2⟩, ?_⟩
      rw [NNReal.dist_eq, Real.coe_toNNReal _ hq_nn, abs_of_nonneg (sub_nonneg.mpr hq2.le)]
      linarith [(le_max_right _ _).trans_lt hq1]
    exact closure_minimal (fun s hs ↦ le_ciSup hbd_grid ⟨s, hs⟩)
      (isClosed_le hf continuous_const) hcls
  · simp only [ciSup_neg ht, Real.sSup_empty]
    exact le_ciSup_of_le hbd_grid ⟨a, mem_ratGridIcc_iff.mpr ⟨Or.inl rfl, le_rfl, hab⟩⟩
      (norm_nonneg _)

/-- Under `IsIndepBrownian W P`, the running maximum
`ω ↦ ⨆ t ∈ Set.Icc a b, ‖continuousPlanarBM W t ω - continuousPlanarBM W a ω‖` is
`P`-a.e. measurable for `a ≤ b`. -/
theorem aemeasurable_sup_norm_continuousPlanarBM (hW : IsIndepBrownian W P)
    {a b : ℝ≥0} (hab : a ≤ b) :
    AEMeasurable (fun ω ↦ ⨆ t ∈ Set.Icc a b,
      ‖continuousPlanarBM W t ω - continuousPlanarBM W a ω‖) P := by
  have : Countable (ratGridIcc a b) := (countable_ratGridIcc a b).to_subtype
  have : Nonempty (ratGridIcc a b) := ⟨⟨a, mem_ratGridIcc_iff.mpr ⟨Or.inl rfl, le_rfl, hab⟩⟩⟩
  have heq : (fun ω ↦ ⨆ t ∈ Set.Icc a b,
      ‖continuousPlanarBM W t ω - continuousPlanarBM W a ω‖) =
      fun ω ↦ (⨆ t : ratGridIcc a b,
        ENNReal.ofReal ‖continuousPlanarBM W t.1 ω - continuousPlanarBM W a ω‖).toReal := by
    ext ω; rw [runningMax_eq_iSup_ratGridIcc W hab ω]
    obtain ⟨_, _, _, _, M_hi, hM_hi⟩ := bddAbove_continuousPlanarBM_sub W hab ω
    have hsup_lt : (⨆ t : ratGridIcc a b,
        ENNReal.ofReal ‖continuousPlanarBM W t.1 ω - continuousPlanarBM W a ω‖) ≤
        ENNReal.ofReal M_hi := iSup_le fun t ↦ ENNReal.ofReal_le_ofReal (hM_hi ⟨t, rfl⟩)
    have hnt := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsup_lt
    have hsup_eq : ENNReal.ofReal (⨆ t : ratGridIcc a b,
        ‖continuousPlanarBM W t.1 ω - continuousPlanarBM W a ω‖) =
        ⨆ t : ratGridIcc a b,
          ENNReal.ofReal ‖continuousPlanarBM W t.1 ω - continuousPlanarBM W a ω‖ :=
      le_antisymm ((ENNReal.ofReal_le_iff_le_toReal hnt).mpr (ciSup_le fun t ↦
        (ENNReal.ofReal_le_iff_le_toReal hnt).mp (le_iSup (fun s : ratGridIcc a b ↦
          ENNReal.ofReal ‖continuousPlanarBM W s.1 ω - continuousPlanarBM W a ω‖) t)))
        (iSup_le fun t ↦ ENNReal.ofReal_le_ofReal (le_ciSup ⟨M_hi, hM_hi⟩ t))
    rw [← hsup_eq, ENNReal.toReal_ofReal (le_ciSup_of_le ⟨M_hi, hM_hi⟩
      ⟨a, mem_ratGridIcc_iff.mpr ⟨Or.inl rfl, le_rfl, hab⟩⟩ (norm_nonneg _))]
  rw [heq]
  exact AEMeasurable.ennreal_toReal (AEMeasurable.iSup fun t ↦
    (((aemeasurable_continuousPlanarBM hW t.1).sub
      (aemeasurable_continuousPlanarBM hW a)).norm).ennreal_ofReal)

private lemma integrable_and_integral_exp_neg_sq_mul_rpow_le (q : ℝ) (hq : 1 ≤ q) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-s ^ 2) * s ^ (2 * q - 1)) (Ioi 0) ∧
      ∫ s : ℝ in Ioi 0, Real.exp (-s ^ 2) * s ^ (2 * q - 1) ≤
        1 + (Nat.factorial (Nat.ceil (2 * q)) : ℝ) := by
  let m : ℕ := Nat.ceil (2 * q)
  have hm_ge : 2 * q - 1 ≤ (m : ℝ) := (by linarith : 2 * q - 1 ≤ 2 * q).trans (Nat.le_ceil _)
  have hexp_eq : ∫ s : ℝ in Ioi 0, s ^ m * Real.exp (-s) = (Nat.factorial m : ℝ) := by
    have hi := integral_pow_expMeasure one_pos m
    rw [integral_expMeasure_eq_integral_Ioi one_pos] at hi; simpa [mul_comm, div_one] using hi
  have hexp_int : IntegrableOn (fun s : ℝ ↦ s ^ m * Real.exp (-s)) (Ioi 0) :=
    ((integrable_expMeasure_iff_integrableOn_Ioi one_pos (fun s ↦ s ^ m)).mp
      (integrable_pow_expMeasure one_pos m)).congr_fun
      (fun s _ ↦ by simp [mul_comm]) measurableSet_Ioi
  have hind_int : IntegrableOn ((Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) (Ioi 0) := by
    rw [integrableOn_indicator_iff
      (measurableSet_Ioc (a := (0 : ℝ)) (b := 1)).nullMeasurableSet, Ioc_inter_Ioi, max_self]
    exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hind_eq : ∫ s : ℝ in Ioi 0, (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) s = 1 := by
    rw [setIntegral_indicator measurableSet_Ioc, setIntegral_const, inter_comm,
      Ioc_inter_Ioi, max_self, Real.volume_real_Ioc_of_le zero_le_one]; norm_num
  have hle : ∀ᵐ s ∂volume.restrict (Ioi 0), Real.exp (-s ^ 2) * s ^ (2 * q - 1) ≤
      (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) s + s ^ m * Real.exp (-s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rcases le_or_gt s 1 with hs1 | hs1
    · have h1 : Real.exp (-s ^ 2) * s ^ (2 * q - 1) ≤ 1 := by
        rw [← one_mul (1 : ℝ)]
        exact mul_le_mul (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg s]))
          (Real.rpow_le_one hs.le hs1 (by linarith)) (Real.rpow_nonneg hs.le _) zero_le_one
      simpa [hs, hs1] using h1.trans (le_add_of_nonneg_right (by positivity))
    · have hmul : Real.exp (-s ^ 2) * s ^ (2 * q - 1) ≤ s ^ m * Real.exp (-s) := by
        rw [mul_comm (Real.exp (-s ^ 2))]
        exact mul_le_mul
          (by rw [← Real.rpow_natCast s m]; exact Real.rpow_le_rpow_of_exponent_le hs1.le hm_ge)
          (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (by positivity)
      exact hmul.trans (le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s))
  have hInt : IntegrableOn (fun s : ℝ ↦ Real.exp (-s ^ 2) * s ^ (2 * q - 1)) (Ioi 0) :=
    (hind_int.add hexp_int).mono' (by fun_prop) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hle] with s (hs : 0 < s) _
      rwa [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hs.le _))])
  exact ⟨hInt, (integral_mono_ae hInt (hind_int.add hexp_int) hle).trans
    ((integral_add hind_int hexp_int).trans (by rw [hind_eq, hexp_eq])).le⟩

private lemma integrable_and_integral_sup_norm_rpow_le (hW : IsIndepBrownian W P)
    {a b : ℝ≥0} (hab : a ≤ b) {q : ℝ} (hq : 1 ≤ q) :
    let M : Ω → ℝ := fun ω ↦ ⨆ t ∈ Set.Icc a b,
      ‖continuousPlanarBM W t ω - continuousPlanarBM W a ω‖
    Integrable (fun ω ↦ M ω ^ (2 * q)) P ∧
      ∫ ω, M ω ^ (2 * q) ∂P ≤
        (16 * q * 4 ^ q * (1 + (Nat.factorial (Nat.ceil (2 * q)) : ℝ))) * ((b : ℝ) - a) ^ q := by
  intro M
  have := hW.toIsIndepPreBrownian.isProbabilityMeasure
  have hM_meas : AEMeasurable M P := aemeasurable_sup_norm_continuousPlanarBM hW hab
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have : Nonempty (ratGridIcc a a) := ⟨⟨a, mem_ratGridIcc_iff.mpr ⟨Or.inl rfl, le_rfl, le_rfl⟩⟩⟩
    have hzero : (fun ω ↦ M ω ^ (2 * q)) = fun _ ↦ (0 : ℝ) := funext fun ω ↦ by
      have h0 : ∀ t : ratGridIcc a a,
          ‖continuousPlanarBM W t.1 ω - continuousPlanarBM W a ω‖ = 0 := fun t ↦ by
        simp [le_antisymm (mem_ratGridIcc_iff.mp t.2).2.2 (mem_ratGridIcc_iff.mp t.2).2.1]
      have hM0 : M ω = 0 := by
        dsimp only [M]; rw [runningMax_eq_iSup_ratGridIcc W le_rfl ω]; simp only [h0, ciSup_const]
      rw [hM0, Real.zero_rpow (by linarith)]
    rw [hzero]
    exact ⟨integrable_const _, by rw [integral_zero, sub_self, Real.zero_rpow (by linarith)]; simp⟩
  · have hM_nn : ∀ ω, 0 ≤ M ω := fun ω ↦ by
      dsimp only [M]; rw [runningMax_eq_iSup_ratGridIcc W hab ω]
      obtain ⟨_, _, _, _, hbd⟩ := bddAbove_continuousPlanarBM_sub W hab ω
      exact le_ciSup_of_le hbd ⟨a, mem_ratGridIcc_iff.mpr ⟨Or.inl rfl, le_rfl, hab⟩⟩ (norm_nonneg _)
    let h : ℝ≥0 := b - a
    have hh : 0 < h := tsub_pos_of_lt hab_lt
    have hh_real : (h : ℝ) = (b : ℝ) - a := NNReal.coe_sub hab
    let W' : Fin 2 → ℝ≥0 → Ω → ℝ := fun i s ω ↦ W i (a + s) ω - W i a ω
    have hW' : IsIndepBrownian W' P := by
      simpa [W'] using isIndepBrownian_smul_shift hW a one_ne_zero
    have htail_le (t : ℝ) (ht : 0 < t) :
        P {ω | t < M ω} ≤ ENNReal.ofReal (8 * Real.exp (-t ^ 2 / (4 * (h : ℝ)))) := by
      have hae_set : {ω | t < M ω} =ᵐ[P]
          {ω | ∃ s : ℝ≥0, s ≤ h ∧ t < ‖euclideanDisplacedProcess 0 W' s ω‖} := by
        filter_upwards [ae_continuousPlanarBM_eq_planarBM hW] with ω hω
        refine ⟨fun hlt ↦ ?_, fun ⟨s, hsh, hs⟩ ↦ ?_⟩
        · obtain ⟨u, hu_mem, hu_max, hbd_all, _⟩ := bddAbove_continuousPlanarBM_sub W hab ω
          have hM_eq : M ω = ‖continuousPlanarBM W u ω - continuousPlanarBM W a ω‖ :=
            le_antisymm (ciSup_le fun v ↦ by
              by_cases hv : v ∈ Set.Icc a b
              · simpa [hv] using hu_max v hv
              · simp [hv, norm_nonneg])
              (le_ciSup_of_le hbd_all u (by simp [hu_mem]))
          rw [hM_eq, hω u, hω a] at hlt
          refine ⟨u - a, tsub_le_iff_left.mpr (by simpa [add_comm, h] using
            (show u ≤ a + h by rw [add_comm, tsub_add_cancel_of_le hab]; exact hu_mem.2)), ?_⟩
          rwa [show euclideanDisplacedProcess 0 W' (u - a) ω =
            planarBM W u ω - planarBM W a ω by
            ext i; simp [euclideanDisplacedProcess_apply, W', add_tsub_cancel_of_le hu_mem.1]]
        · obtain ⟨_, _, _, hbd_all, _⟩ := bddAbove_continuousPlanarBM_sub W hab ω
          have hs_mem : a + s ∈ Set.Icc a b := ⟨le_self_add, add_le_of_le_tsub_left_of_le hab hsh⟩
          rw [show euclideanDisplacedProcess 0 W' s ω =
            continuousPlanarBM W (a + s) ω - continuousPlanarBM W a ω by
            ext i; simp [euclideanDisplacedProcess_apply, W', hω (a + s), hω a]] at hs
          exact hs.trans_le (le_ciSup_of_le hbd_all (a + s) (by simp [hs_mem]))
      rw [measure_congr hae_set, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def]
      refine ENNReal.ofReal_le_ofReal ?_
      simpa only [Fintype.card_fin, Nat.cast_ofNat, show (4 : ℝ) * 2 = 8 by norm_num,
        show (2 : ℝ) * 2 * (h : ℝ) = 4 * (h : ℝ) by ring] using
        hW'.probReal_exit_ball_le_four_mul_card_mul_exp ht hh
    let C : ℝ := 16 * q * 4 ^ q * (1 + (Nat.factorial (Nat.ceil (2 * q)) : ℝ))
    let g : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2 / (4 * (h : ℝ))) * t ^ (2 * q - 1)
    let c : ℝ := 2 * Real.sqrt (h : ℝ)
    have hc_pos : 0 < c := by positivity
    have hcomp_eq : EqOn (fun s ↦ g (c * s))
        (fun s ↦ c ^ (2 * q - 1) * (Real.exp (-s ^ 2) * s ^ (2 * q - 1))) (Ioi 0) := by
      intro s (hs : 0 < s); dsimp only [g]
      have hexp : -(c * s) ^ 2 / (4 * (h : ℝ)) = -s ^ 2 := by
        simp only [c, mul_pow, Real.sq_sqrt (NNReal.coe_nonneg h)]
        field_simp [(NNReal.coe_pos.mpr hh).ne']; ring
      rw [hexp, Real.mul_rpow hc_pos.le hs.le]; ring
    have hg_int : IntegrableOn g (Ioi 0) := by
      have hg_comp : IntegrableOn (fun s ↦ g (c * s)) (Ioi 0) :=
        ((integrable_and_integral_exp_neg_sq_mul_rpow_le q hq).1.const_mul (c ^ (2 * q - 1))).congr
          ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ (hcomp_eq hs).symm)
      rw [← show c * 0 = 0 from mul_zero c]
      exact (integrableOn_Ioi_comp_mul_left_iff g 0 hc_pos).mp hg_comp
    have hba_nn : (0 : ℝ) ≤ (b : ℝ) - a := sub_nonneg.mpr hab
    have hscale : ∫ t in Ioi 0, g t =
        4 ^ q * ((b : ℝ) - a) ^ q * ∫ s in Ioi 0, Real.exp (-s ^ 2) * s ^ (2 * q - 1) := by
      have hcomp := integral_comp_mul_left_Ioi' g 0 hc_pos
      rw [mul_zero] at hcomp
      rw [← hcomp, setIntegral_congr_fun measurableSet_Ioi hcomp_eq, integral_const_mul,
        smul_eq_mul, ← mul_assoc]
      have hc_sq : c ^ (2 : ℝ) = 4 * ((b : ℝ) - a) := by
        rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
        simp only [c, mul_pow, hh_real]; rw [Real.sq_sqrt hba_nn]; ring
      rw [show c * c ^ (2 * q - 1) = 4 ^ q * ((b : ℝ) - a) ^ q by
        calc c * c ^ (2 * q - 1) = c ^ (1 : ℝ) * c ^ (2 * q - 1) := by rw [Real.rpow_one]
          _ = (c ^ (2 : ℝ)) ^ q := by rw [← Real.rpow_add hc_pos, add_sub_cancel,
              ← Real.rpow_mul hc_pos.le]
          _ = 4 ^ q * ((b : ℝ) - a) ^ q := by rw [hc_sq, Real.mul_rpow (by positivity) hba_nn]]
    have hlint_le : ∫⁻ ω, ENNReal.ofReal (M ω ^ (2 * q)) ∂P ≤
        ENNReal.ofReal (C * ((b : ℝ) - a) ^ q) := by
      rw [lintegral_rpow_eq_lintegral_meas_lt_mul P
        (Eventually.of_forall hM_nn) hM_meas (by positivity)]
      calc ENNReal.ofReal (2 * q) *
            ∫⁻ t in Ioi 0, P {ω | t < M ω} * ENNReal.ofReal (t ^ (2 * q - 1))
          ≤ ENNReal.ofReal (2 * q) * ∫⁻ t in Ioi 0,
              ENNReal.ofReal (8 * Real.exp (-t ^ 2 / (4 * (h : ℝ)))) *
                ENNReal.ofReal (t ^ (2 * q - 1)) :=
            mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioi
              fun t (ht : 0 < t) ↦ mul_le_mul_of_nonneg_right (htail_le t ht) bot_le)
        _ = ENNReal.ofReal (2 * q) * ∫⁻ t in Ioi 0, ENNReal.ofReal (8 * g t) := by
            congr 1; refine lintegral_congr_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
            rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
        _ = ENNReal.ofReal (2 * q * ∫ t in Ioi 0, 8 * g t) := by
            rw [← ofReal_integral_eq_lintegral_ofReal (hg_int.const_mul 8)
                ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦
                  mul_nonneg (by positivity)
                    (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _))),
              ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (C * ((b : ℝ) - a) ^ q) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [integral_const_mul, hscale]
            have hle := (integrable_and_integral_exp_neg_sq_mul_rpow_le q hq).2
            have hpow_nn : 0 ≤ ((b : ℝ) - a) ^ q := Real.rpow_nonneg hba_nn _
            calc 2 * q * (8 * (4 ^ q * ((b : ℝ) - a) ^ q *
                  ∫ s in Ioi 0, Real.exp (-s ^ 2) * s ^ (2 * q - 1)))
                = (16 * q * 4 ^ q * ∫ s in Ioi 0, Real.exp (-s ^ 2) * s ^ (2 * q - 1)) *
                    ((b : ℝ) - a) ^ q := by ring
              _ ≤ C * ((b : ℝ) - a) ^ q := by dsimp only [C]; gcongr
    have hInt : Integrable (fun ω ↦ M ω ^ (2 * q)) P :=
      ⟨(hM_meas.pow_const _).aestronglyMeasurable, by
        simp_rw [HasFiniteIntegral, Real.eNorm_of_nonneg (Real.rpow_nonneg (hM_nn _) _)]
        exact hlint_le.trans_lt ENNReal.ofReal_lt_top⟩
    refine ⟨hInt, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hM_nn ω) _) hInt.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) (Real.rpow_nonneg hba_nn _))
      hlint_le

/-- Under `IsIndepBrownian W P`, the `2q`-th power of the running maximum on `[a, b]` (`a ≤ b`,
`1 ≤ q`) is `P`-integrable. -/
theorem integrable_sup_norm_continuousPlanarBM_rpow (hW : IsIndepBrownian W P)
    {a b : ℝ≥0} (hab : a ≤ b) {q : ℝ} (hq : 1 ≤ q) :
    Integrable (fun ω ↦ (⨆ t ∈ Set.Icc a b,
      ‖continuousPlanarBM W t ω - continuousPlanarBM W a ω‖) ^ (2 * q)) P :=
  (integrable_and_integral_sup_norm_rpow_le hW hab hq).1

/-- **Running maximum `2q`-th moment bound for planar Brownian motion**: for every `q ≥ 1`,
there exists a universal constant `C > 0` such that for every `IsIndepBrownian W P` and every
`a ≤ b`, the `2q`-th moment of the running maximum on `[a, b]` is at most
`C * ((b : ℝ) - a) ^ q`. -/
theorem exists_integral_sup_norm_rpow_le {q : ℝ} (hq : 1 ≤ q) :
    ∃ C > 0, ∀ {Ω : Type*} {_mΩ : MeasurableSpace Ω} {P : Measure Ω}
      {W : Fin 2 → ℝ≥0 → Ω → ℝ}, IsIndepBrownian W P → ∀ a b : ℝ≥0, a ≤ b →
        ∫ ω, (⨆ t ∈ Set.Icc a b,
          ‖continuousPlanarBM W t ω - continuousPlanarBM W a ω‖) ^ (2 * q) ∂P ≤
          C * ((b : ℝ) - a) ^ q :=
  ⟨16 * q * 4 ^ q * (1 + (Nat.factorial (Nat.ceil (2 * q)) : ℝ)), by positivity,
    fun hW _ _ hab ↦ (integrable_and_integral_sup_norm_rpow_le hW hab hq).2⟩

end RunningMaxMoments

/-! ### 6. Path-Space Continuity of Pushforward Measures and Compact Images -/

section PathSpaceRegularity

/-- **Continuity of the pushforward probability measure on planar path space**: for any Borel
probability measure `μ` on `ℝ`, the pushforward map
`f ↦ μ.toProbabilityMeasure.map (fun t ↦ f (Set.projIcc 0 1 zero_le_one t))`
from `C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2))` to
`ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))` is continuous. -/
theorem continuous_pushforwardProbMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Continuous (fun f : C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2)) ↦
      μ.toProbabilityMeasure.map (fun t : ℝ ↦ f (Set.projIcc 0 1 zero_le_one t))) := by
  have hcont_eval : Continuous (Function.uncurry
      (fun (f : C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2))) (t : ℝ) ↦
        f (Set.projIcc 0 1 zero_le_one t))) := by fun_prop
  exact (ProbabilityMeasure.continuous_map_of_continuous_uncurry hcont_eval).comp
    (continuous_id.prodMk (continuous_const (y := μ.toProbabilityMeasure)))

/-- Borel measurability of the pushforward probability measure map on planar path space. -/
theorem borel_measurable_pushforwardProbMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    @Measurable C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2))
      (ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) inferInstance (borel _)
      (fun f ↦ μ.toProbabilityMeasure.map (fun t : ℝ ↦ f (Set.projIcc 0 1 zero_le_one t))) :=
  (continuous_pushforwardProbMeasure μ).borel_measurable.mono
    (le_of_eq BorelSpace.measurable_eq) le_rfl

/-- **Lipschitz continuity of the compact image map on planar path space**: for any nonempty
compact subset `K`, `f ↦ K.map f f.continuous` is `1`-Lipschitz into
`TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin 2))`. -/
theorem lipschitzWith_imageNonemptyCompacts
    (K : TopologicalSpace.NonemptyCompacts (Set.Icc (0 : ℝ) 1)) :
    LipschitzWith 1 (fun f : C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2)) ↦
      K.map f f.continuous) := by
  refine LipschitzWith.of_dist_le_mul fun f g ↦ ?_
  rw [NNReal.coe_one, one_mul, TopologicalSpace.NonemptyCompacts.dist_eq]
  refine Metric.hausdorffDist_le_of_mem_dist dist_nonneg (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · rcases hx with ⟨t, ht, rfl⟩; exact ⟨g t, ⟨t, ht, rfl⟩, ContinuousMap.dist_apply_le_dist t⟩
  · rcases hy with ⟨t, ht, rfl⟩
    exact ⟨f t, ⟨t, ht, rfl⟩, by rw [dist_comm]; exact ContinuousMap.dist_apply_le_dist t⟩

/-- **Continuity of the compact image map on planar path space**: for any nonempty compact
`K : TopologicalSpace.NonemptyCompacts (Set.Icc (0 : ℝ) 1)`, `f ↦ K.map f f.continuous` is
continuous into `TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin 2))`. -/
theorem continuous_imageNonemptyCompacts
    (K : TopologicalSpace.NonemptyCompacts (Set.Icc (0 : ℝ) 1)) :
    Continuous (fun f : C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2)) ↦
      K.map f f.continuous) :=
  (lipschitzWith_imageNonemptyCompacts K).continuous

/-- Borel measurability of the compact image map on planar path space. -/
theorem borel_measurable_imageNonemptyCompacts
    (K : TopologicalSpace.NonemptyCompacts (Set.Icc (0 : ℝ) 1)) :
    @Measurable C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2))
      (TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin 2)))
      inferInstance (borel _) (fun f ↦ K.map f f.continuous) :=
  (continuous_imageNonemptyCompacts K).borel_measurable.mono
    (le_of_eq BorelSpace.measurable_eq) le_rfl

end PathSpaceRegularity

/-! ### 7. Domain-Authentic `[Nontrivial]` Positive and Negative Witness -/

section Witnesses

/-- **Domain-authentic `[Nontrivial]` witness for planar Brownian motion**: realized on
`piGluedWienerMeasure (Fin 2)` and `piGluedWienerProcess (Fin 2)`, together with the negative
witness duplicating `gluedWienerProcess` across both coordinates. -/
theorem exists_nontrivial_planarBM_witness :
    let Ω₀ := Fin 2 → ℕ → C(unitInterval, ℝ)
    let P₀ := piGluedWienerMeasure (Fin 2)
    let W₀ := piGluedWienerProcess (Fin 2)
    Nontrivial Ω₀ ∧
      IsIndepBrownian W₀ P₀ ∧
      (∀ ω : Ω₀, Continuous (planarBM W₀ · ω)) ∧
      P₀.real {ω : Ω₀ | ‖planarBM W₀ 1 ω - planarBM W₀ 0 ω‖ < 1} = 1 - Real.exp (-1 / 2) ∧
      (∃ C > 0, ∫ ω : Ω₀, (⨆ t ∈ Set.Icc (0 : ℝ≥0) 1,
        ‖continuousPlanarBM W₀ t ω - continuousPlanarBM W₀ 0 ω‖) ^ 2 ∂P₀ ≤ C) ∧
      ¬ IsIndepBrownian (fun (_ : Fin 2) ↦ gluedWienerProcess) stdWienerInfinitePi := by
  intro Ω₀ P₀ W₀
  have hW₀ : IsIndepBrownian W₀ P₀ := isIndepBrownian_piGluedWienerProcess (Fin 2)
  have hcont : ∀ ω : Ω₀, Continuous (planarBM W₀ · ω) := fun ω ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i ↦ continuous_gluedWienerProcess (ω i))
  have hball : P₀.real {ω : Ω₀ | ‖planarBM W₀ 1 ω - planarBM W₀ 0 ω‖ < 1} =
      1 - Real.exp (-1 / 2) := by
    have h := probReal_norm_planarBM_sub_lt hW₀.toIsIndepPreBrownian one_ne_zero one_pos
    simpa only [NNReal.coe_one, NNReal.coe_zero, sub_zero, abs_one, mul_one, one_pow,
      show (-1 : ℝ) / 2 = -1 / 2 by ring] using h
  obtain ⟨C, hC_pos, hC_le⟩ := exists_integral_sup_norm_rpow_le (q := 1) le_rfl
  refine ⟨inferInstance, hW₀, hcont, hball, ⟨C, hC_pos, ?_⟩,
    not_isIndepBrownian_diag_gluedWienerProcess⟩
  simpa only [show (2 : ℝ) * 1 = 2 by norm_num, Real.rpow_two, NNReal.coe_one, NNReal.coe_zero,
    sub_zero, Real.rpow_one, mul_one] using hC_le hW₀ 0 1 zero_le_one

end Witnesses

end ProbabilityTheory
