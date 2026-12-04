module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.HarmonicTraceDuality

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv

/-!
# Shifted Harmonic Green–Littlewood–Paley Pairing and Reverse Campanato Bound

This module establishes the Green–Littlewood–Paley slice pairing identity and the unconditional
reverse Carleson-to-Campanato seminorm bound (`\label{thm:uhc-harmonic-trace}`(i), Step 1) for all
`α ∈ (-1, 1)` on an arbitrary nontrivial finite-dimensional real inner product space `E`:

1. **Shifted directional-derivative Poisson representation and slice identity**
   (`fderiv_shift_eq_poissonExtension`,
   `integral_inner_gradient_shift_eq_two_mul_second_timeDeriv`):
   for `v ∈ H^{α, 2}(E × (0, ∞))` (`α < 1`), `g ∈ L²(E)` supported in `B(x₀, r)`, and `t, ε > 0`,
   `∫_E ⟪∇ v(y, t + ε), ∇ (P_t g)(y, t)⟫ dy = 2 ∫_{B(x₀, r)} g(z) ∂_τ² v(z, 2t + ε) dz`.
2. **Shifted Green–Littlewood–Paley pairing**
   (`abs_setIntegral_mul_slice_le_harmonicCarlesonSeminorm`): integrating
   `(d/dt)(t Φ'(t) - Φ(t)) = t Φ''(t)` on `(0, ∞)` bounds
   `|∫_{B(x₀, r)} g(z) v(z, ε) dz| ≤ C(E, α) r^{n/2 + α} ‖v‖_{H^{α, 2}} ‖g‖_{L²}` for every
   zero-mean `g ∈ L²(E)` supported in `B(x₀, r)`.
3. **Reverse Campanato-from-Carleson bound**
   (`squareCampanatoSeminorm_le_harmonicCarlesonSeminorm_poissonExtension` and
   `memSquareCampanato_of_memHarmonicCarleson_poissonExtension`): passing `ε → 0⁺` via the `L²`
   Poisson approximate identity yields
   `squareCampanatoSeminorm α f ≤ C(E, α) * harmonicCarlesonSeminorm α (poissonExtension f)`.

## Main declarations

* `MeasureTheory.squareCampanatoSeminorm_le_harmonicCarlesonSeminorm_poissonExtension`.
* `MeasureTheory.memSquareCampanato_of_memHarmonicCarleson_poissonExtension`.
-/

@[expose] public section

noncomputable section

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

private lemma withLp_ext_htr {E : Type*} {z w : WithLp 2 (E × ℝ)}
    (h1 : z.fst = w.fst) (h2 : z.snd = w.snd) : z = w :=
  (WithLp.equiv 2 (E × ℝ)).injective (Prod.ext h1 h2)

section ReverseBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Directional derivative Poisson representation for shifted harmonic Carleson functions**:
if `v ∈ H^{α, 2}(E × (0, ∞))` with `α < 1`, then for every direction `w : WithLp 2 (E × ℝ)` and
heights `s₀ > 0`, `τ > 0`,
`D_w v(x, τ + s₀) = poissonExtension (fun y ↦ D_w v(y, s₀)) x τ`. -/
private lemma fderiv_shift_eq_poissonExtension {α : ℝ} (hα : α < 1) {v : E → ℝ → ℝ}
    (hv : MemHarmonicCarleson α v) (w : WithLp 2 (E × ℝ)) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (x : E) {τ : ℝ} (hτ : 0 < τ) :
    fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (x, τ + s₀)) w =
      poissonExtension
        (fun y : E ↦ fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (y, s₀)) w) x τ := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set V1 : ℝ := volume.real (ball (0 : WithLp 2 (E × ℝ)) 1)
  set A : ℝ := Real.sqrt ((2 : ℝ) ^ (2 * n + 2 * α + 2) / V1) *
    (harmonicCarlesonSeminorm α v).toReal
  have hA : 0 ≤ A := by positivity
  set M : ℝ := A * s₀ ^ (α - 1) * ‖w‖
  have hM : 0 ≤ M := by positivity
  have hgrad_bd (y : E) {σ : ℝ} (hσ : 0 ≤ σ) :
      |fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (y, σ + s₀)) w| ≤ M := by
    have hpos : 0 < σ + s₀ := by linarith
    have h1 := norm_fderiv_upperHalfSpace_le_harmonicCarlesonSeminorm α hv.1 y hpos
    rw [← ENNReal.ofReal_toReal hv.2.ne, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)] at h1
    have h2 : Real.sqrt (totalGradNormSq v y (σ + s₀)) ≤ A * (σ + s₀) ^ (α - 1) :=
      ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1).trans_eq (by dsimp [A, V1, n]; ring)
    rw [totalGradNormSq_def, Real.sqrt_sq (norm_nonneg _)] at h2
    have h3 : ‖fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (y, σ + s₀))‖ ≤ A * s₀ ^ (α - 1) :=
      h2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hs₀ (by linarith) (by linarith)) hA)
    exact ((fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (y, σ + s₀))).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right h3 (norm_nonneg w))
  set dw : E → ℝ := fun y ↦ fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (y, s₀)) w
  have hdw_cont : Continuous dw :=
    (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp
      ((hv.1.contDiffOn.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E)
        (by norm_num)).comp_continuous
          ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
            (continuous_id.prodMk continuous_const)) fun _ ↦ hs₀)
  have hdw_bd (y : E) : |dw y| ≤ M := by
    simpa [dw] using hgrad_bd y le_rfl
  have hdw_tail : Integrable
      (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |dw y|) volume := by
    have hwt : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1))) volume := by
      simpa only [add_comm] using integrable_norm_add_rpow_neg (E := E) one_pos
    refine (hwt.const_mul M).mono'
      (((continuous_const.add continuous_norm).rpow_const fun y ↦
        Or.inl (by linarith [norm_nonneg y] : (1 : ℝ) + ‖y‖ ≠ 0)).aestronglyMeasurable.mul
        hdw_cont.abs.aestronglyMeasurable)
      (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs,
      abs_of_pos (Real.rpow_pos_of_pos (by linarith [norm_nonneg y]) _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hdw_bd y)
      (Real.rpow_nonneg (by linarith [norm_nonneg y]) _)
  set W : E → ℝ → ℝ := fun y σ ↦
    fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (y, σ + s₀)) w - poissonExtension dw y σ
  have hW_harm : IsHarmonicOnUpperHalfSpace W := by
    have h1 : HarmonicOnNhd (fun z : WithLp 2 (E × ℝ) ↦
        fderiv ℝ (toUpperHalfSpace v) (z + WithLp.toLp 2 ((0 : E), s₀)) w)
        (upperHalfSpaceSet E) := by
      have hg := hv.1.fderiv_apply w
      have htr : HarmonicOnNhd (fun z : WithLp 2 (E × ℝ) ↦
          fderiv ℝ (toUpperHalfSpace v) (z + WithLp.toLp 2 ((0 : E), s₀)) w)
          ((fun z ↦ z + WithLp.toLp 2 ((0 : E), s₀)) ⁻¹' upperHalfSpaceSet E) :=
        (TauCeti.harmonicOnNhd_comp_add_right_iff (WithLp.toLp 2 ((0 : E), s₀))).mpr hg
      exact htr.mono fun z hz ↦ show 0 < z.snd + s₀ by linarith [show 0 < z.snd from hz]
    have h2 : toUpperHalfSpace W = (fun z : WithLp 2 (E × ℝ) ↦
        fderiv ℝ (toUpperHalfSpace v) (z + WithLp.toLp 2 ((0 : E), s₀)) w) -
        toUpperHalfSpace (poissonExtension dw) := by
      ext z
      simp [W, show z + WithLp.toLp 2 ((0 : E), s₀) = WithLp.toLp 2 (z.fst, z.snd + s₀) from
        withLp_ext_htr (by simp) (by simp)]
    change HarmonicOnNhd (toUpperHalfSpace W) (upperHalfSpaceSet E)
    rw [h2]
    exact h1.sub (isHarmonicOnUpperHalfSpace_poissonExtension_of_tail
      hdw_cont.aestronglyMeasurable hdw_tail)
  have hW_bdd (y : E) {σ : ℝ} (hσ : 0 < σ) : |W y σ| ≤ 2 * M := by
    have h1 := hgrad_bd y hσ.le
    have h2 : |poissonExtension dw y σ| ≤ M := by
      rw [poissonExtension_def, ← Real.norm_eq_abs]
      have hint : Integrable (fun z ↦ poissonKernel σ (y - z) * |dw z|) volume :=
        (integrable_poissonKernel_mul_of_tail hdw_cont.aestronglyMeasurable hdw_tail
          y hσ).norm.congr (.of_forall fun z ↦ by
            dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (poissonKernel_pos hσ _)])
      have hle := integral_mono hint
        (((integrable_poissonKernel hτ).comp_sub_left y |> fun _ ↦
          ((integrable_poissonKernel hσ).comp_sub_left y).mul_const M))
        fun z ↦ mul_le_mul_of_nonneg_left (hdw_bd z) (poissonKernel_pos hσ _).le
      rw [integral_mul_const, integral_sub_left_eq_self (poissonKernel σ) volume y,
        integral_poissonKernel hσ, one_mul] at hle
      exact (norm_integral_le_integral_norm _).trans ((integral_congr_ae (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (poissonKernel_pos hσ _)])).le.trans hle)
    exact (abs_sub _ _).trans (by linarith)
  have hW_bdry (x₀ : E) : Tendsto (toUpperHalfSpace W)
      (𝓝[upperHalfSpaceSet E] WithLp.toLp 2 (x₀, (0 : ℝ))) (𝓝 0) := by
    have h1 : Tendsto (fun z : WithLp 2 (E × ℝ) ↦
        fderiv ℝ (toUpperHalfSpace v) (z + WithLp.toLp 2 ((0 : E), s₀)) w)
        (𝓝[upperHalfSpaceSet E] WithLp.toLp 2 (x₀, (0 : ℝ))) (𝓝 (dw x₀)) := by
      have hcont : ContinuousAt (fun z : WithLp 2 (E × ℝ) ↦
          fderiv ℝ (toUpperHalfSpace v) (z + WithLp.toLp 2 ((0 : E), s₀)) w)
          (WithLp.toLp 2 (x₀, (0 : ℝ))) :=
        ((ContinuousLinearMap.apply ℝ ℝ w).continuous.continuousAt.comp
          ((hv.1.contDiffOn.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E)
            (by norm_num)).continuousAt ((isOpen_upperHalfSpaceSet E).mem_nhds
              (by simpa using hs₀)))).comp (continuousAt_id.add continuousAt_const)
      have hval : fderiv ℝ (toUpperHalfSpace v)
          (WithLp.toLp 2 (x₀, (0 : ℝ)) + WithLp.toLp 2 ((0 : E), s₀)) w = dw x₀ := by
        rw [show WithLp.toLp 2 (x₀, (0 : ℝ)) + WithLp.toLp 2 ((0 : E), s₀) =
          WithLp.toLp 2 (x₀, s₀) from withLp_ext_htr (by simp) (by simp)]
      rw [← hval]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hsub := h1.sub (tendsto_poissonExtension_of_continuousAt_of_tail
      hdw_cont.aestronglyMeasurable hdw_tail hdw_cont.continuousAt)
    rw [sub_self] at hsub
    exact hsub.congr fun z ↦ by
      simp [W, show z + WithLp.toLp 2 ((0 : E), s₀) = WithLp.toLp 2 (z.fst, z.snd + s₀) from
        withLp_ext_htr (by simp) (by simp)]
  have hW0 := eq_zero_of_isHarmonicOnUpperHalfSpace_bdd_tendsto_zero (by positivity)
    hW_harm hW_bdd hW_bdry x hτ
  exact sub_eq_zero.mp hW0

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma fderiv_poissonKernel_spatial_neg (x : E) {t : ℝ} (ht : 0 < t) (e : E) :
    fderiv ℝ (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
        (WithLp.toLp 2 (-x, t)) (WithLp.toLp 2 (e, (0 : ℝ))) =
      -fderiv ℝ (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
        (WithLp.toLp 2 (x, t)) (WithLp.toLp 2 (e, (0 : ℝ))) := by
  set K : WithLp 2 (E × ℝ) → ℝ := toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w)
  let σ : WithLp 2 (E × ℝ) →L[ℝ] WithLp 2 (E × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
      ((-(ContinuousLinearMap.id ℝ E)).prodMap (ContinuousLinearMap.id ℝ ℝ))
        |>.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).toContinuousLinearMap
  have hK_even : K ∘ σ = K := by
    ext z
    change poissonKernel z.snd (-z.fst) = poissonKernel z.snd z.fst
    exact poissonKernel_neg z.snd z.fst
  have hz : WithLp.toLp 2 (-x, t) ∈ upperHalfSpaceSet E := ht
  have hσx : σ (WithLp.toLp 2 (x, t)) = WithLp.toLp 2 (-x, t) :=
    withLp_ext_htr (by simp [σ]) (by simp [σ])
  have hdiff : DifferentiableAt ℝ K (σ (WithLp.toLp 2 (x, t))) := by
    rw [hσx]
    exact (contDiffOn_poissonKernel.contDiffAt
      ((isOpen_upperHalfSpaceSet E).mem_nhds hz)).differentiableAt (by simp)
  have hcomp := (hdiff.hasFDerivAt.comp (WithLp.toLp 2 (x, t)) σ.hasFDerivAt).fderiv
  rw [hK_even, hσx] at hcomp
  have hval := congrArg (fun L : WithLp 2 (E × ℝ) →L[ℝ] ℝ ↦ L (WithLp.toLp 2 (e, (0 : ℝ)))) hcomp
  have hσe : σ (WithLp.toLp 2 (e, (0 : ℝ))) = -WithLp.toLp 2 (e, (0 : ℝ)) :=
    withLp_ext_htr (by simp [σ]) (by simp [σ])
  simp only [ContinuousLinearMap.comp_apply, hσe, map_neg] at hval
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma fderiv_poissonKernel_time_neg (x : E) {t : ℝ} (ht : 0 < t) :
    fderiv ℝ (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
        (WithLp.toLp 2 (-x, t)) (WithLp.toLp 2 ((0 : E), (1 : ℝ))) =
      fderiv ℝ (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
        (WithLp.toLp 2 (x, t)) (WithLp.toLp 2 ((0 : E), (1 : ℝ))) := by
  set K : WithLp 2 (E × ℝ) → ℝ := toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w)
  let σ : WithLp 2 (E × ℝ) →L[ℝ] WithLp 2 (E × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
      ((-(ContinuousLinearMap.id ℝ E)).prodMap (ContinuousLinearMap.id ℝ ℝ))
        |>.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).toContinuousLinearMap
  have hK_even : K ∘ σ = K := by
    ext z
    change poissonKernel z.snd (-z.fst) = poissonKernel z.snd z.fst
    exact poissonKernel_neg z.snd z.fst
  have hz : WithLp.toLp 2 (-x, t) ∈ upperHalfSpaceSet E := ht
  have hσx : σ (WithLp.toLp 2 (x, t)) = WithLp.toLp 2 (-x, t) :=
    withLp_ext_htr (by simp [σ]) (by simp [σ])
  have hdiff : DifferentiableAt ℝ K (σ (WithLp.toLp 2 (x, t))) := by
    rw [hσx]
    exact (contDiffOn_poissonKernel.contDiffAt
      ((isOpen_upperHalfSpaceSet E).mem_nhds hz)).differentiableAt (by simp)
  have hcomp := (hdiff.hasFDerivAt.comp (WithLp.toLp 2 (x, t)) σ.hasFDerivAt).fderiv
  rw [hK_even, hσx] at hcomp
  have hval := congrArg (fun L : WithLp 2 (E × ℝ) →L[ℝ] ℝ ↦
    L (WithLp.toLp 2 ((0 : E), (1 : ℝ)))) hcomp
  have hσ0 : σ (WithLp.toLp 2 ((0 : E), (1 : ℝ))) = WithLp.toLp 2 ((0 : E), (1 : ℝ)) :=
    withLp_ext_htr (by simp [σ]) (by simp [σ])
  simpa only [ContinuousLinearMap.comp_apply, hσ0] using hval.symm

/-- **Slice gradient-inner-product identity**: for `v ∈ H^{α, 2}(E × (0, ∞))` (`α < 1`),
`g ∈ L²(E)` supported in `B(x₀, r)`, and `t > 0`, `ε > 0`,
`∫_E ⟪∇ v(y, t + ε), ∇ (P_t g)(y, t)⟫ dy = 2 ∫_{z ∈ B(x₀, r)} g(z) ∂_τ² v(z, 2t + ε) dz`. -/
private lemma integral_inner_gradient_shift_eq_two_mul_second_timeDeriv {α : ℝ} (hα : α < 1)
    {v : E → ℝ → ℝ} (hv : MemHarmonicCarleson α v) {x₀ : E} {r : ℝ} {g : E → ℝ}
    (hg_lp : MemLp g 2 volume) (hg_supp : ∀ z ∉ ball x₀ r, g z = 0)
    {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∫ y : E, ⟪∇ (toUpperHalfSpace v) (WithLp.toLp 2 (y, t + ε)),
        ∇ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (y, t))⟫_ℝ =
      2 * ∫ z in ball x₀ r, g z *
        fderiv ℝ (fun p : WithLp 2 (E × ℝ) ↦
          fderiv ℝ (toUpperHalfSpace v) p (WithLp.toLp 2 ((0 : E), (1 : ℝ))))
            (WithLp.toLp 2 (z, 2 * t + ε)) (WithLp.toLp 2 ((0 : E), (1 : ℝ))) := by
  set K : WithLp 2 (E × ℝ) → ℝ := toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w)
  set U : WithLp 2 (E × ℝ) → ℝ := toUpperHalfSpace v
  set e₀ : WithLp 2 (E × ℝ) := WithLp.toLp 2 ((0 : E), (1 : ℝ))
  let bE : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
  let b1 : OrthonormalBasis Unit ℝ ℝ := OrthonormalBasis.singleton Unit ℝ
  let B_onb := bE.prod b1
  have : Fact ((volume : Measure E) (ball x₀ r) < ⊤) := ⟨measure_ball_lt_top⟩
  have hg_int : Integrable g volume := by
    have h1 : IntegrableOn g (ball x₀ r) volume :=
      (hg_lp.restrict (ball x₀ r)).integrable one_le_two
    rw [← integrable_indicator_iff measurableSet_ball] at h1
    exact h1.congr (.of_forall fun z ↦ by by_cases hz : z ∈ ball x₀ r <;> simp [hz, hg_supp z])
  have hg_tail := integrable_poisson_tail_of_memLp_two hg_lp
  set n : ℝ := (finrank ℝ E : ℝ)
  set V1 : ℝ := volume.real (ball (0 : WithLp 2 (E × ℝ)) 1)
  set A : ℝ := Real.sqrt ((2 : ℝ) ^ (2 * n + 2 * α + 2) / V1) *
    (harmonicCarlesonSeminorm α v).toReal
  have hA : 0 ≤ A := by positivity
  have hv_grad_bd (y : E) : ‖fderiv ℝ U (WithLp.toLp 2 (y, t + ε))‖ ≤ A * (t + ε) ^ (α - 1) := by
    have h1 := norm_fderiv_upperHalfSpace_le_harmonicCarlesonSeminorm α hv.1 y (add_pos ht hε)
    rw [← ENNReal.ofReal_toReal hv.2.ne, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)] at h1
    have h2 : Real.sqrt (totalGradNormSq v y (t + ε)) ≤ A * (t + ε) ^ (α - 1) :=
      ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1).trans_eq (by dsimp [A, V1, n]; ring)
    rwa [totalGradNormSq_def, Real.sqrt_sq (norm_nonneg _)] at h2
  have hdir_fubini (w : WithLp 2 (E × ℝ)) :
      Integrable (fun y : E ↦ fderiv ℝ U (WithLp.toLp 2 (y, t + ε)) w *
        fderiv ℝ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (y, t)) w) volume ∧
      ∫ y : E, fderiv ℝ U (WithLp.toLp 2 (y, t + ε)) w *
          fderiv ℝ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (y, t)) w =
        ∫ z in ball x₀ r, g z *
          (∫ y : E, fderiv ℝ U (WithLp.toLp 2 (y, t + ε)) w *
            fderiv ℝ K (WithLp.toLp 2 (y - z, t)) w) := by
    set hw_fn : E → ℝ := fun y ↦ fderiv ℝ U (WithLp.toLp 2 (y, t + ε)) w
    have hhw_cont : Continuous hw_fn :=
      (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp
        ((hv.1.contDiffOn.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E)
          (by norm_num)).comp_continuous
            ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
              (continuous_id.prodMk continuous_const)) fun _ ↦ add_pos ht hε)
    have hhw_bd (y : E) : |hw_fn y| ≤ A * (t + ε) ^ (α - 1) * ‖w‖ :=
      ((fderiv ℝ U (WithLp.toLp 2 (y, t + ε))).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (hv_grad_bd y) (norm_nonneg w))
    have hK_int : Integrable (fun y : E ↦ ‖fderiv ℝ K (WithLp.toLp 2 (y, t))‖) volume :=
      (integrable_fderiv_poissonKernel ht).norm
    have hprod_meas : AEStronglyMeasurable
        (fun p : E × E ↦ hw_fn p.1 * (g p.2 * fderiv ℝ K (WithLp.toLp 2 (p.1 - p.2, t)) w))
        ((volume : Measure E).prod volume) := by
      have hK_cont : Continuous (fun p : E × E ↦ fderiv ℝ K (WithLp.toLp 2 (p.1 - p.2, t)) w) :=
        (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp
          ((contDiffOn_poissonKernel.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E)
            (by simp)).comp_continuous
              ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
                ((continuous_fst.sub continuous_snd).prodMk continuous_const)) fun _ ↦ ht)
      exact (hhw_cont.comp continuous_fst).aestronglyMeasurable.mul
        ((hg_lp.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd).mul hK_cont.aestronglyMeasurable)
    have hprod_int : Integrable
        (fun p : E × E ↦ hw_fn p.1 * (g p.2 * fderiv ℝ K (WithLp.toLp 2 (p.1 - p.2, t)) w))
        ((volume : Measure E).prod volume) := by
      refine ⟨hprod_meas, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      set Mw : ℝ := A * (t + ε) ^ (α - 1) * ‖w‖ * ‖w‖
      have hMw : 0 ≤ Mw := by positivity
      have hle_pt (p : E × E) :
          ‖hw_fn p.1 * (g p.2 * fderiv ℝ K (WithLp.toLp 2 (p.1 - p.2, t)) w)‖ₑ ≤
            ENNReal.ofReal (Mw * |g p.2| * ‖fderiv ℝ K (WithLp.toLp 2 (p.1 - p.2, t))‖) := by
        rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := hhw_bd p.1
        have h2 := (fderiv ℝ K (WithLp.toLp 2 (p.1 - p.2, t))).le_opNorm w
        calc |hw_fn p.1| * (|g p.2| * |fderiv ℝ K (WithLp.toLp 2 (p.1 - p.2, t)) w|)
          _ ≤ (A * (t + ε) ^ (α - 1) * ‖w‖) *
                (|g p.2| * (‖fderiv ℝ K (WithLp.toLp 2 (p.1 - p.2, t))‖ * ‖w‖)) :=
              mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
                (by positivity) (by positivity)
          _ = Mw * |g p.2| * ‖fderiv ℝ K (WithLp.toLp 2 (p.1 - p.2, t))‖ := by dsimp [Mw]; ring
      have hdom_meas : AEMeasurable (fun p : E × E ↦
          ENNReal.ofReal (Mw * |g p.2| * ‖fderiv ℝ K (WithLp.toLp 2 (p.1 - p.2, t))‖))
          ((volume : Measure E).prod volume) := by
        have hK_cont : Continuous (fun p : E × E ↦ ‖fderiv ℝ K (WithLp.toLp 2 (p.1 - p.2, t))‖) :=
          ((contDiffOn_poissonKernel.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E)
            (by simp)).comp_continuous
              ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
                ((continuous_fst.sub continuous_snd).prodMk continuous_const)) fun _ ↦ ht).norm
        exact (((hg_lp.aestronglyMeasurable.norm.const_mul Mw).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd).mul
            hK_cont.aestronglyMeasurable).aemeasurable.ennreal_ofReal
      refine (lintegral_mono hle_pt).trans_lt ?_
      rw [lintegral_prod_symm _ hdom_meas]
      have hinner_z (z : E) : ∫⁻ y : E,
          ENNReal.ofReal (Mw * |g z| * ‖fderiv ℝ K (WithLp.toLp 2 (y - z, t))‖) =
            ENNReal.ofReal (Mw * |g z| * ∫ y : E, ‖fderiv ℝ K (WithLp.toLp 2 (y, t))‖) := by
        have hint_yz : Integrable (fun y : E ↦
            Mw * |g z| * ‖fderiv ℝ K (WithLp.toLp 2 (y - z, t))‖) volume :=
          (hK_int.comp_sub_right z).const_mul (Mw * |g z|)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_yz (.of_forall fun _ ↦ by positivity),
          integral_const_mul, integral_sub_right_eq_self
            (fun y : E ↦ ‖fderiv ℝ K (WithLp.toLp 2 (y, t))‖) z]
      simp_rw [hinner_z]
      have hint_z : Integrable (fun z : E ↦
          Mw * |g z| * ∫ y : E, ‖fderiv ℝ K (WithLp.toLp 2 (y, t))‖) volume :=
        (hg_int.abs.const_mul Mw).mul_const _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_z (.of_forall fun z ↦
        mul_nonneg (mul_nonneg hMw (abs_nonneg _)) (integral_nonneg fun _ ↦ norm_nonneg _))]
      exact ENNReal.ofReal_lt_top
    have hpt_y (y : E) : hw_fn y *
        fderiv ℝ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (y, t)) w =
          ∫ z : E, hw_fn y * (g z * fderiv ℝ K (WithLp.toLp 2 (y - z, t)) w) := by
      rw [fderiv_poissonExtension_of_tail hg_lp.aestronglyMeasurable hg_tail y ht]
      have hclm := (ContinuousLinearMap.apply ℝ ℝ w).integral_comp_comm
        (integrable_smul_fderiv_poissonKernel_of_tail hg_lp.aestronglyMeasurable hg_tail y ht)
      change hw_fn y *
          (ContinuousLinearMap.apply ℝ ℝ w
            (∫ z : E, g z • fderiv ℝ K (WithLp.toLp 2 (y - z, t)))) = _
      rw [← hclm, ← integral_const_mul]
      rfl
    refine ⟨?_, ?_⟩
    · exact hprod_int.integral_prod_left.congr (.of_forall fun y ↦ (hpt_y y).symm)
    · rw [integral_congr_ae (.of_forall hpt_y), integral_integral_swap hprod_int]
      have heq_supp : ∫ z : E, ∫ y : E,
          hw_fn y * (g z * fderiv ℝ K (WithLp.toLp 2 (y - z, t)) w) =
          ∫ z in ball x₀ r, ∫ y : E,
            hw_fn y * (g z * fderiv ℝ K (WithLp.toLp 2 (y - z, t)) w) := by
        rw [← integral_indicator measurableSet_ball]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        by_cases hz : z ∈ ball x₀ r
        · simp [hz]
        · simp [hz, hg_supp z hz]
      rw [heq_supp]
      refine setIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
      simp_rw [show ∀ y : E, hw_fn y * (g z * fderiv ℝ K (WithLp.toLp 2 (y - z, t)) w) =
        g z * (hw_fn y * fderiv ℝ K (WithLp.toLp 2 (y - z, t)) w) from fun _ ↦ by ring]
      rw [integral_const_mul]
  have hinner_eval (z : E) (w : WithLp 2 (E × ℝ)) :
      ∫ y : E, fderiv ℝ U (WithLp.toLp 2 (y, t + ε)) w *
          fderiv ℝ K (WithLp.toLp 2 (z - y, t)) w =
        fderiv ℝ (fun p : WithLp 2 (E × ℝ) ↦ fderiv ℝ U p w)
          (WithLp.toLp 2 (z, 2 * t + ε)) w := by
    set dw : E → ℝ := fun y ↦ fderiv ℝ U (WithLp.toLp 2 (y, t + ε)) w
    have hdw_cont : Continuous dw :=
      (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp
        ((hv.1.contDiffOn.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E)
          (by norm_num)).comp_continuous
            ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
              (continuous_id.prodMk continuous_const)) fun _ ↦ add_pos ht hε)
    have hdw_tail : Integrable
        (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |dw y|) volume := by
      have hwt : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1))) volume := by
        simpa only [add_comm] using integrable_norm_add_rpow_neg (E := E) one_pos
      refine (hwt.const_mul (A * (t + ε) ^ (α - 1) * ‖w‖)).mono'
        (((continuous_const.add continuous_norm).rpow_const fun y ↦
          Or.inl (by linarith [norm_nonneg y] : (1 : ℝ) + ‖y‖ ≠ 0)).aestronglyMeasurable.mul
          hdw_cont.abs.aestronglyMeasurable)
        (.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_abs,
        abs_of_pos (Real.rpow_pos_of_pos (by linarith [norm_nonneg y]) _), mul_comm]
      exact mul_le_mul_of_nonneg_right
        (((fderiv ℝ U (WithLp.toLp 2 (y, t + ε))).le_opNorm w).trans
          (mul_le_mul_of_nonneg_right (hv_grad_bd y) (norm_nonneg w)))
        (Real.rpow_nonneg (by linarith [norm_nonneg y]) _)
    have hev_eq : (fun p : WithLp 2 (E × ℝ) ↦ fderiv ℝ U p w) =ᶠ[𝓝 (WithLp.toLp 2 (z, 2 * t + ε))]
        fun p ↦ toUpperHalfSpace (poissonExtension dw)
          (p - WithLp.toLp 2 ((0 : E), t + ε)) := by
      have hopen : {p : WithLp 2 (E × ℝ) | t + ε < p.snd} ∈ 𝓝 (WithLp.toLp 2 (z, 2 * t + ε)) :=
        (isOpen_lt continuous_const (WithLp.sndL 2 ℝ E ℝ).continuous).mem_nhds
          (show t + ε < 2 * t + ε by linarith)
      filter_upwards [hopen] with p hp
      have hps : 0 < p.snd - (t + ε) := sub_pos.mpr hp
      have hp_eq := fderiv_shift_eq_poissonExtension hα hv w (add_pos ht hε) p.fst hps
      have hp_sum : p.snd - (t + ε) + (t + ε) = p.snd := sub_add_cancel _ _
      have hp_lp : WithLp.toLp 2 (p.fst, p.snd) = p := withLp_ext_htr rfl rfl
      rw [hp_sum, hp_lp] at hp_eq
      change fderiv ℝ (toUpperHalfSpace v) p w =
        poissonExtension dw (p - WithLp.toLp 2 ((0 : E), t + ε)).fst
          (p - WithLp.toLp 2 ((0 : E), t + ε)).snd
      have h1 : (p - WithLp.toLp 2 ((0 : E), t + ε)).fst = p.fst := sub_zero _
      have h2 : (p - WithLp.toLp 2 ((0 : E), t + ε)).snd = p.snd - (t + ε) := rfl
      rw [h1, h2]
      exact hp_eq
    have hdiff_P := hasFDerivAt_poissonExtension_of_tail hdw_cont.aestronglyMeasurable
      hdw_tail z ht
    have hsub_at : WithLp.toLp 2 (z, 2 * t + ε) - WithLp.toLp 2 ((0 : E), t + ε) =
        WithLp.toLp 2 (z, t) :=
      withLp_ext_htr (by simp) (by change 2 * t + ε - (t + ε) = t; ring)
    have hfd_shift : HasFDerivAt
        (fun p : WithLp 2 (E × ℝ) ↦
          toUpperHalfSpace (poissonExtension dw) (p - WithLp.toLp 2 ((0 : E), t + ε)))
        (∫ y : E, dw y • fderiv ℝ K (WithLp.toLp 2 (z - y, t)))
        (WithLp.toLp 2 (z, 2 * t + ε)) := by
      have hsub_fd : HasFDerivAt
          (fun p : WithLp 2 (E × ℝ) ↦ p - WithLp.toLp 2 ((0 : E), t + ε))
          (ContinuousLinearMap.id ℝ (WithLp 2 (E × ℝ))) (WithLp.toLp 2 (z, 2 * t + ε)) :=
        (hasFDerivAt_id (WithLp.toLp 2 (z, 2 * t + ε))).sub_const
          (WithLp.toLp 2 ((0 : E), t + ε))
      rw [← hsub_at] at hdiff_P
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
        hdiff_P.comp (WithLp.toLp 2 (z, 2 * t + ε)) hsub_fd
    rw [hev_eq.fderiv_eq, hfd_shift.fderiv]
    have hclm := (ContinuousLinearMap.apply ℝ ℝ w).integral_comp_comm
      (integrable_smul_fderiv_poissonKernel_of_tail hdw_cont.aestronglyMeasurable hdw_tail z ht)
    exact (integral_congr_ae (.of_forall fun _ ↦ rfl)).trans hclm
  have hinner_expand (y : E) :
      ⟪∇ U (WithLp.toLp 2 (y, t + ε)),
       ∇ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (y, t))⟫_ℝ =
      (∑ i : Fin (finrank ℝ E),
        fderiv ℝ U (WithLp.toLp 2 (y, t + ε)) (WithLp.toLp 2 (bE i, (0 : ℝ))) *
          fderiv ℝ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (y, t))
            (WithLp.toLp 2 (bE i, (0 : ℝ)))) +
      fderiv ℝ U (WithLp.toLp 2 (y, t + ε)) e₀ *
        fderiv ℝ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (y, t)) e₀ := by
    rw [← B_onb.sum_inner_mul_inner, Fintype.sum_sum_type]
    have hterm (q : Fin (finrank ℝ E) ⊕ Unit) :
        ⟪∇ U (WithLp.toLp 2 (y, t + ε)), B_onb q⟫_ℝ *
          ⟪B_onb q, ∇ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (y, t))⟫_ℝ =
        fderiv ℝ U (WithLp.toLp 2 (y, t + ε)) (B_onb q) *
          fderiv ℝ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (y, t)) (B_onb q) := by
      rw [inner_gradient_left, inner_gradient_right, conj_trivial]
    simp_rw [hterm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hbi : B_onb (Sum.inl i) = WithLp.toLp 2 (bE i, (0 : ℝ)) := by
        simp [B_onb, OrthonormalBasis.prod_apply]
      rw [hbi]
    · rw [Fintype.sum_unique]
      have hb0 : B_onb (Sum.inr default) = e₀ := by
        simp [B_onb, b1, e₀, OrthonormalBasis.prod_apply]
      rw [hb0]
  simp_rw [hinner_expand]
  rw [integral_add (integrable_finsetSum _ fun i _ ↦
      (hdir_fubini (WithLp.toLp 2 (bE i, (0 : ℝ)))).1) (hdir_fubini e₀).1,
    integral_finsetSum _ fun i _ ↦ (hdir_fubini (WithLp.toLp 2 (bE i, (0 : ℝ)))).1]
  simp_rw [(hdir_fubini _).2]
  have hspatial_term (i : Fin (finrank ℝ E)) (z : E) :
      ∫ y : E, fderiv ℝ U (WithLp.toLp 2 (y, t + ε)) (WithLp.toLp 2 (bE i, (0 : ℝ))) *
          fderiv ℝ K (WithLp.toLp 2 (y - z, t)) (WithLp.toLp 2 (bE i, (0 : ℝ))) =
        -fderiv ℝ (fun p : WithLp 2 (E × ℝ) ↦ fderiv ℝ U p (WithLp.toLp 2 (bE i, (0 : ℝ))))
          (WithLp.toLp 2 (z, 2 * t + ε)) (WithLp.toLp 2 (bE i, (0 : ℝ))) := by
    have hodd_i (y : E) :
        fderiv ℝ K (WithLp.toLp 2 (y - z, t)) (WithLp.toLp 2 (bE i, (0 : ℝ))) =
          -fderiv ℝ K (WithLp.toLp 2 (z - y, t)) (WithLp.toLp 2 (bE i, (0 : ℝ))) := by
      have h1 := fderiv_poissonKernel_spatial_neg (z - y) ht (bE i)
      rwa [neg_sub] at h1
    simp_rw [hodd_i, mul_neg, integral_neg, hinner_eval z (WithLp.toLp 2 (bE i, (0 : ℝ)))]
  have htime_term (z : E) :
      ∫ y : E, fderiv ℝ U (WithLp.toLp 2 (y, t + ε)) e₀ *
          fderiv ℝ K (WithLp.toLp 2 (y - z, t)) e₀ =
        fderiv ℝ (fun p : WithLp 2 (E × ℝ) ↦ fderiv ℝ U p e₀)
          (WithLp.toLp 2 (z, 2 * t + ε)) e₀ := by
    have heven (y : E) :
        fderiv ℝ K (WithLp.toLp 2 (y - z, t)) e₀ =
          fderiv ℝ K (WithLp.toLp 2 (z - y, t)) e₀ := by
      have h1 := fderiv_poissonKernel_time_neg (z - y) ht
      rwa [neg_sub] at h1
    simp_rw [heven, hinner_eval z e₀]
  simp_rw [hspatial_term, htime_term]
  have hint_d2 (w : WithLp 2 (E × ℝ)) : IntegrableOn (fun z : E ↦
      g z * fderiv ℝ (fun p : WithLp 2 (E × ℝ) ↦ fderiv ℝ U p w)
        (WithLp.toLp 2 (z, 2 * t + ε)) w) (ball x₀ r) volume := by
    have hhw : HarmonicOnNhd (fun p : WithLp 2 (E × ℝ) ↦ fderiv ℝ U p w)
        (upperHalfSpaceSet E) := hv.1.fderiv_apply w
    have hcont_d2 : Continuous (fun z : E ↦
        fderiv ℝ (fun p : WithLp 2 (E × ℝ) ↦ fderiv ℝ U p w)
          (WithLp.toLp 2 (z, 2 * t + ε)) w) :=
      (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp
        ((hhw.contDiffOn.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E)
          (by norm_num)).comp_continuous
            ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
              (continuous_id.prodMk continuous_const)) fun _ ↦ show 0 < 2 * t + ε by positivity)
    obtain ⟨Md2, hMd2⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn
      hcont_d2.continuousOn
    refine (hg_int.integrableOn.norm.mul_const Md2).mono'
      (hg_int.integrableOn.aestronglyMeasurable.mul
        (hcont_d2.continuousOn.aestronglyMeasurable measurableSet_ball)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hMd2 z (ball_subset_closedBall hz)) (norm_nonneg _)
  have hint_neg_i (i : Fin (finrank ℝ E)) : IntegrableOn (fun z : E ↦
      g z * -fderiv ℝ (fun p : WithLp 2 (E × ℝ) ↦
        fderiv ℝ U p (WithLp.toLp 2 (bE i, (0 : ℝ))))
          (WithLp.toLp 2 (z, 2 * t + ε)) (WithLp.toLp 2 (bE i, (0 : ℝ))))
      (ball x₀ r) volume :=
    (hint_d2 (WithLp.toLp 2 (bE i, (0 : ℝ)))).neg.congr_fun
      (fun z _ ↦ by simp) measurableSet_ball
  rw [← integral_finsetSum _ fun i _ ↦ hint_neg_i i,
    ← integral_add (integrable_finsetSum _ fun i _ ↦ hint_neg_i i) (hint_d2 e₀),
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
  set p₀ : WithLp 2 (E × ℝ) := WithLp.toLp 2 (z, 2 * t + ε)
  have hp₀ : p₀ ∈ upperHalfSpaceSet E := show 0 < 2 * t + ε by positivity
  have hlap0 : Δ U p₀ = 0 := (hv.1 p₀ hp₀).2.self_of_nhds
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis U B_onb] at hlap0
  change (∑ q : Fin (finrank ℝ E) ⊕ Unit, iteratedFDeriv ℝ 2 U p₀ ![B_onb q, B_onb q]) = 0 at hlap0
  rw [Fintype.sum_sum_type] at hlap0
  have hit2 (w : WithLp 2 (E × ℝ)) :
      iteratedFDeriv ℝ 2 U p₀ ![w, w] =
        fderiv ℝ (fun p : WithLp 2 (E × ℝ) ↦ fderiv ℝ U p w) p₀ w := by
    rw [iteratedFDeriv_two_apply U p₀ ![w, w]]
    have hdiff2 : DifferentiableAt ℝ (fderiv ℝ U) p₀ :=
      (((hv.1 p₀ hp₀).1).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hcomp : HasFDerivAt (fun p : WithLp 2 (E × ℝ) ↦ fderiv ℝ U p w)
        ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ U) p₀)) p₀ :=
      (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp p₀ hdiff2.hasFDerivAt
    rw [hcomp.fderiv]
    simp
  have hsum_lap :
      (∑ i : Fin (finrank ℝ E),
        fderiv ℝ (fun p : WithLp 2 (E × ℝ) ↦
          fderiv ℝ U p (WithLp.toLp 2 (bE i, (0 : ℝ)))) p₀
            (WithLp.toLp 2 (bE i, (0 : ℝ)))) +
      fderiv ℝ (fun p : WithLp 2 (E × ℝ) ↦ fderiv ℝ U p e₀) p₀ e₀ = 0 := by
    refine Eq.trans ?_ hlap0
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hbi : B_onb (Sum.inl i) = WithLp.toLp 2 (bE i, (0 : ℝ)) := by
        simp [B_onb, OrthonormalBasis.prod_apply]
      rw [hbi, hit2]
    · rw [Fintype.sum_unique]
      have hb0 : B_onb (Sum.inr default) = e₀ := by
        simp [B_onb, b1, e₀, OrthonormalBasis.prod_apply]
      rw [hb0, hit2]
  simp_rw [mul_neg, Finset.sum_neg_distrib, ← Finset.mul_sum]
  linarith [congrArg (fun s ↦ g z * s) hsum_lap]

/-- **Shifted harmonic Green–Littlewood–Paley pairing**: for `[Nontrivial E]`, `α ∈ (-1, 1)`,
`v ∈ H^{α, 2}(E × (0, ∞))`, `ε > 0`, and zero-mean `g ∈ L²(E)` supported in `ball x₀ r`,
`|∫ z in ball x₀ r, g z * v z ε| ≤ C(E, α) * r^{n/2 + α} * ‖v‖_{H^{α, 2}} * ‖g‖_{L²}`. -/
private lemma abs_setIntegral_mul_slice_le_harmonicCarlesonSeminorm [Nontrivial E] {α : ℝ}
    (hα_gt : -1 < α) (hα_lt : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {v : E → ℝ → ℝ}, MemHarmonicCarleson α v →
      ∀ {x₀ : E} {r : ℝ}, 0 < r → ∀ {g : E → ℝ}, MemLp g 2 volume →
      (∀ z ∉ ball x₀ r, g z = 0) → ∫ z : E, g z = 0 → ∀ {ε : ℝ}, 0 < ε →
        |∫ z in ball x₀ r, g z * v z ε| ≤
          C * r ^ ((finrank ℝ E : ℝ) / 2 + α) *
            (harmonicCarlesonSeminorm α v).toReal * Real.sqrt (∫ z : E, g z ^ 2) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set V1 : ℝ := volume.real (ball (0 : WithLp 2 (E × ℝ)) 1)
  set C_sh : ℝ := Real.sqrt (max ((2 : ℝ) ^ (2 * α + n))
    (volume.real (ball (0 : E) 1) / 2 * ((2 : ℝ) ^ (2 * n + 2 * α + 2) / V1)))
  have hC_sh_nn : 0 ≤ C_sh := Real.sqrt_nonneg _
  obtain ⟨C_pair, hC_pair, hpair⟩ := lintegral_norm_gradient_mul_poissonExtension_le (E := E)
    hα_gt hα_lt
  refine ⟨2 * C_pair * (C_sh + 1), by positivity,
    fun {v} hv {x₀} {r} hr {g} hg_lp hg_supp hg_zero {ε} hε ↦ ?_⟩
  set B : Set E := ball x₀ r
  have : Fact ((volume : Measure E) B < ⊤) := ⟨measure_ball_lt_top⟩
  have hg_int : IntegrableOn g B volume := (hg_lp.restrict B).integrable one_le_two
  have hg_zero_B : ∫ z in B, g z = 0 := by
    rw [← integral_indicator measurableSet_ball]
    refine (integral_congr_ae (.of_forall fun z ↦ ?_)).trans hg_zero
    by_cases hz : z ∈ B
    · exact indicator_of_mem hz g
    · rw [indicator_of_notMem hz, hg_supp z hz]
  set U : WithLp 2 (E × ℝ) → ℝ := toUpperHalfSpace v
  set e₀ : WithLp 2 (E × ℝ) := WithLp.toLp 2 ((0 : E), (1 : ℝ))
  set U₁ : WithLp 2 (E × ℝ) → ℝ := fun p ↦ fderiv ℝ U p e₀
  have hU₁_harm : HarmonicOnNhd U₁ (upperHalfSpaceSet E) := hv.1.fderiv_apply e₀
  set A : ℝ := Real.sqrt ((2 : ℝ) ^ (2 * n + 2 * α + 2) / V1) *
    (harmonicCarlesonSeminorm α v).toReal
  have hA : 0 ≤ A := by positivity
  have hv_grad (y : E) {s : ℝ} (hs : 0 < s) :
      Real.sqrt (totalGradNormSq v y s) ≤ A * s ^ (α - 1) := by
    have h1 := norm_fderiv_upperHalfSpace_le_harmonicCarlesonSeminorm α hv.1 y hs
    rw [← ENNReal.ofReal_toReal hv.2.ne, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)] at h1
    exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1).trans_eq
      (by dsimp [A, V1, n]; ring)
  set Φ : ℝ → ℝ := fun t ↦ ∫ z in B, g z * v z (2 * t + ε)
  set Φ₁ : ℝ → ℝ := fun t ↦ ∫ z in B, g z * (2 * U₁ (WithLp.toLp 2 (z, 2 * t + ε)))
  set Φ₂ : ℝ → ℝ := fun t ↦ ∫ z in B, g z * (4 * fderiv ℝ U₁ (WithLp.toLp 2 (z, 2 * t + ε)) e₀)
  have hline_fd (z : E) (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (z, 2 * s + ε)) ((2 : ℝ) • e₀) t := by
    let jt : ℝ →L[ℝ] WithLp 2 (E × ℝ) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ E ℝ)
    have h1 := ((hasFDerivAt_const (WithLp.toLp 2 (z, (0 : ℝ))) t).fun_add
      (jt.hasFDerivAt (x := 2 * t + ε) |>.comp t
        (((hasDerivAt_id t).const_mul 2).add_const ε).hasFDerivAt)).hasDerivAt
    refine h1.congr_of_eventuallyEq (.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · exact withLp_ext_htr (by simp [jt]) (by simp [jt])
    · exact withLp_ext_htr (by simp [jt, e₀]) (by simp [jt, e₀])
  have hΦ_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt Φ (Φ₁ t) t := fun t ht ↦ by
    have ht_pos : 0 < 2 * t + ε := by linarith [mem_Ici.mp ht]
    set δ : ℝ := (2 * t + ε) / 4
    have hδ : 0 < δ := by positivity
    have hsub_uhs : ∀ s ∈ ball t δ, ∀ z : E, 2 * δ < 2 * s + ε := fun s hs _ ↦ by
      have hlt : |s - t| < δ := by simpa [Real.dist_eq] using hs
      dsimp only [δ] at hlt ⊢
      linarith [(abs_lt.mp hlt).1]
    have hM1 : ∃ M1 : ℝ, 0 ≤ M1 ∧ ∀ s ∈ ball t δ, ∀ z ∈ B,
        |2 * U₁ (WithLp.toLp 2 (z, 2 * s + ε))| ≤ M1 := by
      refine ⟨2 * (A * (2 * δ) ^ (α - 1)), by positivity, fun s hs z _ ↦ ?_⟩
      have hpos : 0 < 2 * s + ε := lt_trans (by positivity) (hsub_uhs s hs z)
      have h1 := hv_grad z hpos
      rw [totalGradNormSq_def, Real.sqrt_sq (norm_nonneg _)] at h1
      have h2 : |U₁ (WithLp.toLp 2 (z, 2 * s + ε))| ≤ A * (2 * δ) ^ (α - 1) := by
        have hop := (fderiv ℝ U (WithLp.toLp 2 (z, 2 * s + ε))).le_opNorm e₀
        have he0 : ‖e₀‖ = 1 := by
          rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]; simp [e₀]
        rw [he0, mul_one] at hop
        exact hop.trans (h1.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) (hsub_uhs s hs z).le (by linarith)) hA))
      rw [abs_mul, abs_of_pos two_pos]
      exact mul_le_mul_of_nonneg_left h2 zero_le_two
    obtain ⟨M1, hM1_nn, hM1_bd⟩ := hM1
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s z ↦ g z * v z (2 * s + ε))
      (F' := fun s z ↦ g z * (2 * U₁ (WithLp.toLp 2 (z, 2 * s + ε))))
      (ball_mem_nhds t hδ) ?_ ?_ ?_ ?_ (hg_int.norm.mul_const M1) ?_).2
    · refine eventually_of_mem (ball_mem_nhds t hδ) fun s hs ↦ hg_int.aestronglyMeasurable.mul ?_
      have hc : Continuous (fun z : E ↦ v z (2 * s + ε)) :=
        hv.1.continuousOn.comp_continuous
          ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
            (continuous_id.prodMk continuous_const))
          fun z ↦ lt_trans (by positivity) (hsub_uhs s hs z)
      exact hc.continuousOn.aestronglyMeasurable measurableSet_ball
    · have hc : Continuous (fun z : E ↦ v z (2 * t + ε)) :=
        hv.1.continuousOn.comp_continuous
          ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
            (continuous_id.prodMk continuous_const)) fun _ ↦ ht_pos
      obtain ⟨Mv, hMv⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn hc.continuousOn
      refine (hg_int.norm.mul_const Mv).mono'
        (hg_int.aestronglyMeasurable.mul (hc.continuousOn.aestronglyMeasurable measurableSet_ball))
        ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hMv z (ball_subset_closedBall hz)) (norm_nonneg _)
    · have hc : Continuous (fun z : E ↦ 2 * U₁ (WithLp.toLp 2 (z, 2 * t + ε))) :=
        continuous_const.mul ((ContinuousLinearMap.apply ℝ ℝ e₀).continuous.comp
          ((hv.1.contDiffOn.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E)
            (by norm_num)).comp_continuous
              ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
                (continuous_id.prodMk continuous_const)) fun _ ↦ ht_pos))
      exact hg_int.aestronglyMeasurable.mul
        (hc.continuousOn.aestronglyMeasurable measurableSet_ball)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz s hs
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (g z)]
      exact mul_le_mul_of_nonneg_left (hM1_bd s hs z hz) (norm_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z _ s hs
      have hpos : 0 < 2 * s + ε := lt_trans (by positivity) (hsub_uhs s hs z)
      have hd_U := ((hv.1 (WithLp.toLp 2 (z, 2 * s + ε)) hpos).1.differentiableAt
        (by norm_num)).hasFDerivAt
      have hd_comp := (hd_U.comp_hasDerivAt s (hline_fd z s)).const_mul (g z)
      simpa [U, U₁, toUpperHalfSpace_apply, map_smul, smul_eq_mul] using hd_comp
  have hΦ₁_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt Φ₁ (Φ₂ t) t := fun t ht ↦ by
    have ht_pos : 0 < 2 * t + ε := by linarith [mem_Ici.mp ht]
    set δ : ℝ := (2 * t + ε) / 4
    have hδ : 0 < δ := by positivity
    have hsub_uhs : ∀ s ∈ ball t δ, ∀ z : E, 2 * δ < 2 * s + ε := fun s hs _ ↦ by
      have hlt : |s - t| < δ := by simpa [Real.dist_eq] using hs
      dsimp only [δ] at hlt ⊢
      linarith [(abs_lt.mp hlt).1]
    set dN : ℕ := finrank ℝ (WithLp 2 (E × ℝ))
    have hU₁_fderiv_bd : ∀ (z : E) {τ : ℝ}, 0 < τ →
        ‖fderiv ℝ U₁ (WithLp.toLp 2 (z, τ))‖ ≤
          2 ^ dN * (dN : ℝ) * 4 * A * ((2 : ℝ) ^ (1 - α)) * τ ^ (α - 2) := by
      intro z τ hτ
      set p₀ : WithLp 2 (E × ℝ) := WithLp.toLp 2 (z, τ)
      have hball_sub : ball p₀ (2 * (τ / 4)) ⊆ upperHalfSpaceSet E := fun p hp ↦ by
        have hlt : |p.snd - τ| < τ / 2 := by
          have h1 := (WithLp.norm_snd_le (p := 2) (x := p - p₀)).trans_lt (mem_ball_iff_norm.mp hp)
          simpa [p₀, Real.norm_eq_abs, show 2 * (τ / 4) = τ / 2 by ring] using h1
        exact show 0 < p.snd by linarith [(abs_lt.mp hlt).1]
      have hsup_U₁ : ∀ p ∈ ball p₀ (2 * (τ / 4)),
          ‖U₁ p‖ ≤ A * (τ / 2) ^ (α - 1) := fun p hp ↦ by
        have hp_pos : τ / 2 < p.snd := by
          have hlt : |p.snd - τ| < τ / 2 := by
            have h1 := (WithLp.norm_snd_le (p := 2) (x := p - p₀)).trans_lt
              (mem_ball_iff_norm.mp hp)
            simpa [p₀, Real.norm_eq_abs, show 2 * (τ / 4) = τ / 2 by ring] using h1
          linarith [(abs_lt.mp hlt).1]
        have h1 := hv_grad p.fst (lt_trans (half_pos hτ) hp_pos)
        rw [totalGradNormSq_def, Real.sqrt_sq (norm_nonneg _)] at h1
        have hp_eq : WithLp.toLp 2 (p.fst, p.snd) = p := withLp_ext_htr rfl rfl
        rw [hp_eq] at h1
        have hop := (fderiv ℝ U p).le_opNorm e₀
        have he0 : ‖e₀‖ = 1 := by
          rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]; simp [e₀]
        rw [he0, mul_one] at hop
        exact hop.trans (h1.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (half_pos hτ) hp_pos.le (by linarith)) hA))
      have hhar := (hU₁_harm.mono hball_sub).norm_fderiv_le_of_norm_le hsup_U₁ (by positivity)
      refine hhar.trans_eq ?_
      have hdiv : (τ / 2) ^ (α - 1) = (2 : ℝ) ^ (1 - α) * τ ^ (α - 1) := by
        rw [div_eq_mul_inv, Real.mul_rpow hτ.le (inv_nonneg.mpr zero_le_two),
          Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
          show -(α - 1) = 1 - α by ring, mul_comm]
      have hpow_τ : τ ^ (α - 1) / (τ / 4) = 4 * τ ^ (α - 2) := by
        have h1 : τ ^ (α - 1) / (τ / 4) = 4 * (τ ^ (α - 1) * τ ^ (-1 : ℝ)) := by
          rw [Real.rpow_neg_one]; field_simp
        rw [h1, ← Real.rpow_add hτ]; congr 2; ring
      dsimp only [dN]
      calc 2 ^ finrank ℝ (WithLp 2 (E × ℝ)) * (finrank ℝ (WithLp 2 (E × ℝ)) : ℝ) / (τ / 4) *
            (A * (τ / 2) ^ (α - 1))
        _ = 2 ^ finrank ℝ (WithLp 2 (E × ℝ)) * (finrank ℝ (WithLp 2 (E × ℝ)) : ℝ) * A *
              (2 : ℝ) ^ (1 - α) * (τ ^ (α - 1) / (τ / 4)) := by rw [hdiv]; ring
        _ = _ := by rw [hpow_τ]; ring
    set C_d2 : ℝ := 2 ^ dN * (dN : ℝ) * 4 * A * (2 : ℝ) ^ (1 - α)
    have hC_d2_nn : 0 ≤ C_d2 := by positivity
    set M2 : ℝ := 4 * (C_d2 * (2 * δ) ^ (α - 2))
    have hM2_bd : ∀ s ∈ ball t δ, ∀ z ∈ B,
        |4 * fderiv ℝ U₁ (WithLp.toLp 2 (z, 2 * s + ε)) e₀| ≤ M2 := fun s hs z _ ↦ by
      have hpos : 0 < 2 * s + ε := lt_trans (by positivity) (hsub_uhs s hs z)
      have hop := (fderiv ℝ U₁ (WithLp.toLp 2 (z, 2 * s + ε))).le_opNorm e₀
      have he0 : ‖e₀‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]; simp [e₀]
      rw [he0, mul_one] at hop
      have h1 := hop.trans ((hU₁_fderiv_bd z hpos).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) (hsub_uhs s hs z).le (by linarith)) hC_d2_nn))
      rw [abs_mul, abs_of_pos four_pos]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s z ↦ g z * (2 * U₁ (WithLp.toLp 2 (z, 2 * s + ε))))
      (F' := fun s z ↦ g z * (4 * fderiv ℝ U₁ (WithLp.toLp 2 (z, 2 * s + ε)) e₀))
      (ball_mem_nhds t hδ) ?_ ?_ ?_ ?_ (hg_int.norm.mul_const M2) ?_).2
    · refine eventually_of_mem (ball_mem_nhds t hδ) fun s hs ↦ hg_int.aestronglyMeasurable.mul ?_
      have hc : Continuous (fun z : E ↦ 2 * U₁ (WithLp.toLp 2 (z, 2 * s + ε))) :=
        continuous_const.mul (hU₁_harm.continuousOn.comp_continuous
          ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
            (continuous_id.prodMk continuous_const))
          fun z ↦ lt_trans (by positivity) (hsub_uhs s hs z))
      exact hc.continuousOn.aestronglyMeasurable measurableSet_ball
    · have hc : Continuous (fun z : E ↦ 2 * U₁ (WithLp.toLp 2 (z, 2 * t + ε))) :=
        continuous_const.mul (hU₁_harm.continuousOn.comp_continuous
          ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
            (continuous_id.prodMk continuous_const)) fun _ ↦ ht_pos)
      obtain ⟨Mu1, hMu1⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn hc.continuousOn
      refine (hg_int.norm.mul_const Mu1).mono'
        (hg_int.aestronglyMeasurable.mul (hc.continuousOn.aestronglyMeasurable measurableSet_ball))
        ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hMu1 z (ball_subset_closedBall hz)) (norm_nonneg _)
    · have hc : Continuous (fun z : E ↦
          4 * fderiv ℝ U₁ (WithLp.toLp 2 (z, 2 * t + ε)) e₀) :=
        continuous_const.mul ((ContinuousLinearMap.apply ℝ ℝ e₀).continuous.comp
          ((hU₁_harm.contDiffOn.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E)
            (by norm_num)).comp_continuous
              ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
                (continuous_id.prodMk continuous_const)) fun _ ↦ ht_pos))
      exact hg_int.aestronglyMeasurable.mul
        (hc.continuousOn.aestronglyMeasurable measurableSet_ball)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz s hs
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (g z)]
      exact mul_le_mul_of_nonneg_left (hM2_bd s hs z hz) (norm_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z _ s hs
      have hpos : 0 < 2 * s + ε := lt_trans (by positivity) (hsub_uhs s hs z)
      have hd_U1 := ((hU₁_harm (WithLp.toLp 2 (z, 2 * s + ε)) hpos).1.differentiableAt
        (by norm_num)).hasFDerivAt
      have hd_comp := ((hd_U1.comp_hasDerivAt s (hline_fd z s)).const_mul 2).const_mul (g z)
      refine hd_comp.congr_deriv ?_
      rw [ContinuousLinearMap.map_smul, smul_eq_mul]; ring
  have hΦ_tendsto : Tendsto Φ atTop (𝓝 0) := by
    set K0 : ℝ := A * r * ∫ z in B, |g z|
    have hlim : Tendsto (fun t : ℝ ↦ K0 * (2 * t) ^ (α - 1)) atTop (𝓝 0) := by
      have h1 := ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - α)).comp
        (tendsto_id.const_mul_atTop two_pos)).const_mul K0
      rw [mul_zero] at h1
      exact h1.congr fun t ↦ by dsimp only [Function.comp_def, id_eq]; rw [neg_sub]
    refine squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨r, fun t ht ↦ ?_⟩) hlim
    have ht_pos : 0 < t := lt_of_lt_of_le hr ht
    have h2t_pos : 0 < 2 * t := by positivity
    have hτ_pos : 0 < 2 * t + ε := by positivity
    have hc : Continuous (fun z : E ↦ v z (2 * t + ε)) :=
      hv.1.continuousOn.comp_continuous
        ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
          (continuous_id.prodMk continuous_const)) fun _ ↦ hτ_pos
    obtain ⟨Mv, hMv⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn hc.continuousOn
    have hint_gv : IntegrableOn (fun z : E ↦ g z * v z (2 * t + ε)) B volume := by
      refine (hg_int.norm.mul_const Mv).mono'
        (hg_int.aestronglyMeasurable.mul (hc.continuousOn.aestronglyMeasurable measurableSet_ball))
        ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hMv z (ball_subset_closedBall hz)) (norm_nonneg _)
    have hzero_sub : Φ t = ∫ z in B, g z * (v z (2 * t + ε) - v x₀ (2 * t + ε)) := by
      dsimp only [Φ]
      have h2 : ∫ z in B, g z * v x₀ (2 * t + ε) = 0 := by
        rw [integral_mul_const, hg_zero_B, zero_mul]
      simp_rw [mul_sub]
      rw [integral_sub hint_gv (hg_int.mul_const _), h2, sub_zero]
    have hint_diff : IntegrableOn
        (fun z : E ↦ ‖g z * (v z (2 * t + ε) - v x₀ (2 * t + ε))‖) B volume :=
      ((hint_gv.sub (hg_int.mul_const (v x₀ (2 * t + ε)))).congr_fun
        (fun z _ ↦ (mul_sub _ _ _).symm) measurableSet_ball).norm
    rw [hzero_sub]
    calc ‖∫ z in B, g z * (v z (2 * t + ε) - v x₀ (2 * t + ε))‖
      _ ≤ ∫ z in B, ‖g z * (v z (2 * t + ε) - v x₀ (2 * t + ε))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z in B, |g z| * (A * (2 * t) ^ (α - 1) * r) := by
          refine setIntegral_mono_on hint_diff
            (hg_int.abs.mul_const _) measurableSet_ball fun z hz ↦ ?_
          rw [Real.norm_eq_abs, abs_mul]
          have hz_lt : ‖z - x₀‖ < r := by simpa [B, mem_ball, dist_eq_norm] using hz
          have hosc := abs_sub_le_of_norm_le_height
            (hv.1.contDiffOn.differentiableOn (by norm_num)) hv_grad hτ_pos (x := z) (x₀ := x₀)
          have hpow : (2 * t + ε) ^ (α - 1) ≤ (2 * t) ^ (α - 1) :=
            Real.rpow_le_rpow_of_nonpos h2t_pos (by linarith) (by linarith)
          exact mul_le_mul_of_nonneg_left
            (hosc.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpow hA) hz_lt.le
              (norm_nonneg _) (mul_nonneg hA (Real.rpow_nonneg h2t_pos.le _)))) (abs_nonneg _)
      _ = K0 * (2 * t) ^ (α - 1) := by rw [integral_mul_const]; dsimp only [K0]; ring
  have htΦ₁_tendsto : Tendsto (fun t : ℝ ↦ t * Φ₁ t) atTop (𝓝 0) := by
    set dN : ℕ := finrank ℝ (WithLp 2 (E × ℝ))
    set C_d2 : ℝ := 2 ^ dN * (dN : ℝ) * 4 * A * (2 : ℝ) ^ (1 - α)
    have hC_d2_nn : 0 ≤ C_d2 := by positivity
    set K1 : ℝ := 2 * C_d2 * r * (2 : ℝ) ^ (α - 2) * ∫ z in B, |g z|
    have hlim : Tendsto (fun t : ℝ ↦ K1 * t ^ (α - 1)) atTop (𝓝 0) := by
      have h1 := (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - α)).const_mul K1
      rw [mul_zero] at h1
      exact h1.congr fun t ↦ by rw [neg_sub]
    refine squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨r, fun t ht ↦ ?_⟩) hlim
    have ht_pos : 0 < t := lt_of_lt_of_le hr ht
    have hτ_pos : 0 < 2 * t + ε := by positivity
    have hU₁_fd_bd (w : E) :
        ‖fderiv ℝ U₁ (WithLp.toLp 2 (w, 2 * t + ε))‖ ≤ C_d2 * (2 * t) ^ (α - 2) := by
      set τ : ℝ := 2 * t + ε
      set p₀ : WithLp 2 (E × ℝ) := WithLp.toLp 2 (w, τ)
      have hball_sub : ball p₀ (2 * (τ / 4)) ⊆ upperHalfSpaceSet E := fun p hp ↦ by
        have hlt : |p.snd - τ| < τ / 2 := by
          have h1 := (WithLp.norm_snd_le (p := 2) (x := p - p₀)).trans_lt (mem_ball_iff_norm.mp hp)
          simpa [p₀, Real.norm_eq_abs, show 2 * (τ / 4) = τ / 2 by ring] using h1
        exact show 0 < p.snd by linarith [(abs_lt.mp hlt).1]
      have hsup_U₁ : ∀ p ∈ ball p₀ (2 * (τ / 4)), ‖U₁ p‖ ≤ A * (τ / 2) ^ (α - 1) := fun p hp ↦ by
        have hp_pos : τ / 2 < p.snd := by
          have hlt : |p.snd - τ| < τ / 2 := by
            have h1 := (WithLp.norm_snd_le (p := 2) (x := p - p₀)).trans_lt
              (mem_ball_iff_norm.mp hp)
            simpa [p₀, Real.norm_eq_abs, show 2 * (τ / 4) = τ / 2 by ring] using h1
          linarith [(abs_lt.mp hlt).1]
        have h1 := hv_grad p.fst (lt_trans (half_pos hτ_pos) hp_pos)
        rw [totalGradNormSq_def, Real.sqrt_sq (norm_nonneg _)] at h1
        have hp_eq : WithLp.toLp 2 (p.fst, p.snd) = p := withLp_ext_htr rfl rfl
        rw [hp_eq] at h1
        have hop := (fderiv ℝ U p).le_opNorm e₀
        have he0 : ‖e₀‖ = 1 := by
          rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]; simp [e₀]
        rw [he0, mul_one] at hop
        exact hop.trans (h1.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (half_pos hτ_pos) hp_pos.le (by linarith)) hA))
      have hhar := (hU₁_harm.mono hball_sub).norm_fderiv_le_of_norm_le hsup_U₁ (by positivity)
      have hdiv : (τ / 2) ^ (α - 1) = (2 : ℝ) ^ (1 - α) * τ ^ (α - 1) := by
        rw [div_eq_mul_inv, Real.mul_rpow hτ_pos.le (inv_nonneg.mpr zero_le_two),
          Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
          show -(α - 1) = 1 - α by ring, mul_comm]
      have hpow_τ : τ ^ (α - 1) / (τ / 4) = 4 * τ ^ (α - 2) := by
        have h1 : τ ^ (α - 1) / (τ / 4) = 4 * (τ ^ (α - 1) * τ ^ (-1 : ℝ)) := by
          rw [Real.rpow_neg_one]; field_simp
        rw [h1, ← Real.rpow_add hτ_pos]; congr 2; ring
      have hhar' : ‖fderiv ℝ U₁ p₀‖ ≤ C_d2 * τ ^ (α - 2) :=
        hhar.trans_eq (by
          dsimp only [C_d2, dN]
          calc 2 ^ finrank ℝ (WithLp 2 (E × ℝ)) * (finrank ℝ (WithLp 2 (E × ℝ)) : ℝ) / (τ / 4) *
                (A * (τ / 2) ^ (α - 1))
            _ = 2 ^ finrank ℝ (WithLp 2 (E × ℝ)) * (finrank ℝ (WithLp 2 (E × ℝ)) : ℝ) * A *
                  (2 : ℝ) ^ (1 - α) * (τ ^ (α - 1) / (τ / 4)) := by rw [hdiv]; ring
            _ = _ := by rw [hpow_τ]; ring)
      exact hhar'.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) (by dsimp [τ]; linarith) (by linarith))
        hC_d2_nn)
    have hosc_U₁ (z : E) (hz : z ∈ B) :
        |U₁ (WithLp.toLp 2 (z, 2 * t + ε)) - U₁ (WithLp.toLp 2 (x₀, 2 * t + ε))| ≤
          C_d2 * (2 * t) ^ (α - 2) * r := by
      set q₁ : WithLp 2 (E × ℝ) := WithLp.toLp 2 (z, 2 * t + ε)
      set q₀ : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x₀, 2 * t + ε)
      have hseg_snd : ∀ w ∈ segment ℝ q₀ q₁, w.snd = 2 * t + ε := by
        rintro w ⟨a, b, _, _, hab, rfl⟩
        change a * (2 * t + ε) + b * (2 * t + ε) = 2 * t + ε
        calc a * (2 * t + ε) + b * (2 * t + ε)
          _ = (a + b) * (2 * t + ε) := (add_mul _ _ _).symm
          _ = 2 * t + ε := by rw [hab, one_mul]
      have hmv := (convex_segment q₀ q₁).norm_image_sub_le_of_norm_fderiv_le
        (f := U₁) (C := C_d2 * (2 * t) ^ (α - 2))
        (fun w hw ↦ by
          have hws : w ∈ upperHalfSpaceSet E := by
            rw [mem_upperHalfSpaceSet_iff, hseg_snd w hw]; exact hτ_pos
          exact (hU₁_harm w hws).1.differentiableAt (by norm_num))
        (fun w hw ↦ by
          have hw_eq : w = WithLp.toLp 2 (w.fst, 2 * t + ε) := withLp_ext_htr rfl (hseg_snd w hw)
          rw [hw_eq]; exact hU₁_fd_bd w.fst)
        (left_mem_segment ℝ q₀ q₁) (right_mem_segment ℝ q₀ q₁)
      have hdist : ‖q₁ - q₀‖ ≤ r := by
        have hsub : q₁ - q₀ = WithLp.toLp 2 (z - x₀, (0 : ℝ)) :=
          withLp_ext_htr rfl (sub_self _)
        rw [hsub]
        have hsq : ‖WithLp.toLp 2 (z - x₀, (0 : ℝ))‖ ^ 2 = ‖z - x₀‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]; simp
        have hz_lt : ‖z - x₀‖ < r := by simpa [B, mem_ball, dist_eq_norm] using hz
        nlinarith [norm_nonneg (WithLp.toLp 2 (z - x₀, (0 : ℝ))), norm_nonneg (z - x₀)]
      rw [← Real.norm_eq_abs]
      exact hmv.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
    have hc : Continuous (fun z : E ↦ 2 * U₁ (WithLp.toLp 2 (z, 2 * t + ε))) :=
      continuous_const.mul (hU₁_harm.continuousOn.comp_continuous
        ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
          (continuous_id.prodMk continuous_const)) fun _ ↦ hτ_pos)
    obtain ⟨Mu1, hMu1⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn hc.continuousOn
    have hint_gu1 : IntegrableOn
        (fun z : E ↦ g z * (2 * U₁ (WithLp.toLp 2 (z, 2 * t + ε)))) B volume := by
      refine (hg_int.norm.mul_const Mu1).mono'
        (hg_int.aestronglyMeasurable.mul (hc.continuousOn.aestronglyMeasurable measurableSet_ball))
        ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hMu1 z (ball_subset_closedBall hz)) (norm_nonneg _)
    have hpt_u1 (z : E) : g z * (2 * (U₁ (WithLp.toLp 2 (z, 2 * t + ε)) -
        U₁ (WithLp.toLp 2 (x₀, 2 * t + ε)))) =
        g z * (2 * U₁ (WithLp.toLp 2 (z, 2 * t + ε))) -
          g z * (2 * U₁ (WithLp.toLp 2 (x₀, 2 * t + ε))) := by ring
    have hzero_sub : Φ₁ t = ∫ z in B, g z *
        (2 * (U₁ (WithLp.toLp 2 (z, 2 * t + ε)) - U₁ (WithLp.toLp 2 (x₀, 2 * t + ε)))) := by
      dsimp only [Φ₁]
      have h2 : ∫ z in B, g z * (2 * U₁ (WithLp.toLp 2 (x₀, 2 * t + ε))) = 0 := by
        rw [integral_mul_const, hg_zero_B, zero_mul]
      simp_rw [hpt_u1]
      rw [integral_sub hint_gu1 (hg_int.mul_const _), h2, sub_zero]
    have hint_diff1 : IntegrableOn
        (fun z : E ↦ ‖g z * (2 * (U₁ (WithLp.toLp 2 (z, 2 * t + ε)) -
          U₁ (WithLp.toLp 2 (x₀, 2 * t + ε))))‖) B volume :=
      ((hint_gu1.sub (hg_int.mul_const (2 * U₁ (WithLp.toLp 2 (x₀, 2 * t + ε))))).congr_fun
        (fun z _ ↦ (hpt_u1 z).symm) measurableSet_ball).norm
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht_pos, hzero_sub]
    have hbd_Φ₁ : |∫ z in B, g z *
        (2 * (U₁ (WithLp.toLp 2 (z, 2 * t + ε)) - U₁ (WithLp.toLp 2 (x₀, 2 * t + ε))))| ≤
        2 * C_d2 * r * (2 * t) ^ (α - 2) * ∫ z in B, |g z| := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (setIntegral_mono_on hint_diff1
        (hg_int.abs.mul_const (2 * C_d2 * r * (2 * t) ^ (α - 2))) measurableSet_ball
        fun z hz ↦ ?_).trans_eq (by rw [integral_mul_const]; ring)
      rw [Real.norm_eq_abs, abs_mul, abs_mul (2 : ℝ), abs_of_pos (a := (2 : ℝ)) two_pos]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hosc_U₁ z hz) zero_le_two) (abs_nonneg _)).trans_eq (by ring)
    refine (mul_le_mul_of_nonneg_left hbd_Φ₁ ht_pos.le).trans_eq ?_
    rw [Real.mul_rpow zero_le_two ht_pos.le]
    have htpow : t * t ^ (α - 2) = t ^ (α - 1) := by
      conv_lhs => lhs; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    dsimp only [K1]
    calc t * (2 * C_d2 * r * (2 ^ (α - 2) * t ^ (α - 2)) * ∫ z in B, |g z|)
      _ = 2 * C_d2 * r * 2 ^ (α - 2) * (∫ z in B, |g z|) * (t * t ^ (α - 2)) := by ring
      _ = _ := by rw [htpow]
  set vε : E → ℝ → ℝ := fun x t ↦ v x (t + ε)
  have hvε_car : MemHarmonicCarleson α vε := by
    refine ⟨isHarmonicOnUpperHalfSpace_shift hv.1 hε.le, ?_⟩
    exact (harmonicCarlesonSeminorm_shift_le hα_lt hv.1 hε).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.2)
  have hvε_sem : (harmonicCarlesonSeminorm α vε).toReal ≤
      (C_sh + 1) * (harmonicCarlesonSeminorm α v).toReal := by
    have hsh := harmonicCarlesonSeminorm_shift_le hα_lt hv.1 hε
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv.2.ne) hsh
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_sh_nn] at htr
    exact htr.trans (mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg)
  set μP : Measure (E × ℝ) := (volume : Measure E).prod (volume.restrict (Ioi (0 : ℝ)))
  have hpair_ε := hpair hvε_car hr hg_lp hg_supp hg_zero
  have hprod_int_inner : Integrable (fun p : E × ℝ ↦
      ⟪∇ (toUpperHalfSpace vε) (WithLp.toLp 2 (p.1, p.2)),
       ∇ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (p.1, p.2))⟫_ℝ * p.2) μP := by
    have hμP_eq : μP = (volume.prod volume).restrict (Set.univ ×ˢ Ioi (0 : ℝ)) := by
      dsimp [μP]; rw [← Measure.prod_restrict, Measure.restrict_univ]
    have hg_harm := isHarmonicOnUpperHalfSpace_poissonExtension_of_tail
      hg_lp.aestronglyMeasurable (integrable_poisson_tail_of_memLp_two hg_lp)
    have hmaps : Set.MapsTo ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm : E × ℝ → _)
        (Set.univ ×ˢ Ioi (0 : ℝ)) (upperHalfSpaceSet E) := fun p hp ↦ hp.2
    have hcont_prod : ContinuousOn (fun p : E × ℝ ↦
        ⟪∇ (toUpperHalfSpace vε) (WithLp.toLp 2 (p.1, p.2)),
         ∇ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (p.1, p.2))⟫_ℝ * p.2)
        (Set.univ ×ˢ Ioi (0 : ℝ)) :=
      (((hvε_car.1.gradient.continuousOn.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.continuousOn hmaps).inner
        (hg_harm.gradient.continuousOn.comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.continuousOn hmaps)).mul
            continuousOn_snd)
    have hmeas : AEStronglyMeasurable (fun p : E × ℝ ↦
        ⟪∇ (toUpperHalfSpace vε) (WithLp.toLp 2 (p.1, p.2)),
         ∇ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (p.1, p.2))⟫_ℝ * p.2) μP := by
      rw [hμP_eq]
      exact hcont_prod.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Ioi)
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hle_ae : (fun p : E × ℝ ↦
        ‖⟪∇ (toUpperHalfSpace vε) (WithLp.toLp 2 (p.1, p.2)),
          ∇ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (p.1, p.2))⟫_ℝ * p.2‖ₑ) ≤ᵐ[μP]
        fun p ↦ ENNReal.ofReal
          (‖∇ (toUpperHalfSpace vε) (WithLp.toLp 2 (p.1, p.2))‖ *
            ‖∇ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (p.1, p.2))‖ * p.2) := by
      rw [hμP_eq]
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with p hp
      have ht0 : 0 ≤ p.2 := le_of_lt hp.2
      rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg ht0]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) ht0)
    exact (lintegral_mono_ae hle_ae).trans_lt (hpair_ε.trans_lt ENNReal.ofReal_lt_top)
  have hgrad_vε (y : E) {t : ℝ} (ht : 0 < t) :
      ∇ (toUpperHalfSpace vε) (WithLp.toLp 2 (y, t)) =
        ∇ (toUpperHalfSpace v) (WithLp.toLp 2 (y, t + ε)) := by
    have hev : toUpperHalfSpace vε =ᶠ[𝓝 (WithLp.toLp 2 (y, t))]
        fun p ↦ toUpperHalfSpace v (p + WithLp.toLp 2 ((0 : E), ε)) :=
      .of_forall fun p ↦ by
        simp [vε, toUpperHalfSpace_apply,
          show p + WithLp.toLp 2 ((0 : E), ε) = WithLp.toLp 2 (p.fst, p.snd + ε) from
            withLp_ext_htr (by simp) (by simp)]
    have hsum_lp : WithLp.toLp 2 (y, t) + WithLp.toLp 2 ((0 : E), ε) = WithLp.toLp 2 (y, t + ε) :=
      withLp_ext_htr (by simp) (by simp)
    have hd := ((hv.1 (WithLp.toLp 2 (y, t + ε)) (add_pos ht hε)).1.differentiableAt
      (by norm_num)).hasFDerivAt
    rw [← hsum_lp] at hd
    have hcomp := hd.comp (WithLp.toLp 2 (y, t))
      ((hasFDerivAt_id (WithLp.toLp 2 (y, t))).add_const (WithLp.toLp 2 ((0 : E), ε)))
    rw [ContinuousLinearMap.comp_id, hsum_lp] at hcomp
    have hfd_eq : fderiv ℝ (fun p ↦ toUpperHalfSpace v (p + WithLp.toLp 2 ((0 : E), ε)))
        (WithLp.toLp 2 (y, t)) = fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (y, t + ε)) :=
      hcomp.fderiv
    rw [gradient, gradient, hev.fderiv_eq, hfd_eq]
  have htΦ₂_eq (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      t * Φ₂ t = 2 * ∫ y : E,
        ⟪∇ (toUpperHalfSpace vε) (WithLp.toLp 2 (y, t)),
         ∇ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (y, t))⟫_ℝ * t := by
    have ht_pos : 0 < t := ht
    have hslice := integral_inner_gradient_shift_eq_two_mul_second_timeDeriv hα_lt hv
      hg_lp hg_supp ht_pos hε
    have hΦ₂_rew : Φ₂ t = 4 * ∫ z in B, g z *
        fderiv ℝ U₁ (WithLp.toLp 2 (z, 2 * t + ε)) e₀ := by
      dsimp only [Φ₂]
      simp_rw [show ∀ z : E, g z * (4 * fderiv ℝ U₁ (WithLp.toLp 2 (z, 2 * t + ε)) e₀) =
        4 * (g z * fderiv ℝ U₁ (WithLp.toLp 2 (z, 2 * t + ε)) e₀) from fun _ ↦ by ring]
      rw [integral_const_mul]
    rw [hΦ₂_rew]
    have hcongr_vε : (∫ y : E,
        ⟪∇ (toUpperHalfSpace vε) (WithLp.toLp 2 (y, t)),
         ∇ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (y, t))⟫_ℝ * t) =
        (∫ y : E,
          ⟪∇ (toUpperHalfSpace v) (WithLp.toLp 2 (y, t + ε)),
           ∇ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (y, t))⟫_ℝ) * t := by
      rw [← integral_mul_const]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [hgrad_vε y ht_pos]
    rw [hcongr_vε, hslice]
    ring
  have htΦ₂_int : IntegrableOn (fun t : ℝ ↦ t * Φ₂ t) (Ioi (0 : ℝ)) volume := by
    have hright : Integrable (fun t : ℝ ↦ 2 * ∫ y : E,
        ⟪∇ (toUpperHalfSpace vε) (WithLp.toLp 2 (y, t)),
         ∇ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (y, t))⟫_ℝ * t)
        (volume.restrict (Ioi (0 : ℝ))) :=
      hprod_int_inner.integral_prod_right.const_mul 2
    exact hright.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (htΦ₂_eq t ht).symm)
  set Ψ : ℝ → ℝ := fun t ↦ t * Φ₁ t - Φ t
  have hΨ_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt Ψ (t * Φ₂ t) t := fun t ht ↦ by
    have hd1 := (hasDerivAt_id t).mul (hΦ₁_deriv t ht)
    have hd2 := hd1.sub (hΦ_deriv t ht)
    exact hd2.congr_deriv (by dsimp; ring)
  have hΨ_tendsto : Tendsto Ψ atTop (𝓝 0) := by
    simpa [Ψ] using htΦ₁_tendsto.sub hΦ_tendsto
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hΨ_deriv htΦ₂_int hΨ_tendsto
  have hΨ0 : 0 - Ψ 0 = ∫ z in B, g z * v z ε := by
    dsimp only [Ψ, Φ]
    simp
  rw [hΨ0] at hftc
  rw [← hftc, setIntegral_congr_fun measurableSet_Ioi htΦ₂_eq, integral_const_mul,
    abs_mul, abs_of_pos two_pos, ← integral_prod_symm _ hprod_int_inner]
  have hint_norm_le : |∫ p : E × ℝ,
      ⟪∇ (toUpperHalfSpace vε) (WithLp.toLp 2 (p.1, p.2)),
       ∇ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (p.1, p.2))⟫_ℝ * p.2 ∂μP| ≤
      C_pair * r ^ (n / 2 + α) * (harmonicCarlesonSeminorm α vε).toReal *
        Real.sqrt (∫ z : E, g z ^ 2) := by
    have h1 : ENNReal.ofReal |∫ p : E × ℝ,
        ⟪∇ (toUpperHalfSpace vε) (WithLp.toLp 2 (p.1, p.2)),
         ∇ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (p.1, p.2))⟫_ℝ * p.2 ∂μP| ≤
        ∫⁻ p : E × ℝ, ENNReal.ofReal
          (‖∇ (toUpperHalfSpace vε) (WithLp.toLp 2 (p.1, p.2))‖ *
            ‖∇ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (p.1, p.2))‖ * p.2) ∂μP := by
      have hμP_eq : μP = (volume.prod volume).restrict (Set.univ ×ˢ Ioi (0 : ℝ)) := by
        dsimp [μP]; rw [← Measure.prod_restrict, Measure.restrict_univ]
      calc ENNReal.ofReal |∫ p, _ ∂μP|
        _ = ‖∫ p, ⟪∇ (toUpperHalfSpace vε) (WithLp.toLp 2 (p.1, p.2)),
              ∇ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (p.1, p.2))⟫_ℝ * p.2 ∂μP‖ₑ :=
            (Real.eNorm_eq_ofReal_abs _).symm
        _ ≤ ∫⁻ p, ‖⟪∇ (toUpperHalfSpace vε) (WithLp.toLp 2 (p.1, p.2)),
              ∇ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (p.1, p.2))⟫_ℝ * p.2‖ₑ ∂μP :=
            eNorm_integral_le_lintegral_eNorm _
        _ ≤ _ := by
            refine lintegral_mono_ae ?_
            rw [hμP_eq]
            filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with p hp
            have ht0 : 0 ≤ p.2 := le_of_lt hp.2
            rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg ht0]
            exact ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) ht0)
    have h2 := h1.trans hpair_ε
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
  calc 2 * |∫ p : E × ℝ,
        ⟪∇ (toUpperHalfSpace vε) (WithLp.toLp 2 (p.1, p.2)),
         ∇ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (p.1, p.2))⟫_ℝ * p.2 ∂μP|
    _ ≤ 2 * (C_pair * r ^ (n / 2 + α) * (harmonicCarlesonSeminorm α vε).toReal *
          Real.sqrt (∫ z : E, g z ^ 2)) :=
        mul_le_mul_of_nonneg_left hint_norm_le zero_le_two
    _ ≤ 2 * (C_pair * r ^ (n / 2 + α) * ((C_sh + 1) * (harmonicCarlesonSeminorm α v).toReal) *
          Real.sqrt (∫ z : E, g z ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hvε_sem (by positivity))
            (Real.sqrt_nonneg _)) zero_le_two
    _ = 2 * C_pair * (C_sh + 1) * r ^ (n / 2 + α) *
          (harmonicCarlesonSeminorm α v).toReal * Real.sqrt (∫ z : E, g z ^ 2) := by ring

/-- **Unconditional reverse Carleson-to-Campanato bound**
(`\label{thm:uhc-harmonic-trace}`(i), converse seminorm bound): for `[Nontrivial E]`,
`α ∈ (-1, 1)`, and any locally `L²`, tail-integrable `f : E → ℝ` whose Poisson extension belongs to
`H^{α, 2}(E × (0, ∞))`,
`squareCampanatoSeminorm α f ≤ ENNReal.ofReal C * harmonicCarlesonSeminorm α (poissonExtension f)`
with `C > 0` depending only on `(E, α)`. -/
theorem squareCampanatoSeminorm_le_harmonicCarlesonSeminorm_poissonExtension [Nontrivial E]
    {α : ℝ} (hα_gt : -1 < α) (hα_lt : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : E → ℝ}, AEStronglyMeasurable f volume →
      (∀ (x₀ : E) {R : ℝ}, 0 < R → MemLp f 2 (volume.restrict (ball x₀ R))) →
      Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume →
      MemHarmonicCarleson α (poissonExtension f) →
        squareCampanatoSeminorm α f ≤
          ENNReal.ofReal C * harmonicCarlesonSeminorm α (poissonExtension f) := by
  obtain ⟨C_sl, hC_sl, hsl⟩ := abs_setIntegral_mul_slice_le_harmonicCarlesonSeminorm (E := E)
    hα_gt hα_lt
  refine ⟨C_sl, hC_sl, fun {f} hf_meas hf_loc2 hf_tail hu_car ↦ ?_⟩
  set n : ℝ := (finrank ℝ E : ℝ)
  set S : ℝ := (harmonicCarlesonSeminorm α (poissonExtension f)).toReal
  have hS_nn : 0 ≤ S := ENNReal.toReal_nonneg
  have hS_eq : ENNReal.ofReal S = harmonicCarlesonSeminorm α (poissonExtension f) :=
    ENNReal.ofReal_toReal hu_car.2.ne
  suffices hsq : squareCampanatoSeminorm α f ^ 2 ≤ ENNReal.ofReal ((C_sl * S) ^ 2) by
    have hr := ENNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ 1 / 2)
    have hpow_half (a : ℝ≥0∞) : (a ^ 2) ^ (1 / 2 : ℝ) = a := by
      rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul,
        show (2 : ℝ) * (1 / 2) = 1 by ring, ENNReal.rpow_one]
    rw [hpow_half, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq (mul_nonneg hC_sl.le hS_nn),
      ENNReal.ofReal_mul hC_sl.le, hS_eq] at hr
    exact hr
  rw [squareCampanatoSeminorm_sq_eq_iSup_ball]
  refine iSup₂_le fun x₀ r ↦ iSup_le fun hr ↦ ?_
  set B : Set E := ball x₀ r
  have : Fact ((volume : Measure E) B < ⊤) := ⟨measure_ball_lt_top⟩
  set cB : ℝ := ⨍ z in B, f z
  set g : E → ℝ := B.indicator (fun y ↦ f y - cB)
  have hg_supp : ∀ z ∉ B, g z = 0 := fun z hz ↦ indicator_of_notMem hz _
  have hf_sub_lp : MemLp (fun y ↦ f y - cB) 2 (volume.restrict B) :=
    (hf_loc2 x₀ hr).sub (memLp_const cB)
  have hg_lp : MemLp g 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hf_sub_lp
  have hg_zero : ∫ z : E, g z = 0 := by
    have hf_int_B : IntegrableOn f B volume := (hf_loc2 x₀ hr).integrable one_le_two
    rw [integral_indicator measurableSet_ball,
      integral_sub hf_int_B (integrableOn_const measure_ball_lt_top.ne),
      setIntegral_const, smul_eq_mul]
    dsimp only [cB]
    rw [setAverage_eq, smul_eq_mul, measureReal_def, mul_inv_cancel_left₀
        (ENNReal.toReal_pos (measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne).ne',
      sub_self]
  set N_sq : ℝ := ∫ z : E, g z ^ 2
  have hN_sq_nn : 0 ≤ N_sq := integral_nonneg fun _ ↦ sq_nonneg _
  have hlim_B := tendsto_setIntegral_mul_poissonExtension_of_memLp_ball hr hf_meas
    (hf_loc2 x₀ (by positivity : 0 < 2 * r)) hf_tail hg_lp hg_supp
  have hgf_eq : ∫ z : E, g z * f z = N_sq := by
    have hg_sq_eq : N_sq = ∫ z in B, (f z - cB) ^ 2 := by
      dsimp only [N_sq]
      rw [← integral_indicator measurableSet_ball]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ B
      · dsimp only [g]; rw [indicator_of_mem hz, indicator_of_mem hz]
      · dsimp only [g]; rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_pow two_ne_zero]
    have hgf_B : ∫ z : E, g z * f z = ∫ z in B, (f z - cB) * f z := by
      rw [← integral_indicator measurableSet_ball]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ B
      · dsimp only [g]; rw [indicator_of_mem hz, indicator_of_mem hz]
      · dsimp only [g]; rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_mul]
    have hgc_zero : ∫ z : E, g z * cB = 0 := by rw [integral_mul_const, hg_zero, zero_mul]
    have hgc_B : ∫ z in B, (f z - cB) * cB = 0 := by
      rw [← integral_indicator measurableSet_ball]
      refine (integral_congr_ae (.of_forall fun z ↦ ?_)).trans hgc_zero
      by_cases hz : z ∈ B
      · dsimp only [g]; rw [indicator_of_mem hz, indicator_of_mem hz]
      · dsimp only [g]; rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_mul]
    have hint1 : IntegrableOn (fun z : E ↦ (f z - cB) * f z) B volume :=
      hf_sub_lp.integrable_mul (hf_loc2 x₀ hr)
    have hint2 : IntegrableOn (fun z : E ↦ (f z - cB) * cB) B volume :=
      (hf_sub_lp.integrable one_le_two).mul_const cB
    rw [hg_sq_eq, hgf_B]
    have hsub := integral_sub hint1 hint2
    rw [hgc_B, sub_zero] at hsub
    exact hsub.symm.trans (setIntegral_congr_fun measurableSet_ball fun z _ ↦ by ring)
  rw [hgf_eq] at hlim_B
  have hN_sq_le : N_sq ≤ C_sl * r ^ (n / 2 + α) * S * Real.sqrt N_sq := by
    refine le_of_tendsto (continuous_abs.tendsto N_sq |>.comp hlim_B |>.congr'
      (.of_forall fun _ ↦ rfl))
      (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ ?_) |> fun h ↦
        (le_abs_self N_sq).trans h
    exact hsl hu_car hr hg_lp hg_supp hg_zero hε
  have hN_sq_bound : N_sq ≤ (C_sl * S) ^ 2 * r ^ (n + 2 * α) := by
    by_cases hN0 : Real.sqrt N_sq = 0
    · have h0 : N_sq = 0 := by
        rw [← Real.sq_sqrt hN_sq_nn, hN0, zero_pow two_ne_zero]
      rw [h0]; positivity
    · have hpos : 0 < Real.sqrt N_sq := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hN0)
      have hrt : Real.sqrt N_sq ≤ C_sl * r ^ (n / 2 + α) * S := by
        have h1 : Real.sqrt N_sq * Real.sqrt N_sq ≤ (C_sl * r ^ (n / 2 + α) * S) * Real.sqrt N_sq :=
          (Real.mul_self_sqrt hN_sq_nn).trans_le hN_sq_le
        exact le_of_mul_le_mul_right h1 hpos
      calc N_sq = Real.sqrt N_sq ^ 2 := (Real.sq_sqrt hN_sq_nn).symm
        _ ≤ (C_sl * r ^ (n / 2 + α) * S) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
        _ = (C_sl * S) ^ 2 * (r ^ (n / 2 + α)) ^ 2 := by ring
        _ = (C_sl * S) ^ 2 * r ^ (n + 2 * α) := by
            rw [← Real.rpow_natCast (r ^ (n / 2 + α)) 2, ← Real.rpow_mul hr.le]
            congr 2; ring
  have hlint_eq : ∫⁻ y in B, ‖f y - cB‖ₑ ^ (2 : ℝ) = ENNReal.ofReal N_sq := by
    have hint_g2 : Integrable (fun y : E ↦ g y ^ 2) volume := hg_lp.integrable_sq
    have hcongr_B : ∫⁻ y in B, ‖f y - cB‖ₑ ^ (2 : ℝ) =
        ∫⁻ y : E, ENNReal.ofReal (g y ^ 2) := by
      rw [← lintegral_indicator measurableSet_ball]
      refine lintegral_congr_ae (.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ B
      · dsimp only [g]
        rw [indicator_of_mem hy, indicator_of_mem hy, Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      · dsimp only [g]
        rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_pow two_ne_zero,
          ENNReal.ofReal_zero]
    rw [hcongr_B, ← ofReal_integral_eq_lintegral_ofReal hint_g2 (.of_forall fun _ ↦ sq_nonneg _)]
  rw [hlint_eq, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc r ^ (-(n + 2 * α)) * N_sq
    _ ≤ r ^ (-(n + 2 * α)) * ((C_sl * S) ^ 2 * r ^ (n + 2 * α)) :=
        mul_le_mul_of_nonneg_left hN_sq_bound (Real.rpow_nonneg hr.le _)
    _ = (C_sl * S) ^ 2 * (r ^ (-(n + 2 * α)) * r ^ (n + 2 * α)) := by ring
    _ = (C_sl * S) ^ 2 := by
        rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, mul_one]

/-- **Converse Campanato membership for Poisson extensions** (`\label{thm:uhc-harmonic-trace}`(i)):
if `f` is locally `L²` with Poisson tail integrability and `poissonExtension f ∈ H^{α, 2}` for
`α ∈ (-1, 1)`, then `f ∈ ℒ_{2, n + 2α}(E)`. -/
theorem memSquareCampanato_of_memHarmonicCarleson_poissonExtension [Nontrivial E]
    {α : ℝ} (hα_gt : -1 < α) (hα_lt : α < 1) {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_loc2 : ∀ (x₀ : E) {R : ℝ}, 0 < R → MemLp f 2 (volume.restrict (ball x₀ R)))
    (hf_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume)
    (hu : MemHarmonicCarleson α (poissonExtension f)) :
    MemSquareCampanato α f := by
  obtain ⟨C, _, hbd⟩ :=
    squareCampanatoSeminorm_le_harmonicCarlesonSeminorm_poissonExtension (E := E) hα_gt hα_lt
  have hloc : LocallyIntegrable f volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    obtain ⟨R, hsub⟩ := hK.isBounded.subset_ball (0 : E)
    set R' : ℝ := max R 1
    have hR' : 0 < R' := by positivity
    have : Fact ((volume : Measure E) (ball (0 : E) R') < ⊤) := ⟨measure_ball_lt_top⟩
    have hint_R' : IntegrableOn f (ball (0 : E) R') volume := (hf_loc2 0 hR').integrable one_le_two
    exact hint_R'.mono_set (hsub.trans (ball_subset_ball (le_max_left R 1)))
  exact ⟨hloc, (hbd hf_meas hf_loc2 hf_tail hu).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.2)⟩

end ReverseBound

end MeasureTheory
