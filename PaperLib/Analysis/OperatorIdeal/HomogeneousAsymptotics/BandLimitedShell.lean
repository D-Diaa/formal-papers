module

public import PaperLib.Analysis.OperatorIdeal.HomogeneousAsymptotics.LocalizedBounds

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Calculus.CoordinateDeriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Star
import TauCeti.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Band-Limited Convolution Kernels and Single-Shell Singular-Value Bounds

Establishes the single band-limited frequency-shell singular-value bound on $\mathbb{R}^d$
(`EuclideanSpace ℝ (Fin d)`, $d \ge 1$) that underpins all-order weak-Schatten estimates for
spatially localized Fourier multipliers:

1. **Finite-sum Ky Fan subadditivity** (`ContinuousLinearMap.singularValue_sum_le`):
   if $\sum_{i \in s} k_i \le n$, then $s_n\bigl(\sum_{i \in s} T_i\bigr) \le \sum_{i \in s}
   s_{k_i}(T_i)$.
2. **Convolution representation of integrable $L^2$ multipliers**
   (`MeasureTheory.Lp.coeFn_fourierMultiplierCLM_of_integrable`): for $g \in L^\infty \cap L^1$ and
   $u \in L^2 \cap L^1$, $T_g u(x) = \int (\mathcal{F}^{-1} g)(x - y) u(y)\,dy$ a.e.
3. **Gram + Birman–Solomyak Sobolev-kernel shell bound**
   (`MeasureTheory.Lp.exists_singularValue_indicator_fourierMultiplierCLM_shell_le`): if
   $m_0 \in L^\infty(\mathbb{R}^d)$ vanishes a.e. outside $B(0, \Lambda)$ ($\Lambda \ge 1$) with
   $\|m_0(\eta)\| \le M_0$ a.e. and $S \subseteq \mathbb{R}^d$ is bounded measurable, then for every
   Sobolev order $l \in \mathbb{N}$ the Gram operator
   $$(\mathbf{1}_S \circ T_{m_0}) (\mathbf{1}_S \circ T_{m_0})^\dagger =
     \mathbf{1}_S \circ T_{|m_0|^2} \circ \mathbf{1}_S$$
   equals $\mathcal{T}_K \circ \mathbf{1}_S$ with smooth compactly supported $y$-slices
   $K(x, y) = \mathbf{1}_S(x) (\mathcal{F}^{-1} |m_0|^2)(x - y) \chi_S(y)$ whose $L^2$ Sobolev
   $y$-energy of order $l$ is $O_{S, l}(\Lambda^{2l + d} M_0^4)$. Taking square roots yields
   $$s_k(\mathbf{1}_S \circ T_{m_0}) \le
     C_{S, l} M_0 \Lambda^{l / 2 + d / 4} (k + 1)^{-(1 / 4 + l / (2d))}.$$

## Main declarations

- `ContinuousLinearMap.singularValue_sum_le`: finite-sum Ky Fan singular-value subadditivity.
- `MeasureTheory.Lp.coeFn_fourierMultiplierCLM_of_integrable`: convolution kernel identity on
  $L^1 \cap L^2$ inputs for $L^1 \cap L^\infty$ multipliers.
- `MeasureTheory.Lp.exists_singularValue_indicator_fourierMultiplierCLM_shell_le`: single
  band-limited shell singular-value bound via Gram + Birman–Solomyak Sobolev kernel.
-/

public section

noncomputable section

open ContinuousLinearMap Filter FourierTransform MeasureTheory Metric Set
open scoped BigOperators ComplexConjugate ComplexInnerProductSpace ContDiff ENNReal
  FourierTransform InnerProduct InnerProductSpace NNReal Pointwise RealInnerProductSpace
  SchwartzMap Topology

/-! ### Section 1: Finite-Sum Ky Fan Subadditivity for Singular Values -/

namespace ContinuousLinearMap

section SumSingularValue

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Finite-sum Ky Fan singular-value subadditivity: if $\sum_{i \in s} k_i \le n$, then
$s_n\bigl(\sum_{i \in s} T_i\bigr) \le \sum_{i \in s} s_{k_i}(T_i)$. -/
theorem singularValue_sum_le {ι : Type*} (s : Finset ι) (T : ι → E →L[𝕜] F) (k : ι → ℕ)
    {n : ℕ} (hk : ∑ i ∈ s, k i ≤ n) :
    ((∑ i ∈ s, T i).singularValue n : ℝ) ≤ ∑ i ∈ s, ((T i).singularValue (k i) : ℝ) := by
  classical
  have h1 : (∑ i ∈ s, T i).singularValue n ≤
      (∑ i ∈ s, T i).singularValue (∑ i ∈ s, k i) :=
    (∑ i ∈ s, T i).antitone_singularValue hk
  have h2 : ∀ t : Finset ι,
      (∑ i ∈ t, T i).singularValue (∑ i ∈ t, k i) ≤ ∑ i ∈ t, (T i).singularValue (k i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
      exact ((T a).singularValue_add_index_le (∑ i ∈ t, T i) (k a) (∑ i ∈ t, k i)).trans
        (add_le_add_right ih _)
  exact_mod_cast h1.trans (h2 s)

end SumSingularValue

end ContinuousLinearMap

/-! ### Section 2: Band-Limited Convolution Kernels and Single-Shell Singular-Value Bounds -/

namespace MeasureTheory.Lp

section BandLimitedShell

/-- Convolution representation of a band-limited $L^2$ Fourier multiplier on $L^1 \cap L^2$ inputs:
if $g \in L^\infty(\mathbb{R}^d) \cap L^1(\mathbb{R}^d)$, then for every $u \in L^2(\mathbb{R}^d)$
with $u \in L^1(\mathbb{R}^d)$,
$$(T_g u)(x) = \int_{\mathbb{R}^d} (\mathcal{F}^{-1} g)(x - y) u(y)\,dy \qquad \text{a.e.}$$ -/
private theorem coeFn_fourierMultiplierCLM_of_integrable {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg_top : MemLp g ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hg_int : Integrable g (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hu_int : Integrable (u : EuclideanSpace ℝ (Fin d) → ℂ)
      (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (fourierMultiplierCLM ℂ (hg_top.toLp g) u : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun x ↦ ∫ y, 𝓕⁻ g (x - y) * u y := by
  set m := hg_top.toLp g
  set w := fourierMultiplierCLM ℂ m u
  have hFu_ae : ((𝓕 u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
      EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] 𝓕 (u : EuclideanSpace ℝ (Fin d) → ℂ) := by
    have hmem2 : MemLp (u : EuclideanSpace ℝ (Fin d) → ℂ) 2 volume := Lp.memLp u
    have htoLp : hmem2.toLp (u : EuclideanSpace ℝ (Fin d) → ℂ) = u := Lp.ext hmem2.coeFn_toLp
    simpa [htoLp] using hu_int.coeFn_fourier_toLp hmem2
  set U₁ : ℝ := ∫ y : EuclideanSpace ℝ (Fin d), ‖(u : EuclideanSpace ℝ (Fin d) → ℂ) y‖
  have hFu_bdd : ∀ η : EuclideanSpace ℝ (Fin d),
      ‖𝓕 (u : EuclideanSpace ℝ (Fin d) → ℂ) η‖ ≤ U₁ := by
    intro η
    rw [Real.fourier_eq]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun y ↦ ?_))
    simp [Circle.smul_def]
  have hp_int : Integrable (fun η ↦ g η * 𝓕 (u : EuclideanSpace ℝ (Fin d) → ℂ) η) volume := by
    refine (hg_int.norm.mul_const U₁).mono'
      (hg_int.aestronglyMeasurable.mul hu_int.continuous_fourier.aestronglyMeasurable)
      (.of_forall fun η ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hFu_bdd η) (norm_nonneg _)
  have hFw_ae : ((𝓕 w : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
      EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun η ↦ g η * 𝓕 (u : EuclideanSpace ℝ (Fin d) → ℂ) η := by
    have h1 : 𝓕 w = (m • 𝓕 u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
      fourier_fourierMultiplierCLM m u
    rw [h1]
    filter_upwards [coeFn_lpSMul (r := 2) m (𝓕 u), hg_top.coeFn_toLp, hFu_ae]
      with η hsmul hm hFu
    rw [hsmul, Pi.smul_apply', hm, hFu, smul_eq_mul]
  have hp_mem1 : MemLp (fun η ↦ g η * 𝓕 (u : EuclideanSpace ℝ (Fin d) → ℂ) η) 1 volume :=
    memLp_one_iff_integrable.mpr hp_int
  set v1 : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    hp_mem1.toLp (fun η ↦ g η * 𝓕 (u : EuclideanSpace ℝ (Fin d) → ℂ) η)
  have hdist : 𝓕 (w : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) =
      (v1 : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) := by
    rw [Lp.fourier_toTemperedDistribution_eq]
    ext φ
    rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hFw_ae, hp_mem1.coeFn_toLp] with η h1 h2
    rw [h1, h2]
  have hw_ae : (w : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      𝓕⁻ (fun η ↦ g η * 𝓕 (u : EuclideanSpace ℝ (Fin d) → ℂ) η) :=
    (Lp.ae_eq_fourierInv_of_fourier_eq hdist).trans <| .of_forall fun x ↦ by
      rw [Real.fourierInv_eq, Real.fourierInv_eq]
      exact integral_congr_ae (hp_mem1.coeFn_toLp.mono fun η hη ↦ by simp [v1, hη])
  refine hw_ae.trans (.of_forall fun x ↦ ?_)
  rw [Real.fourierInv_eq]
  have hchar_cont : Continuous fun η : EuclideanSpace ℝ (Fin d) ↦ (𝐞 ⟪η, x⟫_ℝ : ℂ) :=
    Continuous.subtype_val (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const))
  have hg_phase_int : Integrable (fun η : EuclideanSpace ℝ (Fin d) ↦ (𝐞 ⟪η, x⟫_ℝ : ℂ) * g η)
      volume :=
    (hg_int.smul_of_top_right
      (memLp_top_of_bound hchar_cont.aestronglyMeasurable 1 (.of_forall fun η ↦ by simp))).congr
      (.of_forall fun η ↦ by simp)
  have hL : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (innerₗ (EuclideanSpace ℝ (Fin d))) p.1 p.2 := by
    simp only [innerₗ_apply_apply]; fun_prop
  have hparseval := VectorFourier.integral_fourierIntegral_smul_eq_flip
    Real.continuous_fourierChar hL hg_phase_int hu_int
  rw [flip_innerₗ] at hparseval
  have hlhs : (∫ η : EuclideanSpace ℝ (Fin d),
      𝐞 ⟪η, x⟫_ℝ • (g η * 𝓕 (u : EuclideanSpace ℝ (Fin d) → ℂ) η)) =
      ∫ η : EuclideanSpace ℝ (Fin d),
        ((𝐞 ⟪η, x⟫_ℝ : ℂ) * g η) • 𝓕 (u : EuclideanSpace ℝ (Fin d) → ℂ) η :=
    integral_congr_ae (.of_forall fun η ↦ by simp [Circle.smul_def, smul_eq_mul]; ring)
  rw [hlhs]
  refine hparseval.symm.trans (integral_congr_ae (.of_forall fun y ↦ ?_))
  have hfour_shift : 𝓕 (fun η : EuclideanSpace ℝ (Fin d) ↦ (𝐞 ⟪η, x⟫_ℝ : ℂ) * g η) y =
      𝓕⁻ g (x - y) := by
    rw [Real.fourier_eq, Real.fourierInv_eq]
    refine integral_congr_ae (.of_forall fun η ↦ ?_)
    simp only [Circle.smul_def, smul_eq_mul, ← mul_assoc]
    congr 1
    rw [← Circle.coe_mul, ← Real.fourierChar.map_add_eq_mul, inner_sub_right]
    ring_nf
  change 𝓕 (fun η : EuclideanSpace ℝ (Fin d) ↦ (𝐞 ⟪η, x⟫_ℝ : ℂ) * g η) y •
      (u : EuclideanSpace ℝ (Fin d) → ℂ) y = 𝓕⁻ g (x - y) * u y
  rw [hfour_shift, smul_eq_mul]

/-- Smoothness and Plancherel $L^2$ derivative bound for the inverse Fourier transform of a
function supported in `ball 0 Λ`: if $g$ vanishes outside `ball 0 Λ` and satisfies
$\|g(\eta)\| \le B$ everywhere, then $\mathcal{F}^{-1} g \in C^l(\mathbb{R}^d)$ and for every
$r \le l$,
$$\int_{\mathbb{R}^d} \|D^r (\mathcal{F}^{-1} g)(w)\|^2\,dw \le
  (d^{2r} : \mathbb{R}) (2\pi \Lambda)^{2r} \int_{\mathbb{R}^d} \|g(\eta)\|^2\,d\eta.$$ -/
private theorem contDiff_and_integral_norm_iteratedFDeriv_fourierInv_sq_le
    {d : ℕ} (l : ℕ) {Λ B : ℝ} (hΛ : 0 < Λ)
    {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg_meas : AEStronglyMeasurable g (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hg_supp : ∀ η : EuclideanSpace ℝ (Fin d), η ∉ ball 0 Λ → g η = 0)
    (hg_bdd : ∀ η : EuclideanSpace ℝ (Fin d), ‖g η‖ ≤ B) :
    ContDiff ℝ l (𝓕⁻ g) ∧
      ∀ r ≤ l, MemLp (fun w ↦ ‖iteratedFDeriv ℝ r (𝓕⁻ g) w‖) 2
          (volume : Measure (EuclideanSpace ℝ (Fin d))) ∧
        (∫ w : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ r (𝓕⁻ g) w‖ ^ 2) ≤
          (d : ℝ) ^ (2 * r) * (2 * Real.pi * Λ) ^ (2 * r) *
            ∫ η : EuclideanSpace ℝ (Fin d), ‖g η‖ ^ 2 := by
  have hB : 0 ≤ B := (norm_nonneg (g 0)).trans (hg_bdd 0)
  have hg_pow_int : ∀ n : ℕ,
      Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ n * ‖g v‖) volume := fun n ↦ by
    have h1 : Integrable ((ball (0 : EuclideanSpace ℝ (Fin d)) Λ).indicator
        (fun _ ↦ Λ ^ n * B)) volume :=
      (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
    refine h1.mono' ((continuous_norm.pow n).aestronglyMeasurable.mul hg_meas.norm)
      (.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hv : v ∈ ball (0 : EuclideanSpace ℝ (Fin d)) Λ
    · rw [Set.indicator_of_mem hv]
      have hvn : ‖v‖ ≤ Λ := (mem_ball_zero_iff.mp hv).le
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg v) hvn n) (hg_bdd v)
        (norm_nonneg _) (by positivity)
    · simp [hv, hg_supp v hv]
  have hg_pow_L2 : ∀ n : ℕ,
      MemLp (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ n * ‖g v‖) 2 volume := fun n ↦ by
    have h1 : MemLp ((ball (0 : EuclideanSpace ℝ (Fin d)) Λ).indicator
        (fun _ ↦ Λ ^ n * B)) 2
        (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      memLp_indicator_const 2 measurableSet_ball.nullMeasurableSet (Λ ^ n * B)
        (Or.inr measure_ball_lt_top.ne)
    refine h1.mono' ((continuous_norm.pow n).aestronglyMeasurable.mul hg_meas.norm)
      (.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hv : v ∈ ball (0 : EuclideanSpace ℝ (Fin d)) Λ
    · rw [Set.indicator_of_mem hv]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg v) (mem_ball_zero_iff.mp hv).le n)
        (hg_bdd v) (norm_nonneg _) (by positivity)
    · simp [hv, hg_supp v hv]
  have hg_L2 : MemLp g 2 volume := by
    have h0 := hg_pow_L2 0
    simp only [pow_zero, one_mul] at h0
    exact (memLp_norm_iff hg_meas).mp h0
  have hcd_four : ContDiff ℝ (l : ℕ∞) (𝓕 g) :=
    Real.contDiff_fourier fun n _ ↦ hg_pow_int n
  have hfinv_eq : 𝓕⁻ g = (𝓕 g) ∘ (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d))) := by
    ext w; exact Real.fourierInv_eq_fourier_neg g w
  have hcd_finv : ContDiff ℝ l (𝓕⁻ g) := by
    rw [hfinv_eq]
    exact hcd_four.comp (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d))).contDiff
  refine ⟨hcd_finv, fun r hr ↦ ?_⟩
  have hnorm_neg : ∀ w : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ r (𝓕⁻ g) w‖ = ‖iteratedFDeriv ℝ r (𝓕 g) (-w)‖ := fun w ↦ by
    rw [hfinv_eq]
    exact (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d))).norm_iteratedFDeriv_comp_right
      (𝓕 g) w r
  let wordOp (α : Fin r → Fin d) (w : EuclideanSpace ℝ (Fin d)) : ℂ :=
    iteratedFDeriv ℝ r (𝓕 g) w (fun i ↦ EuclideanSpace.single (α i) (1 : ℝ))
  let freqWord (α : Fin r → Fin d) (v : EuclideanSpace ℝ (Fin d)) : ℂ :=
    VectorFourier.fourierPowSMulRight (innerSL ℝ) g v r
      (fun i ↦ EuclideanSpace.single (α i) (1 : ℝ))
  have hword_eq : ∀ (α : Fin r → Fin d) (w : EuclideanSpace ℝ (Fin d)),
      wordOp α w = 𝓕 (freqWord α) w := fun α w ↦ by
    dsimp only [wordOp, freqWord]
    have hit := congrFun (Real.iteratedFDeriv_fourier (N := (l : ℕ∞))
      (fun n _ ↦ hg_pow_int n) hg_meas (by exact_mod_cast hr)) w
    rw [hit]
    have hint_fp : Integrable (fun v ↦ VectorFourier.fourierPowSMulRight (innerSL ℝ) g v r)
        volume :=
      VectorFourier.integrable_fourierPowSMulRight (innerSL ℝ) (hg_pow_int r) hg_meas
    exact Real.fourier_continuousMultilinearMap_apply hint_fp
  have hfreq_bdd : ∀ (α : Fin r → Fin d) (v : EuclideanSpace ℝ (Fin d)),
      ‖freqWord α v‖ ≤ (2 * Real.pi * Λ) ^ r * ‖g v‖ := fun α v ↦ by
    by_cases hv : v ∈ ball (0 : EuclideanSpace ℝ (Fin d)) Λ
    · have hvn : ‖v‖ ≤ Λ := (mem_ball_zero_iff.mp hv).le
      dsimp only [freqWord]
      have hcoef : ‖(-(2 * ↑Real.pi * Complex.I) : ℂ) ^ r‖ = (2 * Real.pi) ^ r := by
        rw [norm_pow]; simp [abs_of_pos Real.pi_pos]
      rw [VectorFourier.fourierPowSMulRight_apply, norm_smul, norm_smul, hcoef]
      have hprod : ‖∏ i : Fin r, innerSL ℝ v (EuclideanSpace.single (α i) (1 : ℝ))‖ ≤ Λ ^ r := by
        rw [Real.norm_eq_abs, Finset.abs_prod]
        have hstep : ∏ i : Fin r, |innerSL ℝ v (EuclideanSpace.single (α i) (1 : ℝ))| ≤
            ∏ _i : Fin r, Λ := by
          gcongr with i _
          rw [innerSL_apply_apply]
          exact (abs_real_inner_le_norm v _).trans (by simp [hvn])
        exact hstep.trans_eq (by simp)
      calc (2 * Real.pi) ^ r *
            (‖∏ i : Fin r, innerSL ℝ v (EuclideanSpace.single (α i) (1 : ℝ))‖ * ‖g v‖)
          ≤ (2 * Real.pi) ^ r * (Λ ^ r * ‖g v‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod (norm_nonneg _))
              (by positivity)
        _ = (2 * Real.pi * Λ) ^ r * ‖g v‖ := by rw [mul_pow]; ring
    · simp [freqWord, VectorFourier.fourierPowSMulRight_apply, hg_supp v hv]
  have hfreq_meas : ∀ α : Fin r → Fin d, AEStronglyMeasurable (freqWord α) volume := fun α ↦ by
    have hm := hg_meas.fourierPowSMulRight (innerSL ℝ (E := EuclideanSpace ℝ (Fin d))) r
    exact (ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin r ↦ EuclideanSpace ℝ (Fin d)) ℂ
      (fun i ↦ EuclideanSpace.single (α i) (1 : ℝ))).continuous.comp_aestronglyMeasurable hm
  have hfreq_int : ∀ α : Fin r → Fin d, Integrable (freqWord α) volume := fun α ↦ by
    have h0 := hg_pow_int 0
    simp only [pow_zero, one_mul] at h0
    exact (h0.const_mul ((2 * Real.pi * Λ) ^ r)).mono' (hfreq_meas α)
      (.of_forall fun v ↦ hfreq_bdd α v)
  have hfreq_L2 : ∀ α : Fin r → Fin d, MemLp (freqWord α) 2 volume := fun α ↦
    (hg_L2.norm.const_mul ((2 * Real.pi * Λ) ^ r)).mono' (hfreq_meas α)
      (.of_forall fun v ↦ hfreq_bdd α v)
  have hword_L2 : ∀ α : Fin r → Fin d, MemLp (wordOp α) 2 volume := fun α ↦ by
    have h := (hfreq_int α).memLp_fourier_two (hfreq_L2 α)
    exact MemLp.ae_eq (.of_forall fun w ↦ (hword_eq α w).symm) h
  have hword_int_sq : ∀ α : Fin r → Fin d,
      ∫ w : EuclideanSpace ℝ (Fin d), ‖wordOp α w‖ ^ 2 ≤
        (2 * Real.pi * Λ) ^ (2 * r) * ∫ η : EuclideanSpace ℝ (Fin d), ‖g η‖ ^ 2 := fun α ↦ by
    have hplanch : eLpNorm (wordOp α) 2 volume = eLpNorm (freqWord α) 2 volume := by
      rw [show wordOp α = 𝓕 (freqWord α) from funext (hword_eq α)]
      exact (hfreq_int α).eLpNorm_fourier_two_eq (hfreq_L2 α)
    have hnorm_eq : ‖(hword_L2 α).toLp (wordOp α)‖ ^ 2 =
        ‖(hfreq_L2 α).toLp (freqWord α)‖ ^ 2 := by
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hword_L2 α).coeFn_toLp,
        eLpNorm_congr_ae (hfreq_L2 α).coeFn_toLp, hplanch]
    have hint1 : ∫ w, ‖wordOp α w‖ ^ 2 = ‖(hword_L2 α).toLp (wordOp α)‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      exact integral_congr_ae ((hword_L2 α).coeFn_toLp.mono fun w hw ↦ by dsimp only; rw [hw])
    have hint2 : ∫ v, ‖freqWord α v‖ ^ 2 = ‖(hfreq_L2 α).toLp (freqWord α)‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      exact integral_congr_ae ((hfreq_L2 α).coeFn_toLp.mono fun v hv ↦ by dsimp only; rw [hv])
    rw [hint1, hnorm_eq, ← hint2, ← integral_const_mul]
    refine integral_mono ((memLp_two_iff_integrable_sq_norm (hfreq_meas α)).mp (hfreq_L2 α))
      (((memLp_two_iff_integrable_sq_norm hg_meas).mp hg_L2).const_mul _) fun v ↦ ?_
    have hb := hfreq_bdd α v
    calc ‖freqWord α v‖ ^ 2
        ≤ ((2 * Real.pi * Λ) ^ r * ‖g v‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ = (2 * Real.pi * Λ) ^ (2 * r) * ‖g v‖ ^ 2 := by rw [mul_pow, ← pow_mul']
  have hsum_L2 : MemLp (fun w : EuclideanSpace ℝ (Fin d) ↦ ∑ α : Fin r → Fin d, ‖wordOp α w‖)
      2 volume :=
    memLp_finsetSum Finset.univ fun α _ ↦ (hword_L2 α).norm
  have hdom_four : ∀ w : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ r (𝓕 g) w‖ ≤ ∑ α : Fin r → Fin d, ‖wordOp α w‖ :=
    fun w ↦ (iteratedFDeriv ℝ r (𝓕 g) w).norm_le_sum_single
  have hiter_four_L2 : MemLp (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖iteratedFDeriv ℝ r (𝓕 g) w‖)
      2 volume :=
    hsum_L2.mono'
      (hcd_four.continuous_iteratedFDeriv (by exact_mod_cast hr)).norm.aestronglyMeasurable
      (.of_forall fun w ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hdom_four w)
  have hiter_finv_L2 : MemLp (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖iteratedFDeriv ℝ r (𝓕⁻ g) w‖)
      2 volume := by
    have hcomp := hiter_four_L2.comp_measurePreserving (Measure.measurePreserving_neg volume)
    exact MemLp.ae_eq (.of_forall fun w ↦ (hnorm_neg w).symm) hcomp
  refine ⟨hiter_finv_L2, ?_⟩
  have hint_neg : (∫ w : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ r (𝓕⁻ g) w‖ ^ 2) =
      ∫ w : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ r (𝓕 g) w‖ ^ 2 := by
    simp_rw [hnorm_neg]
    exact integral_neg_eq_self (fun w : EuclideanSpace ℝ (Fin d) ↦
      ‖iteratedFDeriv ℝ r (𝓕 g) w‖ ^ 2) volume
  rw [hint_neg]
  have hcs : ∀ w : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ r (𝓕 g) w‖ ^ 2 ≤
        (d ^ r : ℝ) * ∑ α : Fin r → Fin d, ‖wordOp α w‖ ^ 2 := fun w ↦ by
    calc ‖iteratedFDeriv ℝ r (𝓕 g) w‖ ^ 2
        ≤ (∑ α : Fin r → Fin d, ‖wordOp α w‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hdom_four w) 2
      _ ≤ (Finset.univ : Finset (Fin r → Fin d)).card *
            ∑ α : Fin r → Fin d, ‖wordOp α w‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = (d ^ r : ℝ) * ∑ α : Fin r → Fin d, ‖wordOp α w‖ ^ 2 := by simp
  calc (∫ w : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ r (𝓕 g) w‖ ^ 2)
      ≤ ∫ w : EuclideanSpace ℝ (Fin d),
          (d ^ r : ℝ) * ∑ α : Fin r → Fin d, ‖wordOp α w‖ ^ 2 := by
        refine integral_mono
          ((memLp_two_iff_integrable_sq_norm (hcd_four.continuous_iteratedFDeriv
            (by exact_mod_cast hr)).norm.aestronglyMeasurable).mp
            hiter_four_L2 |>.congr (.of_forall fun w ↦ by simp))
          ((integrable_finsetSum Finset.univ fun α _ ↦
            (memLp_two_iff_integrable_sq_norm (hword_L2 α).aestronglyMeasurable).mp
              (hword_L2 α)).const_mul _) hcs
    _ = (d ^ r : ℝ) * ∑ α : Fin r → Fin d, ∫ w, ‖wordOp α w‖ ^ 2 := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun α _ ↦
          (memLp_two_iff_integrable_sq_norm (hword_L2 α).aestronglyMeasurable).mp (hword_L2 α)]
    _ ≤ (d ^ r : ℝ) * ∑ _α : Fin r → Fin d,
          (2 * Real.pi * Λ) ^ (2 * r) * ∫ η, ‖g η‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ hword_int_sq α) (by positivity)
    _ = (d : ℝ) ^ (2 * r) * (2 * Real.pi * Λ) ^ (2 * r) * ∫ η, ‖g η‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rw [pow_mul]
        ring

/-- Helper constructing the smooth-in-$y$ kernel $K(x, y) = \mathbf{1}_S(x) (\mathcal{F}^{-1} g)
(x - y) \chi(y)$ and bounding its $L^2$ Sobolev $y$-derivative energy of order $l$. -/
private theorem kernel_sobolev_energy_bound
    {d : ℕ} (hd : 1 ≤ d) (l : ℕ) {R_S : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hS_fin : volume S < ⊤)
    {χ : EuclideanSpace ℝ (Fin d) → ℂ} (hχ_cd_n : ∀ i : ℕ, ContDiff ℝ i χ)
    (hχ_tsupp : tsupport χ ⊆ openCube d R_S)
    {Cχ : ℝ} (hcχ : ∀ i ≤ l, ∀ y : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ i χ y‖ ≤ Cχ + 1)
    {V₁ : ℝ} (hV₁_pos : 0 < V₁)
    {Λ M₀ : ℝ} (hΛ : 1 ≤ Λ) (hM₀ : 0 ≤ M₀)
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg_int : Integrable g volume)
    (hg_sq_int : (∫ η : EuclideanSpace ℝ (Fin d), ‖g η‖ ^ 2) ≤ V₁ * Λ ^ d * M₀ ^ 4)
    (hfinv_cd : ContDiff ℝ l (𝓕⁻ g))
    (hfinv_deriv : ∀ r ≤ l,
      MemLp (fun w ↦ ‖iteratedFDeriv ℝ r (𝓕⁻ g) w‖) 2
        (volume : Measure (EuclideanSpace ℝ (Fin d))) ∧
      (∫ w : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ r (𝓕⁻ g) w‖ ^ 2) ≤
        (d : ℝ) ^ (2 * r) * (2 * Real.pi * Λ) ^ (2 * r) *
          ∫ η : EuclideanSpace ℝ (Fin d), ‖g η‖ ^ 2) :
    let K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ := fun x y ↦
      S.indicator (fun x' ↦ 𝓕⁻ g (x' - y) * χ y) x
    let E_const : ℝ := (2 ^ l * (Cχ + 1) * (l + 1 : ℝ)) *
      Real.sqrt
        ((d : ℝ) * (volume.real S + 1) * ((d : ℝ) ^ (2 * l) * (2 * Real.pi) ^ (2 * l)) * V₁)
    MemLp (Function.uncurry K) 2 (volume.prod volume) ∧
      (∀ x, ContDiff ℝ l (K x)) ∧
      (∀ x, tsupport (K x) ⊆ openCube d R_S) ∧
      (∀ j : Fin d, MemLp (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        iteratedFDeriv ℝ l (K p.1) p.2 (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ)))
        2 (volume.prod volume)) ∧
      (∑ j : Fin d, ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖iteratedFDeriv ℝ l (K p.1) p.2 (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ))‖ ^ 2
        ∂(volume.prod volume)) ≤ (E_const * Λ ^ ((l : ℝ) + (d : ℝ) / 2) * M₀ ^ 2) ^ 2 := by
  intro K E_const
  have hΛ_pos : 0 < Λ := zero_lt_one.trans_le hΛ
  have hχ_cd_l : ContDiff ℝ l χ := hχ_cd_n l
  have hK_cd : ∀ x : EuclideanSpace ℝ (Fin d), ContDiff ℝ l (K x) := fun x ↦ by
    by_cases hxS : x ∈ S
    · have heq : K x = fun y ↦ 𝓕⁻ g (x - y) * χ y := funext fun y ↦ Set.indicator_of_mem hxS _
      rw [heq]
      exact (hfinv_cd.comp (contDiff_const.sub contDiff_id)).mul hχ_cd_l
    · have heq : K x = 0 := funext fun y ↦ Set.indicator_of_notMem hxS _
      rw [heq]; exact contDiff_const
  have hK_supp : ∀ x : EuclideanSpace ℝ (Fin d), tsupport (K x) ⊆ openCube d R_S := fun x ↦ by
    refine (closure_mono fun y hy ↦ ?_).trans hχ_tsupp
    rw [Function.mem_support] at hy ⊢
    intro hχy; refine hy ?_; by_cases hxS : x ∈ S <;> simp [K, hxS, hχy]
  have hK_deriv_pt : ∀ (x y : EuclideanSpace ℝ (Fin d)),
      ‖iteratedFDeriv ℝ l (K x) y‖ ≤
        S.indicator (fun _ ↦ (1 : ℝ)) x *
          (2 ^ l * (Cχ + 1) *
            ∑ r ∈ Finset.range (l + 1), ‖iteratedFDeriv ℝ r (𝓕⁻ g) (x - y)‖) := fun x y ↦ by
    by_cases hxS : x ∈ S
    · have heq : K x = fun z ↦ (𝓕⁻ g) (x - z) * χ z := funext fun z ↦ Set.indicator_of_mem hxS _
      rw [heq, Set.indicator_of_mem hxS, one_mul]
      have hsub_cd : ContDiff ℝ l fun z : EuclideanSpace ℝ (Fin d) ↦ (𝓕⁻ g) (x - z) :=
        hfinv_cd.comp (contDiff_const.sub contDiff_id)
      have hsub_norm : ∀ r : ℕ, ∀ z : EuclideanSpace ℝ (Fin d),
          ‖iteratedFDeriv ℝ r (fun w ↦ (𝓕⁻ g) (x - w)) z‖ =
            ‖iteratedFDeriv ℝ r (𝓕⁻ g) (x - z)‖ := fun r z ↦ by
        have hcomp : (fun w : EuclideanSpace ℝ (Fin d) ↦ (𝓕⁻ g) (x - w)) =
            (fun u ↦ (𝓕⁻ g) (u + x)) ∘
              (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d))) := by
          ext w; simp [sub_eq_add_neg, add_comm]
        rw [hcomp, (LinearIsometryEquiv.neg ℝ
          (E := EuclideanSpace ℝ (Fin d))).norm_iteratedFDeriv_comp_right,
          iteratedFDeriv_comp_add_right]
        simp [sub_eq_add_neg, add_comm]
      have hleib := norm_iteratedFDeriv_mul_le hsub_cd hχ_cd_l y (le_refl (l : ℕ∞ω))
      refine hleib.trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hchoose : (l.choose i : ℝ) ≤ 2 ^ l := by exact_mod_cast Nat.choose_le_two_pow l i
      have hχ_i : ‖iteratedFDeriv ℝ (l - i) χ y‖ ≤ Cχ + 1 := hcχ (l - i) (Nat.sub_le l i) y
      rw [hsub_norm i y]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hchoose (norm_nonneg _)) hχ_i
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    · have heq : K x = 0 := funext fun z ↦ Set.indicator_of_notMem hxS _
      rw [heq, Set.indicator_of_notMem hxS]
      simp
  have hK_meas : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume) := by
    have hcont : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        𝓕⁻ g (p.1 - p.2) * χ p.2 :=
      (hg_int.continuous_fourierInv.comp (continuous_fst.sub continuous_snd)).mul
        ((hχ_cd_n 0).continuous.comp continuous_snd)
    have heq : Function.uncurry K =
        (S ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))).indicator
          (fun p ↦ 𝓕⁻ g (p.1 - p.2) * χ p.2) := by
      ext ⟨x, y⟩; by_cases hxS : x ∈ S <;> simp [K, hxS]
    exact heq ▸ hcont.aestronglyMeasurable.indicator (hS.prod MeasurableSet.univ)
  let shearEquiv : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃ᵐ
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun p ↦ (p.1, p.1 - p.2)
      invFun := fun p ↦ (p.1, p.1 - p.2)
      left_inv := fun ⟨x, y⟩ ↦ by simp
      right_inv := fun ⟨x, y⟩ ↦ by simp
      measurable_toFun := measurable_fst.prodMk (measurable_fst.sub measurable_snd)
      measurable_invFun := measurable_fst.prodMk (measurable_fst.sub measurable_snd) }
  have hshear_mp : MeasurePreserving shearEquiv (volume.prod volume) (volume.prod volume) := by
    refine ⟨shearEquiv.measurable, (Measure.prod_eq fun A B hA hB ↦ ?_).symm⟩
    rw [Measure.map_apply shearEquiv.measurable (hA.prod hB),
      Measure.prod_apply (shearEquiv.measurable (hA.prod hB))]
    have hslice : ∀ x : EuclideanSpace ℝ (Fin d),
        volume (Prod.mk x ⁻¹' (shearEquiv ⁻¹' (A ×ˢ B))) =
          A.indicator (fun _ ↦ volume B) x := fun x ↦ by
      by_cases hxA : x ∈ A
      · have hpre : Prod.mk x ⁻¹' (shearEquiv ⁻¹' (A ×ˢ B)) =
            (fun y : EuclideanSpace ℝ (Fin d) ↦ x - y) ⁻¹' B := by ext y; simp [shearEquiv, hxA]
        have hsub_eq : (fun y : EuclideanSpace ℝ (Fin d) ↦ x - y) =
            (fun z ↦ z + x) ∘ Neg.neg := by ext y; simp [sub_eq_add_neg, add_comm]
        rw [Set.indicator_of_mem hxA, hpre, hsub_eq, Set.preimage_comp,
          (Measure.measurePreserving_neg volume).measure_preimage
            ((measurable_add_const x hB).nullMeasurableSet),
          measure_preimage_add_right]
      · have hpre : Prod.mk x ⁻¹' (shearEquiv ⁻¹' (A ×ˢ B)) = ∅ := by ext y; simp [shearEquiv, hxA]
        rw [Set.indicator_of_notMem hxA, hpre, measure_empty]
    simp_rw [hslice]
    rw [lintegral_indicator hA, setLIntegral_const, mul_comm]
  have hr_shear_L2 : ∀ r ≤ l,
      MemLp (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        S.indicator (fun _ ↦ (1 : ℝ)) p.1 *
          ‖iteratedFDeriv ℝ r (𝓕⁻ g) (p.1 - p.2)‖) 2 (volume.prod volume) := fun r hr ↦ by
    have hf1 : MemLp (S.indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))) 2 volume :=
      memLp_indicator_const 2 hS.nullMeasurableSet (1 : ℝ) (Or.inr hS_fin.ne)
    have hf2 := (hfinv_deriv r hr).1
    have hprod_r : MemLp (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        S.indicator (fun _ ↦ (1 : ℝ)) q.1 •
          ‖iteratedFDeriv ℝ r (𝓕⁻ g) q.2‖) 2 (volume.prod volume) := by
      change eLpNorm _ 2 _ < ⊤
      rw [TauCeti.eLpNorm_prod_smul hf1.aestronglyMeasurable hf2.aestronglyMeasurable]
      exact ENNReal.mul_lt_top hf1 hf2
    exact hprod_r.comp_measurePreserving hshear_mp
  have hmaj_L2 : MemLp (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      S.indicator (fun _ ↦ (1 : ℝ)) p.1 *
        (2 ^ l * (Cχ + 1) *
          ∑ r ∈ Finset.range (l + 1), ‖iteratedFDeriv ℝ r (𝓕⁻ g) (p.1 - p.2)‖))
      2 (volume.prod volume) := by
    have hsum : MemLp (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ∑ r ∈ Finset.range (l + 1),
          S.indicator (fun _ ↦ (1 : ℝ)) p.1 *
            ‖iteratedFDeriv ℝ r (𝓕⁻ g) (p.1 - p.2)‖) 2 (volume.prod volume) :=
      memLp_finsetSum _ fun r hr ↦ hr_shear_L2 r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
    refine MemLp.ae_eq (.of_forall fun p ↦ ?_) (hsum.const_mul (2 ^ l * (Cχ + 1)))
    dsimp only
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hK_L2 : MemLp (Function.uncurry K) 2 (volume.prod volume) := by
    refine ((hr_shear_L2 0 (Nat.zero_le l)).const_mul (Cχ + 1)).mono' hK_meas
      (.of_forall fun ⟨x, y⟩ ↦ ?_)
    dsimp only [Function.uncurry, K]
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS, Set.indicator_of_mem hxS, one_mul, norm_mul,
        norm_iteratedFDeriv_zero]
      have hχ0 : ‖χ y‖ ≤ Cχ + 1 := by
        rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]; exact hcχ 0 (Nat.zero_le l) y
      exact (mul_le_mul_of_nonneg_left hχ0 (norm_nonneg _)).trans_eq (mul_comm _ _)
    · simp [hxS]
  have hK_deriv_meas : ∀ j : Fin d, AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        iteratedFDeriv ℝ l (K p.1) p.2 (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ)))
      (volume.prod volume) := fun j ↦ by
    let F_joint : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ :=
      fun p ↦ 𝓕⁻ g (p.1 - p.2) * χ p.2
    let inrL := ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
    have hcd_joint : ContDiff ℝ l F_joint :=
      (hfinv_cd.comp (contDiff_fst.sub contDiff_snd)).mul (hχ_cd_l.comp contDiff_snd)
    have hcont_joint : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        iteratedFDeriv ℝ l (fun z ↦ 𝓕⁻ g (p.1 - z) * χ z) p.2
          (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ))) := by
      have hval_eq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          iteratedFDeriv ℝ l (fun z ↦ 𝓕⁻ g (p.1 - z) * χ z) p.2
            (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ))) =
          fun p ↦ iteratedFDeriv ℝ l F_joint p
            (fun _ : Fin l ↦ inrL (EuclideanSpace.single j (1 : ℝ))) := by
        ext p
        have hcomp : (fun z ↦ 𝓕⁻ g (p.1 - z) * χ z) =
            (fun q ↦ F_joint (q + (p.1, 0))) ∘ inrL := by
          ext z; dsimp only [Function.comp_apply, F_joint, inrL, inr_apply]; simp
        have hcd_shift : ContDiff ℝ l (fun q ↦ F_joint (q + (p.1, 0))) :=
          hcd_joint.comp (contDiff_id.add contDiff_const)
        rw [hcomp, inrL.iteratedFDeriv_comp_right hcd_shift p.2 (le_refl (l : ℕ∞ω)),
          iteratedFDeriv_comp_add_right]
        have hp_eq : inrL p.2 + (p.1, 0) = p := by ext <;> simp [inrL]
        rw [hp_eq, ContinuousMultilinearMap.compContinuousLinearMap_apply]
      rw [hval_eq]
      exact (ContinuousMultilinearMap.apply ℝ _ ℂ _).continuous.comp
        (hcd_joint.continuous_iteratedFDeriv (le_refl (l : ℕ∞ω)))
    have heq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        iteratedFDeriv ℝ l (K p.1) p.2 (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ))) =
        (S ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))).indicator
          (fun p ↦ iteratedFDeriv ℝ l (fun z ↦ 𝓕⁻ g (p.1 - z) * χ z) p.2
            (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ))) := by
      ext ⟨x, y⟩
      by_cases hxS : x ∈ S
      · have hKx : K x = fun z ↦ 𝓕⁻ g (x - z) * χ z := funext fun z ↦ Set.indicator_of_mem hxS _
        simp [hxS, hKx]
      · have hKx : K x = 0 := funext fun z ↦ Set.indicator_of_notMem hxS _
        rw [Set.indicator_of_notMem (by simp [hxS]), hKx]; simp
    exact heq ▸ hcont_joint.aestronglyMeasurable.indicator (hS.prod MeasurableSet.univ)
  have hK_deriv_bdd : ∀ (j : Fin d) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      ‖iteratedFDeriv ℝ l (K p.1) p.2 (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ))‖ ≤
        S.indicator (fun _ ↦ (1 : ℝ)) p.1 *
          (2 ^ l * (Cχ + 1) *
            ∑ r ∈ Finset.range (l + 1), ‖iteratedFDeriv ℝ r (𝓕⁻ g) (p.1 - p.2)‖) := fun j p ↦ by
    refine ((iteratedFDeriv ℝ l (K p.1) p.2).le_opNorm _).trans ?_
    have hprod1 : ∏ _i : Fin l, ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
    rw [hprod1, mul_one]; exact hK_deriv_pt p.1 p.2
  have hK_deriv_L2 : ∀ j : Fin d,
      MemLp (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        iteratedFDeriv ℝ l (K p.1) p.2 (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ)))
        2 (volume.prod volume) := fun j ↦
    hmaj_L2.mono' (hK_deriv_meas j) (.of_forall (hK_deriv_bdd j))
  refine ⟨hK_L2, hK_cd, hK_supp, hK_deriv_L2, ?_⟩
  have h2piΛ_ge_one : 1 ≤ 2 * Real.pi * Λ := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (2 * Real.pi) * Λ := mul_le_mul (by linarith) hΛ zero_le_one (by linarith)
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hint_g_sq_nonneg : 0 ≤ ∫ η : EuclideanSpace ℝ (Fin d), ‖g η‖ ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hr_shear_int : ∀ r ≤ l,
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        S.indicator (fun _ ↦ (1 : ℝ)) p.1 ^ 2 *
          ‖iteratedFDeriv ℝ r (𝓕⁻ g) (p.1 - p.2)‖ ^ 2 ∂(volume.prod volume) ≤
        (volume.real S + 1) * ((d : ℝ) ^ (2 * l) * (2 * Real.pi) ^ (2 * l)) * V₁ *
          Λ ^ (2 * l + d) * M₀ ^ 4 := fun r hr ↦ by
    have hmp_int : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        S.indicator (fun _ ↦ (1 : ℝ)) p.1 ^ 2 *
          ‖iteratedFDeriv ℝ r (𝓕⁻ g) (p.1 - p.2)‖ ^ 2 ∂(volume.prod volume)) =
        ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          S.indicator (fun _ ↦ (1 : ℝ)) q.1 ^ 2 *
            ‖iteratedFDeriv ℝ r (𝓕⁻ g) q.2‖ ^ 2 ∂(volume.prod volume) :=
      hshear_mp.integral_comp' (f := shearEquiv) fun q ↦
        S.indicator (fun _ ↦ (1 : ℝ)) q.1 ^ 2 * ‖iteratedFDeriv ℝ r (𝓕⁻ g) q.2‖ ^ 2
    have hprod_mul := integral_prod_mul
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (fun x : EuclideanSpace ℝ (Fin d) ↦ S.indicator (fun _ ↦ (1 : ℝ)) x ^ 2)
      (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖iteratedFDeriv ℝ r (𝓕⁻ g) w‖ ^ 2)
    rw [hmp_int, hprod_mul]
    have hx_int : (∫ x : EuclideanSpace ℝ (Fin d),
        S.indicator (fun _ ↦ (1 : ℝ)) x ^ 2) = volume.real S := by
      have hsq_ind : (fun x : EuclideanSpace ℝ (Fin d) ↦
          S.indicator (fun _ ↦ (1 : ℝ)) x ^ 2) = S.indicator (fun _ ↦ (1 : ℝ)) := by
        ext x; by_cases hx : x ∈ S <;> simp [hx]
      rw [hsq_ind, integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]
    rw [hx_int]
    have hy_le : (∫ w : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ r (𝓕⁻ g) w‖ ^ 2) ≤
        ((d : ℝ) ^ (2 * l) * (2 * Real.pi) ^ (2 * l)) * V₁ * Λ ^ (2 * l + d) * M₀ ^ 4 := by
      have hd_pow : (d : ℝ) ^ (2 * r) ≤ (d : ℝ) ^ (2 * l) :=
        pow_le_pow_right₀ hd_ge_one (by omega)
      have h2pi_pow : (2 * Real.pi * Λ) ^ (2 * r) ≤ (2 * Real.pi * Λ) ^ (2 * l) :=
        pow_le_pow_right₀ h2piΛ_ge_one (by omega)
      have hprod_pow : (d : ℝ) ^ (2 * r) * (2 * Real.pi * Λ) ^ (2 * r) ≤
          (d : ℝ) ^ (2 * l) * (2 * Real.pi * Λ) ^ (2 * l) :=
        mul_le_mul hd_pow h2pi_pow (pow_nonneg (le_trans zero_le_one h2piΛ_ge_one) _)
          (pow_nonneg (le_trans zero_le_one hd_ge_one) _)
      have hprod_pos : 0 ≤ (d : ℝ) ^ (2 * l) * (2 * Real.pi * Λ) ^ (2 * l) :=
        mul_nonneg (pow_nonneg (le_trans zero_le_one hd_ge_one) _)
          (pow_nonneg (le_trans zero_le_one h2piΛ_ge_one) _)
      have hstep2 := mul_le_mul hprod_pow hg_sq_int hint_g_sq_nonneg hprod_pos
      refine ((hfinv_deriv r hr).2.trans hstep2).trans_eq ?_
      rw [mul_pow, pow_add]; ring
    have hrhs_pos : 0 ≤ ((d : ℝ) ^ (2 * l) * (2 * Real.pi) ^ (2 * l)) * V₁ *
        Λ ^ (2 * l + d) * M₀ ^ 4 :=
      mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (pow_nonneg (le_trans zero_le_one hd_ge_one) _)
          (pow_nonneg Real.two_pi_pos.le _))
        hV₁_pos.le) (pow_nonneg hΛ_pos.le _)) (pow_nonneg hM₀ _)
    have hvol_le : volume.real S ≤ volume.real S + 1 := le_add_of_nonneg_right zero_le_one
    have hvol_pos : 0 ≤ volume.real S + 1 := add_nonneg measureReal_nonneg zero_le_one
    exact (mul_le_mul hvol_le hy_le (integral_nonneg fun _ ↦ sq_nonneg _) hvol_pos).trans_eq
      (by ring)
  have hmaj_sq_int : ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (S.indicator (fun _ ↦ (1 : ℝ)) p.1 *
        (2 ^ l * (Cχ + 1) *
          ∑ r ∈ Finset.range (l + 1), ‖iteratedFDeriv ℝ r (𝓕⁻ g) (p.1 - p.2)‖)) ^ 2
        ∂(volume.prod volume) ≤
      (2 ^ l * (Cχ + 1) * (l + 1 : ℝ)) ^ 2 *
        ((volume.real S + 1) * ((d : ℝ) ^ (2 * l) * (2 * Real.pi) ^ (2 * l)) * V₁ *
          Λ ^ (2 * l + d) * M₀ ^ 4) := by
    have hpt_cs : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (S.indicator (fun _ ↦ (1 : ℝ)) p.1 *
          (2 ^ l * (Cχ + 1) *
            ∑ r ∈ Finset.range (l + 1), ‖iteratedFDeriv ℝ r (𝓕⁻ g) (p.1 - p.2)‖)) ^ 2 ≤
        (2 ^ l * (Cχ + 1)) ^ 2 * (l + 1 : ℝ) *
          ∑ r ∈ Finset.range (l + 1),
            S.indicator (fun _ ↦ (1 : ℝ)) p.1 ^ 2 *
              ‖iteratedFDeriv ℝ r (𝓕⁻ g) (p.1 - p.2)‖ ^ 2 := fun p ↦ by
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (l + 1))
        (f := fun r ↦ ‖iteratedFDeriv ℝ r (𝓕⁻ g) (p.1 - p.2)‖)
      rw [Finset.card_range, Nat.cast_add, Nat.cast_one] at hcs
      have h1 : (S.indicator (fun _ ↦ (1 : ℝ)) p.1 *
          (2 ^ l * (Cχ + 1) *
            ∑ r ∈ Finset.range (l + 1), ‖iteratedFDeriv ℝ r (𝓕⁻ g) (p.1 - p.2)‖)) ^ 2 =
          S.indicator (fun _ ↦ (1 : ℝ)) p.1 ^ 2 * (2 ^ l * (Cχ + 1)) ^ 2 *
            (∑ r ∈ Finset.range (l + 1), ‖iteratedFDeriv ℝ r (𝓕⁻ g) (p.1 - p.2)‖) ^ 2 := by ring
      rw [h1]
      refine (mul_le_mul_of_nonneg_left hcs (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    have hr_int : ∀ r ∈ Finset.range (l + 1), Integrable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          S.indicator (fun _ ↦ (1 : ℝ)) p.1 ^ 2 *
            ‖iteratedFDeriv ℝ r (𝓕⁻ g) (p.1 - p.2)‖ ^ 2) (volume.prod volume) := fun r hr ↦ by
      have hmem := hr_shear_L2 r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
      exact ((memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem).congr
        (.of_forall fun p ↦ by dsimp only; ring)
    have hint1 := integral_mono ((memLp_two_iff_integrable_sq hmaj_L2.aestronglyMeasurable).mp
      hmaj_L2) ((integrable_finsetSum _ hr_int).const_mul _) hpt_cs
    rw [integral_const_mul, integral_finsetSum _ hr_int] at hint1
    have hcoef_pos : 0 ≤ (2 ^ l * (Cχ + 1)) ^ 2 * (l + 1 : ℝ) :=
      mul_nonneg (sq_nonneg _) (by positivity)
    refine hint1.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr ↦
      hr_shear_int r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))) hcoef_pos).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  have hj_int : ∀ j : Fin d,
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖iteratedFDeriv ℝ l (K p.1) p.2 (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ))‖ ^ 2
        ∂(volume.prod volume) ≤
      (2 ^ l * (Cχ + 1) * (l + 1 : ℝ)) ^ 2 *
        ((volume.real S + 1) * ((d : ℝ) ^ (2 * l) * (2 * Real.pi) ^ (2 * l)) * V₁ *
          Λ ^ (2 * l + d) * M₀ ^ 4) := fun j ↦
    (integral_mono
      ((memLp_two_iff_integrable_sq_norm (hK_deriv_meas j)).mp (hK_deriv_L2 j))
      ((memLp_two_iff_integrable_sq hmaj_L2.aestronglyMeasurable).mp hmaj_L2) fun p ↦
        pow_le_pow_left₀ (norm_nonneg _) (hK_deriv_bdd j p) 2).trans hmaj_sq_int
  have hM_sq : (E_const * Λ ^ ((l : ℝ) + (d : ℝ) / 2) * M₀ ^ 2) ^ 2 =
      (d : ℝ) * ((2 ^ l * (Cχ + 1) * (l + 1 : ℝ)) ^ 2 *
        ((volume.real S + 1) * ((d : ℝ) ^ (2 * l) * (2 * Real.pi) ^ (2 * l)) * V₁ *
          Λ ^ (2 * l + d) * M₀ ^ 4)) := by
    dsimp only [E_const]
    have hrad_pos : 0 ≤ (d : ℝ) * (volume.real S + 1) *
        ((d : ℝ) ^ (2 * l) * (2 * Real.pi) ^ (2 * l)) * V₁ :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg d)
        (add_nonneg measureReal_nonneg zero_le_one))
        (mul_nonneg (pow_nonneg (Nat.cast_nonneg d) _) (pow_nonneg Real.two_pi_pos.le _)))
        hV₁_pos.le
    have hsqrt_sq : Real.sqrt ((d : ℝ) * (volume.real S + 1) *
        ((d : ℝ) ^ (2 * l) * (2 * Real.pi) ^ (2 * l)) * V₁) ^ 2 =
        (d : ℝ) * (volume.real S + 1) *
          ((d : ℝ) ^ (2 * l) * (2 * Real.pi) ^ (2 * l)) * V₁ :=
      Real.sq_sqrt hrad_pos
    have hΛ_pow : (Λ ^ ((l : ℝ) + (d : ℝ) / 2)) ^ 2 = Λ ^ (2 * l + d) := by
      rw [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hΛ_pos.le]
      rw [show ((l : ℝ) + (d : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((2 * l + d : ℕ) : ℝ) by
        push_cast; ring, Real.rpow_natCast]
    have hring : ((2 ^ l * (Cχ + 1) * (l + 1 : ℝ) *
        Real.sqrt ((d : ℝ) * (volume.real S + 1) *
          ((d : ℝ) ^ (2 * l) * (2 * Real.pi) ^ (2 * l)) * V₁)) *
        Λ ^ ((l : ℝ) + (d : ℝ) / 2) * M₀ ^ 2) ^ 2 =
        (2 ^ l * (Cχ + 1) * (l + 1 : ℝ)) ^ 2 *
          Real.sqrt ((d : ℝ) * (volume.real S + 1) *
            ((d : ℝ) ^ (2 * l) * (2 * Real.pi) ^ (2 * l)) * V₁) ^ 2 *
          (Λ ^ ((l : ℝ) + (d : ℝ) / 2)) ^ 2 * (M₀ ^ 2) ^ 2 := by ring
    rw [hring, hsqrt_sq, hΛ_pow]; ring
  rw [hM_sq]
  exact (Finset.sum_le_sum fun j _ ↦ hj_int j).trans_eq (by simp [nsmul_eq_mul])

/-- Helper identifying $\mathbf{1}_S \circ T_g \circ \mathbf{1}_S$ with a Hilbert–Schmidt integral
operator composed with $\mathbf{1}_S$. -/
private theorem indicatorMulCLM_fourierMultiplierCLM_eq_hilbertSchmidtIntegralCLM
    {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hS_fin : volume S < ⊤)
    {χ : EuclideanSpace ℝ (Fin d) → ℂ} (hχ_one : ∀ y ∈ S, χ y = 1)
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg_top : MemLp g ∞ volume) (hg_int : Integrable g volume)
    (hK_L2 : MemLp (Function.uncurry (fun x y : EuclideanSpace ℝ (Fin d) ↦
      S.indicator (fun x' ↦ 𝓕⁻ g (x' - y) * χ y) x)) 2 (volume.prod volume)) :
    indicatorMulCLM (F := ℂ) S hS ∘L fourierMultiplierCLM ℂ (hg_top.toLp g) ∘L
        indicatorMulCLM (F := ℂ) S hS =
      hilbertSchmidtIntegralCLM (hK_L2.toLp (Function.uncurry
        (fun x y : EuclideanSpace ℝ (Fin d) ↦ S.indicator (fun x' ↦ 𝓕⁻ g (x' - y) * χ y) x))) ∘L
      multiplicationOperator (E := ℂ)
        (Complex.ofRealCLM.compLp (TauCeti.linftyIndicator volume S hS)) := by
  ext1 u
  let v := indicatorMulCLM (F := ℂ) S hS u
  have hv_eq : multiplicationOperator (E := ℂ)
      (Complex.ofRealCLM.compLp (TauCeti.linftyIndicator volume S hS)) u = v := by
    rw [← indicatorMulCLM_def S hS]
  have hv_int : Integrable (v : EuclideanSpace ℝ (Fin d) → ℂ) volume := by
    have hv_ind : (v : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] S.indicator u :=
      coeFn_indicatorMulCLM hS u
    have hu_on : IntegrableOn (u : EuclideanSpace ℝ (Fin d) → ℂ) S volume :=
      integrableOn_Lp_of_measure_ne_top u fact_one_le_two_ennreal.elim hS_fin.ne
    exact (hu_on.integrable_indicator hS).congr hv_ind.symm
  refine Lp.ext ?_
  filter_upwards [coeFn_indicatorMulCLM hS (fourierMultiplierCLM ℂ (hg_top.toLp g) v),
    coeFn_fourierMultiplierCLM_of_integrable hg_top hg_int v hv_int,
    coeFn_hilbertSchmidtIntegralCLM (hK_L2.toLp (Function.uncurry
      (fun x y : EuclideanSpace ℝ (Fin d) ↦ S.indicator (fun x' ↦ 𝓕⁻ g (x' - y) * χ y) x))) v,
    Measure.ae_ae_of_ae_prod hK_L2.coeFn_toLp] with x hx1 hx2 hhs hK_ae
  change ((indicatorMulCLM S hS) ((fourierMultiplierCLM ℂ (hg_top.toLp g)) v) :
    EuclideanSpace ℝ (Fin d) → ℂ) x =
    ((hilbertSchmidtIntegralCLM _) (multiplicationOperator _ u) :
      EuclideanSpace ℝ (Fin d) → ℂ) x
  rw [hv_eq, hx1, hhs]
  have hv_ae := coeFn_indicatorMulCLM hS u
  by_cases hxS : x ∈ S
  · rw [Set.indicator_of_mem hxS, hx2]
    refine integral_congr_ae ((hv_ae.and hK_ae).mono fun y ⟨hy, hKy⟩ ↦ ?_)
    dsimp only; rw [hKy]; dsimp only [Function.uncurry]; rw [Set.indicator_of_mem hxS]
    have hv_y : (v : EuclideanSpace ℝ (Fin d) → ℂ) y = S.indicator u y := hy
    rw [hv_y]
    by_cases hyS : y ∈ S <;> simp [hyS, hχ_one]
  · rw [Set.indicator_of_notMem hxS]; symm
    refine integral_eq_zero_of_ae (hK_ae.mono fun y hKy ↦ ?_)
    dsimp only; rw [hKy]; simp [Function.uncurry, hxS]

/-- Helper identifying the band-limited Gram operator $T_0 T_0^\dagger$ with
$\mathbf{1}_S \circ T_g \circ \mathbf{1}_S$. -/
private theorem gram_eq_indicatorMulCLM_fourierMultiplierCLM
    {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    {Λ M₀ : ℝ} (m₀ : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hm₀_supp : ∀ᵐ η ∂volume, η ∉ ball (0 : EuclideanSpace ℝ (Fin d)) Λ → m₀ η = 0)
    (hm₀_bdd : ∀ᵐ η ∂volume, ‖m₀ η‖ ≤ M₀)
    {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg_def : g = (ball (0 : EuclideanSpace ℝ (Fin d)) Λ).indicator
      (fun η ↦ ((min (‖m₀ η‖ ^ 2) (M₀ ^ 2) : ℝ) : ℂ)))
    (hg_top : MemLp g ∞ volume) :
    (indicatorMulCLM (F := ℂ) S hS ∘L fourierMultiplierCLM ℂ m₀) ∘L
        (indicatorMulCLM (F := ℂ) S hS ∘L fourierMultiplierCLM ℂ m₀)† =
      indicatorMulCLM (F := ℂ) S hS ∘L
        fourierMultiplierCLM ℂ (hg_top.toLp g) ∘L indicatorMulCLM (F := ℂ) S hS := by
  have hg_ae : ((m₀ • star m₀ : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
      EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] g := by
    filter_upwards [coeFn_lpSMul (r := ∞) m₀ (star m₀), Lp.coeFn_star m₀, hm₀_supp, hm₀_bdd]
      with η hsmul hstar hsupp hbdd
    rw [hsmul, Pi.smul_apply', hstar, Pi.star_apply, RCLike.star_def, smul_eq_mul,
      Complex.mul_conj', ← Complex.ofReal_pow, hg_def]
    by_cases hη : η ∈ ball 0 Λ
    · rw [Set.indicator_of_mem hη, min_eq_left (pow_le_pow_left₀ (norm_nonneg _) hbdd 2)]
    · simp [hη, hsupp hη]
  have hg_toLp_eq : hg_top.toLp g = (m₀ • star m₀ : Lp ℂ ∞ _) :=
    Lp.ext (hg_top.coeFn_toLp.trans hg_ae.symm)
  rw [adjoint_comp, adjoint_indicatorMulCLM hS, adjoint_fourierMultiplierCLM, ← comp_assoc,
    comp_assoc (indicatorMulCLM S hS), fourierMultiplierCLM_compL_fourierMultiplierCLM,
    hg_toLp_eq, comp_assoc]

/-- **Single band-limited shell singular-value bound** ($d \ge 1$, $l \in \mathbb{N}$): for every
bounded measurable set $S \subseteq \mathbb{R}^d$, there exists $C_{S, l} > 0$ such that for every
$\Lambda \ge 1$, every $M_0 \ge 0$, every $m_0 \in L^\infty(\mathbb{R}^d)$ vanishing a.e. outside
`ball 0 Λ` with $\|m_0(\eta)\| \le M_0$ a.e., and every $k \ge 1$,
$$s_k(\mathbf{1}_S \circ T_{m_0}) \le
  C_{S, l} M_0 \Lambda^{l / 2 + d / 4} ((k + 1 : \mathbb{N}) : \mathbb{R})^{-(1 / 4 + l / (2d))}.$$
-/
theorem exists_singularValue_indicator_fourierMultiplierCLM_shell_le
    {d : ℕ} (hd : 1 ≤ d) (l : ℕ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hS_bdd : Bornology.IsBounded S) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Λ M₀ : ℝ}, 1 ≤ Λ → 0 ≤ M₀ →
      ∀ m₀ : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (∀ᵐ η ∂volume, η ∉ ball (0 : EuclideanSpace ℝ (Fin d)) Λ → m₀ η = 0) →
      (∀ᵐ η ∂volume, ‖m₀ η‖ ≤ M₀) →
      ∀ {k : ℕ}, 1 ≤ k →
      ((indicatorMulCLM (F := ℂ) S hS ∘L fourierMultiplierCLM ℂ m₀).singularValue k : ℝ) ≤
        C * M₀ * Λ ^ ((l : ℝ) / 2 + (d : ℝ) / 4) *
          ((k + 1 : ℕ) : ℝ) ^ (-((1 / 4 : ℝ) + (l : ℝ) / (2 * (d : ℝ)))) := by
  obtain ⟨R₀, hR₀_sub⟩ := hS_bdd.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  let R_S : ℝ := 4 * max R₀ 1
  have hRS_pos : 0 < R_S := by
    have : (0 : ℝ) < max R₀ 1 := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
    linarith
  have hS_sub_cube : S ⊆ euclideanCube 0 (R_S / 2) := fun y hy ↦ by
    have hyb : ‖y‖ < max R₀ 1 := (mem_ball_zero_iff.mp (hR₀_sub hy)).trans_le (le_max_left R₀ 1)
    rw [mem_euclideanCube]; intro i; rw [PiLp.zero_apply, sub_zero]
    have hi : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
    linarith
  let χ : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦ torusCubeCutoffSchwartz d (R_S⁻¹ • y)
  have hχ_cd_n : ∀ i : ℕ, ContDiff ℝ i χ := fun i ↦
    ((torusCubeCutoffSchwartz d).smooth i).comp (contDiff_const_smul R_S⁻¹)
  have hχ_one : ∀ y ∈ S, χ y = 1 := fun y hy ↦ by
    refine torusCubeCutoffSchwartz_eq_one ?_
    rw [mem_euclideanCube]; intro i
    have hi := mem_euclideanCube.mp (hS_sub_cube hy) i
    rw [PiLp.zero_apply, sub_zero] at hi ⊢
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hRS_pos, inv_mul_le_iff₀ hRS_pos]
    linarith
  have hχ_zero : ∀ y ∉ euclideanCube 0 (3 * R_S / 4), χ y = 0 := fun y hy ↦ by
    refine torusCubeCutoffSchwartz_eq_zero_of_notMem fun hmem ↦ hy ?_
    rw [mem_euclideanCube] at hmem ⊢; intro i; have hi := hmem i
    rw [PiLp.zero_apply, sub_zero, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv,
      abs_of_pos hRS_pos, inv_mul_le_iff₀ hRS_pos] at hi
    rw [PiLp.zero_apply, sub_zero]; linarith
  have hχ_tsupp : tsupport χ ⊆ openCube d R_S := by
    refine (closure_minimal (t := euclideanCube 0 (3 * R_S / 4)) (fun y hy ↦ ?_)
      (isClosed_euclideanCube 0 _)).trans fun y hy ↦ ?_
    · by_contra hnot; exact hy (hχ_zero y hnot)
    · rw [mem_openCube]; intro i; have hi := mem_euclideanCube.mp hy i
      rw [PiLp.zero_apply, sub_zero] at hi; linarith
  have hχ_hc : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_euclideanCube 0 (3 * R_S / 4))
      fun y hy ↦ by by_contra hnot; exact hy (hχ_zero y hnot)
  choose cχ hcχ using fun i : ℕ ↦
    ((hχ_cd_n i).continuous_iteratedFDeriv (le_refl (i : ℕ∞ω))).bounded_above_of_compact_support
      (hχ_hc.iteratedFDeriv i)
  let Cχ : ℝ := ∑ i ∈ Finset.range (l + 1), cχ i
  have hcχ_nonneg : ∀ i : ℕ, 0 ≤ cχ i := fun i ↦ (norm_nonneg _).trans (hcχ i 0)
  have hcχ_le : ∀ i ≤ l, ∀ y, ‖iteratedFDeriv ℝ i χ y‖ ≤ Cχ + 1 := fun i hi y ↦
    (hcχ i y).trans ((Finset.single_le_sum (fun j _ ↦ hcχ_nonneg j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans (by linarith))
  have hS_fin : volume S < ⊤ :=
    (measure_mono hS_sub_cube).trans_lt (volume_euclideanCube_lt_top 0 (R_S / 2))
  let V₁ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hV₁_pos : 0 < V₁ :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  let E_const : ℝ := (2 ^ l * (Cχ + 1) * (l + 1 : ℝ)) *
    Real.sqrt ((d : ℝ) * (volume.real S + 1) * ((d : ℝ) ^ (2 * l) * (2 * Real.pi) ^ (2 * l)) * V₁)
  have hE_const_nonneg : 0 ≤ E_const :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two l)
      (add_nonneg (Finset.sum_nonneg fun j _ ↦ hcχ_nonneg j) zero_le_one))
      (add_nonneg (Nat.cast_nonneg l) zero_le_one)) (Real.sqrt_nonneg _)
  have hgram_pref_nonneg : 0 ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) + (l : ℝ) / (d : ℝ)) *
      (4 * R_S / Real.pi) ^ l :=
    mul_nonneg (Real.rpow_nonneg zero_le_two _)
      (pow_nonneg (div_nonneg (by linarith) Real.pi_pos.le) l)
  let C_gram : ℝ := (2 : ℝ) ^ ((1 / 2 : ℝ) + (l : ℝ) / (d : ℝ)) *
    (4 * R_S / Real.pi) ^ l * E_const + 1
  have hC_gram_pos : 0 < C_gram :=
    add_pos_of_nonneg_of_pos (mul_nonneg hgram_pref_nonneg hE_const_nonneg) zero_lt_one
  refine ⟨Real.sqrt C_gram, Real.sqrt_pos.mpr hC_gram_pos,
    fun {Λ M₀} hΛ hM₀ m₀ hm₀_supp hm₀_bdd {k} hk ↦ ?_⟩
  have hΛ_pos : 0 < Λ := zero_lt_one.trans_le hΛ
  let T₀ := indicatorMulCLM (F := ℂ) S hS ∘L fourierMultiplierCLM ℂ m₀
  let g : EuclideanSpace ℝ (Fin d) → ℂ :=
    (ball (0 : EuclideanSpace ℝ (Fin d)) Λ).indicator
      (fun η ↦ ((min (‖m₀ η‖ ^ 2) (M₀ ^ 2) : ℝ) : ℂ))
  have hg_meas : AEStronglyMeasurable g volume :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (((Lp.aestronglyMeasurable m₀).norm.pow 2).inf aestronglyMeasurable_const)).indicator
      measurableSet_ball
  have hg_supp : ∀ η : EuclideanSpace ℝ (Fin d), η ∉ ball 0 Λ → g η = 0 :=
    fun η hη ↦ Set.indicator_of_notMem hη _
  have hg_bdd : ∀ η : EuclideanSpace ℝ (Fin d), ‖g η‖ ≤ M₀ ^ 2 := fun η ↦ by
    change ‖(ball (0 : EuclideanSpace ℝ (Fin d)) Λ).indicator
      (fun η' ↦ ((min (‖m₀ η'‖ ^ 2) (M₀ ^ 2) : ℝ) : ℂ)) η‖ ≤ M₀ ^ 2
    by_cases hη : η ∈ ball 0 Λ
    · rw [Set.indicator_of_mem hη, Complex.norm_real,
        Real.norm_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
      exact min_le_right _ _
    · simp [hη, sq_nonneg M₀]
  have hg_top : MemLp g ∞ volume := memLp_top_of_bound hg_meas (M₀ ^ 2) (.of_forall hg_bdd)
  have hg_int : Integrable g volume := by
    have hmaj : Integrable
        ((ball (0 : EuclideanSpace ℝ (Fin d)) Λ).indicator (fun _ ↦ M₀ ^ 2)) volume :=
      (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
    refine hmaj.mono' hg_meas (.of_forall fun η ↦ ?_)
    by_cases hη : η ∈ ball 0 Λ
    · rw [Set.indicator_of_mem hη]; exact hg_bdd η
    · simp [g, hη]
  have hg_sq_int : (∫ η : EuclideanSpace ℝ (Fin d), ‖g η‖ ^ 2) ≤ V₁ * Λ ^ d * M₀ ^ 4 := by
    have hball_vol : volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) Λ) = Λ ^ d * V₁ := by
      rw [Measure.addHaar_real_ball_of_pos volume 0 hΛ_pos, finrank_euclideanSpace_fin]
    have hconst_int : Integrable
        ((ball (0 : EuclideanSpace ℝ (Fin d)) Λ).indicator (fun _ ↦ M₀ ^ 4)) volume :=
      (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
    have hmaj2 : MemLp
        ((ball (0 : EuclideanSpace ℝ (Fin d)) Λ).indicator (fun _ ↦ M₀ ^ 2)) 2 volume :=
      memLp_indicator_const 2 measurableSet_ball.nullMeasurableSet (M₀ ^ 2)
        (Or.inr measure_ball_lt_top.ne)
    have hg_L2 : MemLp g 2 volume :=
      hmaj2.mono' hg_meas (.of_forall fun η ↦ by
        by_cases hη : η ∈ ball 0 Λ
        · rw [Set.indicator_of_mem hη]; exact hg_bdd η
        · simp [g, hη])
    refine (integral_mono ((memLp_two_iff_integrable_sq_norm hg_meas).mp hg_L2) hconst_int
      fun η ↦ ?_).trans_eq ?_
    · by_cases hη : η ∈ ball 0 Λ
      · rw [Set.indicator_of_mem hη]
        exact (pow_le_pow_left₀ (norm_nonneg _) (hg_bdd η) 2).trans_eq (by ring)
      · simp [g, hη]
    · rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, hball_vol]; ring
  obtain ⟨hfinv_cd, hfinv_deriv⟩ :=
    contDiff_and_integral_norm_iteratedFDeriv_fourierInv_sq_le l hΛ_pos hg_meas hg_supp hg_bdd
  obtain ⟨hK_L2, hK_cd, hK_supp, hK_deriv_L2, hK_energy⟩ :=
    kernel_sobolev_energy_bound hd l hS hS_fin hχ_cd_n hχ_tsupp hcχ_le hV₁_pos
      hΛ hM₀ hg_int hg_sq_int hfinv_cd hfinv_deriv
  let a_S : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    Complex.ofRealCLM.compLp (TauCeti.linftyIndicator volume S hS)
  have hnorm_aS : ‖a_S‖ ≤ 1 := by
    refine Lp.norm_top_le_of_ae_bound zero_le_one ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (TauCeti.linftyIndicator volume S hS),
      TauCeti.coeFn_linftyIndicator (μ := volume) hS] with x h1 h2
    rw [h1, Complex.ofRealCLM_apply, h2]; by_cases hx : x ∈ S <;> simp [hx]
  have hgram_hs : T₀ ∘L T₀† =
      hilbertSchmidtIntegralCLM (hK_L2.toLp (Function.uncurry
        (fun x y : EuclideanSpace ℝ (Fin d) ↦ S.indicator (fun x' ↦ 𝓕⁻ g (x' - y) * χ y) x))) ∘L
      multiplicationOperator (E := ℂ) a_S :=
    (gram_eq_indicatorMulCLM_fourierMultiplierCLM hS m₀ hm₀_supp hm₀_bdd rfl hg_top).trans
      (indicatorMulCLM_fourierMultiplierCLM_eq_hilbertSchmidtIntegralCLM hS hS_fin hχ_one
        hg_top hg_int hK_L2)
  let M_energy : ℝ := E_const * Λ ^ ((l : ℝ) + (d : ℝ) / 2) * M₀ ^ 2
  have hM_energy_nonneg : 0 ≤ M_energy :=
    mul_nonneg (mul_nonneg hE_const_nonneg (Real.rpow_nonneg hΛ_pos.le _)) (sq_nonneg M₀)
  have hsv_gram := singularValue_hilbertSchmidtIntegralCLM_comp_mul_le_of_sobolev hd hRS_pos l
    hK_L2 (.of_forall hK_cd) (.of_forall hK_supp) hK_deriv_L2 hM_energy_nonneg hK_energy a_S hk
  rw [← hgram_hs, singularValue_self_comp_adjoint, NNReal.coe_pow] at hsv_gram
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hsv_sq : (T₀.singularValue k : ℝ) ^ 2 ≤
      (Real.sqrt C_gram * M₀ * Λ ^ ((l : ℝ) / 2 + (d : ℝ) / 4) *
        ((k + 1 : ℕ) : ℝ) ^ (-((1 / 4 : ℝ) + (l : ℝ) / (2 * (d : ℝ))))) ^ 2 := by
    have ha_le : (2 : ℝ) ^ ((1 / 2 : ℝ) + (l : ℝ) / (d : ℝ)) * (4 * R_S / Real.pi) ^ l *
        ‖a_S‖ * M_energy * ((k + 1 : ℕ) : ℝ) ^ (-((1 / 2 : ℝ) + (l : ℝ) / (d : ℝ))) ≤
        C_gram * M₀ ^ 2 * Λ ^ ((l : ℝ) + (d : ℝ) / 2) *
          ((k + 1 : ℕ) : ℝ) ^ (-((1 / 2 : ℝ) + (l : ℝ) / (d : ℝ))) := by
      have h1 : (2 : ℝ) ^ ((1 / 2 : ℝ) + (l : ℝ) / (d : ℝ)) * (4 * R_S / Real.pi) ^ l *
          ‖a_S‖ * E_const ≤ C_gram := by
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_aS hgram_pref_nonneg)
          hE_const_nonneg).trans ?_
        rw [mul_one]; exact le_add_of_nonneg_right zero_le_one
      have htail_pos : 0 ≤ M₀ ^ 2 * Λ ^ ((l : ℝ) + (d : ℝ) / 2) *
          ((k + 1 : ℕ) : ℝ) ^ (-((1 / 2 : ℝ) + (l : ℝ) / (d : ℝ))) :=
        mul_nonneg (mul_nonneg (sq_nonneg M₀) (Real.rpow_nonneg hΛ_pos.le _))
          (Real.rpow_nonneg hk1_pos.le _)
      have h2 := mul_le_mul_of_nonneg_right h1 htail_pos
      have heq1 : (2 : ℝ) ^ ((1 / 2 : ℝ) + (l : ℝ) / (d : ℝ)) * (4 * R_S / Real.pi) ^ l *
          ‖a_S‖ * M_energy * ((k + 1 : ℕ) : ℝ) ^ (-((1 / 2 : ℝ) + (l : ℝ) / (d : ℝ))) =
          ((2 : ℝ) ^ ((1 / 2 : ℝ) + (l : ℝ) / (d : ℝ)) * (4 * R_S / Real.pi) ^ l *
            ‖a_S‖ * E_const) *
            (M₀ ^ 2 * Λ ^ ((l : ℝ) + (d : ℝ) / 2) *
              ((k + 1 : ℕ) : ℝ) ^ (-((1 / 2 : ℝ) + (l : ℝ) / (d : ℝ)))) := by
        dsimp only [M_energy]; ring
      have heq2 : C_gram * (M₀ ^ 2 * Λ ^ ((l : ℝ) + (d : ℝ) / 2) *
          ((k + 1 : ℕ) : ℝ) ^ (-((1 / 2 : ℝ) + (l : ℝ) / (d : ℝ)))) =
          C_gram * M₀ ^ 2 * Λ ^ ((l : ℝ) + (d : ℝ) / 2) *
            ((k + 1 : ℕ) : ℝ) ^ (-((1 / 2 : ℝ) + (l : ℝ) / (d : ℝ))) := by ring
      rw [heq1, ← heq2]; exact h2
    refine (hsv_gram.trans ha_le).trans_eq ?_
    have hΛ_sq : (Λ ^ ((l : ℝ) / 2 + (d : ℝ) / 4)) ^ 2 = Λ ^ ((l : ℝ) + (d : ℝ) / 2) := by
      rw [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hΛ_pos.le]; congr 1; push_cast; ring
    have hk_sq : (((k + 1 : ℕ) : ℝ) ^ (-((1 / 4 : ℝ) + (l : ℝ) / (2 * (d : ℝ))))) ^ 2 =
        ((k + 1 : ℕ) : ℝ) ^ (-((1 / 2 : ℝ) + (l : ℝ) / (d : ℝ))) := by
      rw [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hk1_pos.le]; congr 1; push_cast; ring
    have hring : (Real.sqrt C_gram * M₀ * Λ ^ ((l : ℝ) / 2 + (d : ℝ) / 4) *
        ((k + 1 : ℕ) : ℝ) ^ (-((1 / 4 : ℝ) + (l : ℝ) / (2 * (d : ℝ))))) ^ 2 =
        (Real.sqrt C_gram) ^ 2 * M₀ ^ 2 * (Λ ^ ((l : ℝ) / 2 + (d : ℝ) / 4)) ^ 2 *
          (((k + 1 : ℕ) : ℝ) ^ (-((1 / 4 : ℝ) + (l : ℝ) / (2 * (d : ℝ))))) ^ 2 := by ring
    rw [hring, Real.sq_sqrt hC_gram_pos.le, hΛ_sq, hk_sq]
  have hrhs_nonneg : 0 ≤ Real.sqrt C_gram * M₀ * Λ ^ ((l : ℝ) / 2 + (d : ℝ) / 4) *
      ((k + 1 : ℕ) : ℝ) ^ (-((1 / 4 : ℝ) + (l : ℝ) / (2 * (d : ℝ)))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hM₀) (Real.rpow_nonneg hΛ_pos.le _))
      (Real.rpow_nonneg hk1_pos.le _)
  exact le_of_sq_le_sq hsv_sq hrhs_nonneg

end BandLimitedShell


end MeasureTheory.Lp

end
