/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.AsymptoticVolume
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem

import PaperLib.Geometry.Riemannian.SaloffCoste.DistanceCutoff
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Divergence Maximum Principles on Complete Noncompact Riemannian Manifolds

Develops the Alías–Caminha–Nascimento divergence maximum principles on complete boundaryless
smooth Riemannian manifolds `(M, g)`:

1. **Convergence to zero at infinity** (`TauCeti.Manifold.ConvergesToZeroAtInfinity`):
   basepoint-independent decay `u(x) → 0` as `dist(x, x₀) → ∞`, cocompact filter equivalence on
   proper metric spaces, compactness of superlevel sets `{x | c ≤ u x}` for `c > 0`, and
   nontriviality of the radial cobounded filter on noncompact proper spaces.
2. **Polynomial volume bounds** (`TauCeti.Manifold.HasPolynomialVolumeBoundLike`,
   `TauCeti.Manifold.HasPolynomialVolumeBound`): eventual geodesic-ball volume finiteness and
   `Vol_g(B(p, r)) = O(P(r))` as `r → ∞`, monomial characterization `Vol_g(B(p, r)) ≤ C r^d`,
   finite-volume and Euclidean space instances, and the `L^∞`-to-pointwise bound bridge for
   continuous functions on open-positive measure spaces.
3. **Vanishing-at-infinity divergence maximum principle**: if `w ≥ 0` is smooth with `w(x) → 0`
   at infinity, `⟨∇w, X⟩ ≥ 0`, and `div X ≥ 0` on a complete Riemannian manifold, then
   `⟨∇w, X⟩ ≡ 0`; in particular, every nonnegative smooth subharmonic function vanishing at
   infinity on a complete noncompact Riemannian manifold vanishes identically.
4. **Polynomial-volume divergence maximum principle**: on a complete Riemannian manifold with
   polynomial volume growth, if `X` is a bounded smooth vector field, `w ≥ 0` is smooth with
   `⟨∇w, X⟩ ≥ 0`, and `div X ≥ α' w` for some constant `α' > 0`, then `w ≡ 0`.
5. **Euclidean sharpness witnesses**: counterexamples on `ℝ²` showing necessity of boundedness of
   `X` (`w = 1`, `X(x) = x`) and necessity of vanishing at infinity (`w(x) = ‖x‖²`).

## Main declarations

* `TauCeti.Manifold.ConvergesToZeroAtInfinity`,
  `TauCeti.Manifold.convergesToZeroAtInfinity_iff_tendsto_cocompact`,
  `TauCeti.Manifold.isCompact_le_of_convergesToZeroAtInfinity`,
  `TauCeti.Manifold.neBot_comap_dist_atTop_of_not_compactSpace`.
* `TauCeti.Manifold.HasPolynomialVolumeBoundLike`,
  `TauCeti.Manifold.HasPolynomialVolumeBound`,
  `TauCeti.Manifold.hasPolynomialVolumeBound_iff_exists_pow_bound`,
  `TauCeti.Manifold.hasPolynomialVolumeBound_of_isFiniteMeasure`,
  `TauCeti.Manifold.hasPolynomialVolumeBound_euclideanSpace`,
  `TauCeti.Manifold.exists_le_of_memLp_top_of_continuous`.
* `TauCeti.Manifold.inner_mgradient_eq_zero_of_convergesToZeroAtInfinity_of_divergence_nonneg`,
  `TauCeti.Manifold.eq_zero_of_convergesToZeroAtInfinity_of_laplaceBeltrami_nonneg`.
* `TauCeti.Manifold.eq_zero_of_hasPolynomialVolumeBound_of_divergence_ge`.
* `TauCeti.Manifold.not_forall_eq_zero_of_unbounded_vectorField_euclideanSpace`,
  `TauCeti.Manifold.not_forall_eq_zero_of_not_convergesToZeroAtInfinity_euclideanSpace`.
-/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold RealInnerProductSpace Topology
open scoped PaperLib.Geometry.Riemannian

namespace TauCeti.Manifold

/-! ### 1. Convergence to zero at infinity -/

section ConvergesToZeroAtInfinity

/-- A real-valued function `u : M → ℝ` on a pseudometric space **converges to zero at infinity**
with respect to a basepoint `x₀ : M` if `u x → 0` as `dist x x₀ → ∞`. -/
def ConvergesToZeroAtInfinity {M : Type*} [PseudoMetricSpace M] (x₀ : M) (u : M → ℝ) : Prop :=
  Filter.Tendsto u (Filter.comap (fun x ↦ dist x x₀) Filter.atTop) (𝓝 0)

/-- Definitional unfolding of `TauCeti.Manifold.ConvergesToZeroAtInfinity`. -/
theorem convergesToZeroAtInfinity_def {M : Type*} [PseudoMetricSpace M] (x₀ : M) (u : M → ℝ) :
    ConvergesToZeroAtInfinity x₀ u =
      Filter.Tendsto u (Filter.comap (fun x ↦ dist x x₀) Filter.atTop) (𝓝 0) :=
  (rfl)

/-- Characterization of `TauCeti.Manifold.ConvergesToZeroAtInfinity`. -/
@[simp, grind =]
theorem convergesToZeroAtInfinity_iff {M : Type*} [PseudoMetricSpace M] {x₀ : M} {u : M → ℝ} :
    ConvergesToZeroAtInfinity x₀ u ↔
      Filter.Tendsto u (Filter.comap (fun x ↦ dist x x₀) Filter.atTop) (𝓝 0) :=
  Iff.rfl

/-- Basepoint independence of `ConvergesToZeroAtInfinity`: convergence to zero at infinity with
respect to `x₀` implies convergence to zero at infinity with respect to any basepoint `x₁`. -/
theorem ConvergesToZeroAtInfinity.congr_basepoint {M : Type*} [PseudoMetricSpace M]
    {x₀ x₁ : M} {u : M → ℝ} (h : ConvergesToZeroAtInfinity x₀ u) :
    ConvergesToZeroAtInfinity x₁ u := by
  rw [convergesToZeroAtInfinity_def, Metric.comap_dist_right_atTop] at h ⊢
  exact h

/-- Equivalence of `ConvergesToZeroAtInfinity` across arbitrary basepoints `x₀` and `x₁`. -/
theorem convergesToZeroAtInfinity_iff_of_basepoint {M : Type*} [PseudoMetricSpace M]
    (x₀ x₁ : M) {u : M → ℝ} :
    ConvergesToZeroAtInfinity x₀ u ↔ ConvergesToZeroAtInfinity x₁ u :=
  ⟨fun h ↦ h.congr_basepoint, fun h ↦ h.congr_basepoint⟩

/-- Scalar multiplication preserves `ConvergesToZeroAtInfinity`. -/
theorem ConvergesToZeroAtInfinity.const_mul {M : Type*} [PseudoMetricSpace M]
    {x₀ : M} {u : M → ℝ} (c : ℝ) (h : ConvergesToZeroAtInfinity x₀ u) :
    ConvergesToZeroAtInfinity x₀ (fun x ↦ c * u x) := by
  rw [convergesToZeroAtInfinity_def] at h ⊢
  simpa only [mul_zero] using h.const_mul c

/-- Taking pointwise norms preserves `ConvergesToZeroAtInfinity`. -/
theorem ConvergesToZeroAtInfinity.norm {M : Type*} [PseudoMetricSpace M]
    {x₀ : M} {u : M → ℝ} (h : ConvergesToZeroAtInfinity x₀ u) :
    ConvergesToZeroAtInfinity x₀ (fun x ↦ ‖u x‖) := by
  rw [convergesToZeroAtInfinity_def] at h ⊢
  simpa only [norm_zero] using h.norm

/-- Squaring preserves `ConvergesToZeroAtInfinity`. -/
theorem ConvergesToZeroAtInfinity.sq {M : Type*} [PseudoMetricSpace M]
    {x₀ : M} {u : M → ℝ} (h : ConvergesToZeroAtInfinity x₀ u) :
    ConvergesToZeroAtInfinity x₀ (fun x ↦ u x ^ 2) := by
  rw [convergesToZeroAtInfinity_def] at h ⊢
  simpa only [zero_pow two_ne_zero] using h.pow 2

/-- On a proper metric space, `ConvergesToZeroAtInfinity x₀ u` is equivalent to convergence of `u`
to `0` along `Filter.cocompact M`. -/
theorem convergesToZeroAtInfinity_iff_tendsto_cocompact {M : Type*} [MetricSpace M] [ProperSpace M]
    {x₀ : M} {u : M → ℝ} :
    ConvergesToZeroAtInfinity x₀ u ↔ Filter.Tendsto u (Filter.cocompact M) (𝓝 0) := by
  rw [convergesToZeroAtInfinity_def, Metric.comap_dist_right_atTop, Metric.cobounded_eq_cocompact]

/-- On a proper metric space, if a continuous function `u : M → ℝ` converges to zero at infinity,
then every positive superlevel set `{x : M | c ≤ u x}` (`0 < c`) is compact. -/
theorem isCompact_le_of_convergesToZeroAtInfinity {M : Type*} [MetricSpace M] [ProperSpace M]
    {x₀ : M} {u : M → ℝ} (hu : Continuous u) (hlim : ConvergesToZeroAtInfinity x₀ u)
    {c : ℝ} (hc : 0 < c) :
    IsCompact {x : M | c ≤ u x} := by
  have hcocomp : {x : M | u x < c} ∈ Filter.cocompact M :=
    (convergesToZeroAtInfinity_iff_tendsto_cocompact.mp hlim).eventually (Iio_mem_nhds hc)
  obtain ⟨K, hK, hKsub⟩ := Filter.mem_cocompact.mp hcocomp
  refine hK.of_isClosed_subset (isClosed_le continuous_const hu) fun x hx ↦ ?_
  by_contra hxK
  have hlt : u x < c := hKsub hxK
  exact not_lt_of_ge hx hlt

/-- On a noncompact proper metric space, the radial filter `comap (dist · x₀) atTop` at infinity
is nontrivial (`Filter.NeBot`). -/
theorem neBot_comap_dist_atTop_of_not_compactSpace {M : Type*} [MetricSpace M] [ProperSpace M]
    (x₀ : M) (hnc : ¬ CompactSpace M) :
    Filter.NeBot (Filter.comap (fun x ↦ dist x x₀) Filter.atTop) := by
  rw [Metric.comap_dist_right_atTop, Metric.cobounded_eq_cocompact, Filter.neBot_iff]
  intro hbot
  have hempty : (∅ : Set M) ∈ Filter.cocompact M := by rw [hbot]; exact Filter.mem_bot
  obtain ⟨K, hK, hKsub⟩ := Filter.mem_cocompact.mp hempty
  have huniv : K = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by_contra fun hx ↦ hKsub hx
  exact hnc ⟨huniv ▸ hK⟩

end ConvergesToZeroAtInfinity

/-! ### 2. Polynomial volume bounds and the `L^∞` continuity bridge -/

section PolynomialVolumeBound

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- A `C¹` manifold `M` equipped with a metric `d` and continuous Riemannian metric `g` satisfies
a **polynomial volume bound with profile `P`** (`P : Polynomial ℝ`) if `0 < P.eval r` for all
`r > 0` and there exists a basepoint `p : M` such that metric balls `Metric.ball p r` eventually
have finite Riemannian volume and satisfy `Vol_g(B(p, r)) = O(P(r))` as `r → ∞`. -/
def HasPolynomialVolumeBoundLike (I : ModelWithCorners ℝ E H) (M : Type*)
    [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (P : Polynomial ℝ) : Prop :=
  (∀ r : ℝ, 0 < r → 0 < P.eval r) ∧
    ∃ p : M,
      (∀ᶠ r in Filter.atTop, TauCeti.riemannianVolume I M (Metric.ball p r) ≠ ⊤) ∧
        Asymptotics.IsBigO Filter.atTop
          (fun r : ℝ ↦ (TauCeti.riemannianVolume I M).real (Metric.ball p r))
          (fun r : ℝ ↦ P.eval r)

/-- Definitional unfolding of `TauCeti.Manifold.HasPolynomialVolumeBoundLike`. -/
theorem hasPolynomialVolumeBoundLike_def (I : ModelWithCorners ℝ E H) (M : Type*)
    [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (P : Polynomial ℝ) :
    HasPolynomialVolumeBoundLike I M P =
      ((∀ r : ℝ, 0 < r → 0 < P.eval r) ∧
        ∃ p : M,
          (∀ᶠ r in Filter.atTop, TauCeti.riemannianVolume I M (Metric.ball p r) ≠ ⊤) ∧
            Asymptotics.IsBigO Filter.atTop
              (fun r : ℝ ↦ (TauCeti.riemannianVolume I M).real (Metric.ball p r))
              (fun r : ℝ ↦ P.eval r)) :=
  (rfl)

/-- Characterization of `TauCeti.Manifold.HasPolynomialVolumeBoundLike`. -/
@[grind =]
theorem hasPolynomialVolumeBoundLike_iff {I : ModelWithCorners ℝ E H} {M : Type*}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {P : Polynomial ℝ} :
    HasPolynomialVolumeBoundLike I M P ↔
      (∀ r : ℝ, 0 < r → 0 < P.eval r) ∧
        ∃ p : M,
          (∀ᶠ r in Filter.atTop, TauCeti.riemannianVolume I M (Metric.ball p r) ≠ ⊤) ∧
            Asymptotics.IsBigO Filter.atTop
              (fun r : ℝ ↦ (TauCeti.riemannianVolume I M).real (Metric.ball p r))
              (fun r : ℝ ↦ P.eval r) :=
  Iff.rfl

/-- A `C¹` manifold `M` equipped with a metric `d` and continuous Riemannian metric `g` has a
**polynomial volume bound** if metric balls around some basepoint `p : M` eventually have finite
Riemannian volume and satisfy `Vol_g(B(p, r)) = O(P(r))` as `r → ∞` for some real polynomial `P`
positive on `(0, ∞)`. -/
def HasPolynomialVolumeBound (I : ModelWithCorners ℝ E H) (M : Type*)
    [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] : Prop :=
  ∃ P : Polynomial ℝ, HasPolynomialVolumeBoundLike I M P

/-- Definitional unfolding of `TauCeti.Manifold.HasPolynomialVolumeBound`. -/
theorem hasPolynomialVolumeBound_def (I : ModelWithCorners ℝ E H) (M : Type*)
    [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    HasPolynomialVolumeBound I M = ∃ P : Polynomial ℝ, HasPolynomialVolumeBoundLike I M P :=
  (rfl)

/-- Characterization of `TauCeti.Manifold.HasPolynomialVolumeBound`. -/
@[grind =]
theorem hasPolynomialVolumeBound_iff {I : ModelWithCorners ℝ E H} {M : Type*}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    HasPolynomialVolumeBound I M ↔ ∃ P : Polynomial ℝ, HasPolynomialVolumeBoundLike I M P :=
  Iff.rfl

end Defs

section Properties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- A Riemannian manifold satisfying `HasPolynomialVolumeBound` is nonempty, witnessed by the
basepoint of its polynomial volume bound. -/
theorem HasPolynomialVolumeBound.nonempty (h : HasPolynomialVolumeBound I M) : Nonempty M := by
  obtain ⟨_, -, p, -⟩ := h
  exact ⟨p⟩

/-- Monomial characterization of `HasPolynomialVolumeBound`: `(M, g)` has a polynomial volume
bound if and only if geodesic balls around some `p : M` eventually have finite Riemannian volume
and satisfy `Vol_g(B(p, r)) ≤ C * r ^ d` eventually as `r → ∞` for some `d : ℕ` and `C > 0`. -/
theorem hasPolynomialVolumeBound_iff_exists_pow_bound :
    HasPolynomialVolumeBound I M ↔
      ∃ (p : M) (d : ℕ) (C : ℝ), 0 < C ∧
        (∀ᶠ r in Filter.atTop, TauCeti.riemannianVolume I M (Metric.ball p r) ≠ ⊤) ∧
        ∀ᶠ r in Filter.atTop,
          (TauCeti.riemannianVolume I M).real (Metric.ball p r) ≤ C * r ^ d := by
  constructor
  · rintro ⟨P, -, p, hfin, hO⟩
    obtain ⟨C₀, hC₀⟩ := Asymptotics.isBigO_iff.mp hO
    let d : ℕ := P.natDegree
    let S : ℝ := ∑ i ∈ Finset.range (d + 1), |P.coeff i|
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    let C : ℝ := max C₀ 0 * S + 1
    have hC_pos : 0 < C := by positivity
    refine ⟨p, d, C, hC_pos, hfin, ?_⟩
    filter_upwards [hC₀, eventually_ge_atTop (1 : ℝ)] with r hr hr1
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hP_le : |P.eval r| ≤ S * r ^ d := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
      rw [abs_mul, abs_pow, abs_of_pos hr_pos]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hr1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (abs_nonneg _)
    have hvol_nn : 0 ≤ (TauCeti.riemannianVolume I M).real (Metric.ball p r) := measureReal_nonneg
    calc (TauCeti.riemannianVolume I M).real (Metric.ball p r)
        = ‖(TauCeti.riemannianVolume I M).real (Metric.ball p r)‖ :=
          (Real.norm_of_nonneg hvol_nn).symm
      _ ≤ C₀ * ‖P.eval r‖ := hr
      _ ≤ max C₀ 0 * |P.eval r| := by
          rw [Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
      _ ≤ max C₀ 0 * (S * r ^ d) := mul_le_mul_of_nonneg_left hP_le (le_max_right _ _)
      _ = (max C₀ 0 * S) * r ^ d := (mul_assoc _ _ _).symm
      _ ≤ C * r ^ d := by
          dsimp only [C]
          nlinarith [pow_pos hr_pos d]
  · rintro ⟨p, d, C, hC, hfin, hev⟩
    refine ⟨Polynomial.X ^ d, fun r hr ↦ by simpa using pow_pos hr d, p, hfin,
      Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩⟩
    filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with r hrle hr
    have hvol_nn : 0 ≤ (TauCeti.riemannianVolume I M).real (Metric.ball p r) := measureReal_nonneg
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Real.norm_of_nonneg hvol_nn,
      Real.norm_of_nonneg (pow_nonneg hr.le d)]
    exact hrle

/-- Every nonempty `C¹` Riemannian manifold of finite total Riemannian volume satisfies
`HasPolynomialVolumeBound`, witnessed by the constant polynomial `1`. -/
theorem hasPolynomialVolumeBound_of_isFiniteMeasure [Nonempty M]
    [IsFiniteMeasure (TauCeti.riemannianVolume I M)] :
    HasPolynomialVolumeBound I M := by
  obtain ⟨p⟩ := ‹Nonempty M›
  refine ⟨Polynomial.C 1, fun _ _ ↦ by simp, p,
    Filter.Eventually.of_forall fun _ ↦ (MeasureTheory.measure_lt_top _ _).ne,
    Asymptotics.isBigO_iff.mpr ⟨(TauCeti.riemannianVolume I M).real Set.univ, ?_⟩⟩
  filter_upwards with r
  have hvol_nn : 0 ≤ (TauCeti.riemannianVolume I M).real (Metric.ball p r) := measureReal_nonneg
  simp only [Polynomial.eval_C, Real.norm_of_nonneg hvol_nn, norm_one, mul_one]
  exact measureReal_mono (Set.subset_univ _)

end Properties

private lemma riemannianVolume_euclideanSpace_eq_volume (n : ℕ) :
    TauCeti.riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) =
      volume := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  refine Measure.ext fun s hs ↦ ?_
  have hcov := b.setLIntegral_riemannianVolume_image_of_injOn
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := EuclideanSpace ℝ (Fin n))
    rfl hs injective_id.injOn (fun _ _ ↦ mdifferentiableAt_id) (fun _ ↦ 1)
  have hjac (x : EuclideanSpace ℝ (Fin n)) :
      TauCeti.riemannianJacobian (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) b
        (@id (EuclideanSpace ℝ (Fin n))) x = 1 := by
    rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram]
    have hgram : Matrix.gram ℝ (fun i : Fin n ↦
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (@id (EuclideanSpace ℝ (Fin n))) x (b i)) = 1 := by
      ext i j
      rw [Matrix.gram_apply, Matrix.one_apply, mfderiv_id]
      exact (orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal) i j
    rw [hgram, Matrix.det_one, Real.sqrt_one]
  simp only [image_id, setLIntegral_one, mul_one] at hcov
  rw [hcov, setLIntegral_congr_fun hs (fun x _ ↦ by rw [hjac x, ENNReal.ofReal_one]),
    setLIntegral_one, OrthonormalBasis.addHaar_eq_volume]

/-- Standard `n`-dimensional Euclidean space `EuclideanSpace ℝ (Fin n)` satisfies
`HasPolynomialVolumeBound` for every `n : ℕ`. -/
theorem hasPolynomialVolumeBound_euclideanSpace (n : ℕ) :
    HasPolynomialVolumeBound 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hasPolynomialVolumeBound_of_isFiniteMeasure
  · rw [hasPolynomialVolumeBound_iff_exists_pow_bound]
    let E := EuclideanSpace ℝ (Fin n)
    have _ : Nontrivial E := by
      refine ⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ ?_⟩
      have h0 := congrArg (fun v : E ↦ v ⟨0, hn⟩) h
      simp at h0
    let V₁ : ℝ := volume.real (Metric.ball (0 : E) 1)
    have hV₁_nn : 0 ≤ V₁ := measureReal_nonneg
    refine ⟨0, Module.finrank ℝ E, V₁ + 1, by positivity,
      Filter.Eventually.of_forall fun _ ↦ MeasureTheory.measure_ball_lt_top.ne, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [riemannianVolume_euclideanSpace_eq_volume n, Measure.real_def,
      (volume : Measure E).addHaar_ball (0 : E) hr.le,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _), mul_comm]
    change V₁ * r ^ Module.finrank ℝ E ≤ (V₁ + 1) * r ^ Module.finrank ℝ E
    nlinarith [pow_pos hr (Module.finrank ℝ E)]

/-- **Continuous `L^∞`-to-pointwise bound bridge.** On a topological measurable space equipped with
a measure `μ` positive on nonempty open sets, every continuous function `g : α → ℝ` belonging to
`L^∞(μ)` (`MemLp g ⊤ μ`) is uniformly bounded everywhere on `α`. -/
theorem exists_le_of_memLp_top_of_continuous
    {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} [μ.IsOpenPosMeasure] {g : α → ℝ}
    (hg : Continuous g) (hL : MemLp g ⊤ μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |g x| ≤ C := by
  refine ⟨(eLpNorm g ⊤ μ).toReal, ENNReal.toReal_nonneg, ?_⟩
  have hfin : eLpNormEssSup g μ ≠ ⊤ := by
    have hlt := hL.eLpNorm_lt_top
    rw [eLpNorm_exponent_top hg.aestronglyMeasurable] at hlt
    exact hlt.ne
  have hae : (fun x ↦ |g x|) ≤ᵐ[μ] fun _ ↦ (eLpNorm g ⊤ μ).toReal := by
    refine (ae_le_eLpNormEssSup (f := g) (μ := μ)).mono fun x hx ↦ ?_
    rw [eLpNorm_exponent_top hg.aestronglyMeasurable]
    rw [← ofReal_norm, Real.norm_eq_abs] at hx
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hx
  exact (Continuous.ae_le_iff_le μ hg.abs continuous_const).mp hae

end PolynomialVolumeBound

/-! ### 3. Vanishing-at-infinity divergence maximum principle (Alías–Caminha–Nascimento 2019) -/

section VanishingAtInfinityMaximumPrinciple

private lemma contMDiff_infty_mgradient
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    CMDiff ∞ (T% (mgradient I f)) := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  exact contMDiff_mgradient (I := I) (n := (∞ : ℕ∞ω)) (by simpa using hf)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- **Divergence maximum principle under vanishing at infinity.** On a complete boundaryless smooth
Riemannian manifold `(M, g)`, let `X` be a smooth vector field and `w : M → ℝ` a nonnegative smooth
function converging to zero at infinity. If `0 ≤ inner ℝ (mgradient I w x) (X x)` and
`0 ≤ divergence I X x` for all `x : M`, then `inner ℝ (mgradient I w x) (X x) = 0` identically on
`M`. -/
theorem inner_mgradient_eq_zero_of_convergesToZeroAtInfinity_of_divergence_nonneg
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X))
    {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w) {x₀ : M}
    (hw_nonneg : ∀ x, 0 ≤ w x)
    (hinner : ∀ x, 0 ≤ inner ℝ (mgradient I w x) (X x))
    (hdiv : ∀ x, 0 ≤ divergence I X x)
    (hlim : ConvergesToZeroAtInfinity x₀ w) (x : M) :
    inner ℝ (mgradient I w x) (X x) = 0 := by
  rcases (hw_nonneg x).eq_or_lt with hx0 | hwx
  · have hmin : IsLocalMin w x := Filter.Eventually.of_forall fun y ↦ hx0 ▸ hw_nonneg y
    have hgrad : mgradient I w x = 0 :=
      mgradient_eq_zero_iff.mpr (mem_criticalPoints.mp (hmin.mem_criticalPoints (I := I)))
    rw [hgrad, inner_zero_left]
  · have _ : ProperSpace M := properSpace_of_completeSpace I
    have _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    let _ : MeasurableSpace M := borel M
    have _ : BorelSpace M := ⟨rfl⟩
    set c : ℝ := w x / 2
    have hc_pos : 0 < c := half_pos hwx
    have hwxc : 0 < w x - c := by dsimp only [c]; linarith
    let u : M → ℝ := fun y ↦ w y - c
    have hu_smooth : ContMDiff I 𝓘(ℝ) ∞ u := hw.sub contMDiff_const
    let φ : M → ℝ := expNegInvGlue ∘ u
    have hφ_smooth : ContMDiff I 𝓘(ℝ) ∞ φ := expNegInvGlue.contDiff.contMDiff.comp hu_smooth
    have hK : IsCompact {y : M | c ≤ w y} :=
      isCompact_le_of_convergesToZeroAtInfinity hw.continuous hlim hc_pos
    have hφ_comp : HasCompactSupport φ :=
      HasCompactSupport.intro hK fun y hy ↦ by
        simp only [φ, u, Function.comp_apply]
        exact expNegInvGlue.zero_of_nonpos (by simp only [mem_ofPred_eq, not_le] at hy; linarith)
    let Y : Π y : M, TangentSpace I y := fun y ↦ φ y • X y
    have hY_smooth : CMDiff ∞ (T% Y) := hφ_smooth.smul_section hX
    have hY_comp : HasCompactSupport (β := E) Y :=
      hφ_comp.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left _ _)
    have hgrad_u : ∀ y, mgradient I u y = mgradient I w y := fun y ↦ by
      have heq : u = w + fun _ ↦ -c := by funext z; simp [u, sub_eq_add_neg]
      have hw1 : MDifferentiable I 𝓘(ℝ) w := (hw.of_le (by simp)).mdifferentiable one_ne_zero
      have hc1 : MDifferentiable I 𝓘(ℝ) (fun _ : M ↦ -c) :=
        (contMDiff_const (n := 1)).mdifferentiable one_ne_zero
      rw [heq, mgradient_add hw1 hc1, mgradient_const, Pi.add_apply, Pi.zero_apply, add_zero]
    have hdiv_Y : ∀ y, divergence I Y y =
        φ y * divergence I X y +
          ((u y)⁻¹ ^ 2 * φ y) * inner ℝ (mgradient I w y) (X y) := fun y ↦ by
      have h1 := divergence_smul_function I φ X y
        ((hφ_smooth y).mdifferentiableAt (by simp)) ((hX y).mdifferentiableAt (by simp))
      have h2 : mvfderiv I φ y (X y) =
          ((u y)⁻¹ ^ 2 * φ y) * inner ℝ (mgradient I w y) (X y) := by
        rw [← inner_mgradient,
          mgradient_comp_hasDerivAt (expNegInvGlue.hasDerivAt (u y))
            ((hu_smooth y).mdifferentiableAt (by simp)),
          hgrad_u y, real_inner_smul_left]
        rfl
      exact h1.trans (by rw [h2])
    have hdiv_Y_nn : ∀ y, 0 ≤ divergence I Y y := fun y ↦ by
      rw [hdiv_Y y]
      exact add_nonneg (mul_nonneg (expNegInvGlue.nonneg _) (hdiv y))
        (mul_nonneg (mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _)) (hinner y))
    have hdiv_Y_cont : Continuous (divergence I Y) :=
      (contMDiff_divergence (n := 0) (m := 2) (k := 1) (by norm_num) (by norm_num)
        (hY_smooth.of_le (by simp))).continuous
    have hdiv_Y_int : Integrable (divergence I Y) (TauCeti.riemannianVolume I M) :=
      integrable_divergence (hY_smooth.of_le (by simp)) hY_comp
    have hint0 : ∫ y, divergence I Y y ∂TauCeti.riemannianVolume I M = 0 :=
      integral_divergence_eq_zero (hY_smooth.of_le (by simp)) hY_comp
    have hae0 : divergence I Y =ᵐ[TauCeti.riemannianVolume I M] 0 :=
      (integral_eq_zero_iff_of_nonneg hdiv_Y_nn hdiv_Y_int).mp hint0
    have hle0 : ∀ y, divergence I Y y ≤ 0 :=
      (Continuous.ae_le_iff_le (TauCeti.riemannianVolume I M) hdiv_Y_cont continuous_const).mp
        (hae0.mono fun _ hy ↦ hy.le)
    have hx_eq0 : divergence I Y x = 0 := le_antisymm (hle0 x) (hdiv_Y_nn x)
    rw [hdiv_Y x] at hx_eq0
    have ht1_nn : 0 ≤ φ x * divergence I X x :=
      mul_nonneg (expNegInvGlue.nonneg _) (hdiv x)
    have hcoeff_pos : 0 < (u x)⁻¹ ^ 2 * φ x :=
      mul_pos (pow_pos (inv_pos.mpr hwxc) 2) (expNegInvGlue.pos_of_pos hwxc)
    have ht2_nn : 0 ≤ ((u x)⁻¹ ^ 2 * φ x) * inner ℝ (mgradient I w x) (X x) :=
      mul_nonneg hcoeff_pos.le (hinner x)
    have ht2_eq0 : ((u x)⁻¹ ^ 2 * φ x) * inner ℝ (mgradient I w x) (X x) = 0 := by linarith
    exact (mul_eq_zero.mp ht2_eq0).resolve_left hcoeff_pos.ne'

/-- **Subharmonic vanishing theorem on complete noncompact Riemannian manifolds.** On a complete
noncompact boundaryless smooth Riemannian manifold `(M, g)`, every nonnegative smooth subharmonic
function `w : M → ℝ` (`0 ≤ laplaceBeltrami I w x`) converging to zero at infinity vanishes
identically. -/
theorem eq_zero_of_convergesToZeroAtInfinity_of_laplaceBeltrami_nonneg
    (hnc : ¬ CompactSpace M) {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w) {x₀ : M}
    (hw_nonneg : ∀ x, 0 ≤ w x)
    (hsub : ∀ x, 0 ≤ laplaceBeltrami I w x)
    (hlim : ConvergesToZeroAtInfinity x₀ w) (x : M) :
    w x = 0 := by
  have _ : ProperSpace M := properSpace_of_completeSpace I
  have hgrad_smooth : CMDiff ∞ (T% (mgradient I w)) := contMDiff_infty_mgradient hw
  have hinner0 : ∀ y, inner ℝ (mgradient I w y) (mgradient I w y) = 0 :=
    inner_mgradient_eq_zero_of_convergesToZeroAtInfinity_of_divergence_nonneg
      hgrad_smooth hw hw_nonneg (fun _ ↦ real_inner_self_nonneg)
      (fun y ↦ by rw [← laplaceBeltrami_def]; exact hsub y) hlim
  have hnorm0 : ∀ y, ‖mgradient I w y‖ ≤ 0 := fun y ↦ by
    rw [inner_self_eq_zero.mp (hinner0 y), norm_zero]
  have hconst : ∀ y, w y = w x := fun y ↦ by
    have hd := abs_sub_le_mul_dist_of_norm_mgradient_le (hw.of_le (by simp)) le_rfl hnorm0 y x
    rw [ zero_mul, abs_nonpos_iff, sub_eq_zero] at hd
    exact hd
  have _ : Filter.NeBot (Filter.comap (fun y ↦ dist y x₀) Filter.atTop) :=
    neBot_comap_dist_atTop_of_not_compactSpace x₀ hnc
  have htend_wx : Filter.Tendsto w (Filter.comap (fun y ↦ dist y x₀) Filter.atTop) (𝓝 (w x)) :=
    tendsto_const_nhds.congr fun y ↦ (hconst y).symm
  exact tendsto_nhds_unique htend_wx hlim

end VanishingAtInfinityMaximumPrinciple

/-! ### 4. Polynomial-volume divergence maximum principle (Alías–Caminha–Nascimento 2021) -/

section PolynomialVolumeMaximumPrinciple

private lemma mul_pow_le_half_mul_pow_succ_add {α' B a : ℝ} (hα' : 0 < α') (hB : 0 ≤ B)
    (ha : 0 ≤ a) (k : ℕ) :
    B * a ^ k ≤ (α' / 2) * a ^ (k + 1) + B ^ (k + 1) * (2 / α') ^ k := by
  have hnn1 : 0 ≤ (α' / 2) * a ^ (k + 1) := by positivity
  have hnn2 : 0 ≤ B ^ (k + 1) * (2 / α') ^ k := by positivity
  rcases le_or_gt (2 * B) (α' * a) with hcase | hcase
  · have hBle : B ≤ (α' / 2) * a := by linarith
    have h1 : B * a ^ k ≤ (α' / 2) * a ^ (k + 1) := by
      calc B * a ^ k ≤ ((α' / 2) * a) * a ^ k :=
            mul_le_mul_of_nonneg_right hBle (pow_nonneg ha k)
        _ = (α' / 2) * a ^ (k + 1) := by rw [pow_succ', mul_assoc]
    linarith
  · have hale : a ≤ B * (2 / α') := by
      rw [mul_div_assoc', le_div_iff₀ hα']
      linarith
    have h1 : B * a ^ k ≤ B ^ (k + 1) * (2 / α') ^ k := by
      calc B * a ^ k ≤ B * (B * (2 / α')) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hale k) hB
        _ = B ^ (k + 1) * (2 / α') ^ k := by rw [mul_pow, ← mul_assoc, ← pow_succ']
    linarith

private lemma mvfderiv_pow_succ_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} {y : M} (hf : MDifferentiableAt I 𝓘(ℝ) f y) (k : ℕ) (v : TangentSpace I y) :
    mvfderiv I (fun z ↦ f z ^ (k + 1)) y v =
      ((k + 1 : ℝ) * f y ^ k) * inner ℝ (mgradient I f y) v := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ t ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * f y ^ k) (f y) := by
    simpa only [Nat.add_sub_cancel] using hasDerivAt_pow (k + 1) (f y)
  rw [← inner_mgradient,
    show (fun z ↦ f z ^ (k + 1)) = (fun t : ℝ ↦ t ^ (k + 1)) ∘ f from rfl,
    mgradient_comp_hasDerivAt hderiv hf, real_inner_smul_left, Nat.cast_add, Nat.cast_one]

private lemma half_mul_pow_le_divergence_smul_add_indicator
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X))
    {M_X : ℝ} (hMX_pos : 0 < M_X) (hX_le : ∀ y, ‖X y‖ ≤ M_X)
    {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w) (hw_nonneg : ∀ y, 0 ≤ w y)
    (hinner : ∀ y, 0 ≤ inner ℝ (mgradient I w y) (X y))
    {α' : ℝ} (hα' : 0 < α') (hdiv : ∀ y, α' * w y ≤ divergence I X y)
    {p : M} {R : ℝ} (hR_pos : 0 < R) (d : ℕ)
    {η : M → ℝ} (hη_smooth : ContMDiff I 𝓘(ℝ) ∞ η)
    (hη_nonneg : ∀ y, 0 ≤ η y) (hη_supp : tsupport η ⊆ Metric.ball p (2 * R))
    (hη_grad : ∀ y, ‖mgradient I η y‖ ≤ 2 / R) (y : M) :
    (α' / 2) * (η y * w y) ^ (d + 2) ≤
      divergence I (fun z ↦ (η z ^ (d + 2) * w z ^ (d + 1)) • X z) y +
        (Metric.ball p (2 * R)).indicator
          (fun _ ↦ (((d : ℝ) + 2) * (2 * M_X) / R) ^ (d + 2) * (2 / α') ^ (d + 1)) y := by
  let f : M → ℝ := fun z ↦ η z ^ (d + 2) * w z ^ (d + 1)
  have hf_smooth : ContMDiff I 𝓘(ℝ) ∞ f := (hη_smooth.pow (d + 2)).mul (hw.pow (d + 1))
  set B : ℝ := ((d : ℝ) + 2) * (2 * M_X) / R
  have hB_nn : 0 ≤ B := by positivity
  set c_R : ℝ := B ^ (d + 2) * (2 / α') ^ (d + 1)
  by_cases hy : y ∈ Metric.ball p (2 * R)
  · rw [Set.indicator_of_mem hy]
    have hdivY := divergence_smul_function I f X y
      ((hf_smooth y).mdifferentiableAt (by simp)) ((hX y).mdifferentiableAt (by simp))
    have hmvf : mvfderiv I f y (X y) =
        η y ^ (d + 2) * (((d + 1 : ℝ) * w y ^ d) * inner ℝ (mgradient I w y) (X y)) +
          w y ^ (d + 1) * (((d + 2 : ℝ) * η y ^ (d + 1)) *
            inner ℝ (mgradient I η y) (X y)) := by
      have hd1 : MDifferentiableAt I 𝓘(ℝ) (fun z ↦ η z ^ (d + 2)) y :=
        ((hη_smooth.pow (d + 2)) y).mdifferentiableAt (by simp)
      have hd2 : MDifferentiableAt I 𝓘(ℝ) (fun z ↦ w z ^ (d + 1)) y :=
        ((hw.pow (d + 1)) y).mdifferentiableAt (by simp)
      change mvfderiv I ((fun z ↦ η z ^ (d + 2)) * (fun z ↦ w z ^ (d + 1))) y (X y) = _
      rw [mvfderiv_mul hd1 hd2, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        mvfderiv_pow_succ_apply ((hw y).mdifferentiableAt (by simp)) d (X y),
        mvfderiv_pow_succ_apply ((hη_smooth y).mdifferentiableAt (by simp)) (d + 1) (X y)]
      push_cast
      ring
    have hη_nn : 0 ≤ η y := hη_nonneg y
    have hw_nn : 0 ≤ w y := hw_nonneg y
    have ht1 : α' * (η y * w y) ^ (d + 2) ≤ f y * divergence I X y := by
      calc α' * (η y * w y) ^ (d + 2)
          = η y ^ (d + 2) * w y ^ (d + 1) * (α' * w y) := by rw [mul_pow, pow_succ]; ring
        _ ≤ η y ^ (d + 2) * w y ^ (d + 1) * divergence I X y :=
            mul_le_mul_of_nonneg_left (hdiv y) (by positivity)
    have ht2 : 0 ≤ η y ^ (d + 2) *
        (((d + 1 : ℝ) * w y ^ d) * inner ℝ (mgradient I w y) (X y)) :=
      mul_nonneg (pow_nonneg hη_nn _) (mul_nonneg (by positivity) (hinner y))
    have hcs : -((2 / R) * M_X) ≤ inner ℝ (mgradient I η y) (X y) := by
      have h1 : |inner ℝ (mgradient I η y) (X y)| ≤ (2 / R) * M_X :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hη_grad y) (hX_le y) (norm_nonneg _) (by positivity))
      exact neg_le_of_abs_le h1
    have ht3 : -(B * (η y * w y) ^ (d + 1)) ≤
        w y ^ (d + 1) * (((d + 2 : ℝ) * η y ^ (d + 1)) *
          inner ℝ (mgradient I η y) (X y)) := by
      have hfac : 0 ≤ w y ^ (d + 1) * ((d + 2 : ℝ) * η y ^ (d + 1)) := by positivity
      calc -(B * (η y * w y) ^ (d + 1))
          = w y ^ (d + 1) * ((d + 2 : ℝ) * η y ^ (d + 1)) * (-((2 / R) * M_X)) := by
              dsimp only [B]; rw [mul_pow]; ring
        _ ≤ w y ^ (d + 1) * ((d + 2 : ℝ) * η y ^ (d + 1)) *
              inner ℝ (mgradient I η y) (X y) :=
            mul_le_mul_of_nonneg_left hcs hfac
        _ = w y ^ (d + 1) * (((d + 2 : ℝ) * η y ^ (d + 1)) *
              inner ℝ (mgradient I η y) (X y)) := mul_assoc _ _ _
    have hyoung := mul_pow_le_half_mul_pow_succ_add hα' hB_nn
      (mul_nonneg hη_nn hw_nn) (d + 1)
    change divergence I (f • X) y + c_R ≥ _
    rw [hdivY, hmvf]
    dsimp only [c_R]
    linarith
  · have hy_not_η : y ∉ tsupport η := fun hmem ↦ hy (hη_supp hmem)
    have hη0 : η y = 0 := image_eq_zero_of_notMem_tsupport hy_not_η
    have hy_not_Y : y ∉ tsupport (α := E) (fun z ↦ f z • X z) :=
      fun hmem ↦ hy_not_η (tsupport_smul_subset_left f X hmem |>
        fun hfmem ↦ by
          by_contra hnot
          have : f =ᶠ[𝓝 y] 0 := by
            filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with z hz
            simp [f, hz]
          exact notMem_tsupport_iff_eventuallyEq.mpr this hfmem)
    rw [Set.indicator_of_notMem hy, divergence_eq_zero_of_notMem_tsupport I hy_not_Y, hη0,
      zero_mul, zero_pow (by omega), mul_zero, add_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- **Divergence maximum principle under polynomial volume growth.** On a complete boundaryless
smooth Riemannian manifold `(M, g)` satisfying `HasPolynomialVolumeBound I M`, let `X` be a
uniformly bounded smooth vector field and `w : M → ℝ` a nonnegative smooth function. If
`0 ≤ inner ℝ (mgradient I w x) (X x)` and `α' * w x ≤ divergence I X x` for all `x : M` with
some constant `0 < α'`, then `w` vanishes identically on `M`. -/
theorem eq_zero_of_hasPolynomialVolumeBound_of_divergence_ge
    (hvol : HasPolynomialVolumeBound I M)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X))
    (hX_bdd : ∃ C : ℝ, ∀ x, ‖X x‖ ≤ C)
    {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w)
    (hw_nonneg : ∀ x, 0 ≤ w x)
    (hinner : ∀ x, 0 ≤ inner ℝ (mgradient I w x) (X x))
    {α' : ℝ} (hα' : 0 < α')
    (hdiv : ∀ x, α' * w x ≤ divergence I X x) (x : M) :
    w x = 0 := by
  have _ : ProperSpace M := properSpace_of_completeSpace I
  set μ := TauCeti.riemannianVolume I M
  obtain ⟨p, d, C_vol, hC_vol, -, hev_vol⟩ := hasPolynomialVolumeBound_iff_exists_pow_bound.mp hvol
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hev_vol
  obtain ⟨C₀, hC₀⟩ := hX_bdd
  set M_X : ℝ := max C₀ 1
  have hMX_pos : 0 < M_X := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hX_le : ∀ y, ‖X y‖ ≤ M_X := fun y ↦ (hC₀ y).trans (le_max_left _ _)
  have hw_pow_cont : Continuous (fun y ↦ w y ^ (d + 2)) := hw.continuous.pow (d + 2)
  have hint_ball_x : IntegrableOn (fun y ↦ w y ^ (d + 2)) (Metric.ball x 1) μ :=
    (hw_pow_cont.continuousOn.integrableOn_compact (isCompact_closedBall x 1)).mono_set
      Metric.ball_subset_closedBall
  set I_x : ℝ := ∫ y in Metric.ball x 1, w y ^ (d + 2) ∂μ
  set K₁ : ℝ := ((d : ℝ) + 2) * (2 * M_X)
  have hK₁_pos : 0 < K₁ := by positivity
  set K_tot : ℝ := K₁ ^ (d + 2) * (2 / α') ^ (d + 1) * C_vol * (2 : ℝ) ^ d
  have hK_tot_pos : 0 < K_tot := by positivity
  have hmain : (α' / 2) * I_x ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set R : ℝ := max (max (dist x p + 1) (max R₀ 1)) (K_tot / ε + 1)
    have hR_ge1 : 1 ≤ R :=
      ((le_max_right R₀ 1).trans (le_max_right _ _)).trans (le_max_left _ _)
    have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge1
    have hR_R₀ : R₀ ≤ 2 * R := by
      have h1 : R₀ ≤ R :=
        ((le_max_left R₀ 1).trans (le_max_right _ _)).trans (le_max_left _ _)
      linarith
    have hR_xp : dist x p + 1 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
    have hR_ε : K_tot / ε < R := by
      linarith [le_max_right (max (dist x p + 1) (max R₀ 1)) (K_tot / ε + 1)]
    obtain ⟨η, hη_smooth, -, hη01, hη_one, hη_supp, hη_grad⟩ :=
      exists_smooth_radial_bump_ball (I := I) p (r₁ := R) (r₂ := 2 * R) (by linarith)
    have hη_grad' : ∀ y, ‖mgradient I η y‖ ≤ 2 / R := fun y ↦ by
      simpa only [show 2 * R - R = R by ring] using hη_grad y
    let f : M → ℝ := fun y ↦ η y ^ (d + 2) * w y ^ (d + 1)
    have hf_smooth : ContMDiff I 𝓘(ℝ) ∞ f := (hη_smooth.pow (d + 2)).mul (hw.pow (d + 1))
    have hf_supp : tsupport f ⊆ Metric.ball p (2 * R) := by
      refine (closure_minimal (fun y hy ↦ ?_) isClosed_closure).trans hη_supp
      exact subset_tsupport η fun hη0 ↦ hy (by simp [f, hη0])
    have hf_comp : HasCompactSupport f :=
      (isCompact_closedBall p (2 * R)).of_isClosed_subset isClosed_closure
        (hf_supp.trans Metric.ball_subset_closedBall)
    let Y : Π y : M, TangentSpace I y := fun y ↦ f y • X y
    have hY_smooth : CMDiff ∞ (T% Y) := hf_smooth.smul_section hX
    have hY_comp : HasCompactSupport (β := E) Y :=
      hf_comp.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left _ _)
    set B : ℝ := K₁ / R
    set c_R : ℝ := B ^ (d + 2) * (2 / α') ^ (d + 1)
    have hpt : ∀ y, (α' / 2) * (η y * w y) ^ (d + 2) ≤
        divergence I Y y + (Metric.ball p (2 * R)).indicator (fun _ ↦ c_R) y :=
      half_mul_pow_le_divergence_smul_add_indicator hX hMX_pos hX_le hw hw_nonneg hinner hα'
        hdiv hR_pos d hη_smooth (fun y ↦ (hη01 y).1) hη_supp hη_grad'
    have hηw_comp : HasCompactSupport (fun y ↦ (η y * w y) ^ (d + 2)) := by
      have hsub : tsupport (fun y ↦ (η y * w y) ^ (d + 2)) ⊆ Metric.ball p (2 * R) :=
        (closure_minimal (fun y hy ↦ subset_tsupport η fun hη0 ↦ by
          rw [Function.mem_support] at hy; exact hy (by simp [hη0]))
          isClosed_closure).trans hη_supp
      exact (isCompact_closedBall p (2 * R)).of_isClosed_subset isClosed_closure
        (hsub.trans Metric.ball_subset_closedBall)
    have hηw_int : Integrable (fun y ↦ (η y * w y) ^ (d + 2)) μ :=
      ((hη_smooth.continuous.mul hw.continuous).pow (d + 2)).integrable_of_hasCompactSupport
        hηw_comp
    have hdivY_int : Integrable (divergence I Y) μ :=
      integrable_divergence (hY_smooth.of_le (by simp)) hY_comp
    have hind_int : Integrable ((Metric.ball p (2 * R)).indicator (fun _ ↦ c_R)) μ :=
      (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator
        Metric.isOpen_ball.measurableSet
    have hIx_le : I_x ≤ ∫ y, (η y * w y) ^ (d + 2) ∂μ := by
      rw [show I_x = ∫ y, (Metric.ball x 1).indicator (fun z ↦ w z ^ (d + 2)) y ∂μ from
        (integral_indicator Metric.isOpen_ball.measurableSet).symm]
      refine integral_mono
        (hint_ball_x.integrable_indicator Metric.isOpen_ball.measurableSet) hηw_int fun y ↦ ?_
      by_cases hy : y ∈ Metric.ball x 1
      · have hy_cb : y ∈ Metric.closedBall p R := by
          rw [Metric.mem_closedBall]
          linarith [Metric.mem_ball.mp hy, dist_triangle y x p]
        rw [Set.indicator_of_mem hy, hη_one y hy_cb, one_mul]
      · rw [Set.indicator_of_notMem hy]
        exact pow_nonneg (mul_nonneg (hη01 y).1 (hw_nonneg y)) (d + 2)
    have hint_le := integral_mono (hηw_int.const_mul (α' / 2)) (hdivY_int.add hind_int) hpt
    simp only [Pi.add_apply] at hint_le
    rw [integral_const_mul, integral_add hdivY_int hind_int,
      integral_divergence_eq_zero (hY_smooth.of_le (by simp)) hY_comp, zero_add,
      integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const,
      smul_eq_mul] at hint_le
    have hvol_2R : μ.real (Metric.ball p (2 * R)) ≤ C_vol * (2 * R) ^ d := hR₀ (2 * R) hR_R₀
    have hc_nn : 0 ≤ c_R := by dsimp only [c_R, B]; positivity
    have hrhs_le : μ.real (Metric.ball p (2 * R)) * c_R ≤ K_tot / R := by
      have h1 : μ.real (Metric.ball p (2 * R)) * c_R ≤ (C_vol * (2 * R) ^ d) * c_R :=
        mul_le_mul_of_nonneg_right hvol_2R hc_nn
      have h2 : (C_vol * (2 * R) ^ d) * c_R = K_tot / R ^ 2 := by
        dsimp only [c_R, B, K_tot]
        have hR_ne : R ≠ 0 := hR_pos.ne'
        have hRd_ne : R ^ d ≠ 0 := pow_ne_zero d hR_ne
        rw [div_pow, mul_pow, show R ^ (d + 2) = R ^ d * R ^ 2 by ring]
        field_simp [hR_ne, hRd_ne]
      have h3 : K_tot / R ^ 2 ≤ K_tot / R :=
        div_le_div_of_nonneg_left hK_tot_pos.le hR_pos (by nlinarith)
      exact h1.trans (h2.le.trans h3)
    have hKR_ε : K_tot / R ≤ ε := by
      rw [div_le_iff₀ hR_pos]; linarith [(div_lt_iff₀ hε).mp hR_ε]
    have hα_half : 0 ≤ α' / 2 := by positivity
    calc (α' / 2) * I_x
        ≤ (α' / 2) * ∫ y, (η y * w y) ^ (d + 2) ∂μ := mul_le_mul_of_nonneg_left hIx_le hα_half
      _ ≤ μ.real (Metric.ball p (2 * R)) * c_R := hint_le
      _ ≤ K_tot / R := hrhs_le
      _ ≤ 0 + ε := by linarith
  have hIx_nn : 0 ≤ I_x :=
    setIntegral_nonneg Metric.isOpen_ball.measurableSet fun y _ ↦ pow_nonneg (hw_nonneg y) (d + 2)
  have hIx_zero : I_x = 0 := by nlinarith
  have hae_zero : (fun y ↦ w y ^ (d + 2)) =ᵐ[μ.restrict (Metric.ball x 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg
      (fun y ↦ pow_nonneg (hw_nonneg y) (d + 2)) hint_ball_x).mp hIx_zero
  have heq_on : Set.EqOn (fun y ↦ w y ^ (d + 2)) 0 (Metric.ball x 1) :=
    μ.eqOn_open_of_ae_eq hae_zero Metric.isOpen_ball hw_pow_cont.continuousOn continuousOn_const
  exact eq_zero_of_pow_eq_zero (heq_on (Metric.mem_ball_self zero_lt_one))

end PolynomialVolumeMaximumPrinciple

/-! ### 5. Euclidean sharpness witnesses on `ℝ²` -/

section EuclideanSharpness

/-- **Sharpness of vector-field boundedness on `ℝ²`.** On `EuclideanSpace ℝ (Fin 2)` (which
satisfies `HasPolynomialVolumeBound`), the constant function `w = 1` and the unbounded smooth
radial vector field `X x = x` satisfy `0 ≤ inner ℝ (mgradient I w x) (X x)` and
`2 * w x ≤ divergence I X x` everywhere while `¬ ∀ x, w x = 0`. -/
theorem not_forall_eq_zero_of_unbounded_vectorField_euclideanSpace :
    ∃ (X : Π x : EuclideanSpace ℝ (Fin 2),
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)
      (w : EuclideanSpace ℝ (Fin 2) → ℝ),
      HasPolynomialVolumeBound 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ∧
      CMDiff ∞ (T% X) ∧
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ w ∧
      (∀ x, 0 ≤ w x) ∧
      (∀ x, 0 ≤ inner ℝ (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) w x) (X x)) ∧
      (∀ x, 2 * w x ≤ divergence 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) X x) ∧
      ¬ ∀ x, w x = 0 := by
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ ^ 2
  have hq_smooth : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ q :=
    (contDiff_norm_sq ℝ).contMDiff
  let X : Π x : EuclideanSpace ℝ (Fin 2),
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x := fun x ↦ x
  have hX_eq : X = (2⁻¹ : ℝ) • mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q := by
    funext x
    change x = (2⁻¹ : ℝ) • mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y ↦ ‖y‖ ^ 2) x
    rw [mgradient_norm_sq_model_space]
    change x = (2⁻¹ : ℝ) • ((2 : ℕ) • x)
    rw [two_nsmul, ← two_smul ℝ x, smul_smul]
    norm_num
  have hX_smooth : CMDiff ∞ (T% X) := by
    rw [hX_eq]
    exact (contMDiff_const (n := ∞)).smul_section (contMDiff_infty_mgradient hq_smooth)
  have hdiv : ∀ x : EuclideanSpace ℝ (Fin 2),
      divergence 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) X x = 2 := fun x ↦ by
    have hgrad_diff := ((contMDiff_infty_mgradient hq_smooth) x).mdifferentiableAt (by simp)
    rw [hX_eq, divergence_smul 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (2⁻¹ : ℝ) _ x hgrad_diff,
      ← laplaceBeltrami_def]
    change (2⁻¹ : ℝ) * laplaceBeltrami (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x = 2
    rw [laplaceBeltrami_norm_sq, finrank_euclideanSpace_fin]
    norm_num
  let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  refine ⟨X, w, hasPolynomialVolumeBound_euclideanSpace 2, hX_smooth, contMDiff_const,
    fun _ ↦ zero_le_one,
    fun x ↦ by rw [show w = fun _ ↦ (1 : ℝ) from rfl, mgradient_const]; simp,
    fun x ↦ by rw [hdiv x]; simp [w],
    fun h ↦ one_ne_zero (h 0)⟩

/-- **Sharpness of vanishing at infinity on `ℝ²`.** On the noncompact complete manifold
`EuclideanSpace ℝ (Fin 2)`, the smooth nonnegative function `w x = ‖x‖ ^ 2` satisfies
`0 ≤ laplaceBeltrami I w x` everywhere (`laplaceBeltrami I w x = 4`), fails to converge to zero
at infinity, and satisfies neither `∀ x, inner ℝ (mgradient I w x) (mgradient I w x) = 0` nor
`∀ x, w x = 0`. -/
theorem not_forall_eq_zero_of_not_convergesToZeroAtInfinity_euclideanSpace :
    ¬ CompactSpace (EuclideanSpace ℝ (Fin 2)) ∧
    ∃ w : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ w ∧
      (∀ x, 0 ≤ w x) ∧
      (∀ x, 0 ≤ laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) w x) ∧
      ¬ ConvergesToZeroAtInfinity (0 : EuclideanSpace ℝ (Fin 2)) w ∧
      (¬ ∀ x, inner ℝ (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) w x)
          (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) w x) = 0) ∧
      ¬ ∀ x, w x = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀, EuclideanSpace.single]
  have hnc : ¬ CompactSpace (EuclideanSpace ℝ (Fin 2)) := by
    intro hc
    obtain ⟨R, hR⟩ := isCompact_univ.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    set s : ℝ := max R 0 + 1
    have hs_pos : 0 < s := by positivity
    have hmem : s • e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R :=
      hR (Set.mem_univ _)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, he₀_norm, mul_one,
      Real.norm_of_nonneg hs_pos.le] at hmem
    linarith [le_max_left R 0]
  let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
  have hw_smooth : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ w :=
    (contDiff_norm_sq ℝ).contMDiff
  have hlap : ∀ x : EuclideanSpace ℝ (Fin 2),
      0 ≤ laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) w x := fun x ↦ by
    change 0 ≤ laplaceBeltrami (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x
    rw [laplaceBeltrami_norm_sq]
    positivity
  have hnot_lim : ¬ ConvergesToZeroAtInfinity (0 : EuclideanSpace ℝ (Fin 2)) w := by
    intro hlim
    have hK := isCompact_le_of_convergesToZeroAtInfinity hw_smooth.continuous hlim zero_lt_one
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    set s : ℝ := max R 1 + 1
    have hs_gt1 : 1 < s := by linarith [le_max_right R 1]
    have hmem_w : (1 : ℝ) ≤ w (s • e₀) := by
      dsimp only [w]
      rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (zero_lt_one.trans hs_gt1).le]
      nlinarith
    have hmem_ball := hR hmem_w
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, he₀_norm, mul_one,
      Real.norm_of_nonneg (zero_lt_one.trans hs_gt1).le] at hmem_ball
    linarith [le_max_left R 1]
  have hnot_grad : ¬ ∀ x : EuclideanSpace ℝ (Fin 2),
      inner ℝ (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) w x)
        (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) w x) = 0 := by
    intro h0
    have h0_e₀ := h0 e₀
    have hgrad_e₀ : mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) w e₀ = 2 • e₀ :=
      mgradient_norm_sq_model_space e₀
    rw [hgrad_e₀, inner_tangentSpace_vectorSpace] at h0_e₀
    change inner ℝ ((2 : ℕ) • e₀) ((2 : ℕ) • e₀) = 0 at h0_e₀
    rw [two_nsmul, ← two_smul ℝ e₀, real_inner_self_eq_norm_sq, norm_smul, he₀_norm] at h0_e₀
    norm_num at h0_e₀
  have hnot_w0 : ¬ ∀ x : EuclideanSpace ℝ (Fin 2), w x = 0 := by
    intro hw0
    have h1 := hw0 e₀
    dsimp only [w] at h1
    rw [he₀_norm, one_pow] at h1
    exact one_ne_zero h1
  exact ⟨hnc, w, hw_smooth, fun x ↦ sq_nonneg ‖x‖, hlap, hnot_lim, hnot_grad, hnot_w0⟩

end EuclideanSharpness

end TauCeti.Manifold
