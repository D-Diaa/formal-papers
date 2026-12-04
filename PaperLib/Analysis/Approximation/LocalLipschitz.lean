/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

/-!
# Local Lipschitz Constants, Clipped ReLU, and Network Spectral Bounds

Metric-space theory of global, pointwise local, and $\gamma$-local Lipschitz constants,
coupled with interval-bound local Lipschitz spectral certification for clipped-ReLU multilayer
perceptrons:

1. **Global, pointwise local, and $\gamma$-local Lipschitz constants
   (`namespace PaperLib.Metric`)**:
   `PaperLib.Metric.globalLipConst`, `PaperLib.Metric.localLipConstAt`,
   `PaperLib.Metric.gammaLocalLipConst`, and `PaperLib.Metric.gammaLocalLipReal` on arbitrary
   pseudometric spaces, characterized via difference inequalities and `LipschitzWith`, together
   with monotonicity in the radius $\gamma$, submultiplicativity under composition, and
   left-continuity in $\gamma$ for continuous maps on normed real vector spaces via radial
   segments.
2. **Clipped ReLU (`namespace PaperLib.Real`)**: `PaperLib.Real.reluClip`, piecewise and
   $\max/\min$ representations, global $1$-Lipschitz regularity, constancy on inactive and saturated
   intervals, and the interval-mask Lipschitz inequality.
3. **Diagonal spectral-norm masking (`namespace PaperLib.Matrix`)**: `ℓ²` operator-norm preservation
   under left, right, and two-sided multiplication by diagonal matrices with entries bounded by
   `1` in absolute value.
4. **Interval-bound local Lipschitz spectral bound (`namespace PaperLib.Approximation`)**:
   Euclidean realizations `PaperLib.Approximation.evalPrefixEucl` and
   `PaperLib.Approximation.realizeEucl`, pre-activations `PaperLib.Approximation.preAct`, valid
   interval bounds `PaperLib.Approximation.PreActBoundedOn`, varying-neuron masks
   `PaperLib.Approximation.varyingMask` and `PaperLib.Approximation.varyingDiag`, layerwise masked
   spectral norms `PaperLib.Approximation.localSpectralLayerNorm`, prefix and full spectral bounds
   `PaperLib.Approximation.localSpectralPrefixBound` and
   `PaperLib.Approximation.localSpectralBound`,
   local Lipschitz certification of clipped-ReLU MLPs, domination by the global spectral product,
   and a concrete two-layer witness exhibiting strict improvement over the global spectral bound.

## Main definitions

* `PaperLib.Metric.globalLipConst`, `PaperLib.Metric.localLipConstAt`,
  `PaperLib.Metric.gammaLocalLipConst`, `PaperLib.Metric.gammaLocalLipReal`.
* `PaperLib.Real.reluClip`.
* `PaperLib.Approximation.varyingMask`, `PaperLib.Approximation.varyingDiag`,
  `PaperLib.Approximation.activeMask`, `PaperLib.Approximation.reluClipMLP`,
  `PaperLib.Approximation.evalPrefixEucl`, `PaperLib.Approximation.realizeEucl`,
  `PaperLib.Approximation.preAct`, `PaperLib.Approximation.PreActBoundedOn`,
  `PaperLib.Approximation.currVaryingDiag`, `PaperLib.Approximation.prevVaryingDiag`,
  `PaperLib.Approximation.localSpectralMatrix`, `PaperLib.Approximation.localSpectralLayerNorm`,
  `PaperLib.Approximation.localSpectralPrefixBound`, `PaperLib.Approximation.localSpectralBound`.

## Main results

* `PaperLib.Metric.globalLipConst_le_iff`, `PaperLib.Metric.lipschitzWith_iff_globalLipConst_le`,
  `PaperLib.Metric.localLipConstAt_le_iff`, `PaperLib.Metric.gammaLocalLipConst_le_iff`,
  `PaperLib.Metric.dist_le_gammaLocalLipReal_mul`, `PaperLib.Metric.gammaLocalLipConst_mono`,
  `PaperLib.Metric.gammaLocalLipReal_mono`, `PaperLib.Metric.gammaLocalLipConst_le_localLipConstAt`,
  `PaperLib.Metric.localLipConstAt_le_globalLipConst`,
  `PaperLib.Metric.gammaLocalLipConst_of_nonpos`, `PaperLib.Metric.gammaLocalLipConst_comp_le`,
  `PaperLib.Metric.iSup_gammaLocalLipConst_Iio_eq`.
* `PaperLib.Real.reluClip_of_nonpos`, `PaperLib.Real.reluClip_of_mem_Ioo`,
  `PaperLib.Real.reluClip_of_ge`, `PaperLib.Real.reluClip_eq_max_min`,
  `PaperLib.Real.reluClip_nonneg`, `PaperLib.Real.reluClip_le`,
  `PaperLib.Real.lipschitzWith_reluClip`, `PaperLib.Real.abs_reluClip_sub_le`,
  `PaperLib.Real.reluClip_eq_zero_of_le_zero`, `PaperLib.Real.reluClip_eq_self_of_ge`,
  `PaperLib.Real.reluClip_const_of_ub_nonpos`, `PaperLib.Real.reluClip_const_of_lb_ge`,
  `PaperLib.Real.abs_reluClip_sub_le_of_mem_Icc`.
* `PaperLib.Matrix.l2_opNorm_diagonal_mul_le_of_abs_le_one`,
  `PaperLib.Matrix.l2_opNorm_mul_diagonal_le_of_abs_le_one`,
  `PaperLib.Matrix.l2_opNorm_diagonal_mul_diagonal_le_of_abs_le_one`.
* `PaperLib.Approximation.norm_evalPrefixEucl_sub_le_localSpectralPrefixBound`,
  `PaperLib.Approximation.norm_realizeEucl_sub_le_localSpectralBound`,
  `PaperLib.Approximation.gammaLocalLipReal_realizeEucl_le_localSpectralBound`,
  `PaperLib.Approximation.localSpectralBound_le_globalSpectralBound`,
  `PaperLib.Approximation.exists_twoLayer_reluClip_localSpectralBound_lt_global`.

## References

* J. Cheeger, *Differentiability of Lipschitz functions on metric measure spaces*, Geom. Funct.
  Anal. **9** (1999), 428–517, doi:10.1007/s000390050094.
* H. Rademacher, *Über partielle und totale Differenzierbarkeit von Funktionen mehrerer Variabeln
  und über die Transformation der Doppelintegrale*, Math. Ann. **79** (1919), 340–359,
  doi:10.1007/bf01498415.
* D. Preiss, *Differentiability of Lipschitz functions on Banach spaces*, J. Funct. Anal. **91**
  (1990), 312–345, doi:10.1016/0022-1236(90)90147-d.
* F. H. Clarke, *Optimization and Nonsmooth Analysis*, Classics Appl. Math. **5**, SIAM, 1990,
  doi:10.1137/1.9781611971309.
* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, rev. ed.,
  CRC Press, 2015, doi:10.1201/b18333.

## Tags

Lipschitz constant, local Lipschitz constant, clipped ReLU, neural network, spectral bound
-/

public section

open scoped NNReal ENNReal Topology Matrix

/-! ### Global, pointwise local, and $\gamma$-local Lipschitz constants -/

section MetricScope

open Metric (closedBall mem_closedBall closedBall_subset_closedBall)

namespace PaperLib.Metric

section LocalLipConst

variable {α β δ : Type*}

/-- Global extended Lipschitz constant of `f : α → β`: the supremum of `edist (f y) (f x) /
edist y x` over all distinct-distance pairs `(x, y)`. -/
noncomputable def globalLipConst [PseudoMetricSpace α] [PseudoMetricSpace β] (f : α → β) : ℝ≥0∞ :=
  ⨆ (x : α) (y : α) (_ : edist x y ≠ 0), edist (f y) (f x) / edist y x

/-- Pointwise local extended Lipschitz constant of `f : α → β` at `x`: the supremum of
`edist (f y) (f x) / edist y x` over all `y` with `edist y x ≠ 0`. -/
noncomputable def localLipConstAt [PseudoMetricSpace α] [PseudoMetricSpace β]
    (f : α → β) (x : α) : ℝ≥0∞ :=
  ⨆ (y : α) (_ : edist y x ≠ 0), edist (f y) (f x) / edist y x

/-- $\gamma$-local extended Lipschitz constant of `f : α → β` centered at `x`: the supremum of
`edist (f y) (f x) / edist y x` over `y ∈ closedBall x γ` with `edist y x ≠ 0`. -/
noncomputable def gammaLocalLipConst [PseudoMetricSpace α] [PseudoMetricSpace β]
    (f : α → β) (x : α) (γ : ℝ) : ℝ≥0∞ :=
  ⨆ (y ∈ closedBall x γ) (_ : edist y x ≠ 0), edist (f y) (f x) / edist y x

/-- Real-valued $\gamma$-local Lipschitz constant `(gammaLocalLipConst f x γ).toReal`
(defaulting to `0` when infinite). -/
noncomputable def gammaLocalLipReal [PseudoMetricSpace α] [PseudoMetricSpace β]
    (f : α → β) (x : α) (γ : ℝ) : ℝ :=
  (gammaLocalLipConst f x γ).toReal

theorem globalLipConst_def [PseudoMetricSpace α] [PseudoMetricSpace β] (f : α → β) :
    globalLipConst f = ⨆ (x : α) (y : α) (_ : edist x y ≠ 0), edist (f y) (f x) / edist y x := by
  rfl

theorem localLipConstAt_def [PseudoMetricSpace α] [PseudoMetricSpace β] (f : α → β) (x : α) :
    localLipConstAt f x = ⨆ (y : α) (_ : edist y x ≠ 0), edist (f y) (f x) / edist y x := by
  rfl

theorem gammaLocalLipConst_def [PseudoMetricSpace α] [PseudoMetricSpace β]
    (f : α → β) (x : α) (γ : ℝ) :
    gammaLocalLipConst f x γ =
      ⨆ (y ∈ closedBall x γ) (_ : edist y x ≠ 0), edist (f y) (f x) / edist y x := by
  rfl

theorem gammaLocalLipReal_def [PseudoMetricSpace α] [PseudoMetricSpace β]
    (f : α → β) (x : α) (γ : ℝ) :
    gammaLocalLipReal f x γ = (gammaLocalLipConst f x γ).toReal := by
  rfl

theorem gammaLocalLipReal_nonneg [PseudoMetricSpace α] [PseudoMetricSpace β]
    (f : α → β) (x : α) (γ : ℝ) : 0 ≤ gammaLocalLipReal f x γ :=
  ENNReal.toReal_nonneg

section PseudoMetric

variable [PseudoMetricSpace α] [PseudoMetricSpace β]

theorem globalLipConst_le_iff_ne_zero {f : α → β} {K : ℝ≥0∞} :
    globalLipConst f ≤ K ↔ ∀ x y : α, edist x y ≠ 0 → edist (f y) (f x) ≤ K * edist y x := by
  simp only [globalLipConst_def, iSup_le_iff]
  refine ⟨fun h x y hne ↦ ?_, fun h x y hne ↦ ?_⟩
  · have hyx : edist y x ≠ 0 := by rwa [edist_comm]
    exact (ENNReal.div_le_iff_le_mul (.inl hyx) (.inl (edist_ne_top y x))).mp (h x y hne)
  · have hyx : edist y x ≠ 0 := by rwa [edist_comm]
    exact (ENNReal.div_le_iff_le_mul (.inl hyx) (.inl (edist_ne_top y x))).mpr (h x y hne)

theorem localLipConstAt_le_iff_ne_zero {f : α → β} {x : α} {K : ℝ≥0∞} :
    localLipConstAt f x ≤ K ↔ ∀ y : α, edist y x ≠ 0 → edist (f y) (f x) ≤ K * edist y x := by
  simp only [localLipConstAt_def, iSup_le_iff]
  exact ⟨fun h y hne ↦
      (ENNReal.div_le_iff_le_mul (.inl hne) (.inl (edist_ne_top y x))).mp (h y hne),
    fun h y hne ↦
      (ENNReal.div_le_iff_le_mul (.inl hne) (.inl (edist_ne_top y x))).mpr (h y hne)⟩

theorem gammaLocalLipConst_le_iff_ne_zero {f : α → β} {x : α} {γ : ℝ} {K : ℝ≥0∞} :
    gammaLocalLipConst f x γ ≤ K ↔
      ∀ y ∈ closedBall x γ, edist y x ≠ 0 → edist (f y) (f x) ≤ K * edist y x := by
  simp only [gammaLocalLipConst_def, iSup_le_iff]
  exact ⟨fun h y hy hne ↦
      (ENNReal.div_le_iff_le_mul (.inl hne) (.inl (edist_ne_top y x))).mp (h y hy hne),
    fun h y hy hne ↦
      (ENNReal.div_le_iff_le_mul (.inl hne) (.inl (edist_ne_top y x))).mpr (h y hy hne)⟩

theorem globalLipConst_le_of_lipschitzWith {f : α → β} {K : ℝ≥0} (hf : LipschitzWith K f) :
    globalLipConst f ≤ K :=
  globalLipConst_le_iff_ne_zero.mpr fun x y _ ↦ hf y x

/-- Monotonicity of `gammaLocalLipConst` in the radius `γ`. -/
theorem gammaLocalLipConst_mono (f : α → β) (x : α) {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) :
    gammaLocalLipConst f x γ₁ ≤ gammaLocalLipConst f x γ₂ :=
  gammaLocalLipConst_le_iff_ne_zero.mpr fun y hy hne ↦
    gammaLocalLipConst_le_iff_ne_zero.mp le_rfl y (closedBall_subset_closedBall hγ hy) hne

/-- Monotonicity of `gammaLocalLipReal` in the radius `γ` when finite at the larger radius. -/
theorem gammaLocalLipReal_mono (f : α → β) (x : α) {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂)
    (hfin : gammaLocalLipConst f x γ₂ ≠ ⊤) :
    gammaLocalLipReal f x γ₁ ≤ gammaLocalLipReal f x γ₂ :=
  ENNReal.toReal_mono hfin (gammaLocalLipConst_mono f x hγ)

theorem gammaLocalLipConst_le_localLipConstAt (f : α → β) (x : α) (γ : ℝ) :
    gammaLocalLipConst f x γ ≤ localLipConstAt f x :=
  gammaLocalLipConst_le_iff_ne_zero.mpr fun y _ hne ↦
    localLipConstAt_le_iff_ne_zero.mp le_rfl y hne

theorem localLipConstAt_le_globalLipConst (f : α → β) (x : α) :
    localLipConstAt f x ≤ globalLipConst f :=
  localLipConstAt_le_iff_ne_zero.mpr fun y hne ↦
    globalLipConst_le_iff_ne_zero.mp le_rfl x y (by rwa [edist_comm])

/-- On a closed ball of nonpositive radius, `gammaLocalLipConst` vanishes. -/
theorem gammaLocalLipConst_of_nonpos (f : α → β) (x : α) {γ : ℝ} (hγ : γ ≤ 0) :
    gammaLocalLipConst f x γ = 0 := by
  rw [← le_zero_iff, gammaLocalLipConst_le_iff_ne_zero]
  intro y hy hne
  have hd : dist y x ≤ 0 := (mem_closedBall.mp hy).trans hγ
  have h0 : dist y x = 0 := le_antisymm hd dist_nonneg
  exact False.elim (hne (by rw [edist_dist, h0, ENNReal.ofReal_zero]))

@[simp, grind =]
theorem gammaLocalLipReal_of_nonpos (f : α → β) (x : α) {γ : ℝ} (hγ : γ ≤ 0) :
    gammaLocalLipReal f x γ = 0 := by
  simp [gammaLocalLipReal_def, gammaLocalLipConst_of_nonpos f x hγ]

/-- An explicit radial distance bound on `closedBall x γ` bounds both `gammaLocalLipConst`
and `gammaLocalLipReal`. -/
theorem gammaLocalLipConst_le_of_forall_dist_le {f : α → β} {x : α} {γ K : ℝ} (hK : 0 ≤ K)
    (h : ∀ y ∈ closedBall x γ, dist (f y) (f x) ≤ K * dist y x) :
    gammaLocalLipConst f x γ ≤ ENNReal.ofReal K := by
  refine gammaLocalLipConst_le_iff_ne_zero.mpr fun y hy _ ↦ ?_
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul hK]
  exact ENNReal.ofReal_le_ofReal (h y hy)

theorem gammaLocalLipReal_le_of_forall_dist_le {f : α → β} {x : α} {γ K : ℝ} (hK : 0 ≤ K)
    (h : ∀ y ∈ closedBall x γ, dist (f y) (f x) ≤ K * dist y x) :
    gammaLocalLipReal f x γ ≤ K :=
  (ENNReal.toReal_le_of_le_ofReal hK (gammaLocalLipConst_le_of_forall_dist_le hK h))

end PseudoMetric

section MetricDomain

variable [MetricSpace α] [PseudoMetricSpace β]

theorem globalLipConst_le_iff {f : α → β} {K : ℝ≥0∞} :
    globalLipConst f ≤ K ↔ ∀ x y : α, edist (f y) (f x) ≤ K * edist y x := by
  rw [globalLipConst_le_iff_ne_zero]
  refine ⟨fun h x y ↦ ?_, fun h x y _ ↦ h x y⟩
  by_cases hne : edist x y = 0
  · rw [edist_eq_zero.mp hne, edist_self]; exact zero_le
  · exact h x y hne

theorem lipschitzWith_iff_globalLipConst_le {f : α → β} {K : ℝ≥0} :
    LipschitzWith K f ↔ globalLipConst f ≤ K := by
  rw [globalLipConst_le_iff]
  exact ⟨fun h x y ↦ h y x, fun h x y ↦ h y x⟩

theorem localLipConstAt_le_iff {f : α → β} {x : α} {K : ℝ≥0∞} :
    localLipConstAt f x ≤ K ↔ ∀ y : α, edist (f y) (f x) ≤ K * edist y x := by
  rw [localLipConstAt_le_iff_ne_zero]
  refine ⟨fun h y ↦ ?_, fun h y _ ↦ h y⟩
  by_cases hne : edist y x = 0
  · rw [edist_eq_zero.mp hne, edist_self]; exact zero_le
  · exact h y hne

theorem gammaLocalLipConst_le_iff {f : α → β} {x : α} {γ : ℝ} {K : ℝ≥0∞} :
    gammaLocalLipConst f x γ ≤ K ↔
      ∀ y ∈ closedBall x γ, edist (f y) (f x) ≤ K * edist y x := by
  rw [gammaLocalLipConst_le_iff_ne_zero]
  refine ⟨fun h y hy ↦ ?_, fun h y hy _ ↦ h y hy⟩
  by_cases hne : edist y x = 0
  · rw [edist_eq_zero.mp hne, edist_self]; exact zero_le
  · exact h y hy hne

/-- Radial distance bound in terms of `gammaLocalLipReal` when `gammaLocalLipConst` is finite. -/
theorem dist_le_gammaLocalLipReal_mul {f : α → β} {x y : α} {γ : ℝ}
    (hfin : gammaLocalLipConst f x γ ≠ ⊤) (hy : y ∈ closedBall x γ) :
    dist (f y) (f x) ≤ gammaLocalLipReal f x γ * dist y x := by
  have he : edist (f y) (f x) ≤ gammaLocalLipConst f x γ * edist y x :=
    gammaLocalLipConst_le_iff.mp le_rfl y hy
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_toReal hfin,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at he
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg dist_nonneg)).mp he

end MetricDomain

section Composition

variable [PseudoMetricSpace α] [MetricSpace β] [PseudoMetricSpace δ]

/-- Submultiplicativity of `gammaLocalLipConst` under composition when `f` maps
`closedBall x γ` into `closedBall (f x) γ₂`. -/
theorem gammaLocalLipConst_comp_le {g : β → δ} {f : α → β} {x : α} {γ γ₂ : ℝ}
    (hmap : ∀ y ∈ closedBall x γ, f y ∈ closedBall (f x) γ₂) :
    gammaLocalLipConst (g ∘ f) x γ ≤
      gammaLocalLipConst g (f x) γ₂ * gammaLocalLipConst f x γ := by
  refine gammaLocalLipConst_le_iff_ne_zero.mpr fun y hy hy_ne ↦ ?_
  by_cases hf0 : edist (f y) (f x) = 0
  · rw [Function.comp_apply, Function.comp_apply, edist_eq_zero.mp hf0, edist_self]
    exact zero_le
  · have hg : edist (g (f y)) (g (f x)) ≤
        gammaLocalLipConst g (f x) γ₂ * edist (f y) (f x) :=
      gammaLocalLipConst_le_iff_ne_zero.mp le_rfl (f y) (hmap y hy) hf0
    have hf : edist (f y) (f x) ≤ gammaLocalLipConst f x γ * edist y x :=
      gammaLocalLipConst_le_iff_ne_zero.mp le_rfl y hy hy_ne
    exact hg.trans (by rw [mul_assoc]; exact mul_le_mul_right hf _)

end Composition

section LeftContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace β]

/-- Left-continuity of `gammaLocalLipConst` in the radius `γ₀ > 0` for maps continuous on
`closedBall x γ₀` in a real normed space. -/
theorem iSup_gammaLocalLipConst_Iio_eq {f : E → β} {x : E} {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hf : ContinuousOn f (closedBall x γ₀)) :
    (⨆ (γ : {γ : ℝ // γ < γ₀}), gammaLocalLipConst f x γ.1) = gammaLocalLipConst f x γ₀ := by
  apply le_antisymm
  · exact iSup_le fun γ ↦ gammaLocalLipConst_mono f x γ.2.le
  · set L : ℝ≥0∞ := ⨆ (γ : {γ : ℝ // γ < γ₀}), gammaLocalLipConst f x γ.1
    refine gammaLocalLipConst_le_iff_ne_zero.mpr fun y hy hne ↦ ?_
    rcases lt_or_eq_of_le (mem_closedBall.mp hy) with hlt | heq
    · have hle : gammaLocalLipConst f x (dist y x) ≤ L := le_iSup (fun γ : {γ : ℝ // γ < γ₀} ↦
        gammaLocalLipConst f x γ.1) ⟨dist y x, hlt⟩
      exact (gammaLocalLipConst_le_iff_ne_zero.mp le_rfl y (mem_closedBall.mpr le_rfl)
        hne).trans (mul_le_mul_left hle _)
    · let z : ℝ → E := fun t ↦ x + t • (y - x)
      have hz_dist : ∀ t : ℝ, 0 ≤ t → dist (z t) x = t * γ₀ := fun t ht ↦ by
        simp [z, norm_smul, Real.norm_of_nonneg ht, ← dist_eq_norm, heq]
      have hz_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, z t ∈ closedBall x γ₀ := fun t ht ↦ by
        rw [mem_closedBall, hz_dist t ht.1]
        nlinarith [ht.2, hγ₀]
      have hz_cont : Continuous z := by fun_prop
      have hz_tend : Filter.Tendsto z (𝓝[<] (1 : ℝ)) (𝓝[closedBall x γ₀] y) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hz1 : z 1 = y := by simp [z]
          rw [← hz1]
          exact hz_cont.continuousWithinAt.tendsto
        · exact Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht ↦
            hz_mem t ⟨ht.1.le, ht.2.le⟩
      have hfz : Filter.Tendsto (fun t ↦ edist (f (z t)) (f x)) (𝓝[<] (1 : ℝ))
          (𝓝 (edist (f y) (f x))) := by
        have hf_lim : Filter.Tendsto (fun t ↦ f (z t)) (𝓝[<] (1 : ℝ)) (𝓝 (f y)) :=
          (hf.continuousWithinAt hy).tendsto.comp hz_tend
        have hd_lim : Filter.Tendsto (fun t ↦ dist (f (z t)) (f x)) (𝓝[<] (1 : ℝ))
            (𝓝 (dist (f y) (f x))) := hf_lim.dist tendsto_const_nhds
        have hd_lim' : Filter.Tendsto (fun t ↦ ENNReal.ofReal (dist (f (z t)) (f x)))
            (𝓝[<] (1 : ℝ)) (𝓝 (ENNReal.ofReal (dist (f y) (f x)))) :=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp hd_lim
        simpa only [edist_dist] using hd_lim'
      refine le_of_tendsto hfz ?_
      refine Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht ↦ ?_
      have ht_pos : 0 < t := ht.1
      have hzt_lt : t * γ₀ < γ₀ := mul_lt_of_lt_one_left hγ₀ ht.2
      have hzt_ne : edist (z t) x ≠ 0 := by
        rw [edist_dist, hz_dist t ht_pos.le]
        exact (ENNReal.ofReal_pos.mpr (mul_pos ht_pos hγ₀)).ne'
      have hle_t : gammaLocalLipConst f x (t * γ₀) ≤ L :=
        le_iSup (fun γ : {γ : ℝ // γ < γ₀} ↦ gammaLocalLipConst f x γ.1) ⟨t * γ₀, hzt_lt⟩
      have hbound := gammaLocalLipConst_le_iff_ne_zero.mp hle_t (z t)
        (mem_closedBall.mpr (hz_dist t ht_pos.le).le) hzt_ne
      have hed : edist (z t) x ≤ edist y x := by
        rw [edist_dist, edist_dist, hz_dist t ht_pos.le, heq]
        exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hγ₀.le ht.2.le)
      exact hbound.trans (mul_le_mul_right hed L)

end LeftContinuity

section Witnesses

/-- Nontrivial witness on `ℝ`: the identity map has `gammaLocalLipConst id x γ = 1` for `γ > 0`. -/
theorem gammaLocalLipConst_id_real (x : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    gammaLocalLipConst (id : ℝ → ℝ) x γ = 1 := by
  apply le_antisymm
  · exact gammaLocalLipConst_le_iff.mpr fun y _ ↦ by simp
  · refine le_trans ?_ (le_iSup₂ (f := fun y (_ : y ∈ closedBall x γ) ↦
      ⨆ (_ : edist y x ≠ 0), edist y x / edist y x) (x + γ)
      (mem_closedBall.mpr (by simp [abs_of_pos hγ])))
    have hne : edist (x + γ) x ≠ 0 := by simp [edist_dist, hγ.ne']
    exact le_trans (by rw [ENNReal.div_self hne (edist_ne_top _ _)])
      (le_iSup (fun (_ : edist (x + γ) x ≠ 0) ↦ edist (x + γ) x / edist (x + γ) x) hne)

/-- Sharpness witness for `iSup_gammaLocalLipConst_Iio_eq`: without continuity on the boundary
of `closedBall 0 1`, the left limit of `gammaLocalLipConst` can be strictly smaller than the value
at `γ₀ = 1`. -/
theorem exists_gammaLocalLipConst_strict_jump_discontinuous :
    ∃ f : ℝ → ℝ,
      (⨆ (γ : {γ : ℝ // γ < 1}), gammaLocalLipConst f 0 γ.1) = 0 ∧
        gammaLocalLipConst f 0 1 = 1 := by
  classical
  let f : ℝ → ℝ := fun t ↦ if |t| < 1 then 0 else 1
  refine ⟨f, ?_, ?_⟩
  · apply le_antisymm _ zero_le
    refine iSup_le fun ⟨γ, hγ⟩ ↦ gammaLocalLipConst_le_iff.mpr fun y hy ↦ ?_
    have hy' : |y| < 1 := by
      have hd : |y| ≤ γ := by simpa [Real.dist_eq] using mem_closedBall.mp hy
      exact hd.trans_lt hγ
    simp [f, hy']
  · apply le_antisymm
    · refine gammaLocalLipConst_le_iff.mpr fun y hy ↦ ?_
      have hd : |y| ≤ 1 := by simpa [Real.dist_eq] using mem_closedBall.mp hy
      by_cases hlt : |y| < 1
      · simp [f, hlt]
      · have hy1 : |y| = 1 := le_antisymm hd (not_lt.mp hlt)
        simp [f, edist_dist, hy1]
    · have h1mem : (1 : ℝ) ∈ closedBall (0 : ℝ) 1 := by
        simp [mem_closedBall]
      have h1ne : edist (1 : ℝ) 0 ≠ 0 := by simp
      refine le_trans ?_ (le_iSup₂ (f := fun y (_ : y ∈ closedBall (0 : ℝ) 1) ↦
        ⨆ (_ : edist y 0 ≠ 0), edist (f y) (f 0) / edist y 0) 1 h1mem)
      exact le_trans (by simp [f])
        (le_iSup (fun (_ : edist (1 : ℝ) 0 ≠ 0) ↦ edist (f 1) (f 0) / edist (1 : ℝ) 0) h1ne)

end Witnesses

end LocalLipConst

end PaperLib.Metric

end MetricScope

/-! ### Clipped ReLU activation -/

section RealScope

open Real (dist_eq)

namespace PaperLib.Real

section ReluClip

/-- The clipped ReLU activation `reluClip θ x = min (max x 0) θ` (defined piecewise so it agrees
with `0` for `x ≤ 0`, `x` for `0 < x < θ`, and `θ` for `θ ≤ x`). -/
noncomputable def reluClip (θ x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x < θ then x else θ

theorem reluClip_def (θ x : ℝ) :
    reluClip θ x = if x ≤ 0 then 0 else if x < θ then x else θ := by
  rfl

@[simp, grind =]
theorem reluClip_of_nonpos {θ x : ℝ} (hx : x ≤ 0) : reluClip θ x = 0 := by
  simp [reluClip_def, hx]

theorem reluClip_eq_zero_of_le_zero {θ x : ℝ} (hx : x ≤ 0) : reluClip θ x = 0 :=
  reluClip_of_nonpos hx

theorem reluClip_of_mem_Ioo {θ x : ℝ} (hx : x ∈ Set.Ioo 0 θ) : reluClip θ x = x := by
  simp [reluClip_def, not_le.mpr hx.1, hx.2]

theorem reluClip_of_ge {θ x : ℝ} (hθ : 0 ≤ θ) (hx : θ ≤ x) : reluClip θ x = θ := by
  by_cases hx0 : x ≤ 0
  · have : θ = 0 := le_antisymm (hx.trans hx0) hθ
    rw [reluClip_of_nonpos hx0, this]
  · simp [reluClip_def, hx0, not_lt.mpr hx]

theorem reluClip_eq_self_of_ge {θ x : ℝ} (hx0 : 0 ≤ x) (hxθ : x ≤ θ) : reluClip θ x = x := by
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · exact reluClip_of_nonpos le_rfl
  · rcases eq_or_lt_of_le hxθ with rfl | hlt
    · exact reluClip_of_ge hx0 le_rfl
    · exact reluClip_of_mem_Ioo ⟨hpos, hlt⟩

@[simp, grind =]
theorem reluClip_zero (x : ℝ) : reluClip 0 x = 0 := by
  by_cases hx : x ≤ 0
  · exact reluClip_of_nonpos hx
  · exact reluClip_of_ge le_rfl (le_of_not_ge hx)

theorem reluClip_eq_max_min {θ : ℝ} (hθ : 0 ≤ θ) (x : ℝ) :
    reluClip θ x = max 0 (min x θ) := by
  by_cases hx0 : x ≤ 0
  · rw [reluClip_of_nonpos hx0, max_eq_left (min_le_left x θ |>.trans hx0)]
  · push Not at hx0
    by_cases hxθ : x < θ
    · rw [reluClip_of_mem_Ioo ⟨hx0, hxθ⟩, min_eq_left hxθ.le, max_eq_right hx0.le]
    · push Not at hxθ
      rw [reluClip_of_ge hθ hxθ, min_eq_right hxθ, max_eq_right hθ]

theorem reluClip_eq_min_max {θ : ℝ} (hθ : 0 ≤ θ) (x : ℝ) :
    reluClip θ x = min (max 0 x) θ := by
  rw [reluClip_eq_max_min hθ]
  by_cases hx0 : x ≤ 0
  · rw [max_eq_left hx0, min_eq_left hθ, max_eq_left ((min_le_left _ _).trans hx0)]
  · push Not at hx0
    rw [max_eq_right hx0.le]
    by_cases hxθ : x ≤ θ
    · rw [min_eq_left hxθ, max_eq_right hx0.le]
    · push Not at hxθ
      rw [min_eq_right hxθ.le, max_eq_right hθ]

theorem reluClip_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (x : ℝ) : 0 ≤ reluClip θ x := by
  rw [reluClip_eq_max_min hθ]
  exact le_max_left 0 _

theorem reluClip_le {θ : ℝ} (hθ : 0 ≤ θ) (x : ℝ) : reluClip θ x ≤ θ := by
  rw [reluClip_eq_min_max hθ]
  exact min_le_right _ θ

/-- Clipped ReLU with threshold `θ ≥ 0` is globally `1`-Lipschitz. -/
theorem lipschitzWith_reluClip {θ : ℝ} (hθ : 0 ≤ θ) : LipschitzWith 1 (reluClip θ) := by
  have hfun : reluClip θ = fun x ↦ max 0 (min x θ) := funext (reluClip_eq_max_min hθ)
  rw [hfun]
  exact (LipschitzWith.id.min_const θ).const_max 0

theorem abs_reluClip_sub_le {θ : ℝ} (hθ : 0 ≤ θ) (u v : ℝ) :
    |reluClip θ u - reluClip θ v| ≤ |u - v| := by
  simpa only [dist_eq, NNReal.coe_one, one_mul] using
    (lipschitzWith_reluClip hθ).dist_le_mul u v

/-- On any interval bounded above by `0`, `reluClip θ` is identically `0` and hence constant. -/
theorem reluClip_const_of_ub_nonpos {θ ub u v : ℝ} (hub : ub ≤ 0) (hu : u ≤ ub) (hv : v ≤ ub) :
    reluClip θ u = reluClip θ v := by
  rw [reluClip_of_nonpos (hu.trans hub), reluClip_of_nonpos (hv.trans hub)]

/-- On any interval bounded below by `θ ≥ 0`, `reluClip θ` is identically `θ` and hence constant. -/
theorem reluClip_const_of_lb_ge {θ lb u v : ℝ} (hθ : 0 ≤ θ) (hlb : θ ≤ lb)
    (hu : lb ≤ u) (hv : lb ≤ v) :
    reluClip θ u = reluClip θ v := by
  rw [reluClip_of_ge hθ (hlb.trans hu), reluClip_of_ge hθ (hlb.trans hv)]

/-- Interval-mask difference bound for `reluClip θ`: on `[lb, ub]`, the Lipschitz constant drops to
`0` whenever `ub ≤ 0` or `θ ≤ lb`. -/
theorem abs_reluClip_sub_le_of_mem_Icc {θ lb ub u v : ℝ} (hθ : 0 ≤ θ)
    (hu : u ∈ Set.Icc lb ub) (hv : v ∈ Set.Icc lb ub) :
    |reluClip θ u - reluClip θ v| ≤ (if 0 < ub ∧ lb < θ then (1 : ℝ) else 0) * |u - v| := by
  split_ifs with h
  · simpa using abs_reluClip_sub_le hθ u v
  · rw [zero_mul, abs_nonpos_iff, sub_eq_zero]
    rw [not_and_or, not_lt, not_lt] at h
    rcases h with hub | hlb
    · exact reluClip_const_of_ub_nonpos hub hu.2 hv.2
    · exact reluClip_const_of_lb_ge hθ hlb hu.1 hv.1

end ReluClip

end PaperLib.Real

end RealScope

/-! ### Diagonal spectral-norm masking -/

section MatrixScope

open Matrix (diagonal l2_opNorm_diagonal l2_opNorm_mul)
open scoped Matrix.Norms.L2Operator

namespace PaperLib.Matrix

section DiagonalSpectralMask

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Left multiplication by a diagonal matrix with entries bounded by `1` in absolute value does
not increase the `ℓ²` operator norm. -/
theorem l2_opNorm_diagonal_mul_le_of_abs_le_one [DecidableEq m] [DecidableEq n] {d₁ : m → ℝ}
    (hd₁ : ∀ i, |d₁ i| ≤ 1) (W : Matrix m n ℝ) :
    ‖diagonal d₁ * W‖ ≤ ‖W‖ := by
  have hd_le : ‖(diagonal d₁ : Matrix m m ℝ)‖ ≤ 1 := by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      simpa [Real.norm_eq_abs] using hd₁ i
  calc ‖diagonal d₁ * W‖ ≤ ‖diagonal d₁‖ * ‖W‖ := l2_opNorm_mul _ _
    _ ≤ 1 * ‖W‖ := mul_le_mul_of_nonneg_right hd_le (norm_nonneg W)
    _ = ‖W‖ := one_mul _

/-- Right multiplication by a diagonal matrix with entries bounded by `1` in absolute value does
not increase the `ℓ²` operator norm. -/
theorem l2_opNorm_mul_diagonal_le_of_abs_le_one [DecidableEq n] (W : Matrix m n ℝ) {d₂ : n → ℝ}
    (hd₂ : ∀ j, |d₂ j| ≤ 1) :
    ‖W * diagonal d₂‖ ≤ ‖W‖ := by
  have hd_le : ‖(diagonal d₂ : Matrix n n ℝ)‖ ≤ 1 := by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
      simpa [Real.norm_eq_abs] using hd₂ j
  calc ‖W * diagonal d₂‖ ≤ ‖W‖ * ‖diagonal d₂‖ := l2_opNorm_mul _ _
    _ ≤ ‖W‖ * 1 := mul_le_mul_of_nonneg_left hd_le (norm_nonneg W)
    _ = ‖W‖ := mul_one _

/-- Two-sided multiplication by diagonal matrices with entries bounded by `1` in absolute value
does not increase the `ℓ²` operator norm. -/
theorem l2_opNorm_diagonal_mul_diagonal_le_of_abs_le_one [DecidableEq m] [DecidableEq n]
    {d₁ : m → ℝ} {d₂ : n → ℝ} (hd₁ : ∀ i, |d₁ i| ≤ 1) (W : Matrix m n ℝ)
    (hd₂ : ∀ j, |d₂ j| ≤ 1) :
    ‖diagonal d₁ * W * diagonal d₂‖ ≤ ‖W‖ :=
  (l2_opNorm_mul_diagonal_le_of_abs_le_one (diagonal d₁ * W) hd₂).trans
    (l2_opNorm_diagonal_mul_le_of_abs_le_one hd₁ W)

end DiagonalSpectralMask

end PaperLib.Matrix

end MatrixScope

/-! ### Interval-bound local Lipschitz spectral bound for clipped-ReLU MLPs -/

namespace PaperLib.Approximation

open TauCeti.Neuromanifold (MLPSpec)
open scoped Matrix.Norms.L2Operator

section MasksAndRealization

/-- Indicator mask for coordinates whose pre-activation interval `[lb i, ub i]` overlaps `(0, θ)`
(`1` if `0 < ub i ∧ lb i < θ`, `0` otherwise). -/
noncomputable def varyingMask (θ : ℝ) {n : ℕ} (lb ub : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if 0 < ub i ∧ lb i < θ then 1 else 0

/-- Diagonal masking matrix associated to `varyingMask θ lb ub`. -/
noncomputable def varyingDiag (θ : ℝ) {n : ℕ} (lb ub : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (varyingMask θ lb ub)

/-- Indicator mask for coordinates guaranteed to lie in the linear region `[0, θ]`. -/
noncomputable def activeMask (θ : ℝ) {n : ℕ} (lb ub : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if 0 ≤ lb i ∧ ub i ≤ θ then 1 else 0

/-- Definitional unfolding lemma for `varyingMask`. -/
theorem varyingMask_def (θ : ℝ) {n : ℕ} (lb ub : Fin n → ℝ) :
    varyingMask θ lb ub = fun i ↦ if 0 < ub i ∧ lb i < θ then 1 else 0 := by
  rfl

/-- Definitional unfolding lemma for `varyingDiag`. -/
theorem varyingDiag_def (θ : ℝ) {n : ℕ} (lb ub : Fin n → ℝ) :
    varyingDiag θ lb ub = Matrix.diagonal (varyingMask θ lb ub) := by
  rfl

/-- Definitional unfolding lemma for `activeMask`. -/
theorem activeMask_def (θ : ℝ) {n : ℕ} (lb ub : Fin n → ℝ) :
    activeMask θ lb ub = fun i ↦ if 0 ≤ lb i ∧ ub i ≤ θ then 1 else 0 := by
  rfl

theorem abs_varyingMask_le_one (θ : ℝ) {n : ℕ} (lb ub : Fin n → ℝ) (i : Fin n) :
    |varyingMask θ lb ub i| ≤ 1 := by
  rw [varyingMask_def]
  dsimp only
  split_ifs <;> norm_num

theorem varyingMask_mul_self (θ : ℝ) {n : ℕ} (lb ub : Fin n → ℝ) (i : Fin n) :
    varyingMask θ lb ub i * varyingMask θ lb ub i = varyingMask θ lb ub i := by
  rw [varyingMask_def]
  dsimp only
  split_ifs <;> norm_num

/-- The depth-`L` MLP specification with widths `width` and hidden activation
`PaperLib.Real.reluClip θ` on every hidden layer. -/
noncomputable abbrev reluClipMLP (θ : ℝ) {L : ℕ} (width : Fin (L + 1) → ℕ) : MLPSpec ℝ L where
  width := width
  activation _ := PaperLib.Real.reluClip θ

@[simp]
theorem reluClipMLP_width (θ : ℝ) {L : ℕ} (width : Fin (L + 1) → ℕ) :
    (reluClipMLP θ width).width = width :=
  rfl

@[simp]
theorem reluClipMLP_activation (θ : ℝ) {L : ℕ} (width : Fin (L + 1) → ℕ) (j : Fin (L - 1)) :
    (reluClipMLP θ width).activation j = PaperLib.Real.reluClip θ :=
  rfl

/-- Prefix evaluation of an MLP on Euclidean spaces `EuclideanSpace ℝ (Fin _)`. -/
def evalPrefixEucl {L : ℕ} (A : MLPSpec ℝ L) (params : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (k : Fin (L + 1)) :
    EuclideanSpace ℝ (Fin (A.width k)) :=
  WithLp.toLp 2 (A.evalPrefix params (WithLp.ofLp x) k)

/-- Full Euclidean realization of an MLP. -/
def realizeEucl {L : ℕ} (A : MLPSpec ℝ L) (params : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    EuclideanSpace ℝ (Fin (A.width (Fin.last L))) :=
  WithLp.toLp 2 (A.realize params (WithLp.ofLp x))

theorem evalPrefixEucl_def {L : ℕ} (A : MLPSpec ℝ L) (params : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (k : Fin (L + 1)) :
    evalPrefixEucl A params x k = WithLp.toLp 2 (A.evalPrefix params (WithLp.ofLp x) k) := by
  rfl

theorem realizeEucl_def {L : ℕ} (A : MLPSpec ℝ L) (params : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    realizeEucl A params x = WithLp.toLp 2 (A.realize params (WithLp.ofLp x)) := by
  rfl

@[simp]
theorem evalPrefixEucl_zero {L : ℕ} (A : MLPSpec ℝ L) (params : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    evalPrefixEucl A params x 0 = x := by
  ext i
  simp [evalPrefixEucl_def]

theorem evalPrefixEucl_last {L : ℕ} (A : MLPSpec ℝ L) (params : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    evalPrefixEucl A params x (Fin.last L) = realizeEucl A params x := by
  rw [evalPrefixEucl_def, realizeEucl_def, MLPSpec.realize_def]

/-- Pre-activation vector at layer `k : Fin L`: `(params k).1 *ᵥ h_k + (params k).2`. -/
def preAct {L : ℕ} (A : MLPSpec ℝ L) (params : A.Parameters)
    (x : Fin (A.width 0) → ℝ) (k : Fin L) : Fin (A.width k.succ) → ℝ :=
  (params k).1 *ᵥ (A.evalPrefix params x k.castSucc) + (params k).2

theorem preAct_def {L : ℕ} (A : MLPSpec ℝ L) (params : A.Parameters)
    (x : Fin (A.width 0) → ℝ) (k : Fin L) :
    preAct A params x k = (params k).1 *ᵥ (A.evalPrefix params x k.castSucc) + (params k).2 := by
  rfl

theorem evalPrefix_succ_eq_layerActivation_preAct {L : ℕ} (A : MLPSpec ℝ L) (params : A.Parameters)
    (x : Fin (A.width 0) → ℝ) (k : Fin L) (j : Fin (A.width k.succ)) :
    A.evalPrefix params x k.succ j = A.layerActivation k (preAct A params x k j) := by
  rw [MLPSpec.evalPrefix_succ, preAct_def]
  rfl

/-- Coordinatewise pre-activation interval bounds `[lb k i, ub k i]` over
`Metric.closedBall x γ`. -/
def PreActBoundedOn {L : ℕ} (A : MLPSpec ℝ L) (params : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (γ : ℝ)
    (lb ub : (k : Fin L) → Fin (A.width k.succ) → ℝ) : Prop :=
  ∀ y ∈ Metric.closedBall x γ, ∀ (k : Fin L) (i : Fin (A.width k.succ)),
    lb k i ≤ preAct A params (WithLp.ofLp y) k i ∧
      preAct A params (WithLp.ofLp y) k i ≤ ub k i

theorem preActBoundedOn_def {L : ℕ} (A : MLPSpec ℝ L) (params : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (γ : ℝ)
    (lb ub : (k : Fin L) → Fin (A.width k.succ) → ℝ) :
    PreActBoundedOn A params x γ lb ub ↔
      ∀ y ∈ Metric.closedBall x γ, ∀ (k : Fin L) (i : Fin (A.width k.succ)),
        lb k i ≤ preAct A params (WithLp.ofLp y) k i ∧
          preAct A params (WithLp.ofLp y) k i ≤ ub k i :=
  Iff.rfl

end MasksAndRealization

section LocalSpectralBound

/-- Left diagonal mask at layer `k`: `varyingDiag θ (lb k) (ub k)` on hidden layers (`k + 1 < L`),
and the identity matrix `1` on the output layer (`k + 1 = L`). -/
noncomputable def currVaryingDiag {L : ℕ} (A : MLPSpec ℝ L) (θ : ℝ)
    (lb ub : (k : Fin L) → Fin (A.width k.succ) → ℝ) (k : Fin L) :
    Matrix (Fin (A.width k.succ)) (Fin (A.width k.succ)) ℝ :=
  if k.val + 1 < L then varyingDiag θ (lb k) (ub k) else 1

/-- Right diagonal mask at layer `k`: the identity matrix `1` at the input layer `k = 0`, and
`varyingDiag θ (lb j.castSucc) (ub j.castSucc)` at layer `k = j.succ`. -/
noncomputable def prevVaryingDiag {L : ℕ} (A : MLPSpec ℝ L) (θ : ℝ)
    (lb ub : (k : Fin L) → Fin (A.width k.succ) → ℝ) :
    (k : Fin L) → Matrix (Fin (A.width k.castSucc)) (Fin (A.width k.castSucc)) ℝ :=
  match L with
  | 0 => fun k ↦ Fin.elim0 k
  | _ + 1 => Fin.cases 1 fun j ↦ varyingDiag θ (lb j.castSucc) (ub j.castSucc)

/-- Effective masked weight matrix at layer `k : Fin L`:
`I_k * W_k * I_{k-1}` on interior hidden layers, `I_0 * W_0` on the first hidden layer,
`W_{L-1} * I_{L-2}` on the output layer (when `L ≥ 2`), and `W_0` when `L = 1`. -/
noncomputable def localSpectralMatrix {L : ℕ} (A : MLPSpec ℝ L) (θ : ℝ) (params : A.Parameters)
    (lb ub : (k : Fin L) → Fin (A.width k.succ) → ℝ) (k : Fin L) :
    Matrix (Fin (A.width k.succ)) (Fin (A.width k.castSucc)) ℝ :=
  currVaryingDiag A θ lb ub k * (params k).1 * prevVaryingDiag A θ lb ub k

/-- Layerwise `ℓ²` operator norm of `localSpectralMatrix A θ params lb ub k`. -/
noncomputable def localSpectralLayerNorm {L : ℕ} (A : MLPSpec ℝ L) (θ : ℝ) (params : A.Parameters)
    (lb ub : (k : Fin L) → Fin (A.width k.succ) → ℝ) (k : Fin L) : ℝ :=
  ‖localSpectralMatrix A θ params lb ub k‖

/-- Prefix product of `localSpectralLayerNorm` up to prefix depth `s : Fin (L + 1)`. -/
noncomputable def localSpectralPrefixBound {L : ℕ} (A : MLPSpec ℝ L) (θ : ℝ)
    (params : A.Parameters) (lb ub : (k : Fin L) → Fin (A.width k.succ) → ℝ)
    (s : Fin (L + 1)) : ℝ :=
  ∏ k ∈ Finset.univ.filter (fun k : Fin L ↦ k.val < s.val),
    localSpectralLayerNorm A θ params lb ub k

/-- Full interval-bound local spectral Lipschitz bound:
`∏ k : Fin L, localSpectralLayerNorm A θ params lb ub k`. -/
noncomputable def localSpectralBound {L : ℕ} (A : MLPSpec ℝ L) (θ : ℝ) (params : A.Parameters)
    (lb ub : (k : Fin L) → Fin (A.width k.succ) → ℝ) : ℝ :=
  ∏ k : Fin L, localSpectralLayerNorm A θ params lb ub k

/-- Definitional unfolding lemma for `currVaryingDiag`. -/
theorem currVaryingDiag_def {L : ℕ} (A : MLPSpec ℝ L) (θ : ℝ)
    (lb ub : (k : Fin L) → Fin (A.width k.succ) → ℝ) (k : Fin L) :
    currVaryingDiag A θ lb ub k =
      if k.val + 1 < L then varyingDiag θ (lb k) (ub k) else 1 := by
  rfl

/-- Definitional unfolding lemma for `prevVaryingDiag`. -/
theorem prevVaryingDiag_def {L : ℕ} (A : MLPSpec ℝ L) (θ : ℝ)
    (lb ub : (k : Fin L) → Fin (A.width k.succ) → ℝ) :
    prevVaryingDiag A θ lb ub =
      match L with
      | 0 => fun k ↦ Fin.elim0 k
      | _ + 1 => Fin.cases 1 fun j ↦ varyingDiag θ (lb j.castSucc) (ub j.castSucc) := by
  rfl

theorem localSpectralMatrix_def {L : ℕ} (A : MLPSpec ℝ L) (θ : ℝ) (params : A.Parameters)
    (lb ub : (k : Fin L) → Fin (A.width k.succ) → ℝ) (k : Fin L) :
    localSpectralMatrix A θ params lb ub k =
      currVaryingDiag A θ lb ub k * (params k).1 * prevVaryingDiag A θ lb ub k := by
  rfl

theorem localSpectralLayerNorm_def {L : ℕ} (A : MLPSpec ℝ L) (θ : ℝ) (params : A.Parameters)
    (lb ub : (k : Fin L) → Fin (A.width k.succ) → ℝ) (k : Fin L) :
    localSpectralLayerNorm A θ params lb ub k = ‖localSpectralMatrix A θ params lb ub k‖ := by
  rfl

theorem localSpectralPrefixBound_def {L : ℕ} (A : MLPSpec ℝ L) (θ : ℝ) (params : A.Parameters)
    (lb ub : (k : Fin L) → Fin (A.width k.succ) → ℝ) (s : Fin (L + 1)) :
    localSpectralPrefixBound A θ params lb ub s =
      ∏ k ∈ Finset.univ.filter (fun k : Fin L ↦ k.val < s.val),
        localSpectralLayerNorm A θ params lb ub k := by
  rfl

theorem localSpectralBound_def {L : ℕ} (A : MLPSpec ℝ L) (θ : ℝ) (params : A.Parameters)
    (lb ub : (k : Fin L) → Fin (A.width k.succ) → ℝ) :
    localSpectralBound A θ params lb ub =
      ∏ k : Fin L, localSpectralLayerNorm A θ params lb ub k := by
  rfl

@[simp]
theorem localSpectralLayerNorm_nonneg {L : ℕ} (A : MLPSpec ℝ L) (θ : ℝ) (params : A.Parameters)
    (lb ub : (k : Fin L) → Fin (A.width k.succ) → ℝ) (k : Fin L) :
    0 ≤ localSpectralLayerNorm A θ params lb ub k :=
  norm_nonneg _

@[simp]
theorem localSpectralPrefixBound_nonneg {L : ℕ} (A : MLPSpec ℝ L) (θ : ℝ) (params : A.Parameters)
    (lb ub : (k : Fin L) → Fin (A.width k.succ) → ℝ) (s : Fin (L + 1)) :
    0 ≤ localSpectralPrefixBound A θ params lb ub s :=
  Finset.prod_nonneg fun _ _ ↦ localSpectralLayerNorm_nonneg _ _ _ _ _ _

@[simp]
theorem localSpectralBound_nonneg {L : ℕ} (A : MLPSpec ℝ L) (θ : ℝ) (params : A.Parameters)
    (lb ub : (k : Fin L) → Fin (A.width k.succ) → ℝ) :
    0 ≤ localSpectralBound A θ params lb ub :=
  Finset.prod_nonneg fun _ _ ↦ localSpectralLayerNorm_nonneg _ _ _ _ _ _

@[simp]
theorem localSpectralPrefixBound_zero {L : ℕ} (A : MLPSpec ℝ L) (θ : ℝ) (params : A.Parameters)
    (lb ub : (k : Fin L) → Fin (A.width k.succ) → ℝ) :
    localSpectralPrefixBound A θ params lb ub 0 = 1 := by
  simp [localSpectralPrefixBound_def]

@[simp]
theorem localSpectralPrefixBound_last {L : ℕ} (A : MLPSpec ℝ L) (θ : ℝ) (params : A.Parameters)
    (lb ub : (k : Fin L) → Fin (A.width k.succ) → ℝ) :
    localSpectralPrefixBound A θ params lb ub (Fin.last L) =
      localSpectralBound A θ params lb ub := by
  simp [localSpectralPrefixBound_def, localSpectralBound_def]

theorem localSpectralPrefixBound_succ {L : ℕ} (A : MLPSpec ℝ L) (θ : ℝ) (params : A.Parameters)
    (lb ub : (k : Fin L) → Fin (A.width k.succ) → ℝ) (k : Fin L) :
    localSpectralPrefixBound A θ params lb ub k.succ =
      localSpectralLayerNorm A θ params lb ub k *
        localSpectralPrefixBound A θ params lb ub k.castSucc := by
  have hset : Finset.univ.filter (fun j : Fin L ↦ j.val < k.succ.val) =
      insert k (Finset.univ.filter (fun j : Fin L ↦ j.val < k.castSucc.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  have hnot : k ∉ Finset.univ.filter (fun j : Fin L ↦ j.val < k.castSucc.val) := by
    simp
  rw [localSpectralPrefixBound_def, hset, Finset.prod_insert hnot, localSpectralPrefixBound_def]

@[simp]
theorem localSpectralLayerNorm_of_lt {L : ℕ} (A : MLPSpec ℝ L) (θ : ℝ) (params : A.Parameters)
    (lb ub : (k : Fin L) → Fin (A.width k.succ) → ℝ) {k : Fin L} (hk : k.val + 1 < L) :
    localSpectralLayerNorm A θ params lb ub k =
      ‖varyingDiag θ (lb k) (ub k) * (params k).1 * prevVaryingDiag A θ lb ub k‖ := by
  simp [localSpectralLayerNorm_def, localSpectralMatrix_def, currVaryingDiag_def, hk]

@[simp]
theorem localSpectralLayerNorm_last {L : ℕ} (A : MLPSpec ℝ (L + 1)) (θ : ℝ)
    (params : A.Parameters) (lb ub : (k : Fin (L + 1)) → Fin (A.width k.succ) → ℝ) :
    localSpectralLayerNorm A θ params lb ub (Fin.last L) =
      ‖(params (Fin.last L)).1 * prevVaryingDiag A θ lb ub (Fin.last L)‖ := by
  simp [localSpectralLayerNorm_def, localSpectralMatrix_def, currVaryingDiag_def]

/-- Dropping the output-side mask on a hidden layer cannot decrease the layer operator norm. -/
theorem localSpectralLayerNorm_le_without_curr {L : ℕ} (A : MLPSpec ℝ L) (θ : ℝ)
    (params : A.Parameters) (lb ub : (k : Fin L) → Fin (A.width k.succ) → ℝ) (k : Fin L) :
    localSpectralLayerNorm A θ params lb ub k ≤
      ‖(params k).1 * prevVaryingDiag A θ lb ub k‖ := by
  rw [localSpectralLayerNorm_def, localSpectralMatrix_def]
  by_cases hk : k.val + 1 < L
  · simp only [currVaryingDiag_def, hk, ↓reduceIte, varyingDiag_def, Matrix.mul_assoc]
    exact PaperLib.Matrix.l2_opNorm_diagonal_mul_le_of_abs_le_one
      (abs_varyingMask_le_one θ (lb k) (ub k)) _
  · simp only [currVaryingDiag_def, hk, ↓reduceIte, Matrix.one_mul, le_rfl]

private theorem currVaryingDiag_eq_diagonal {L : ℕ} (A : MLPSpec ℝ L) (θ : ℝ)
    (lb ub : (k : Fin L) → Fin (A.width k.succ) → ℝ) (k : Fin L) :
    ∃ d : Fin (A.width k.succ) → ℝ,
      currVaryingDiag A θ lb ub k = Matrix.diagonal d ∧ ∀ i, |d i| ≤ 1 := by
  by_cases hk : k.val + 1 < L
  · exact ⟨varyingMask θ (lb k) (ub k), by simp [currVaryingDiag_def, hk, varyingDiag_def],
      abs_varyingMask_le_one θ (lb k) (ub k)⟩
  · exact ⟨fun _ ↦ 1, by simp [currVaryingDiag_def, hk], fun _ ↦ by norm_num⟩

private theorem prevVaryingDiag_eq_diagonal {L : ℕ} (A : MLPSpec ℝ L) (θ : ℝ)
    (lb ub : (k : Fin L) → Fin (A.width k.succ) → ℝ) (k : Fin L) :
    ∃ d : Fin (A.width k.castSucc) → ℝ,
      prevVaryingDiag A θ lb ub k = Matrix.diagonal d ∧ ∀ j, |d j| ≤ 1 := by
  cases L with
  | zero => exact Fin.elim0 k
  | succ L' =>
    refine Fin.cases ?_ ?_ k
    · exact ⟨fun _ ↦ 1,
        by rw [prevVaryingDiag_def]; dsimp only; rw [Fin.cases_zero, Matrix.diagonal_one],
        fun _ ↦ by norm_num⟩
    · intro j
      exact ⟨varyingMask θ (lb j.castSucc) (ub j.castSucc),
        by simp [prevVaryingDiag_def, varyingDiag_def],
        abs_varyingMask_le_one θ (lb j.castSucc) (ub j.castSucc)⟩

/-- Every masked layer spectral norm is bounded above by the unmasked weight spectral norm. -/
theorem localSpectralLayerNorm_le_weight_norm {L : ℕ} (A : MLPSpec ℝ L) (θ : ℝ)
    (params : A.Parameters) (lb ub : (k : Fin L) → Fin (A.width k.succ) → ℝ) (k : Fin L) :
    localSpectralLayerNorm A θ params lb ub k ≤ ‖(params k).1‖ := by
  rcases currVaryingDiag_eq_diagonal A θ lb ub k with ⟨d₁, h₁, hd₁⟩
  rcases prevVaryingDiag_eq_diagonal A θ lb ub k with ⟨d₂, h₂, hd₂⟩
  rw [localSpectralLayerNorm_def, localSpectralMatrix_def, h₁, h₂]
  exact PaperLib.Matrix.l2_opNorm_diagonal_mul_diagonal_le_of_abs_le_one hd₁ (params k).1 hd₂

/-- The interval-bound local spectral bound is bounded above by the global spectral norm product
`∏ k : Fin L, ‖(params k).1‖`. -/
theorem localSpectralBound_le_globalSpectralBound {L : ℕ} (A : MLPSpec ℝ L) (θ : ℝ)
    (params : A.Parameters) (lb ub : (k : Fin L) → Fin (A.width k.succ) → ℝ) :
    localSpectralBound A θ params lb ub ≤ ∏ k : Fin L, ‖(params k).1‖ :=
  Finset.prod_le_prod₀ (fun k _ ↦ localSpectralLayerNorm_nonneg _ _ _ _ _ k)
    (fun k _ ↦ localSpectralLayerNorm_le_weight_norm A θ params lb ub k)

private theorem preAct_sub_eq_mulVec {L : ℕ} (A : MLPSpec ℝ L) (params : A.Parameters)
    (x y : EuclideanSpace ℝ (Fin (A.width 0))) (k : Fin L) :
    preAct A params (WithLp.ofLp y) k - preAct A params (WithLp.ofLp x) k =
      (params k).1 *ᵥ
        WithLp.ofLp (evalPrefixEucl A params y k.castSucc -
          evalPrefixEucl A params x k.castSucc) := by
  ext i
  simp [preAct_def, evalPrefixEucl_def, Matrix.mulVec_sub]

private theorem evalPrefixEucl_prefix_bound_and_mask {L : ℕ} (width : Fin (L + 1) → ℕ)
    {θ : ℝ} (hθ : 0 ≤ θ) (params : (reluClipMLP θ width).Parameters)
    {x y : EuclideanSpace ℝ (Fin (width 0))} {γ : ℝ}
    {lb ub : (k : Fin L) → Fin (width k.succ) → ℝ}
    (hb : PreActBoundedOn (reluClipMLP θ width) params x γ lb ub)
    (hy : y ∈ Metric.closedBall x γ) (s : Fin (L + 1)) :
    ‖evalPrefixEucl (reluClipMLP θ width) params y s -
        evalPrefixEucl (reluClipMLP θ width) params x s‖ ≤
      localSpectralPrefixBound (reluClipMLP θ width) θ params lb ub s * ‖y - x‖ ∧
      ∀ (k : Fin L), s = k.succ → k.val + 1 < L →
        varyingDiag θ (lb k) (ub k) *ᵥ
          WithLp.ofLp (evalPrefixEucl (reluClipMLP θ width) params y k.succ -
            evalPrefixEucl (reluClipMLP θ width) params x k.succ) =
          WithLp.ofLp (evalPrefixEucl (reluClipMLP θ width) params y k.succ -
            evalPrefixEucl (reluClipMLP θ width) params x k.succ) := by
  have hx : x ∈ Metric.closedBall x γ := by
    rw [Metric.mem_closedBall, dist_self]
    exact dist_nonneg.trans (Metric.mem_closedBall.mp hy)
  induction s using Fin.induction with
  | zero =>
    refine ⟨?_, fun k hk _ ↦ False.elim (Fin.succ_ne_zero k hk.symm)⟩
    simp
  | succ k ih =>
    have hprev : prevVaryingDiag (reluClipMLP θ width) θ lb ub k *ᵥ
        WithLp.ofLp (evalPrefixEucl (reluClipMLP θ width) params y k.castSucc -
          evalPrefixEucl (reluClipMLP θ width) params x k.castSucc) =
        WithLp.ofLp (evalPrefixEucl (reluClipMLP θ width) params y k.castSucc -
          evalPrefixEucl (reluClipMLP θ width) params x k.castSucc) := by
      cases L with
      | zero => exact Fin.elim0 k
      | succ L' =>
        induction k using Fin.cases with
        | zero =>
          rw [prevVaryingDiag_def]
          dsimp only
          rw [Fin.cases_zero, Matrix.one_mulVec]
        | succ j =>
          have hj_lt : j.castSucc.val + 1 < L' + 1 := by simp
          rw [prevVaryingDiag_def]
          dsimp only
          rw [Fin.cases_succ]
          exact ih.2 j.castSucc rfl hj_lt
    have hpre_eq :
        preAct (reluClipMLP θ width) params (WithLp.ofLp y) k -
            preAct (reluClipMLP θ width) params (WithLp.ofLp x) k =
          ((params k).1 * prevVaryingDiag (reluClipMLP θ width) θ lb ub k) *ᵥ
            WithLp.ofLp (evalPrefixEucl (reluClipMLP θ width) params y k.castSucc -
              evalPrefixEucl (reluClipMLP θ width) params x k.castSucc) := by
      rw [preAct_sub_eq_mulVec, ← Matrix.mulVec_mulVec, hprev]
    by_cases hk_lt : k.val + 1 < L
    · have hact : (reluClipMLP θ width).layerActivation k = PaperLib.Real.reluClip θ :=
        (reluClipMLP θ width).layerActivation_of_lt k hk_lt
      let v : EuclideanSpace ℝ (Fin (width k.succ)) :=
        WithLp.toLp 2 (localSpectralMatrix (reluClipMLP θ width) θ params lb ub k *ᵥ
          WithLp.ofLp (evalPrefixEucl (reluClipMLP θ width) params y k.castSucc -
            evalPrefixEucl (reluClipMLP θ width) params x k.castSucc))
      have hcoord : ∀ i : Fin (width k.succ),
          |(evalPrefixEucl (reluClipMLP θ width) params y k.succ -
              evalPrefixEucl (reluClipMLP θ width) params x k.succ) i| ≤ |v i| := fun i ↦ by
        have hiy := hb y hy k i
        have hix := hb x hx k i
        have hdiff := PaperLib.Real.abs_reluClip_sub_le_of_mem_Icc hθ hiy hix
        have hvi : v i = varyingMask θ (lb k) (ub k) i *
            (preAct (reluClipMLP θ width) params (WithLp.ofLp y) k i -
              preAct (reluClipMLP θ width) params (WithLp.ofLp x) k i) := by
          have hpre_i := congr_fun hpre_eq i
          simp only [v, localSpectralMatrix_def, currVaryingDiag_def, hk_lt,
            ↓reduceIte, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, varyingDiag_def,
            Matrix.mulVec_diagonal, Pi.sub_apply] at hpre_i ⊢
          rw [hpre_i]
        have hm_nonneg : 0 ≤ varyingMask θ (lb k) (ub k) i := by
          rw [varyingMask_def]; dsimp only; split_ifs <;> norm_num
        rw [PiLp.sub_apply, evalPrefixEucl_def, evalPrefixEucl_def, PiLp.toLp_apply,
          PiLp.toLp_apply, evalPrefix_succ_eq_layerActivation_preAct,
          evalPrefix_succ_eq_layerActivation_preAct, hact, hvi, abs_mul, abs_of_nonneg hm_nonneg]
        simpa only [varyingMask_def, Pi.sub_apply] using hdiff
      have hnorm : ‖evalPrefixEucl (reluClipMLP θ width) params y k.succ -
          evalPrefixEucl (reluClipMLP θ width) params x k.succ‖ ≤ ‖v‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi := hcoord i
        simpa [Real.norm_eq_abs, sq_abs] using
          (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hi
      have hv_norm : ‖v‖ ≤ localSpectralLayerNorm (reluClipMLP θ width) θ params lb ub k *
          ‖evalPrefixEucl (reluClipMLP θ width) params y k.castSucc -
            evalPrefixEucl (reluClipMLP θ width) params x k.castSucc‖ := by
        simpa [v, localSpectralLayerNorm_def, EuclideanSpace.equiv] using
          Matrix.l2_opNorm_mulVec (localSpectralMatrix (reluClipMLP θ width) θ params lb ub k)
            (evalPrefixEucl (reluClipMLP θ width) params y k.castSucc -
              evalPrefixEucl (reluClipMLP θ width) params x k.castSucc)
      have hbound : ‖evalPrefixEucl (reluClipMLP θ width) params y k.succ -
          evalPrefixEucl (reluClipMLP θ width) params x k.succ‖ ≤
          localSpectralPrefixBound (reluClipMLP θ width) θ params lb ub k.succ * ‖y - x‖ := by
        rw [localSpectralPrefixBound_succ, mul_assoc]
        exact hnorm.trans (hv_norm.trans (mul_le_mul_of_nonneg_left ih.1
          (localSpectralLayerNorm_nonneg _ _ _ _ _ _)))
      refine ⟨hbound, fun k' hk' _ ↦ ?_⟩
      have hk'_eq : k' = k := Fin.succ_inj.mp hk'.symm
      subst k'
      ext i
      rw [varyingDiag_def, Matrix.mulVec_diagonal]
      change varyingMask θ (lb k) (ub k) i *
          (evalPrefixEucl (reluClipMLP θ width) params y k.succ -
            evalPrefixEucl (reluClipMLP θ width) params x k.succ) i =
        (evalPrefixEucl (reluClipMLP θ width) params y k.succ -
          evalPrefixEucl (reluClipMLP θ width) params x k.succ) i
      by_cases hm : 0 < ub k i ∧ lb k i < θ
      · simp [varyingMask_def, hm]
      · have heq_zero :
            (evalPrefixEucl (reluClipMLP θ width) params y k.succ -
              evalPrefixEucl (reluClipMLP θ width) params x k.succ) i = 0 := by
          rw [PiLp.sub_apply, evalPrefixEucl_def, evalPrefixEucl_def, PiLp.toLp_apply,
            PiLp.toLp_apply, evalPrefix_succ_eq_layerActivation_preAct,
            evalPrefix_succ_eq_layerActivation_preAct, hact, sub_eq_zero]
          rw [not_and_or, not_lt, not_lt] at hm
          rcases hm with hub | hlb
          · exact PaperLib.Real.reluClip_const_of_ub_nonpos hub (hb y hy k i).2 (hb x hx k i).2
          · exact PaperLib.Real.reluClip_const_of_lb_ge hθ hlb (hb y hy k i).1 (hb x hx k i).1
        simp [varyingMask_def, hm, heq_zero]
    · have hk_eq : k.val + 1 = L := by omega
      have hact : (reluClipMLP θ width).layerActivation k = id :=
        (reluClipMLP θ width).layerActivation_of_val_add_one_eq k hk_eq
      have hdiff_eq :
          evalPrefixEucl (reluClipMLP θ width) params y k.succ -
              evalPrefixEucl (reluClipMLP θ width) params x k.succ =
            WithLp.toLp 2 (localSpectralMatrix (reluClipMLP θ width) θ params lb ub k *ᵥ
              WithLp.ofLp (evalPrefixEucl (reluClipMLP θ width) params y k.castSucc -
                evalPrefixEucl (reluClipMLP θ width) params x k.castSucc)) := by
        ext i
        simp only [localSpectralMatrix_def, currVaryingDiag_def, hk_lt, ↓reduceIte,
          Matrix.one_mul]
        rw [PiLp.sub_apply, evalPrefixEucl_def, evalPrefixEucl_def, PiLp.toLp_apply,
          PiLp.toLp_apply, evalPrefix_succ_eq_layerActivation_preAct,
          evalPrefix_succ_eq_layerActivation_preAct, hact, id_eq, id_eq]
        exact congr_fun hpre_eq i
      have hv_norm : ‖evalPrefixEucl (reluClipMLP θ width) params y k.succ -
          evalPrefixEucl (reluClipMLP θ width) params x k.succ‖ ≤
          localSpectralLayerNorm (reluClipMLP θ width) θ params lb ub k *
            ‖evalPrefixEucl (reluClipMLP θ width) params y k.castSucc -
              evalPrefixEucl (reluClipMLP θ width) params x k.castSucc‖ := by
        rw [hdiff_eq]
        simpa [localSpectralLayerNorm_def, EuclideanSpace.equiv] using
          Matrix.l2_opNorm_mulVec (localSpectralMatrix (reluClipMLP θ width) θ params lb ub k)
            (evalPrefixEucl (reluClipMLP θ width) params y k.castSucc -
              evalPrefixEucl (reluClipMLP θ width) params x k.castSucc)
      have hbound : ‖evalPrefixEucl (reluClipMLP θ width) params y k.succ -
          evalPrefixEucl (reluClipMLP θ width) params x k.succ‖ ≤
          localSpectralPrefixBound (reluClipMLP θ width) θ params lb ub k.succ * ‖y - x‖ := by
        rw [localSpectralPrefixBound_succ, mul_assoc]
        exact hv_norm.trans (mul_le_mul_of_nonneg_left ih.1
          (localSpectralLayerNorm_nonneg _ _ _ _ _ _))
      refine ⟨hbound, fun k' hk' hk'_lt ↦ ?_⟩
      obtain rfl : k' = k := Fin.succ_inj.mp hk'.symm
      exact False.elim (hk_lt hk'_lt)

/-- Prefix local Lipschitz norm bound on `Metric.closedBall x γ` for clipped-ReLU MLPs. -/
theorem norm_evalPrefixEucl_sub_le_localSpectralPrefixBound {L : ℕ} (width : Fin (L + 1) → ℕ)
    {θ : ℝ} (hθ : 0 ≤ θ) (params : (reluClipMLP θ width).Parameters)
    {x y : EuclideanSpace ℝ (Fin (width 0))} {γ : ℝ}
    {lb ub : (k : Fin L) → Fin (width k.succ) → ℝ}
    (hb : PreActBoundedOn (reluClipMLP θ width) params x γ lb ub)
    (hy : y ∈ Metric.closedBall x γ) (s : Fin (L + 1)) :
    ‖evalPrefixEucl (reluClipMLP θ width) params y s -
        evalPrefixEucl (reluClipMLP θ width) params x s‖ ≤
      localSpectralPrefixBound (reluClipMLP θ width) θ params lb ub s * ‖y - x‖ :=
  (evalPrefixEucl_prefix_bound_and_mask width hθ params hb hy s).1

/-- Full local Lipschitz norm bound on `Metric.closedBall x γ` for clipped-ReLU MLPs:
`‖realizeEucl ... params y - realizeEucl ... params x‖ ≤ localSpectralBound ... * ‖y - x‖`. -/
theorem norm_realizeEucl_sub_le_localSpectralBound {L : ℕ} (width : Fin (L + 1) → ℕ)
    {θ : ℝ} (hθ : 0 ≤ θ) (params : (reluClipMLP θ width).Parameters)
    {x y : EuclideanSpace ℝ (Fin (width 0))} {γ : ℝ}
    {lb ub : (k : Fin L) → Fin (width k.succ) → ℝ}
    (hb : PreActBoundedOn (reluClipMLP θ width) params x γ lb ub)
    (hy : y ∈ Metric.closedBall x γ) :
    ‖realizeEucl (reluClipMLP θ width) params y -
        realizeEucl (reluClipMLP θ width) params x‖ ≤
      localSpectralBound (reluClipMLP θ width) θ params lb ub * ‖y - x‖ := by
  have h := norm_evalPrefixEucl_sub_le_localSpectralPrefixBound width hθ params hb hy (Fin.last L)
  rw [evalPrefixEucl_last, evalPrefixEucl_last, localSpectralPrefixBound_last] at h
  exact h

/-- The $\gamma$-local Lipschitz constant of a clipped-ReLU MLP at `x` is bounded above by
`localSpectralBound`. -/
theorem gammaLocalLipReal_realizeEucl_le_localSpectralBound {L : ℕ} (width : Fin (L + 1) → ℕ)
    {θ : ℝ} (hθ : 0 ≤ θ) (params : (reluClipMLP θ width).Parameters)
    (x : EuclideanSpace ℝ (Fin (width 0))) (γ : ℝ)
    {lb ub : (k : Fin L) → Fin (width k.succ) → ℝ}
    (hb : PreActBoundedOn (reluClipMLP θ width) params x γ lb ub) :
    PaperLib.Metric.gammaLocalLipReal (realizeEucl (reluClipMLP θ width) params) x γ ≤
      localSpectralBound (reluClipMLP θ width) θ params lb ub :=
  PaperLib.Metric.gammaLocalLipReal_le_of_forall_dist_le
    (localSpectralBound_nonneg _ _ _ _ _)
    fun y hy ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact norm_realizeEucl_sub_le_localSpectralBound width hθ params hb hy

end LocalSpectralBound

section ConcreteWitness

private abbrev witnessWidth : Fin 3 → ℕ :=
  fun k ↦ Nat.casesOn k.1 2 fun m ↦ Nat.casesOn m 3 fun _ ↦ 2

private def witnessW0 : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![1, 0], ![0, 2]]

private def witnessB0 : Fin 3 → ℝ := ![-2, 0, 3]

private def witnessW1 : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![3, 1, 4], ![0, 0, 0]]

private def witnessB1 : Fin 2 → ℝ := ![0, 0]

private def witnessParams : (reluClipMLP 1 witnessWidth).Parameters
  | ⟨0, _⟩ => (witnessW0, witnessB0)
  | ⟨1, _⟩ => (witnessW1, witnessB1)

private def witnessLb : (k : Fin 2) → Fin (witnessWidth k.succ) → ℝ
  | ⟨0, _⟩ => ![-3, -1, 1]
  | ⟨1, _⟩ => ![4, 0]

private def witnessUb : (k : Fin 2) → Fin (witnessWidth k.succ) → ℝ
  | ⟨0, _⟩ => ![-1, 1, 5]
  | ⟨1, _⟩ => ![5, 0]

private lemma abs_coord_le_one_of_mem_closedBall {n : ℕ}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (i : Fin n) : |y i| ≤ 1 := by
  have h1 : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have h2 : |y i| ≤ ‖y‖ := by
    have := PiLp.norm_apply_le y i
    simpa [Real.norm_eq_abs] using this
  exact h2.trans h1

private lemma witness_preAct_zero (y : EuclideanSpace ℝ (Fin 2)) :
    preAct (reluClipMLP 1 witnessWidth) witnessParams (WithLp.ofLp y) 0 =
      ![y 0 - 2, y 0, 2 * y 1 + 3] := by
  have h0 :
      (reluClipMLP 1 witnessWidth).evalPrefix witnessParams (WithLp.ofLp y) (Fin.castSucc 0) =
        WithLp.ofLp y := by
    simpa only [Fin.castSucc_zero] using
      (reluClipMLP 1 witnessWidth).evalPrefix_zero witnessParams (WithLp.ofLp y)
  ext i
  rw [preAct_def, show witnessParams 0 = (witnessW0, witnessB0) from rfl]
  simp only [h0, Pi.add_apply]
  dsimp only [Matrix.mulVec, dotProduct]
  change (∑ j : Fin 2, witnessW0 i j * y j) + witnessB0 i = _
  rw [Fin.sum_univ_two]
  fin_cases i
  · simp [witnessW0, witnessB0]; ring
  · simp [witnessW0, witnessB0]
  · simp [witnessW0, witnessB0]

private lemma witness_preAct_zero_coord (y : EuclideanSpace ℝ (Fin 2)) :
    preAct (reluClipMLP 1 witnessWidth) witnessParams (WithLp.ofLp y) 0 ⟨0, by decide⟩ =
        y 0 - 2 ∧
      preAct (reluClipMLP 1 witnessWidth) witnessParams (WithLp.ofLp y) 0 ⟨1, by decide⟩ = y 0 ∧
      preAct (reluClipMLP 1 witnessWidth) witnessParams (WithLp.ofLp y) 0 ⟨2, by decide⟩ =
        2 * y 1 + 3 :=
  ⟨by rw [witness_preAct_zero]; rfl, by rw [witness_preAct_zero]; rfl,
    by rw [witness_preAct_zero]; rfl⟩

private lemma witness_preActBoundedOn :
    PreActBoundedOn (reluClipMLP 1 witnessWidth) witnessParams 0 1 witnessLb witnessUb := by
  intro y hy k i
  let y' : EuclideanSpace ℝ (Fin 2) := y
  have hy0 : |y' 0| ≤ 1 := abs_coord_le_one_of_mem_closedBall hy ⟨0, by decide⟩
  have hy1 : |y' 1| ≤ 1 := abs_coord_le_one_of_mem_closedBall hy ⟨1, by decide⟩
  have hy0_bounds : -1 ≤ y' 0 ∧ y' 0 ≤ 1 := abs_le.mp hy0
  have hy1_bounds : -1 ≤ y' 1 ∧ y' 1 ≤ 1 := abs_le.mp hy1
  rcases witness_preAct_zero_coord y' with ⟨hp_0, hp_1, hp_2⟩
  induction k using Fin.cases with
  | zero =>
    fin_cases i
    · change -3 ≤ _ ∧ _ ≤ -1; rw [hp_0]; constructor <;> linarith
    · change -1 ≤ _ ∧ _ ≤ 1; rw [hp_1]; constructor <;> linarith
    · change 1 ≤ _ ∧ _ ≤ 5; rw [hp_2]; constructor <;> linarith
  | succ j =>
    obtain rfl : j = 0 := Fin.eq_zero j
    have hact0 : (reluClipMLP 1 witnessWidth).layerActivation 0 = PaperLib.Real.reluClip 1 :=
      (reluClipMLP 1 witnessWidth).layerActivation_of_lt 0 (by decide)
    have h0_eval : (reluClipMLP 1 witnessWidth).evalPrefix witnessParams (WithLp.ofLp y')
        (0 : Fin 2).succ (0 : Fin 3) = 0 := by
      rw [evalPrefix_succ_eq_layerActivation_preAct, hact0]
      exact PaperLib.Real.reluClip_of_nonpos
        (by rw [show preAct (reluClipMLP 1 witnessWidth) witnessParams (WithLp.ofLp y') 0
          (0 : Fin 3) = y' 0 - 2 from hp_0]; linarith)
    have h2_eval : (reluClipMLP 1 witnessWidth).evalPrefix witnessParams (WithLp.ofLp y')
        (0 : Fin 2).succ (2 : Fin 3) = 1 := by
      rw [evalPrefix_succ_eq_layerActivation_preAct, hact0]
      exact PaperLib.Real.reluClip_of_ge zero_le_one
        (by rw [show preAct (reluClipMLP 1 witnessWidth) witnessParams (WithLp.ofLp y') 0
          (2 : Fin 3) = 2 * y' 1 + 3 from hp_2]; linarith)
    have h1_nonneg : 0 ≤ (reluClipMLP 1 witnessWidth).evalPrefix witnessParams (WithLp.ofLp y')
        (0 : Fin 2).succ (1 : Fin 3) := by
      rw [evalPrefix_succ_eq_layerActivation_preAct, hact0]
      exact PaperLib.Real.reluClip_nonneg zero_le_one _
    have h1_le : (reluClipMLP 1 witnessWidth).evalPrefix witnessParams (WithLp.ofLp y')
        (0 : Fin 2).succ (1 : Fin 3) ≤ 1 := by
      rw [evalPrefix_succ_eq_layerActivation_preAct, hact0]
      exact PaperLib.Real.reluClip_le zero_le_one _
    fin_cases i
    · have hp10 :
          preAct (reluClipMLP 1 witnessWidth) witnessParams (WithLp.ofLp y')
              (Fin.succ 0) ⟨0, by decide⟩ =
            (reluClipMLP 1 witnessWidth).evalPrefix witnessParams (WithLp.ofLp y')
              (0 : Fin 2).succ (1 : Fin 3) + 4 := by
        rw [preAct_def, show witnessParams (Fin.succ 0) = (witnessW1, witnessB1) from rfl]
        dsimp only [Pi.add_apply, Matrix.mulVec, dotProduct]
        change (∑ j : Fin 3, witnessW1 ⟨0, by decide⟩ j *
          (reluClipMLP 1 witnessWidth).evalPrefix witnessParams (WithLp.ofLp y')
            (0 : Fin 2).succ j) + witnessB1 ⟨0, by decide⟩ = _
        rw [Fin.sum_univ_three]
        simp only [witnessW1, witnessB1, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.isValue, reluClipMLP_width,
          one_mul, add_zero]
        rw [h0_eval, h2_eval]
        ring
      change 4 ≤ _ ∧ _ ≤ 5; rw [hp10]; constructor <;> linarith
    · change 0 ≤ _ ∧ _ ≤ 0
      rw [preAct_def, show witnessParams (Fin.succ 0) = (witnessW1, witnessB1) from rfl]
      dsimp only [Pi.add_apply, Matrix.mulVec, dotProduct]
      change _ ≤ (∑ j : Fin 3, witnessW1 ⟨1, by decide⟩ j * _) + witnessB1 ⟨1, by decide⟩ ∧
        (∑ j : Fin 3, witnessW1 ⟨1, by decide⟩ j * _) + witnessB1 ⟨1, by decide⟩ ≤ _
      rw [Fin.sum_univ_three]
      simp [witnessW1, witnessB1]

private lemma witness_l2_opNorm_le_one {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (hmul : ∀ v, M *ᵥ WithLp.ofLp v = f v)
    (hsq : ∀ v, ∑ i : Fin m, (f v i) ^ 2 ≤ ∑ j : Fin n, (v j) ^ 2) : ‖M‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  have hcoe : ∀ i : Fin m,
      (((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M) v) i = f v i := fun i ↦ by
    change (Matrix.toEuclideanLin M v) i = f v i
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    exact congr_fun (hmul v) i
  simpa only [Real.norm_eq_abs, sq_abs, hcoe] using hsq v

private lemma witness_norm0_le : ‖Matrix.diagonal (![0, 1, 0] : Fin 3 → ℝ) * witnessW0‖ ≤ 1 := by
  refine witness_l2_opNorm_le_one _ (fun v ↦ ![0, v 0, 0]) (fun v ↦ ?_) (fun v ↦ ?_)
  · ext i
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, witnessW0]
  · simp [Fin.sum_univ_three, Fin.sum_univ_two]
    nlinarith [sq_nonneg (v 1)]

private lemma witness_norm1_le : ‖witnessW1 * Matrix.diagonal (![0, 1, 0] : Fin 3 → ℝ)‖ ≤ 1 := by
  refine witness_l2_opNorm_le_one _ (fun u ↦ ![u 1, 0]) (fun u ↦ ?_) (fun u ↦ ?_)
  · have hd : Matrix.diagonal (![0, 1, 0] : Fin 3 → ℝ) *ᵥ WithLp.ofLp u = ![0, u 1, 0] := by
      ext j
      rw [Matrix.mulVec_diagonal]
      fin_cases j <;> simp
    ext i
    rw [← Matrix.mulVec_mulVec, hd]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, witnessW1]
  · simp [Fin.sum_univ_two, Fin.sum_univ_three]
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 2)]

/-- Concrete nontrivial two-layer clipped-ReLU MLP witness (`Fin 2 → Fin 3 → Fin 2`) where the
interval-bound local spectral bound `localSpectralBound` is `≤ 1` (and tight to the true
`γ`-local Lipschitz constant `1`), strictly improving on the global spectral product `≥ 8`. -/
theorem exists_twoLayer_reluClip_localSpectralBound_lt_global :
    ∃ (width : Fin 3 → ℕ) (params : (reluClipMLP 1 width).Parameters)
      (lb ub : (k : Fin 2) → Fin (width k.succ) → ℝ),
      PreActBoundedOn (reluClipMLP 1 width) params 0 1 lb ub ∧
        PaperLib.Metric.gammaLocalLipReal (realizeEucl (reluClipMLP 1 width) params) 0 1 = 1 ∧
        localSpectralBound (reluClipMLP 1 width) 1 params lb ub ≤ 1 ∧
        8 ≤ ∏ k : Fin 2, ‖(params k).1‖ ∧
        localSpectralBound (reluClipMLP 1 width) 1 params lb ub <
          ∏ k : Fin 2, ‖(params k).1‖ := by
  refine ⟨witnessWidth, witnessParams, witnessLb, witnessUb, witness_preActBoundedOn, ?_⟩
  have hmask0 : varyingMask 1 (witnessLb 0) (witnessUb 0) = ![0, 1, 0] := by
    ext i
    fin_cases i <;> simp [varyingMask_def, witnessLb, witnessUb]
  have hnorm0 :
      localSpectralLayerNorm (reluClipMLP 1 witnessWidth) 1 witnessParams witnessLb witnessUb 0 ≤
        1 := by
    rw [localSpectralLayerNorm_of_lt _ 1 witnessParams witnessLb witnessUb (by decide),
      show prevVaryingDiag (reluClipMLP 1 witnessWidth) 1 witnessLb witnessUb 0 = 1 from rfl,
      Matrix.mul_one, varyingDiag_def, hmask0,
      show witnessParams 0 = (witnessW0, witnessB0) from rfl]
    exact witness_norm0_le
  have hnorm1 :
      localSpectralLayerNorm (reluClipMLP 1 witnessWidth) 1 witnessParams witnessLb witnessUb 1 ≤
        1 := by
    rw [show (1 : Fin 2) = Fin.last 1 from rfl, localSpectralLayerNorm_last,
      show prevVaryingDiag (reluClipMLP 1 witnessWidth) 1 witnessLb witnessUb (Fin.last 1) =
        varyingDiag 1 (witnessLb 0) (witnessUb 0) from rfl,
      varyingDiag_def, hmask0, show witnessParams (Fin.last 1) = (witnessW1, witnessB1) from rfl]
    exact witness_norm1_le
  have hloc :
      localSpectralBound (reluClipMLP 1 witnessWidth) 1 witnessParams witnessLb witnessUb ≤ 1 := by
    rw [localSpectralBound_def, Fin.prod_univ_two]
    nlinarith [localSpectralLayerNorm_nonneg (reluClipMLP 1 witnessWidth) 1 witnessParams
      witnessLb witnessUb 0, localSpectralLayerNorm_nonneg (reluClipMLP 1 witnessWidth) 1
      witnessParams witnessLb witnessUb 1]
  have hlip_le :
      PaperLib.Metric.gammaLocalLipReal
          (realizeEucl (reluClipMLP 1 witnessWidth) witnessParams) 0 1 ≤ 1 :=
    (gammaLocalLipReal_realizeEucl_le_localSpectralBound witnessWidth zero_le_one
      witnessParams 0 1 witness_preActBoundedOn).trans hloc
  have hlip_ge :
      1 ≤ PaperLib.Metric.gammaLocalLipReal
          (realizeEucl (reluClipMLP 1 witnessWidth) witnessParams) 0 1 := by
    let y : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    have hy_mem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      simp [y, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hdist_y : dist y 0 = 1 := by
      simp [y, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hact0 : (reluClipMLP 1 witnessWidth).layerActivation 0 = PaperLib.Real.reluClip 1 :=
      (reluClipMLP 1 witnessWidth).layerActivation_of_lt 0 (by decide)
    have hdist_fy :
        dist (realizeEucl (reluClipMLP 1 witnessWidth) witnessParams y)
          (realizeEucl (reluClipMLP 1 witnessWidth) witnessParams 0) = 1 := by
      have h1y :
          (reluClipMLP 1 witnessWidth).evalPrefix witnessParams (WithLp.ofLp y)
            (Fin.last 1).castSucc = ![0, 1, 1] := by
        funext i
        change (reluClipMLP 1 witnessWidth).evalPrefix witnessParams (WithLp.ofLp y)
          (0 : Fin 2).succ i = ![0, 1, 1] i
        rw [evalPrefix_succ_eq_layerActivation_preAct, hact0]
        rcases witness_preAct_zero_coord y with ⟨hp0, hp1, hp2⟩
        fin_cases i
        · exact PaperLib.Real.reluClip_of_nonpos (by rw [hp0]; norm_num [y])
        · rw [hp1, show (y : EuclideanSpace ℝ (Fin 2)) 0 = 1 by norm_num [y]]
          exact PaperLib.Real.reluClip_eq_self_of_ge zero_le_one le_rfl
        · exact PaperLib.Real.reluClip_of_ge zero_le_one (by rw [hp2]; norm_num [y])
      have h10 :
          (reluClipMLP 1 witnessWidth).evalPrefix witnessParams
            (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin 2))) (Fin.last 1).castSucc = ![0, 0, 1] := by
        funext i
        change (reluClipMLP 1 witnessWidth).evalPrefix witnessParams
          (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin 2))) (0 : Fin 2).succ i = ![0, 0, 1] i
        rw [evalPrefix_succ_eq_layerActivation_preAct, hact0]
        rcases witness_preAct_zero_coord 0 with ⟨hp0, hp1, hp2⟩
        fin_cases i
        · exact PaperLib.Real.reluClip_of_nonpos (by rw [hp0]; norm_num)
        · exact PaperLib.Real.reluClip_of_nonpos (by rw [hp1]; norm_num)
        · exact PaperLib.Real.reluClip_of_ge zero_le_one (by rw [hp2]; norm_num)
      have hreal (z : EuclideanSpace ℝ (Fin 2)) (u : Fin 3 → ℝ)
          (hu : (reluClipMLP 1 witnessWidth).evalPrefix witnessParams (WithLp.ofLp z)
            (Fin.last 1).castSucc = u) (i : ℕ) (hi : i < 2) :
          realizeEucl (reluClipMLP 1 witnessWidth) witnessParams z ⟨i, hi⟩ =
            (witnessW1 *ᵥ u + witnessB1) ⟨i, hi⟩ := by
        rw [realizeEucl_def, PiLp.toLp_apply, MLPSpec.realize_succ, hu]
        rfl
      have hfy0 : realizeEucl (reluClipMLP 1 witnessWidth) witnessParams y ⟨0, by decide⟩ = 5 := by
        rw [hreal y _ h1y 0 (by decide)]; simp [witnessW1, witnessB1]; norm_num
      have hfy1 : realizeEucl (reluClipMLP 1 witnessWidth) witnessParams y ⟨1, by decide⟩ = 0 := by
        rw [hreal y _ h1y 1 (by decide)]; simp [witnessW1, witnessB1]
      have hf00 : realizeEucl (reluClipMLP 1 witnessWidth) witnessParams 0 ⟨0, by decide⟩ = 4 := by
        rw [hreal 0 _ h10 0 (by decide)]; simp [witnessW1, witnessB1]
      have hf01 : realizeEucl (reluClipMLP 1 witnessWidth) witnessParams 0 ⟨1, by decide⟩ = 0 := by
        rw [hreal 0 _ h10 1 (by decide)]; simp [witnessW1, witnessB1]
      rw [EuclideanSpace.dist_eq]
      change √(∑ i : Fin 2,
          dist ((realizeEucl (reluClipMLP 1 witnessWidth) witnessParams y) ⟨i.1, i.2⟩)
            ((realizeEucl (reluClipMLP 1 witnessWidth) witnessParams 0) ⟨i.1, i.2⟩) ^ 2) = 1
      rw [Fin.sum_univ_two]
      change √(dist (realizeEucl (reluClipMLP 1 witnessWidth) witnessParams y ⟨0, by decide⟩)
            (realizeEucl (reluClipMLP 1 witnessWidth) witnessParams 0 ⟨0, by decide⟩) ^ 2 +
          dist (realizeEucl (reluClipMLP 1 witnessWidth) witnessParams y ⟨1, by decide⟩)
            (realizeEucl (reluClipMLP 1 witnessWidth) witnessParams 0 ⟨1, by decide⟩) ^ 2) = 1
      rw [hfy0, hfy1, hf00, hf01]
      norm_num [Real.dist_eq]
    have hfin :
        PaperLib.Metric.gammaLocalLipConst
            (realizeEucl (reluClipMLP 1 witnessWidth) witnessParams) 0 1 ≠ ⊤ := by
      have hbd :
          PaperLib.Metric.gammaLocalLipConst
              (realizeEucl (reluClipMLP 1 witnessWidth) witnessParams) 0 1 ≤
            ENNReal.ofReal 1 :=
        PaperLib.Metric.gammaLocalLipConst_le_of_forall_dist_le zero_le_one fun z hz ↦ by
          rw [dist_eq_norm, dist_eq_norm]
          exact (norm_realizeEucl_sub_le_localSpectralBound witnessWidth zero_le_one witnessParams
            witness_preActBoundedOn hz).trans (mul_le_mul_of_nonneg_right hloc (norm_nonneg _))
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbd
    have hbd := PaperLib.Metric.dist_le_gammaLocalLipReal_mul hfin hy_mem
    rw [hdist_y, hdist_fy, mul_one] at hbd
    exact hbd
  have hw0 : 2 ≤ ‖(witnessParams 0).1‖ := by
    let v : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    have hv : ‖v‖ = 1 := by simp [v, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hmv := Matrix.l2_opNorm_mulVec (witnessParams 0).1 v
    rw [hv, mul_one] at hmv
    refine le_trans ?_ hmv
    have hm :
        ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm ((witnessParams 0).1 *ᵥ WithLp.ofLp v)‖ = 2 := by
      rw [show witnessParams 0 = (witnessW0, witnessB0) from rfl]
      dsimp only [EuclideanSpace.equiv]
      simp [witnessW0, v, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    exact le_of_eq hm.symm
  have hw1 : 4 ≤ ‖(witnessParams 1).1‖ := by
    let u : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
    have hu : ‖u‖ = 1 := by simp [u, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    have hmv := Matrix.l2_opNorm_mulVec (witnessParams 1).1 u
    rw [hu, mul_one] at hmv
    refine le_trans ?_ hmv
    have hm :
        ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm ((witnessParams 1).1 *ᵥ WithLp.ofLp u)‖ = 4 := by
      rw [show witnessParams 1 = (witnessW1, witnessB1) from rfl]
      dsimp only [EuclideanSpace.equiv]
      simp [witnessW1, u, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    exact le_of_eq hm.symm
  have hglob : 8 ≤ ∏ k : Fin 2, ‖(witnessParams k).1‖ := by
    rw [Fin.prod_univ_two]; nlinarith
  exact ⟨le_antisymm hlip_le hlip_ge, hloc, hglob, lt_of_le_of_lt hloc (by linarith)⟩

end ConcreteWitness

end PaperLib.Approximation
