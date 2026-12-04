module

public import PaperLib.Geometry.BrakkeFlow.ParabolicGeometry
public import PaperLib.Geometry.BrakkeFlow.SphereEntropy
public import PaperLib.Geometry.MeanCurvatureBernstein.GraphicalHypersurface
public import PaperLib.Geometry.MeasureTheory.RectifiableCurrent.Basic
public import PaperLib.MeasureTheory.Geometric.Varifold
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Integral Brakke Flows, Huisken Gaussian Density, Tangent Flows, and Cyclic Varifolds

Canonical definitions and verified `0`-axiom API (under standard Lean axioms) for:
1. Backwards heat kernel `backwardsHeatKernel` (`ρ_{X₀}`), parabolic scaling invariance, Huisken
   Gaussian density ratio `brakkeGaussianDensityRatio` (`Θ_μ(X₀, r)`), monotonicity-to-limit
   convergence, and Huisken Gaussian density `brakkeGaussianDensity` (`Θ_μ(X₀)`).
2. Parabolic measure/flow dilations `parabolicDilateMeasure`, `parabolicDilateFlow`, Huisken density
   scaling, and self-similar MCF rescaling `rescaledFlowOfMCF`.
3. Orthogonal mean curvature `HasOrthogonalMeanCurvatureOn`, integral Brakke `X`-flows
   `IsIntegralBrakkeXFlowOn`, and integral Brakke flows `IsIntegralBrakkeFlowOn`.
4. Spacetime support `brakkeFlowSupport`, weak convergence `IsRadonWeakLimit` /
   `BrakkeFlowWeakLimit`, tangent flows `IsBrakkeTangentFlowAt` / `brakkeTangentFlowsAt`, smooth
   multiplicity-one neighborhoods `IsSmoothMultiplicityOneMCFNhd`, regular/singular sets
   `brakkeFlowRegularSet` / `brakkeFlowSingularSet`, and `IsUnitRegularBrakkeFlow`.
5. Cyclic integral varifolds `IsCyclicIntegralVarifoldOn` and cyclic Brakke flows
   `IsCyclicIntegralBrakkeFlow`.
-/

public section

open Filter MeasureTheory Set Metric Module Topology
open scoped ContDiff InnerProductSpace ENNReal NNReal Distributions

namespace MeasureTheory

/-! ### 1. Backwards Heat Kernel and Huisken Gaussian Density -/

section BackwardsHeatKernelAndDensity

variable {E : Type*} [NormedAddCommGroup E]

/-- Backwards heat kernel `ρ_{X₀}(X)` centered at `X₀ = (x₀, t₀)` for `k`-dimensional MCF. -/
noncomputable def backwardsHeatKernel (k : ℕ) (X₀ X : E × ℝ) : ℝ :=
  if X.2 < X₀.2 then (4 * Real.pi * (X₀.2 - X.2)) ^ (-(k : ℝ) / 2) *
    Real.exp (-‖X.1 - X₀.1‖ ^ 2 / (4 * (X₀.2 - X.2))) else 0

/-- Definitional unfolding of `MeasureTheory.backwardsHeatKernel`. -/
theorem backwardsHeatKernel_def (k : ℕ) (X₀ X : E × ℝ) :
    backwardsHeatKernel k X₀ X = if X.2 < X₀.2 then (4 * Real.pi * (X₀.2 - X.2)) ^ (-(k : ℝ) / 2) *
      Real.exp (-‖X.1 - X₀.1‖ ^ 2 / (4 * (X₀.2 - X.2))) else 0 := by rw [backwardsHeatKernel]

/-- Pointwise evaluation formula for `MeasureTheory.backwardsHeatKernel`. -/
theorem backwardsHeatKernel_apply (k : ℕ) (X₀ X : E × ℝ) :
    backwardsHeatKernel k X₀ X = if X.2 < X₀.2 then (4 * Real.pi * (X₀.2 - X.2)) ^ (-(k : ℝ) / 2) *
      Real.exp (-‖X.1 - X₀.1‖ ^ 2 / (4 * (X₀.2 - X.2))) else 0 := by rw [backwardsHeatKernel_def]

/-- Evaluation of `backwardsHeatKernel` strictly before `X₀.2`. -/
@[simp] theorem backwardsHeatKernel_of_lt {k : ℕ} {X₀ X : E × ℝ} (h : X.2 < X₀.2) :
    backwardsHeatKernel k X₀ X = (4 * Real.pi * (X₀.2 - X.2)) ^ (-(k : ℝ) / 2) *
      Real.exp (-‖X.1 - X₀.1‖ ^ 2 / (4 * (X₀.2 - X.2))) := by
  rw [backwardsHeatKernel_def]; exact ite_eq_left_iff.mpr fun h' ↦ absurd h h'

/-- Vanishing of `backwardsHeatKernel` at or after `X₀.2`. -/
@[simp] theorem backwardsHeatKernel_of_le {k : ℕ} {X₀ X : E × ℝ} (h : X₀.2 ≤ X.2) :
    backwardsHeatKernel k X₀ X = 0 := by
  rw [backwardsHeatKernel_def]; exact ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_lt.mpr h)

/-- Nonnegativity of `backwardsHeatKernel`. -/
theorem backwardsHeatKernel_nonneg (k : ℕ) (X₀ X : E × ℝ) : 0 ≤ backwardsHeatKernel k X₀ X := by
  rw [backwardsHeatKernel_def]; split_ifs with h
  · have hdt : 0 < X₀.2 - X.2 := sub_pos.mpr h; positivity
  · exact le_rfl

/-- Strict positivity of `backwardsHeatKernel` for `X.2 < X₀.2`. -/
theorem backwardsHeatKernel_pos {k : ℕ} {X₀ X : E × ℝ} (h : X.2 < X₀.2) :
    0 < backwardsHeatKernel k X₀ X := by
  rw [backwardsHeatKernel_of_lt h]; have hdt : 0 < X₀.2 - X.2 := sub_pos.mpr h; positivity

/-- Relation between `backwardsHeatKernel` and `gaussianVarifoldWeight` for `X.2 < X₀.2`. -/
theorem backwardsHeatKernel_eq_mul_gaussianVarifoldWeight {k : ℕ} {X₀ X : E × ℝ} (h : X.2 < X₀.2) :
    backwardsHeatKernel k X₀ X = (4 * Real.pi * (X₀.2 - X.2)) ^ (-(k : ℝ) / 2) *
      gaussianVarifoldWeight X₀.1 (X₀.2 - X.2) X.1 := by
  rw [backwardsHeatKernel_of_lt h, gaussianVarifoldWeight_apply]

/-- Parabolic scaling invariance of `backwardsHeatKernel` for `0 < c`. -/
theorem backwardsHeatKernel_parabolicDil [NormedSpace ℝ E] (k : ℕ) {c : ℝ} (hc : 0 < c)
    (X₀ X : E × ℝ) :
    backwardsHeatKernel k (parabolicDil c X₀) (parabolicDil c X) =
      c ^ (-(k : ℝ)) * backwardsHeatKernel k X₀ X := by
  by_cases h : X.2 < X₀.2
  · have h' : (parabolicDil c X).2 < (parabolicDil c X₀).2 := by
      simpa [parabolicDil_def] using mul_lt_mul_of_pos_left h (sq_pos_of_pos hc)
    rw [backwardsHeatKernel_of_lt h, backwardsHeatKernel_of_lt h', parabolicDil_def,
      parabolicDil_def]
    dsimp only; have hdt : 0 < X₀.2 - X.2 := sub_pos.mpr h
    have hc2 : (c ^ 2) ^ (-(k : ℝ) / 2) = c ^ (-(k : ℝ)) := by
      rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc.le]; congr 1; push_cast; ring
    have hpre : (4 * Real.pi * (c ^ 2 * X₀.2 - c ^ 2 * X.2)) ^ (-(k : ℝ) / 2) =
        c ^ (-(k : ℝ)) * (4 * Real.pi * (X₀.2 - X.2)) ^ (-(k : ℝ) / 2) := by
      rw [show 4 * Real.pi * (c ^ 2 * X₀.2 - c ^ 2 * X.2) = c ^ 2 * (4 * Real.pi * (X₀.2 - X.2))
        by ring, Real.mul_rpow (sq_nonneg c) (by positivity), hc2]
    have hexp : -‖c • X.1 - c • X₀.1‖ ^ 2 / (4 * (c ^ 2 * X₀.2 - c ^ 2 * X.2)) =
        -‖X.1 - X₀.1‖ ^ 2 / (4 * (X₀.2 - X.2)) := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, mul_pow]
      have hdt0 : X₀.2 - X.2 ≠ 0 := hdt.ne'; field_simp [hc.ne', hdt0]
    rw [hpre, hexp]; ring
  · have hle : X₀.2 ≤ X.2 := le_of_not_gt h
    have hle' : (parabolicDil c X₀).2 ≤ (parabolicDil c X).2 := by
      simpa [parabolicDil_def] using mul_le_mul_of_nonneg_left hle (sq_nonneg c)
    rw [backwardsHeatKernel_of_le hle, backwardsHeatKernel_of_le hle', mul_zero]

variable [MeasurableSpace E]

/-- Huisken Gaussian density ratio `Θ_μ^k(X₀, r) = ∫ ρ_{X₀}(x, t₀ - r²) dμ(t₀ - r²)`. -/
noncomputable def brakkeGaussianDensityRatio (k : ℕ) (μ : ℝ → Measure E)
    (X₀ : E × ℝ) (r : ℝ) : ℝ≥0∞ :=
  measureGaussianArea k X₀.1 (r ^ 2) (μ (X₀.2 - r ^ 2))

/-- Definitional unfolding of `MeasureTheory.brakkeGaussianDensityRatio`. -/
theorem brakkeGaussianDensityRatio_def (k : ℕ) (μ : ℝ → Measure E) (X₀ : E × ℝ) (r : ℝ) :
    brakkeGaussianDensityRatio k μ X₀ r =
      measureGaussianArea k X₀.1 (r ^ 2) (μ (X₀.2 - r ^ 2)) := by rw [brakkeGaussianDensityRatio]

/-- Pointwise evaluation formula for `MeasureTheory.brakkeGaussianDensityRatio`. -/
theorem brakkeGaussianDensityRatio_apply (k : ℕ) (μ : ℝ → Measure E)
    (X₀ : E × ℝ) (r : ℝ) :
    brakkeGaussianDensityRatio k μ X₀ r =
      measureGaussianArea k X₀.1 (r ^ 2) (μ (X₀.2 - r ^ 2)) := by
        rw [brakkeGaussianDensityRatio_def]

/-- Expression of `brakkeGaussianDensityRatio` as the Lebesgue integral of
`backwardsHeatKernel k X₀ (·, X₀.2 - r²)` for `0 < r`. -/
theorem brakkeGaussianDensityRatio_eq_lintegral_backwardsHeatKernel [OpensMeasurableSpace E]
    (k : ℕ) (μ : ℝ → Measure E) (X₀ : E × ℝ) {r : ℝ} (hr : 0 < r) :
    brakkeGaussianDensityRatio k μ X₀ r =
      ∫⁻ x, ENNReal.ofReal (backwardsHeatKernel k X₀ (x, X₀.2 - r ^ 2)) ∂(μ (X₀.2 - r ^ 2)) := by
  have hlt : ∀ x : E, (x, X₀.2 - r ^ 2).2 < X₀.2 := fun _ ↦ sub_lt_self X₀.2 (sq_pos_of_pos hr)
  have hpre : 0 ≤ (4 * Real.pi * r ^ 2) ^ (-(k : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  have hm : Measurable fun x : E ↦ ENNReal.ofReal (gaussianVarifoldWeight X₀.1 (r ^ 2) x) :=
    ENNReal.measurable_ofReal.comp (continuous_gaussianVarifoldWeight X₀.1 (r ^ 2)).measurable
  rw [brakkeGaussianDensityRatio_def, measureGaussianArea_def, ← lintegral_const_mul _ hm]
  refine lintegral_congr fun x ↦ ?_
  rw [backwardsHeatKernel_eq_mul_gaussianVarifoldWeight (hlt x),
    show X₀.2 - (x, X₀.2 - r ^ 2).2 = r ^ 2 by dsimp; ring, ENNReal.ofReal_mul hpre]

/-- For `0 < r`, `brakkeGaussianDensityRatio k μ X₀ r` is bounded by `measureEntropy`. -/
theorem brakkeGaussianDensityRatio_le_measureEntropy (k : ℕ) (μ : ℝ → Measure E)
    (X₀ : E × ℝ) {r : ℝ} (hr : 0 < r) :
    brakkeGaussianDensityRatio k μ X₀ r ≤ measureEntropy k (μ (X₀.2 - r ^ 2)) :=
  measureGaussianArea_le_measureEntropy (sq_pos_of_pos hr) (μ (X₀.2 - r ^ 2))

/-- Huisken Gaussian density ratio of the zero flow vanishes. -/
@[simp] theorem brakkeGaussianDensityRatio_zero (k : ℕ) (X₀ : E × ℝ) (r : ℝ) :
    brakkeGaussianDensityRatio k (fun _ ↦ (0 : Measure E)) X₀ r = 0 :=
  measureGaussianArea_zero k X₀.1 (r ^ 2)

/-- Additivity of `brakkeGaussianDensityRatio` in the measure flow. -/
@[simp] theorem brakkeGaussianDensityRatio_add (k : ℕ) (μ ν : ℝ → Measure E) (X₀ : E × ℝ) (r : ℝ) :
    brakkeGaussianDensityRatio k (fun t ↦ μ t + ν t) X₀ r =
      brakkeGaussianDensityRatio k μ X₀ r + brakkeGaussianDensityRatio k ν X₀ r :=
  measureGaussianArea_add k X₀.1 (r ^ 2) (μ (X₀.2 - r ^ 2)) (ν (X₀.2 - r ^ 2))

/-- Positive `ℝ≥0∞`-homogeneity of `brakkeGaussianDensityRatio` in the measure flow. -/
@[simp] theorem brakkeGaussianDensityRatio_smul (k : ℕ) (c : ℝ≥0∞) (μ : ℝ → Measure E)
    (X₀ : E × ℝ) (r : ℝ) :
    brakkeGaussianDensityRatio k (fun t ↦ c • μ t) X₀ r =
      c * brakkeGaussianDensityRatio k μ X₀ r :=
  measureGaussianArea_smul k X₀.1 (r ^ 2) c (μ (X₀.2 - r ^ 2))

/-- Monotonicity of `brakkeGaussianDensityRatio` in the measure flow. -/
theorem brakkeGaussianDensityRatio_mono {k : ℕ} {μ ν : ℝ → Measure E} (hμν : ∀ t, μ t ≤ ν t)
    (X₀ : E × ℝ) (r : ℝ) :
    brakkeGaussianDensityRatio k μ X₀ r ≤ brakkeGaussianDensityRatio k ν X₀ r :=
  measureGaussianArea_mono (hμν (X₀.2 - r ^ 2))

/-- Huisken Gaussian `k`-density `Θ_μ^k(X₀) = liminf_{r → 0⁺} Θ_μ^k(X₀, r)`. -/
noncomputable def brakkeGaussianDensity (k : ℕ) (μ : ℝ → Measure E) (X₀ : E × ℝ) : ℝ≥0∞ :=
  Filter.liminf (fun r : ℝ ↦ brakkeGaussianDensityRatio k μ X₀ r) (𝓝[>] 0)

/-- Definitional unfolding of `MeasureTheory.brakkeGaussianDensity`. -/
theorem brakkeGaussianDensity_def (k : ℕ) (μ : ℝ → Measure E) (X₀ : E × ℝ) :
    brakkeGaussianDensity k μ X₀ =
      Filter.liminf (fun r : ℝ ↦ brakkeGaussianDensityRatio k μ X₀ r) (𝓝[>] 0) := by
  rw [brakkeGaussianDensity]

/-- Pointwise evaluation formula for `MeasureTheory.brakkeGaussianDensity`. -/
theorem brakkeGaussianDensity_apply (k : ℕ) (μ : ℝ → Measure E) (X₀ : E × ℝ) :
    brakkeGaussianDensity k μ X₀ =
      Filter.liminf (fun r : ℝ ↦ brakkeGaussianDensityRatio k μ X₀ r) (𝓝[>] 0) := by
  rw [brakkeGaussianDensity_def]

/-- Huisken Gaussian density of the zero flow vanishes. -/
@[simp] theorem brakkeGaussianDensity_zero (k : ℕ) (X₀ : E × ℝ) :
    brakkeGaussianDensity k (fun _ ↦ (0 : Measure E)) X₀ = 0 := by
  simp [brakkeGaussianDensity_apply]

/-- Monotonicity of `brakkeGaussianDensity` in the measure flow. -/
theorem brakkeGaussianDensity_mono {k : ℕ} {μ ν : ℝ → Measure E} (hμν : ∀ t, μ t ≤ ν t)
    (X₀ : E × ℝ) : brakkeGaussianDensity k μ X₀ ≤ brakkeGaussianDensity k ν X₀ :=
  liminf_le_liminf (Eventually.of_forall fun r ↦ brakkeGaussianDensityRatio_mono hμν X₀ r)

private lemma tendsto_nhdsGT_zero_iInf_of_monotoneOn_Ioo {f : ℝ → ℝ≥0∞} {R : ℝ} (hR : 0 < R)
    (hmono : MonotoneOn f (Ioo 0 R)) :
    Tendsto f (𝓝[>] 0) (𝓝 (⨅ r : Ioo (0 : ℝ) R, f r)) := by
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun a ha ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    exact hb.trans_le (iInf_le (fun s : Ioo (0 : ℝ) R ↦ f s) ⟨r, hr⟩)
  · obtain ⟨⟨r₀, hr₀⟩, hfr₀⟩ := iInf_lt_iff.mp ha
    filter_upwards [Ioo_mem_nhdsGT hr₀.1] with r hr
    exact (hmono ⟨hr.1, hr.2.trans hr₀.2⟩ hr₀ hr.2.le).trans_lt hfr₀

/-- When `brakkeGaussianDensityRatio k μ X₀` is monotone on `(0, R]`, its limit as `r → 0⁺`
equals `brakkeGaussianDensity k μ X₀`. -/
theorem tendsto_brakkeGaussianDensityRatio_of_monotoneOn {k : ℕ} {μ : ℝ → Measure E}
    {X₀ : E × ℝ} {R : ℝ} (hR : 0 < R)
    (hmono : MonotoneOn (brakkeGaussianDensityRatio k μ X₀) (Ioc 0 R)) :
    Tendsto (brakkeGaussianDensityRatio k μ X₀) (𝓝[>] 0) (𝓝 (brakkeGaussianDensity k μ X₀)) := by
  have ht := tendsto_nhdsGT_zero_iInf_of_monotoneOn_Ioo hR (hmono.mono Ioo_subset_Ioc_self)
  rwa [brakkeGaussianDensity_def, ht.liminf_eq]

/-- If `brakkeGaussianDensityRatio k μ X₀ r = c` on `(0, R]`, then
`brakkeGaussianDensity k μ X₀ = c`. -/
theorem brakkeGaussianDensity_eq_of_const {k : ℕ} {μ : ℝ → Measure E} {X₀ : E × ℝ} {R : ℝ}
    {c : ℝ≥0∞} (hR : 0 < R) (hconst : ∀ r ∈ Ioc 0 R, brakkeGaussianDensityRatio k μ X₀ r = c) :
    brakkeGaussianDensity k μ X₀ = c := by
  rw [brakkeGaussianDensity_def]
  have hev : (fun r ↦ brakkeGaussianDensityRatio k μ X₀ r) =ᶠ[𝓝[>] 0] fun _ ↦ c :=
    eventually_nhdsWithin_iff.mpr (Metric.mem_nhds_iff.mpr ⟨R, hR, fun r hr hpos ↦
      hconst r ⟨hpos, (by simpa [Real.dist_eq, abs_of_pos hpos] using hr : r < R).le⟩⟩)
  rw [liminf_congr hev, liminf_const]

end BackwardsHeatKernelAndDensity

/-! ### 2. Parabolic Dilation and Rescaling of Measure Flows -/

section ParabolicDilationAndRescaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Parabolic spatial `k`-dilation `c^k (x ↦ c • (x - x₀))_* μ` of a measure `μ`. -/
noncomputable def parabolicDilateMeasure (k : ℕ) (c : ℝ) (x₀ : E) (μ : Measure E) : Measure E :=
  ENNReal.ofReal (c ^ k) • μ.map (fun x ↦ c • (x - x₀))

/-- Definitional unfolding of `MeasureTheory.parabolicDilateMeasure`. -/
theorem parabolicDilateMeasure_def (k : ℕ) (c : ℝ) (x₀ : E) (μ : Measure E) :
    parabolicDilateMeasure k c x₀ μ = ENNReal.ofReal (c ^ k) • μ.map (fun x ↦ c • (x - x₀)) := by
  rw [parabolicDilateMeasure]

/-- Pointwise evaluation formula for `MeasureTheory.parabolicDilateMeasure`. -/
theorem parabolicDilateMeasure_apply (k : ℕ) (c : ℝ) (x₀ : E) (μ : Measure E) :
    parabolicDilateMeasure k c x₀ μ = ENNReal.ofReal (c ^ k) • μ.map (fun x ↦ c • (x - x₀)) := by
  rw [parabolicDilateMeasure_def]

/-- Parabolic dilation of the zero measure is zero. -/
@[simp] theorem parabolicDilateMeasure_zero (k : ℕ) (c : ℝ) (x₀ : E) :
    parabolicDilateMeasure k c x₀ (0 : Measure E) = 0 := by
  simp [parabolicDilateMeasure_apply]

/-- Unit-scale parabolic dilation `c = 1` translates by `-x₀`. -/
theorem parabolicDilateMeasure_one (k : ℕ) (x₀ : E) (μ : Measure E) :
    parabolicDilateMeasure k 1 x₀ μ = μ.map (fun x ↦ x - x₀) := by
  simp [parabolicDilateMeasure_apply]

/-- Unit-scale parabolic dilation centered at `0` is the identity. -/
@[simp] theorem parabolicDilateMeasure_one_zero (k : ℕ) (μ : Measure E) :
    parabolicDilateMeasure k 1 (0 : E) μ = μ := by
  simp [parabolicDilateMeasure_apply]

/-- Multiplicativity of parabolic measure dilation for `0 ≤ c₁, c₂`. -/
theorem parabolicDilateMeasure_mul [BorelSpace E] (k : ℕ) {c₁ c₂ : ℝ} (_hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂) (x₀ : E) (μ : Measure E) :
    parabolicDilateMeasure k (c₁ * c₂) x₀ μ =
      parabolicDilateMeasure k c₁ 0 (parabolicDilateMeasure k c₂ x₀ μ) := by
  rw [parabolicDilateMeasure_def, parabolicDilateMeasure_def, parabolicDilateMeasure_def]
  simp only [sub_zero]
  have hm₁ : Measurable (fun x : E ↦ c₁ • x) := (continuous_const_smul c₁).measurable
  have hm₂ : Measurable (fun x : E ↦ c₂ • (x - x₀)) :=
    (continuous_const_smul c₂).measurable.comp (continuous_id.sub continuous_const).measurable
  rw [Measure.map_smul _ hm₁.aemeasurable, smul_smul, mul_comm (ENNReal.ofReal (c₁ ^ k)),
    ← ENNReal.ofReal_mul (pow_nonneg hc₂ k), mul_comm (c₂ ^ k), ← mul_pow,
    Measure.map_map hm₁ hm₂]
  congr 2; ext x; simp [smul_smul]

/-- Parabolically rescaled measure flow `μ^c(t) = c^k (x ↦ c • (x - x₀))_* μ(t₀ + c⁻² t)`. -/
noncomputable def parabolicDilateFlow (k : ℕ) (c : ℝ) (X₀ : E × ℝ) (μ : ℝ → Measure E)
    (t : ℝ) : Measure E :=
  parabolicDilateMeasure k c X₀.1 (μ (X₀.2 + (c ^ 2)⁻¹ * t))

/-- Definitional unfolding of `MeasureTheory.parabolicDilateFlow`. -/
theorem parabolicDilateFlow_def (k : ℕ) (c : ℝ) (X₀ : E × ℝ) (μ : ℝ → Measure E) :
    parabolicDilateFlow k c X₀ μ =
      fun t ↦ parabolicDilateMeasure k c X₀.1 (μ (X₀.2 + (c ^ 2)⁻¹ * t)) := by
  ext t; rw [parabolicDilateFlow]

/-- Pointwise evaluation formula for `MeasureTheory.parabolicDilateFlow`. -/
@[simp] theorem parabolicDilateFlow_apply (k : ℕ) (c : ℝ) (X₀ : E × ℝ) (μ : ℝ → Measure E)
    (t : ℝ) :
    parabolicDilateFlow k c X₀ μ t =
      parabolicDilateMeasure k c X₀.1 (μ (X₀.2 + (c ^ 2)⁻¹ * t)) := by
  rw [parabolicDilateFlow_def]

private lemma parabolicDilateMeasure_eq_add_smul [BorelSpace E] (k : ℕ) (c : ℝ) (x₀ : E)
    (μ : Measure E) :
    parabolicDilateMeasure k c x₀ μ = ENNReal.ofReal (c ^ k) • (μ.map (· + (-x₀))).map (c • ·) := by
  have hm : Measurable fun x : E ↦ x + (-x₀) := (continuous_id.add continuous_const).measurable
  rw [parabolicDilateMeasure_def, Measure.map_map (continuous_const_smul c).measurable hm]
  congr 2; ext x; simp [sub_eq_add_neg]

/-- Parabolic scaling identity for `measureGaussianArea` (`0 < c`, `0 < σ`). -/
theorem measureGaussianArea_parabolicDilateMeasure [BorelSpace E] (k : ℕ) {c : ℝ} (hc : 0 < c)
    (x₀ y₀ : E) {σ : ℝ} (hσ : 0 < σ) (μ : Measure E) :
    measureGaussianArea k y₀ σ (parabolicDilateMeasure k c x₀ μ) =
      measureGaussianArea k (x₀ + c⁻¹ • y₀) (σ / c ^ 2) μ := by
  rw [parabolicDilateMeasure_eq_add_smul,
    measureGaussianArea_smul_map_smul k hc y₀ hσ (μ.map (· + (-x₀))),
    measureGaussianArea_map_add k (c⁻¹ • y₀) (-x₀) (σ / c ^ 2) μ, sub_neg_eq_add, add_comm]

/-- Parabolic dilation invariance of Colding–Minicozzi entropy (`0 < c`). -/
theorem measureEntropy_parabolicDilateMeasure [BorelSpace E] (k : ℕ) {c : ℝ} (hc : 0 < c)
    (x₀ : E) (μ : Measure E) :
    measureEntropy k (parabolicDilateMeasure k c x₀ μ) = measureEntropy k μ := by
  rw [parabolicDilateMeasure_eq_add_smul, measureEntropy_smul_map_smul k hc, measureEntropy_map_add]

/-- Parabolic scaling law for `brakkeGaussianDensityRatio` at arbitrary basepoint `Y₀`. -/
theorem brakkeGaussianDensityRatio_parabolicDilateFlow [BorelSpace E] (k : ℕ) {c : ℝ} (hc : 0 < c)
    (X₀ Y₀ : E × ℝ) (μ : ℝ → Measure E) {r : ℝ} (hr : 0 < r) :
    brakkeGaussianDensityRatio k (parabolicDilateFlow k c X₀ μ) Y₀ r =
      brakkeGaussianDensityRatio k μ (X₀.1 + c⁻¹ • Y₀.1, X₀.2 + (c ^ 2)⁻¹ * Y₀.2) (r / c) := by
  rw [brakkeGaussianDensityRatio_def, parabolicDilateFlow_apply,
    measureGaussianArea_parabolicDilateMeasure k hc X₀.1 Y₀.1 (sq_pos_of_pos hr),
    brakkeGaussianDensityRatio_def]
  congr 1; · ring
  · congr 1; ring

/-- Classical Huisken density ratio scaling `Θ_{μ^c}(0, r) = Θ_μ(X₀, r / c)`. -/
theorem brakkeGaussianDensityRatio_parabolicDilateFlow_zero [BorelSpace E] (k : ℕ) {c : ℝ}
    (hc : 0 < c) (X₀ : E × ℝ) (μ : ℝ → Measure E) {r : ℝ} (hr : 0 < r) :
    brakkeGaussianDensityRatio k (parabolicDilateFlow k c X₀ μ) (0 : E × ℝ) r =
      brakkeGaussianDensityRatio k μ X₀ (r / c) := by
  simpa using brakkeGaussianDensityRatio_parabolicDilateFlow k hc X₀ 0 μ hr

/-- Unit-scale parabolic flow dilation `c = 1` shifts spacetime by `-X₀`. -/
theorem parabolicDilateFlow_one (k : ℕ) (X₀ : E × ℝ) (μ : ℝ → Measure E) (t : ℝ) :
    parabolicDilateFlow k 1 X₀ μ t = (μ (X₀.2 + t)).map (fun x ↦ x - X₀.1) := by
  simp [parabolicDilateFlow_apply, parabolicDilateMeasure_one]

/-- Unit-scale parabolic flow dilation centered at `0` is the identity. -/
@[simp] theorem parabolicDilateFlow_one_zero (k : ℕ) (μ : ℝ → Measure E) :
    parabolicDilateFlow k 1 (0 : E × ℝ) μ = μ := by ext t; simp

/-- Multiplicativity of parabolic flow dilation centered at `0` for `0 ≤ c₁, c₂`. -/
theorem parabolicDilateFlow_mul [BorelSpace E] (k : ℕ) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂) (X₀ : E × ℝ) (μ : ℝ → Measure E) :
    parabolicDilateFlow k (c₁ * c₂) X₀ μ =
      parabolicDilateFlow k c₁ (0 : E × ℝ) (parabolicDilateFlow k c₂ X₀ μ) := by
  ext t; simp only [parabolicDilateFlow_apply, Prod.fst_zero, Prod.snd_zero, zero_add]
  rw [← parabolicDilateMeasure_mul k hc₁ hc₂ X₀.1]
  congr 2; rw [mul_pow, mul_inv, mul_comm ((c₁ ^ 2)⁻¹), mul_assoc]

/-- Self-similar MCF rescaled flow `τ ↦ e^{kτ/2} (x ↦ e^{τ/2} (x - x₀))_* μ(t₀ - e^{-τ})`. -/
noncomputable def rescaledFlowOfMCF (k : ℕ) (X₀ : E × ℝ) (μ : ℝ → Measure E) (τ : ℝ) : Measure E :=
  parabolicDilateMeasure k (Real.exp (τ / 2)) X₀.1 (μ (X₀.2 - Real.exp (-τ)))

/-- Definitional unfolding of `MeasureTheory.rescaledFlowOfMCF`. -/
theorem rescaledFlowOfMCF_def (k : ℕ) (X₀ : E × ℝ) (μ : ℝ → Measure E) :
    rescaledFlowOfMCF k X₀ μ =
      fun τ ↦ parabolicDilateMeasure k (Real.exp (τ / 2)) X₀.1 (μ (X₀.2 - Real.exp (-τ))) := by
  ext τ; rw [rescaledFlowOfMCF]

/-- Pointwise evaluation formula for `MeasureTheory.rescaledFlowOfMCF`. -/
@[simp] theorem rescaledFlowOfMCF_apply (k : ℕ) (X₀ : E × ℝ) (μ : ℝ → Measure E) (τ : ℝ) :
    rescaledFlowOfMCF k X₀ μ τ =
      parabolicDilateMeasure k (Real.exp (τ / 2)) X₀.1 (μ (X₀.2 - Real.exp (-τ))) := by
  rw [rescaledFlowOfMCF_def]

/-- A self-shrinking flow `μ(t) = parabolicDilateMeasure k (√(-t)) 0 ν` (`t < 0`) becomes
static under `rescaledFlowOfMCF k 0`. -/
theorem rescaledFlowOfMCF_static_shrinker [BorelSpace E] (k : ℕ) (μ : ℝ → Measure E)
    (ν : Measure E)
    (hshrink : ∀ t < (0 : ℝ), μ t = parabolicDilateMeasure k (Real.sqrt (-t)) 0 ν) (τ : ℝ) :
    rescaledFlowOfMCF k (0 : E × ℝ) μ τ = ν := by
  have hneg : (0 : ℝ) - Real.exp (-τ) < 0 := sub_lt_self 0 (Real.exp_pos (-τ))
  simp only [rescaledFlowOfMCF_apply, Prod.fst_zero, Prod.snd_zero]
  rw [hshrink _ hneg,
    ← parabolicDilateMeasure_mul k (Real.exp_pos _).le (Real.sqrt_nonneg _) 0 ν]
  have hsq : Real.exp (-τ / 2) ^ 2 = Real.exp (-τ) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hsqrt : Real.sqrt (-((0 : ℝ) - Real.exp (-τ))) = Real.exp (-τ / 2) := by
    rw [zero_sub, neg_neg, ← hsq, Real.sqrt_sq (Real.exp_pos _).le]
  rw [hsqrt, ← Real.exp_add, show τ / 2 + -τ / 2 = 0 by ring, Real.exp_zero,
    parabolicDilateMeasure_one_zero]

end ParabolicDilationAndRescaling

/-! ### 3. Integral Brakke Flows and Integral Brakke `X`-Flows -/

section IntegralBrakkeFlows

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- A `k`-varifold `V` on `Ω` has orthogonal generalized mean curvature `H` if
`HasGeneralizedMeanCurvatureOn k Ω V H` and `p.2 (H p.1) = 0` `V`-a.e. -/
def HasOrthogonalMeanCurvatureOn (k : ℕ) (Ω : Set E) (V : Measure (E × (E →L[ℝ] E)))
    (H : E → E) : Prop :=
  HasGeneralizedMeanCurvatureOn k Ω V H ∧ ∀ᵐ p ∂V, p.2 (H p.1) = 0

/-- Definitional unfolding of `MeasureTheory.HasOrthogonalMeanCurvatureOn`. -/
theorem hasOrthogonalMeanCurvatureOn_def (k : ℕ) (Ω : Set E) (V : Measure (E × (E →L[ℝ] E)))
    (H : E → E) :
    HasOrthogonalMeanCurvatureOn k Ω V H =
      (HasGeneralizedMeanCurvatureOn k Ω V H ∧ ∀ᵐ p ∂V, p.2 (H p.1) = 0) := by
  rw [HasOrthogonalMeanCurvatureOn]

/-- Characterization of `MeasureTheory.HasOrthogonalMeanCurvatureOn`. -/
@[simp] theorem hasOrthogonalMeanCurvatureOn_iff {k : ℕ} {Ω : Set E}
    {V : Measure (E × (E →L[ℝ] E))} {H : E → E} :
    HasOrthogonalMeanCurvatureOn k Ω V H ↔
      HasGeneralizedMeanCurvatureOn k Ω V H ∧ ∀ᵐ p ∂V, p.2 (H p.1) = 0 := by
  rw [hasOrthogonalMeanCurvatureOn_def]

/-- Zero orthogonal generalized mean curvature is equivalent to varifold stationarity. -/
theorem hasOrthogonalMeanCurvatureOn_zero_iff {k : ℕ} {Ω : Set E} {V : Measure (E × (E →L[ℝ] E))} :
    HasOrthogonalMeanCurvatureOn k Ω V 0 ↔ IsStationaryVarifoldOn k Ω V := by
  simp [hasGeneralizedMeanCurvatureOn_zero_iff]

section

variable [BorelSpace E]

/-- Integral Brakke `X`-flow of dimension `k` on `I ⊆ ℝ` with forcing vector field `X`. -/
def IsIntegralBrakkeXFlowOn (k : ℕ) (I : Set ℝ) (X : E → ℝ → E) (μ : ℝ → Measure E) : Prop :=
  (∀ t ∈ I, IsLocallyFiniteMeasure (μ t)) ∧ ∃ (V : ℝ → Measure (E × (E →L[ℝ] E))) (H : ℝ → E → E),
    (∀ᵐ t ∂(volume.restrict I), IsIntegralVarifoldOn k univ (V t) ∧
      μ t = varifoldWeight k (V t) ∧ HasOrthogonalMeanCurvatureOn k univ (V t) (H t)) ∧
    (∀ t₁ t₂ : ℝ, Icc t₁ t₂ ⊆ I → ∀ K : Set E, IsCompact K →
      ∫⁻ t in Icc t₁ t₂, ∫⁻ x in K, ENNReal.ofReal (1 + ‖H t x‖ ^ 2) ∂(μ t) < ⊤) ∧
    (∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → Icc t₁ t₂ ⊆ I →
      ∀ f : E × ℝ → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → (∀ p, 0 ≤ f p) →
        (∫ x, f (x, t₂) ∂(μ t₂)) - (∫ x, f (x, t₁) ∂(μ t₁)) ≤ ∫ t in Icc t₁ t₂, ∫ p,
          (⟪p.2.orthCompl (gradient (fun y ↦ f (y, t)) p.1), H t p.1 + X p.1 t⟫_ℝ -
            f (p.1, t) * ⟪H t p.1, H t p.1 + p.2.orthCompl (X p.1 t)⟫_ℝ +
            deriv (fun s ↦ f (p.1, s)) t) ∂(V t))

/-- Definitional unfolding of `MeasureTheory.IsIntegralBrakkeXFlowOn`. -/
theorem isIntegralBrakkeXFlowOn_def (k : ℕ) (I : Set ℝ) (X : E → ℝ → E) (μ : ℝ → Measure E) :
    IsIntegralBrakkeXFlowOn k I X μ = ((∀ t ∈ I, IsLocallyFiniteMeasure (μ t)) ∧
      ∃ (V : ℝ → Measure (E × (E →L[ℝ] E))) (H : ℝ → E → E),
        (∀ᵐ t ∂(volume.restrict I), IsIntegralVarifoldOn k univ (V t) ∧
          μ t = varifoldWeight k (V t) ∧ HasOrthogonalMeanCurvatureOn k univ (V t) (H t)) ∧
        (∀ t₁ t₂ : ℝ, Icc t₁ t₂ ⊆ I → ∀ K : Set E, IsCompact K →
          ∫⁻ t in Icc t₁ t₂, ∫⁻ x in K, ENNReal.ofReal (1 + ‖H t x‖ ^ 2) ∂(μ t) < ⊤) ∧
        (∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → Icc t₁ t₂ ⊆ I →
          ∀ f : E × ℝ → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → (∀ p, 0 ≤ f p) →
            (∫ x, f (x, t₂) ∂(μ t₂)) - (∫ x, f (x, t₁) ∂(μ t₁)) ≤ ∫ t in Icc t₁ t₂, ∫ p,
              (⟪p.2.orthCompl (gradient (fun y ↦ f (y, t)) p.1), H t p.1 + X p.1 t⟫_ℝ -
                f (p.1, t) * ⟪H t p.1, H t p.1 + p.2.orthCompl (X p.1 t)⟫_ℝ +
                deriv (fun s ↦ f (p.1, s)) t) ∂(V t))) := by rw [IsIntegralBrakkeXFlowOn]

/-- Characterization of `MeasureTheory.IsIntegralBrakkeXFlowOn`. -/
@[simp] theorem isIntegralBrakkeXFlowOn_iff {k : ℕ} {I : Set ℝ} {X : E → ℝ → E}
    {μ : ℝ → Measure E} :
    IsIntegralBrakkeXFlowOn k I X μ ↔ (∀ t ∈ I, IsLocallyFiniteMeasure (μ t)) ∧
      ∃ (V : ℝ → Measure (E × (E →L[ℝ] E))) (H : ℝ → E → E),
        (∀ᵐ t ∂(volume.restrict I), IsIntegralVarifoldOn k univ (V t) ∧
          μ t = varifoldWeight k (V t) ∧ HasOrthogonalMeanCurvatureOn k univ (V t) (H t)) ∧
        (∀ t₁ t₂ : ℝ, Icc t₁ t₂ ⊆ I → ∀ K : Set E, IsCompact K →
          ∫⁻ t in Icc t₁ t₂, ∫⁻ x in K, ENNReal.ofReal (1 + ‖H t x‖ ^ 2) ∂(μ t) < ⊤) ∧
        (∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → Icc t₁ t₂ ⊆ I →
          ∀ f : E × ℝ → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → (∀ p, 0 ≤ f p) →
            (∫ x, f (x, t₂) ∂(μ t₂)) - (∫ x, f (x, t₁) ∂(μ t₁)) ≤ ∫ t in Icc t₁ t₂, ∫ p,
              (⟪p.2.orthCompl (gradient (fun y ↦ f (y, t)) p.1), H t p.1 + X p.1 t⟫_ℝ -
                f (p.1, t) * ⟪H t p.1, H t p.1 + p.2.orthCompl (X p.1 t)⟫_ℝ +
                deriv (fun s ↦ f (p.1, s)) t) ∂(V t)) := by rw [isIntegralBrakkeXFlowOn_def]

/-- Restricting an integral Brakke `X`-flow from `I` to a subset `J ⊆ I`. -/
theorem IsIntegralBrakkeXFlowOn.mono {k : ℕ} {I J : Set ℝ} {X : E → ℝ → E} {μ : ℝ → Measure E}
    (hμ : IsIntegralBrakkeXFlowOn k I X μ) (hJI : J ⊆ I) : IsIntegralBrakkeXFlowOn k J X μ := by
  rcases hμ with ⟨hloc, V, H, hV, hL2, hbr⟩
  exact ⟨fun t ht ↦ hloc t (hJI ht), V, H, ae_mono (Measure.restrict_mono hJI le_rfl) hV,
    fun t₁ t₂ hsub ↦ hL2 t₁ t₂ (hsub.trans hJI),
    fun t₁ t₂ ht₁₂ hsub ↦ hbr t₁ t₂ ht₁₂ (hsub.trans hJI)⟩

/-- Integral `k`-Brakke flow on `I ⊆ ℝ`: an integral Brakke `X`-flow with `X = 0`. -/
def IsIntegralBrakkeFlowOn (k : ℕ) (I : Set ℝ) (μ : ℝ → Measure E) : Prop :=
  IsIntegralBrakkeXFlowOn k I (fun _ _ ↦ 0) μ

/-- Definitional unfolding of `MeasureTheory.IsIntegralBrakkeFlowOn`. -/
theorem isIntegralBrakkeFlowOn_def (k : ℕ) (I : Set ℝ) (μ : ℝ → Measure E) :
    IsIntegralBrakkeFlowOn k I μ = IsIntegralBrakkeXFlowOn k I (fun _ _ ↦ 0) μ := by
  rw [IsIntegralBrakkeFlowOn]

end

private noncomputable def smoothBallCutoff (n : ℕ) (x : E) : ℝ :=
  Real.smoothTransition (2 - ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2)

private lemma hasDerivAt_snd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (x : F) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x, s)) (fderiv ℝ f (x, t) (0, (1 : ℝ))) t :=
  ((hf.differentiable one_ne_zero (x, t)).hasFDerivAt.comp t
    ((hasFDerivAt_const (𝕜 := ℝ) x t).prodMk (hasFDerivAt_id (𝕜 := ℝ) t))).hasDerivAt

private lemma smoothBallCutoff_contDiff (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (n : ℕ) : ContDiff ℝ 1 (smoothBallCutoff (E := F) n) :=
  (Real.smoothTransition.contDiff (n := 1)).comp
    (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const (((n : ℝ) + 1) ^ 2)))

private lemma smoothBallCutoff_hasCompactSupport (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (n : ℕ) :
    HasCompactSupport (smoothBallCutoff (E := F) n) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 (Real.sqrt 2 * ((n : ℝ) + 1))) fun x hx ↦ ?_
  rw [mem_closedBall, dist_zero_right]; by_contra hgt
  have h1 : 0 < (n : ℝ) + 1 := by positivity
  have hsq := pow_le_pow_left₀ (by positivity) (le_of_not_ge hgt) 2
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  exact hx (Real.smoothTransition.zero_of_nonpos
    (by linarith [(le_div_iff₀ (sq_pos_of_pos h1)).mpr hsq]))

private lemma cutoffInner_aestronglyMeasurable {k : ℕ}
    {V : Measure (E × (E →L[ℝ] E))} {H : E → E}
    (hH : HasGeneralizedMeanCurvatureOn k univ V H) {φ : E → ℝ}
    (hφ1 : ContDiff ℝ 1 φ) (hφ2 : HasCompactSupport φ) (v : E) :
    AEStronglyMeasurable (fun x : E ↦ φ x * ⟪v, H x⟫_ℝ) (varifoldWeight k V) := by
  have hsupp : HasCompactSupport (fun x : E ↦ φ x • v) := by
    refine HasCompactSupport.of_support_subset_isCompact hφ2.isCompact fun x hx ↦ ?_
    refine subset_tsupport φ fun h0 ↦ hx ?_
    simp [h0]
  have hint : Integrable (fun x : E ↦ ⟪H x, φ x • v⟫_ℝ) (varifoldWeight k V) :=
    ((hasGeneralizedMeanCurvatureOn_iff.mp hH).2
      ⟨hφ1.smul contDiff_const, hsupp, subset_univ _⟩).1
  refine hint.aestronglyMeasurable.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [inner_smul_right, real_inner_comm (H x) v]

private lemma coordInner_aestronglyMeasurable {k : ℕ}
    {V : Measure (E × (E →L[ℝ] E))} {H : E → E}
    (hH : HasGeneralizedMeanCurvatureOn k univ V H) (v : E) (n : ℕ) :
    AEStronglyMeasurable (fun x : E ↦ smoothBallCutoff (E := E) n x * ⟪v, H x⟫_ℝ)
      (varifoldWeight k V) :=
  cutoffInner_aestronglyMeasurable hH (smoothBallCutoff_contDiff E n)
    (smoothBallCutoff_hasCompactSupport E n) v

private lemma aestronglyMeasurable_of_hasGeneralizedMeanCurvatureOn {k : ℕ}
    {V : Measure (E × (E →L[ℝ] E))} {H : E → E}
    (hH : HasGeneralizedMeanCurvatureOn k univ V H) :
    AEStronglyMeasurable H (varifoldWeight k V) := by
  let b := stdOrthonormalBasis ℝ E
  have hsm (n : ℕ) :
      AEStronglyMeasurable (fun x ↦ smoothBallCutoff (E := E) n x • H x) (varifoldWeight k V) := by
    have hsum : (fun x ↦ smoothBallCutoff (E := E) n x • H x) =
        fun x ↦ ∑ i, (smoothBallCutoff (E := E) n x * ⟪b i, H x⟫_ℝ) • b i := by
      ext x
      have hrepr : H x = ∑ i, ⟪b i, H x⟫_ℝ • b i := (b.sum_repr' (H x)).symm
      calc smoothBallCutoff (E := E) n x • H x
          = smoothBallCutoff (E := E) n x • ∑ i, ⟪b i, H x⟫_ℝ • b i := by rw [← hrepr]
        _ = ∑ i, smoothBallCutoff (E := E) n x • (⟪b i, H x⟫_ℝ • b i) := Finset.smul_sum
        _ = ∑ i, (smoothBallCutoff (E := E) n x * ⟪b i, H x⟫_ℝ) • b i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [smul_smul]
    rw [hsum]; refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    exact (coordInner_aestronglyMeasurable hH (b i) n).smul_const (b i)
  refine aestronglyMeasurable_of_tendsto_ae atTop hsm (Eventually.of_forall fun x ↦ ?_)
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  have h1 : 0 < (n : ℝ) + 1 := by positivity
  have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hdiv : ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2 ≤ 1 :=
    (div_le_one (sq_pos_of_pos h1)).mpr (pow_le_pow_left₀ (norm_nonneg x) (by linarith) 2)
  dsimp only
  rw [show smoothBallCutoff (E := E) n x = 1 from
    Real.smoothTransition.one_of_one_le (by linarith), one_smul]

private lemma setIntegral_brakkeXFlow_zero_eq [BorelSpace E] {k : ℕ} {I : Set ℝ}
    {V : ℝ → Measure (E × (E →L[ℝ] E))} {H : ℝ → E → E} {μ : ℝ → Measure E}
    (hVH : ∀ᵐ t ∂(volume.restrict I), IsIntegralVarifoldOn k univ (V t) ∧
      μ t = varifoldWeight k (V t) ∧ HasOrthogonalMeanCurvatureOn k univ (V t) (H t))
    {t₁ t₂ : ℝ} (hsub : Icc t₁ t₂ ⊆ I) (f : E × ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
    (∫ t in Icc t₁ t₂, ∫ p, (⟪p.2.orthCompl (gradient (fun y ↦ f (y, t)) p.1), H t p.1 + 0⟫_ℝ -
      f (p.1, t) * ⟪H t p.1, H t p.1 + p.2.orthCompl 0⟫_ℝ +
      deriv (fun s ↦ f (p.1, s)) t) ∂(V t)) =
      ∫ t in Icc t₁ t₂, ∫ x, (-‖H t x‖ ^ 2 * f (x, t) +
        fderiv ℝ (fun y ↦ f (y, t)) x (H t x) + deriv (fun s ↦ f (x, s)) t) ∂(μ t) := by
  refine setIntegral_congr_ae measurableSet_Icc ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
    (ae_mono (Measure.restrict_mono hsub le_rfl) hVH)] with t ht htI
  obtain ⟨hVt, hμt, hHt⟩ := ht htI
  let g : E → ℝ := fun x ↦
    -‖H t x‖ ^ 2 * f (x, t) + fderiv ℝ (fun y ↦ f (y, t)) x (H t x) + deriv (fun s ↦ f (x, s)) t
  have hae : (fun p : E × (E →L[ℝ] E) ↦
      ⟪p.2.orthCompl (gradient (fun y ↦ f (y, t)) p.1), H t p.1 + 0⟫_ℝ -
        f (p.1, t) * ⟪H t p.1, H t p.1 + p.2.orthCompl 0⟫_ℝ +
        deriv (fun s ↦ f (p.1, s)) t) =ᵐ[V t] fun p ↦ g p.1 := by
    have hP_gr : ∀ᵐ p ∂(V t), p.2 ∈ projectionGrassmannian E k := by
      have hsub_compl :
          {p : E × (E →L[ℝ] E) | p.2 ∉ projectionGrassmannian E k} ⊆
            (univ ×ˢ projectionGrassmannian E k)ᶜ := fun p hp hmem ↦ hp hmem.2
      exact measure_mono_null hsub_compl hVt.1.compl_univ_prod_eq_zero
    filter_upwards [hP_gr, hHt.2] with p hpP hpH
    have hsa : IsSelfAdjoint p.2 := (mem_projectionGrassmannian_iff.mp hpP).1
    have horth : ⟪p.2.orthCompl (gradient (fun y ↦ f (y, t)) p.1), H t p.1 + 0⟫_ℝ =
        fderiv ℝ (fun y ↦ f (y, t)) p.1 (H t p.1) := by
      rw [add_zero, ContinuousLinearMap.orthCompl_apply, inner_sub_left,
        inner_gradient_left, ← p.2.adjoint_inner_right, hsa.adjoint_eq, hpH,
        inner_zero_right, sub_zero]
    have hnorm : f (p.1, t) * ⟪H t p.1, H t p.1 + p.2.orthCompl 0⟫_ℝ =
        ‖H t p.1‖ ^ 2 * f (p.1, t) := by
      rw [map_zero, add_zero, real_inner_self_eq_norm_sq, mul_comm]
    dsimp only [g]; rw [horth, hnorm]; ring
  have hg_aesm : AEStronglyMeasurable g (varifoldWeight k (V t)) := by
    have hH_aesm := aestronglyMeasurable_of_hasGeneralizedMeanCurvatureOn hHt.1
    have hf_cont : Continuous fun x : E ↦ f (x, t) :=
      hf.continuous.comp (continuous_id.prodMk continuous_const)
    have hF_cont : Continuous fun x : E ↦ fderiv ℝ f (x, t) :=
      (hf.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_const)
    have hdf_eq : (fun x : E ↦ fderiv ℝ (fun y : E ↦ f (y, t)) x (H t x)) =
        fun x : E ↦ fderiv ℝ f (x, t) (H t x, (0 : ℝ)) := by
      ext x
      have h1 := (hf.differentiable one_ne_zero (x, t)).hasFDerivAt
      have hcomp := (h1.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk
        (hasFDerivAt_const t x))).fderiv
      rw [show (fun y : E ↦ f (y, t)) = f ∘ fun x : E ↦ (id x, t) from rfl, hcomp]; rfl
    have hdt_eq : (fun x : E ↦ deriv (fun s : ℝ ↦ f (x, s)) t) =
        fun x : E ↦ fderiv ℝ f (x, t) (0, (1 : ℝ)) :=
      funext fun x ↦ (hasDerivAt_snd hf x t).deriv
    let ev0 : (E × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, (1 : ℝ))
    have hdt_cont : Continuous fun x : E ↦ deriv (fun s : ℝ ↦ f (x, s)) t := by
      rw [hdt_eq]; exact ev0.continuous.comp hF_cont
    have hdf_aesm : AEStronglyMeasurable (fun x : E ↦ fderiv ℝ f (x, t) (H t x, (0 : ℝ)))
        (varifoldWeight k (V t)) := by
      let ev : (E × ℝ →L[ℝ] ℝ) × (E × ℝ) → ℝ := fun p ↦ p.1 p.2
      have hev : Continuous ev := isBoundedBilinearMap_apply.continuous
      exact hev.comp_aestronglyMeasurable
        (hF_cont.aestronglyMeasurable.prodMk (hH_aesm.prodMk aestronglyMeasurable_const))
    refine (((hH_aesm.norm.pow 2).neg.mul hf_cont.aestronglyMeasurable).add ?_).add
      hdt_cont.aestronglyMeasurable
    rwa [hdf_eq]
  rw [integral_congr_ae hae, hμt, hVt.1.varifoldWeight_eq_map_fst,
    integral_map measurable_fst.aemeasurable (hVt.1.varifoldWeight_eq_map_fst ▸ hg_aesm)]

/-- Characterization of `MeasureTheory.IsIntegralBrakkeFlowOn` via spatial weight integrals. -/
@[simp] theorem isIntegralBrakkeFlowOn_iff [BorelSpace E] {k : ℕ} {I : Set ℝ}
    {μ : ℝ → Measure E} :
    IsIntegralBrakkeFlowOn k I μ ↔ (∀ t ∈ I, IsLocallyFiniteMeasure (μ t)) ∧
      ∃ (V : ℝ → Measure (E × (E →L[ℝ] E))) (H : ℝ → E → E),
        (∀ᵐ t ∂(volume.restrict I), IsIntegralVarifoldOn k univ (V t) ∧
          μ t = varifoldWeight k (V t) ∧ HasOrthogonalMeanCurvatureOn k univ (V t) (H t)) ∧
        (∀ t₁ t₂ : ℝ, Icc t₁ t₂ ⊆ I → ∀ K : Set E, IsCompact K →
          ∫⁻ t in Icc t₁ t₂, ∫⁻ x in K, ENNReal.ofReal (1 + ‖H t x‖ ^ 2) ∂(μ t) < ⊤) ∧
        (∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → Icc t₁ t₂ ⊆ I →
          ∀ f : E × ℝ → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → (∀ p, 0 ≤ f p) →
            (∫ x, f (x, t₂) ∂(μ t₂)) - (∫ x, f (x, t₁) ∂(μ t₁)) ≤ ∫ t in Icc t₁ t₂, ∫ x,
              (-‖H t x‖ ^ 2 * f (x, t) + fderiv ℝ (fun y ↦ f (y, t)) x (H t x) +
                deriv (fun s ↦ f (x, s)) t) ∂(μ t)) := by
  rw [isIntegralBrakkeFlowOn_def, isIntegralBrakkeXFlowOn_iff]
  refine and_congr_right fun _ ↦
    exists₂_congr fun V H ↦ and_congr_right fun hVH ↦ and_congr_right fun _ ↦ ?_
  refine forall₄_congr fun t₁ t₂ _ hsub ↦ forall₄_congr fun f hf _ _ ↦ ?_
  rw [setIntegral_brakkeXFlow_zero_eq hVH hsub f hf]

/-- Restricting an integral Brakke flow from `I` to a subset `J ⊆ I`. -/
theorem IsIntegralBrakkeFlowOn.mono [BorelSpace E] {k : ℕ} {I J : Set ℝ} {μ : ℝ → Measure E}
    (hμ : IsIntegralBrakkeFlowOn k I μ) (hJI : J ⊆ I) : IsIntegralBrakkeFlowOn k J μ :=
  IsIntegralBrakkeXFlowOn.mono hμ hJI

end IntegralBrakkeFlows

/-! ### 4. Support, Weak Convergence, Regular/Singular Set, Unit-Regularity, Tangent Flows -/

section SupportWeakLimitAndRegularity

/-- Spacetime support `closure (⋃ t ∈ I, spt(μ t) × {t})` of a measure flow `μ` on `I`. -/
def brakkeFlowSupport {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (I : Set ℝ) (μ : ℝ → Measure E) : Set (E × ℝ) :=
  closure (⋃ t ∈ I, (μ t).support ×ˢ {t})

/-- Definitional unfolding of `MeasureTheory.brakkeFlowSupport`. -/
theorem brakkeFlowSupport_def {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (I : Set ℝ) (μ : ℝ → Measure E) :
    brakkeFlowSupport I μ = closure (⋃ t ∈ I, (μ t).support ×ˢ {t}) := by rw [brakkeFlowSupport]

/-- Pointwise evaluation formula for `MeasureTheory.brakkeFlowSupport`. -/
theorem brakkeFlowSupport_apply {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (I : Set ℝ) (μ : ℝ → Measure E) :
    brakkeFlowSupport I μ = closure (⋃ t ∈ I, (μ t).support ×ˢ {t}) := by rw [brakkeFlowSupport_def]

/-- `brakkeFlowSupport I μ` is closed in `E × ℝ`. -/
theorem isClosed_brakkeFlowSupport {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (I : Set ℝ) (μ : ℝ → Measure E) : IsClosed (brakkeFlowSupport I μ) := by
  rw [brakkeFlowSupport_def]; exact isClosed_closure

/-- For each `t ∈ I`, `(μ t).support ×ˢ {t} ⊆ brakkeFlowSupport I μ`. -/
theorem subset_brakkeFlowSupport {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {I : Set ℝ} {μ : ℝ → Measure E} {t : ℝ} (ht : t ∈ I) :
    (μ t).support ×ˢ {t} ⊆ brakkeFlowSupport I μ := by
  rw [brakkeFlowSupport_def]
  exact subset_trans (subset_biUnion_of_mem (u := fun s ↦ (μ s).support ×ˢ {s}) ht) subset_closure

/-- The spacetime support of the zero flow is empty. -/
@[simp] theorem brakkeFlowSupport_zero (E : Type*) [TopologicalSpace E] [MeasurableSpace E]
    (I : Set ℝ) : brakkeFlowSupport I (fun _ ↦ (0 : Measure E)) = ∅ := by
  rw [brakkeFlowSupport_def]; simp only [Measure.support_zero, empty_prod, iUnion_empty,
    closure_empty]

/-- Monotonicity of `brakkeFlowSupport` in the time set `I`. -/
theorem brakkeFlowSupport_mono {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {I J : Set ℝ} (hIJ : I ⊆ J) (μ : ℝ → Measure E) :
    brakkeFlowSupport I μ ⊆ brakkeFlowSupport J μ := by
  rw [brakkeFlowSupport_def,
    brakkeFlowSupport_def]; exact closure_mono (biUnion_subset_biUnion_left hIJ)

/-- Weak convergence `μ_i ⇀ μ` against continuous compactly supported test functions. -/
def IsRadonWeakLimit {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μs : ℕ → Measure X) (μ : Measure X) : Prop :=
  ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun i ↦ ∫ x, f x ∂(μs i)) atTop (𝓝 (∫ x, f x ∂μ))

/-- Definitional unfolding of `MeasureTheory.IsRadonWeakLimit`. -/
theorem isRadonWeakLimit_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μs : ℕ → Measure X) (μ : Measure X) :
    IsRadonWeakLimit μs μ = (∀ f : X → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun i ↦ ∫ x, f x ∂(μs i)) atTop (𝓝 (∫ x, f x ∂μ))) := by rw [IsRadonWeakLimit]

/-- Characterization of `MeasureTheory.IsRadonWeakLimit`. -/
@[simp] theorem isRadonWeakLimit_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μs : ℕ → Measure X} {μ : Measure X} :
    IsRadonWeakLimit μs μ ↔ ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun i ↦ ∫ x, f x ∂(μs i)) atTop (𝓝 (∫ x, f x ∂μ)) := by rw [isRadonWeakLimit_def]

/-- A constant sequence of measures converges weakly to itself. -/
theorem isRadonWeakLimit_const {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) : IsRadonWeakLimit (fun _ ↦ μ) μ := fun _ _ _ ↦ tendsto_const_nhds

/-- Passing to a strictly monotone subsequence preserves `IsRadonWeakLimit`. -/
theorem IsRadonWeakLimit.comp_strictMono {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μs : ℕ → Measure X} {μ : Measure X} (h : IsRadonWeakLimit μs μ)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : IsRadonWeakLimit (fun i ↦ μs (φ i)) μ :=
  fun f hf hfc ↦ (h f hf hfc).comp hφ.tendsto_atTop

/-- Brakke flow weak convergence `μ_i ⇀ μ` on `I`. -/
def BrakkeFlowWeakLimit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (k : ℕ) (I : Set ℝ)
    (μs : ℕ → ℝ → Measure E) (μ : ℝ → Measure E) : Prop :=
  (∀ t ∈ I, IsRadonWeakLimit (fun i ↦ μs i t) (μ t)) ∧ (∀ᵐ t ∂(volume.restrict I),
    ∃ (Vs : ℕ → Measure (E × (E →L[ℝ] E))) (V : Measure (E × (E →L[ℝ] E))) (φ : ℕ → ℕ),
      StrictMono φ ∧ (∀ i, IsIntegralVarifoldOn k univ (Vs i) ∧ μs i t = varifoldWeight k (Vs i)) ∧
      IsIntegralVarifoldOn k univ V ∧ μ t = varifoldWeight k V ∧
        IsRadonWeakLimit (fun i ↦ Vs (φ i)) V)

/-- Definitional unfolding of `MeasureTheory.BrakkeFlowWeakLimit`. -/
theorem brakkeFlowWeakLimit_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (k : ℕ) (I : Set ℝ)
    (μs : ℕ → ℝ → Measure E) (μ : ℝ → Measure E) :
    BrakkeFlowWeakLimit k I μs μ = ((∀ t ∈ I, IsRadonWeakLimit (fun i ↦ μs i t) (μ t)) ∧
      (∀ᵐ t ∂(volume.restrict I),
        ∃ (Vs : ℕ → Measure (E × (E →L[ℝ] E))) (V : Measure (E × (E →L[ℝ] E))) (φ : ℕ → ℕ),
          StrictMono φ ∧
          (∀ i, IsIntegralVarifoldOn k univ (Vs i) ∧ μs i t = varifoldWeight k (Vs i)) ∧
          IsIntegralVarifoldOn k univ V ∧ μ t = varifoldWeight k V ∧
          IsRadonWeakLimit (fun i ↦ Vs (φ i)) V)) := by rw [BrakkeFlowWeakLimit]

/-- Characterization of `MeasureTheory.BrakkeFlowWeakLimit`. -/
@[simp] theorem brakkeFlowWeakLimit_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (k : ℕ) (I : Set ℝ) (μs : ℕ → ℝ → Measure E) (μ : ℝ → Measure E) :
    BrakkeFlowWeakLimit k I μs μ ↔ (∀ t ∈ I, IsRadonWeakLimit (fun i ↦ μs i t) (μ t)) ∧
      (∀ᵐ t ∂(volume.restrict I),
        ∃ (Vs : ℕ → Measure (E × (E →L[ℝ] E))) (V : Measure (E × (E →L[ℝ] E))) (φ : ℕ → ℕ),
          StrictMono φ ∧
          (∀ i, IsIntegralVarifoldOn k univ (Vs i) ∧ μs i t = varifoldWeight k (Vs i)) ∧
          IsIntegralVarifoldOn k univ V ∧ μ t = varifoldWeight k V ∧
          IsRadonWeakLimit (fun i ↦ Vs (φ i)) V) := by rw [brakkeFlowWeakLimit_def]

/-- Brakke tangent flow `ν` on `(-∞, 0)` to `μ` at `X₀` on domain `I`. -/
def IsBrakkeTangentFlowAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (k : ℕ) (I : Set ℝ)
    (μ : ℝ → Measure E) (X₀ : E × ℝ) (ν : ℝ → Measure E) : Prop :=
  ∃ c : ℕ → ℝ, Tendsto c atTop atTop ∧
    (∀ t ∈ Iio (0 : ℝ), ∀ᶠ i in atTop, X₀.2 + (c i ^ 2)⁻¹ * t ∈ I) ∧
    BrakkeFlowWeakLimit k (Iio 0) (fun i ↦ parabolicDilateFlow k (c i) X₀ μ) ν

/-- Definitional unfolding of `MeasureTheory.IsBrakkeTangentFlowAt`. -/
theorem isBrakkeTangentFlowAt_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (k : ℕ) (I : Set ℝ) (μ : ℝ → Measure E) (X₀ : E × ℝ) (ν : ℝ → Measure E) :
    IsBrakkeTangentFlowAt k I μ X₀ ν = (∃ c : ℕ → ℝ, Tendsto c atTop atTop ∧
      (∀ t ∈ Iio (0 : ℝ), ∀ᶠ i in atTop, X₀.2 + (c i ^ 2)⁻¹ * t ∈ I) ∧
      BrakkeFlowWeakLimit k (Iio 0) (fun i ↦ parabolicDilateFlow k (c i) X₀ μ) ν) := by
  rw [IsBrakkeTangentFlowAt]

/-- Characterization of `MeasureTheory.IsBrakkeTangentFlowAt`. -/
@[simp] theorem isBrakkeTangentFlowAt_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (k : ℕ) (I : Set ℝ) (μ : ℝ → Measure E) (X₀ : E × ℝ) (ν : ℝ → Measure E) :
    IsBrakkeTangentFlowAt k I μ X₀ ν ↔ ∃ c : ℕ → ℝ, Tendsto c atTop atTop ∧
      (∀ t ∈ Iio (0 : ℝ), ∀ᶠ i in atTop, X₀.2 + (c i ^ 2)⁻¹ * t ∈ I) ∧
      BrakkeFlowWeakLimit k (Iio 0) (fun i ↦ parabolicDilateFlow k (c i) X₀ μ) ν := by
  rw [isBrakkeTangentFlowAt_def]

/-- Set of Brakke tangent flows to `μ` at `X₀`. -/
def brakkeTangentFlowsAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (k : ℕ) (I : Set ℝ)
    (μ : ℝ → Measure E) (X₀ : E × ℝ) : Set (ℝ → Measure E) :=
  {ν | IsBrakkeTangentFlowAt k I μ X₀ ν}

/-- Definitional unfolding of `MeasureTheory.brakkeTangentFlowsAt`. -/
theorem brakkeTangentFlowsAt_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (k : ℕ) (I : Set ℝ)
    (μ : ℝ → Measure E) (X₀ : E × ℝ) :
    brakkeTangentFlowsAt k I μ X₀ = {ν | IsBrakkeTangentFlowAt k I μ X₀ ν} := by
  rw [brakkeTangentFlowsAt]

/-- Membership characterization for `MeasureTheory.brakkeTangentFlowsAt`. -/
@[simp] theorem mem_brakkeTangentFlowsAt_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} {I : Set ℝ} {μ : ℝ → Measure E} {X₀ : E × ℝ} {ν : ℝ → Measure E} :
    ν ∈ brakkeTangentFlowsAt k I μ X₀ ↔ IsBrakkeTangentFlowAt k I μ X₀ ν := by
  rw [brakkeTangentFlowsAt_def]; rfl

/-- Smooth multiplicity-one MCF neighborhood around `X₀` in `μ` on `I`. -/
def IsSmoothMultiplicityOneMCFNhd {n : ℕ} (I : Set ℝ)
    (μ : ℝ → Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (X₀ : EuclideanSpace ℝ (Fin (n + 1)) × ℝ) : Prop :=
  ∃ (r : ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (Q : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ),
    0 < r ∧ Ioo (X₀.2 - r ^ 2) (X₀.2 + r ^ 2) ⊆ I ∧ IsOpen U ∧
      ContDiffOn ℝ ∞ u (U ×ˢ Ioo (X₀.2 - r ^ 2) (X₀.2 + r ^ 2)) ∧
      X₀.1 ∈ (fun y ↦ Q (TauCeti.graphImmersion (fun z ↦ u (z, X₀.2)) y)) '' U ∧
      (∀ t ∈ Ioo (X₀.2 - r ^ 2) (X₀.2 + r ^ 2), ∀ y ∈ U, deriv (fun s ↦ u (y, s)) t =
        TauCeti.graphAreaElement (fun z ↦ u (z, t)) y *
          TauCeti.graphMeanCurvature (fun z ↦ u (z, t)) y) ∧
      (∀ t ∈ Ioo (X₀.2 - r ^ 2) (X₀.2 + r ^ 2), (μ t).restrict (ball X₀.1 r) = μHE[n].restrict
        (((fun y ↦ Q (TauCeti.graphImmersion (fun z ↦ u (z, t)) y)) '' U) ∩ ball X₀.1 r))

/-- Definitional unfolding of `MeasureTheory.IsSmoothMultiplicityOneMCFNhd`. -/
theorem isSmoothMultiplicityOneMCFNhd_def {n : ℕ} (I : Set ℝ)
    (μ : ℝ → Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (X₀ : EuclideanSpace ℝ (Fin (n + 1)) × ℝ) :
    IsSmoothMultiplicityOneMCFNhd I μ X₀ = (∃ (r : ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
      (Q : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ),
      0 < r ∧ Ioo (X₀.2 - r ^ 2) (X₀.2 + r ^ 2) ⊆ I ∧ IsOpen U ∧
        ContDiffOn ℝ ∞ u (U ×ˢ Ioo (X₀.2 - r ^ 2) (X₀.2 + r ^ 2)) ∧
        X₀.1 ∈ (fun y ↦ Q (TauCeti.graphImmersion (fun z ↦ u (z, X₀.2)) y)) '' U ∧
        (∀ t ∈ Ioo (X₀.2 - r ^ 2) (X₀.2 + r ^ 2), ∀ y ∈ U, deriv (fun s ↦ u (y, s)) t =
          TauCeti.graphAreaElement (fun z ↦ u (z, t)) y *
            TauCeti.graphMeanCurvature (fun z ↦ u (z, t)) y) ∧
        (∀ t ∈ Ioo (X₀.2 - r ^ 2) (X₀.2 + r ^ 2), (μ t).restrict (ball X₀.1 r) = μHE[n].restrict
          (((fun y ↦ Q (TauCeti.graphImmersion (fun z ↦ u (z, t)) y)) '' U) ∩ ball X₀.1 r))) := by
  rw [IsSmoothMultiplicityOneMCFNhd]

/-- Characterization of `MeasureTheory.IsSmoothMultiplicityOneMCFNhd`. -/
@[simp] theorem isSmoothMultiplicityOneMCFNhd_iff {n : ℕ} {I : Set ℝ}
    {μ : ℝ → Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {X₀ : EuclideanSpace ℝ (Fin (n + 1)) × ℝ} :
    IsSmoothMultiplicityOneMCFNhd I μ X₀ ↔ ∃ (r : ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
      (Q : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ),
      0 < r ∧ Ioo (X₀.2 - r ^ 2) (X₀.2 + r ^ 2) ⊆ I ∧ IsOpen U ∧
        ContDiffOn ℝ ∞ u (U ×ˢ Ioo (X₀.2 - r ^ 2) (X₀.2 + r ^ 2)) ∧
        X₀.1 ∈ (fun y ↦ Q (TauCeti.graphImmersion (fun z ↦ u (z, X₀.2)) y)) '' U ∧
        (∀ t ∈ Ioo (X₀.2 - r ^ 2) (X₀.2 + r ^ 2), ∀ y ∈ U, deriv (fun s ↦ u (y, s)) t =
          TauCeti.graphAreaElement (fun z ↦ u (z, t)) y *
            TauCeti.graphMeanCurvature (fun z ↦ u (z, t)) y) ∧
        (∀ t ∈ Ioo (X₀.2 - r ^ 2) (X₀.2 + r ^ 2), (μ t).restrict (ball X₀.1 r) = μHE[n].restrict
          (((fun y ↦ Q (TauCeti.graphImmersion (fun z ↦ u (z, t)) y)) '' U) ∩ ball X₀.1 r)) := by
  rw [isSmoothMultiplicityOneMCFNhd_def]

/-- Spacetime regular set `Reg(μ, I)`. -/
def brakkeFlowRegularSet {n : ℕ} (I : Set ℝ)
    (μ : ℝ → Measure (EuclideanSpace ℝ (Fin (n + 1)))) :
    Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ) :=
  {X | IsSmoothMultiplicityOneMCFNhd I μ X}

/-- Definitional unfolding of `MeasureTheory.brakkeFlowRegularSet`. -/
theorem brakkeFlowRegularSet_def {n : ℕ} (I : Set ℝ)
    (μ : ℝ → Measure (EuclideanSpace ℝ (Fin (n + 1)))) :
    brakkeFlowRegularSet I μ = {X | IsSmoothMultiplicityOneMCFNhd I μ X} := by
  rw [brakkeFlowRegularSet]

/-- Membership characterization for `MeasureTheory.brakkeFlowRegularSet`. -/
@[simp] theorem mem_brakkeFlowRegularSet_iff {n : ℕ} {I : Set ℝ}
    {μ : ℝ → Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {X : EuclideanSpace ℝ (Fin (n + 1)) × ℝ} :
    X ∈ brakkeFlowRegularSet I μ ↔ IsSmoothMultiplicityOneMCFNhd I μ X := by
  rw [brakkeFlowRegularSet_def]; rfl

private lemma graphImmersion_slice_pos_measure {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ U)
    (Q : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContinuousWithinAt v U y₀) {ε : ℝ} (hε : 0 < ε) :
    0 < μHE[n] (((fun y ↦ Q (TauCeti.graphImmersion v y)) '' U) ∩
      ball (Q (TauCeti.graphImmersion v y₀)) ε) := by
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun y ↦ Q (TauCeti.graphImmersion v y)
  have hanti : AntilipschitzWith 1 φ := by
    refine AntilipschitzWith.of_le_mul_dist fun y₁ y₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub, Q.norm_map,
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    exact le_add_of_le_of_nonneg (le_of_eq (Finset.sum_congr rfl fun i _ ↦ by
      simp [TauCeti.graphImmersion_castSucc])) (sq_nonneg _)
  have hφ_cont : ContinuousAt φ y₀ := by
    have hcomp : (fun z ↦ TauCeti.graphImmersion v z) =
        fun z ↦ WithLp.toLp 2 (Fin.snoc z.ofLp (v z)) :=
      funext fun z ↦ TauCeti.graphImmersion_def v z
    refine Q.continuous.continuousAt.comp ((PiLp.continuous_toLp 2
      (fun _ : Fin (n + 1) ↦ ℝ)).continuousAt.comp
        (continuousAt_pi.mpr (Fin.lastCases ?_ fun i ↦ ?_)))
    · simpa [hcomp] using hv.continuousAt (hU.mem_nhds hy₀)
    · have hcont_i : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp i :=
        (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ))
      simpa using hcont_i.continuousAt
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hφ_cont.preimage_mem_nhds (ball_mem_nhds (φ y₀) hε)) (hU.mem_nhds hy₀))
  have himg : φ '' ball y₀ δ ⊆ (φ '' U) ∩ ball (φ y₀) ε := by
    rintro z ⟨y, hy, rfl⟩; exact ⟨⟨y, (hδ_ball hy).2, rfl⟩, (hδ_ball hy).1⟩
  have hle := hanti.le_hausdorffMeasure_image (Nat.cast_nonneg n) (ball y₀ δ)
  simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at hle
  have hpos_e : (0 : ℝ≥0∞) < μHE[n] (ball y₀ δ) := by
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]; exact measure_ball_pos volume y₀ hδ
  have hne_c :
      Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n))) μH[n] ≠ 0 :=
    Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero n
  have hpos_h : 0 < μH[n] (ball y₀ δ) := by
    by_contra h0
    have h0' : μH[n] (ball y₀ δ) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    rw [Measure.euclideanHausdorffMeasure_def, FunLike.coe_smul, Pi.smul_apply, ENNReal.smul_def,
      smul_eq_mul, h0', mul_zero] at hpos_e
    exact lt_irrefl 0 hpos_e
  refine lt_of_lt_of_le ?_ (measure_mono himg)
  rw [Measure.euclideanHausdorffMeasure_def, FunLike.coe_smul, Pi.smul_apply, ENNReal.smul_def,
    smul_eq_mul]
  exact ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr hne_c) (lt_of_lt_of_le hpos_h hle).ne'

/-- Every regular point `X₀ ∈ brakkeFlowRegularSet I μ` lies in `brakkeFlowSupport I μ`. -/
theorem brakkeFlowRegularSet_subset_brakkeFlowSupport {n : ℕ} (I : Set ℝ)
    (μ : ℝ → Measure (EuclideanSpace ℝ (Fin (n + 1)))) :
    brakkeFlowRegularSet I μ ⊆ brakkeFlowSupport I μ := by
  rintro ⟨x₀, t₀⟩ hreg
  obtain ⟨r, U, Q, u, hr, hI, hU, huc, ⟨y₀, hy₀U, hx₀⟩, _, hrest⟩ :=
    mem_brakkeFlowRegularSet_iff.mp hreg
  dsimp only at hx₀ hI huc hrest
  have ht₀_mem : t₀ ∈ Ioo (t₀ - r ^ 2) (t₀ + r ^ 2) :=
    ⟨sub_lt_self t₀ (sq_pos_of_pos hr), lt_add_of_pos_right t₀ (sq_pos_of_pos hr)⟩
  have hx₀_supp : x₀ ∈ (μ t₀).support := by
    rw [Measure.mem_support_iff_forall]; intro V hV
    obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.mp hV
    set ε : ℝ := min ρ r; have hε : 0 < ε := lt_min hρ hr
    have hu_cont : ContinuousWithinAt (fun z ↦ u (z, t₀)) U y₀ :=
      (huc.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun z hz ↦ ⟨hz, ht₀_mem⟩).continuousWithinAt hy₀U
    have hpos := graphImmersion_slice_pos_measure hU hy₀U Q hu_cont hε
    rw [hx₀] at hpos
    have hle_eps : μHE[n] (((fun y ↦ Q (TauCeti.graphImmersion (fun z ↦ u (z, t₀)) y)) '' U) ∩
        ball x₀ ε) ≤ (μ t₀) (ball x₀ ε) := by
      have hεr : ball x₀ ε ⊆ ball x₀ r := ball_subset_ball (min_le_right _ _)
      have hball := congrArg (fun m : Measure (EuclideanSpace ℝ (Fin (n + 1))) ↦ m (ball x₀ ε))
        (hrest t₀ ht₀_mem)
      rw [Measure.restrict_apply isOpen_ball.measurableSet, inter_eq_self_of_subset_left hεr,
        Measure.restrict_apply isOpen_ball.measurableSet] at hball
      rw [hball, inter_left_comm, inter_eq_self_of_subset_left hεr, inter_comm]
    exact lt_of_lt_of_le hpos
      (hle_eps.trans (measure_mono ((ball_subset_ball (min_le_left _ _)).trans hρV)))
  exact subset_brakkeFlowSupport (hI ht₀_mem) ⟨hx₀_supp, rfl⟩

/-- Spacetime singular set `Sing(μ) = spt(μ ⌊ [T₀, ∞)) \ (Reg(μ, [T₀, ∞)) ∪ ℝ^{n+1} × {T₀})`. -/
def brakkeFlowSingularSet {n : ℕ} (T₀ : ℝ)
    (μ : ℝ → Measure (EuclideanSpace ℝ (Fin (n + 1)))) :
    Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ) :=
  brakkeFlowSupport (Ici T₀) μ \ (brakkeFlowRegularSet (Ici T₀) μ ∪ univ ×ˢ {T₀})

/-- Definitional unfolding of `MeasureTheory.brakkeFlowSingularSet`. -/
theorem brakkeFlowSingularSet_def {n : ℕ} (T₀ : ℝ)
    (μ : ℝ → Measure (EuclideanSpace ℝ (Fin (n + 1)))) :
    brakkeFlowSingularSet T₀ μ =
      brakkeFlowSupport (Ici T₀) μ \ (brakkeFlowRegularSet (Ici T₀) μ ∪ univ ×ˢ {T₀}) := by
  rw [brakkeFlowSingularSet]

/-- Membership characterization for `MeasureTheory.brakkeFlowSingularSet`. -/
@[simp] theorem mem_brakkeFlowSingularSet_iff {n : ℕ} {T₀ : ℝ}
    {μ : ℝ → Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {X : EuclideanSpace ℝ (Fin (n + 1)) × ℝ} :
    X ∈ brakkeFlowSingularSet T₀ μ ↔
      X ∈ brakkeFlowSupport (Ici T₀) μ ∧ X ∉ brakkeFlowRegularSet (Ici T₀) μ ∧ X.2 ≠ T₀ := by
  rw [brakkeFlowSingularSet_def]; simp

/-- `brakkeFlowSingularSet T₀ μ ⊆ brakkeFlowSupport (Ici T₀) μ`. -/
theorem brakkeFlowSingularSet_subset_brakkeFlowSupport {n : ℕ} (T₀ : ℝ)
    (μ : ℝ → Measure (EuclideanSpace ℝ (Fin (n + 1)))) :
    brakkeFlowSingularSet T₀ μ ⊆ brakkeFlowSupport (Ici T₀) μ := by
  rw [brakkeFlowSingularSet_def]; exact sdiff_subset

/-- `brakkeFlowRegularSet (Ici T₀) μ` and `brakkeFlowSingularSet T₀ μ` are disjoint. -/
theorem disjoint_brakkeFlowRegularSet_brakkeFlowSingularSet {n : ℕ} (T₀ : ℝ)
    (μ : ℝ → Measure (EuclideanSpace ℝ (Fin (n + 1)))) :
    Disjoint (brakkeFlowRegularSet (Ici T₀) μ) (brakkeFlowSingularSet T₀ μ) := by
  rw [brakkeFlowSingularSet_def]
  exact disjoint_sdiff_self_right.mono_right (sdiff_subset_sdiff_right subset_union_left)

/-- Unit-regular integral `n`-Brakke flow on `I`. -/
def IsUnitRegularBrakkeFlow {n : ℕ} (I : Set ℝ)
    (μ : ℝ → Measure (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  IsIntegralBrakkeFlowOn n I μ ∧ ∀ X : EuclideanSpace ℝ (Fin (n + 1)) × ℝ,
    X.2 ∈ interior I → brakkeGaussianDensity n μ X = 1 → X ∈ brakkeFlowRegularSet I μ

/-- Definitional unfolding of `MeasureTheory.IsUnitRegularBrakkeFlow`. -/
theorem isUnitRegularBrakkeFlow_def {n : ℕ} (I : Set ℝ)
    (μ : ℝ → Measure (EuclideanSpace ℝ (Fin (n + 1)))) :
    IsUnitRegularBrakkeFlow I μ = (IsIntegralBrakkeFlowOn n I μ ∧
      ∀ X : EuclideanSpace ℝ (Fin (n + 1)) × ℝ,
        X.2 ∈ interior I → brakkeGaussianDensity n μ X = 1 → X ∈ brakkeFlowRegularSet I μ) := by
  rw [IsUnitRegularBrakkeFlow]

/-- Characterization of `MeasureTheory.IsUnitRegularBrakkeFlow`. -/
@[simp] theorem isUnitRegularBrakkeFlow_iff {n : ℕ} {I : Set ℝ}
    {μ : ℝ → Measure (EuclideanSpace ℝ (Fin (n + 1)))} :
    IsUnitRegularBrakkeFlow I μ ↔ IsIntegralBrakkeFlowOn n I μ ∧
      ∀ X : EuclideanSpace ℝ (Fin (n + 1)) × ℝ,
        X.2 ∈ interior I → brakkeGaussianDensity n μ X = 1 → X ∈ brakkeFlowRegularSet I μ := by
  rw [isUnitRegularBrakkeFlow_def]

end SupportWeakLimitAndRegularity

/-! ### 5. Cyclic Integral Varifolds and Cyclic Brakke Flows -/

section CyclicVarifoldsAndFlows

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def HasVanishingMod2BoundaryOn :
    (k : ℕ) → (Ω : TopologicalSpace.Opens E) → Set E → (E → ⋀[ℝ]^k E) → (E → ℝ) → Prop
  | 0, _, _, _, _ => True
  | m + 1, Ω, M, ξ, θ_T => ∃ S : 𝓓(Ω, E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] ℝ,
      Distribution.IsIntegerRectifiableCurrentOn m Ω S ∧
        (Distribution.rectifiableIntegrationCurrent Ω M ξ θ_T) ∘L TestFunction.extDerivCLM =
          (2 : ℝ) • S

/-- An integral `k`-varifold `V` on `Ω` is cyclic if it admits an integer rectifiable
`k`-current representative `T` with agreeing mod-`2` multiplicity and `∂T = 2 • S`. -/
def IsCyclicIntegralVarifoldOn (k : ℕ) (Ω : Set E) (V : Measure (E × (E →L[ℝ] E))) : Prop :=
  ∃ (hΩ : IsOpen Ω) (M : Set E) (θ_V : E → ℝ≥0) (Q : E → E →L[ℝ] E),
    M ⊆ Ω ∧ MeasurableSet M ∧ TauCeti.CountablyRectifiable k M ∧ Measurable θ_V ∧
    LocallyIntegrableOn (fun x ↦ (θ_V x : ℝ)) Ω μHE[k] ∧ (∀ x, 0 < θ_V x ↔ x ∈ M) ∧
    (∀ᵐ x ∂μHE[k], x ∈ M → ∃ m : ℕ, θ_V x = m) ∧ Measurable Q ∧
    (∀ᵐ x ∂μHE[k], x ∈ M →
      ∃ P : Submodule ℝ E, IsApproximateTangentPlaneAt k M x P ∧ Q x = P.starProjection) ∧
    V = Measure.map (fun x ↦ (x, Q x)) ((μHE[k].restrict M).withDensity fun x ↦ (θ_V x : ℝ≥0∞)) ∧
    ∃ (ξ : E → ⋀[ℝ]^k E) (θ_T : E → ℝ),
      Measurable ξ ∧ IsSimpleUnitOrientationOn k Ω M ξ ∧ Measurable θ_T ∧
      LocallyIntegrableOn (fun x ↦ θ_T x • ξ x) Ω (μHE[k].restrict M) ∧
      (∀ᵐ x ∂μHE[k], x ∈ M →
        ∃ (z : ℤ) (m : ℕ), θ_T x = z ∧ (θ_V x : ℝ) = m ∧ z.natAbs % 2 = m % 2) ∧
      HasVanishingMod2BoundaryOn k ⟨Ω, hΩ⟩ M ξ θ_T

/-- Definitional unfolding of `MeasureTheory.IsCyclicIntegralVarifoldOn`. -/
theorem isCyclicIntegralVarifoldOn_def (k : ℕ) (Ω : Set E) (V : Measure (E × (E →L[ℝ] E))) :
    IsCyclicIntegralVarifoldOn k Ω V =
      (∃ (hΩ : IsOpen Ω) (M : Set E) (θ_V : E → ℝ≥0) (Q : E → E →L[ℝ] E),
        M ⊆ Ω ∧ MeasurableSet M ∧ TauCeti.CountablyRectifiable k M ∧ Measurable θ_V ∧
        LocallyIntegrableOn (fun x ↦ (θ_V x : ℝ)) Ω μHE[k] ∧ (∀ x, 0 < θ_V x ↔ x ∈ M) ∧
        (∀ᵐ x ∂μHE[k], x ∈ M → ∃ m : ℕ, θ_V x = m) ∧ Measurable Q ∧
        (∀ᵐ x ∂μHE[k], x ∈ M →
          ∃ P : Submodule ℝ E, IsApproximateTangentPlaneAt k M x P ∧ Q x = P.starProjection) ∧
        V = Measure.map (fun x ↦ (x, Q x))
          ((μHE[k].restrict M).withDensity fun x ↦ (θ_V x : ℝ≥0∞)) ∧
        ∃ (ξ : E → ⋀[ℝ]^k E) (θ_T : E → ℝ),
          Measurable ξ ∧ IsSimpleUnitOrientationOn k Ω M ξ ∧ Measurable θ_T ∧
          LocallyIntegrableOn (fun x ↦ θ_T x • ξ x) Ω (μHE[k].restrict M) ∧
          (∀ᵐ x ∂μHE[k], x ∈ M →
            ∃ (z : ℤ) (m : ℕ), θ_T x = z ∧ (θ_V x : ℝ) = m ∧ z.natAbs % 2 = m % 2) ∧
          match k with
          | 0 => True
          | m + 1 => ∃ S : 𝓓((⟨Ω, hΩ⟩ : TopologicalSpace.Opens E), E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] ℝ,
              Distribution.IsIntegerRectifiableCurrentOn m ⟨Ω, hΩ⟩ S ∧
                (Distribution.rectifiableIntegrationCurrent ⟨Ω, hΩ⟩ M ξ θ_T) ∘L
                  TestFunction.extDerivCLM = (2 : ℝ) • S) := by
  rw [IsCyclicIntegralVarifoldOn]; cases k <;> rfl

/-- Characterization of `MeasureTheory.IsCyclicIntegralVarifoldOn`. -/
@[simp] theorem isCyclicIntegralVarifoldOn_iff {k : ℕ} {Ω : Set E}
    {V : Measure (E × (E →L[ℝ] E))} :
    IsCyclicIntegralVarifoldOn k Ω V ↔
      ∃ (hΩ : IsOpen Ω) (M : Set E) (θ_V : E → ℝ≥0) (Q : E → E →L[ℝ] E),
        M ⊆ Ω ∧ MeasurableSet M ∧ TauCeti.CountablyRectifiable k M ∧ Measurable θ_V ∧
        LocallyIntegrableOn (fun x ↦ (θ_V x : ℝ)) Ω μHE[k] ∧ (∀ x, 0 < θ_V x ↔ x ∈ M) ∧
        (∀ᵐ x ∂μHE[k], x ∈ M → ∃ m : ℕ, θ_V x = m) ∧ Measurable Q ∧
        (∀ᵐ x ∂μHE[k], x ∈ M →
          ∃ P : Submodule ℝ E, IsApproximateTangentPlaneAt k M x P ∧ Q x = P.starProjection) ∧
        V = Measure.map (fun x ↦ (x, Q x))
          ((μHE[k].restrict M).withDensity fun x ↦ (θ_V x : ℝ≥0∞)) ∧
        ∃ (ξ : E → ⋀[ℝ]^k E) (θ_T : E → ℝ),
          Measurable ξ ∧ IsSimpleUnitOrientationOn k Ω M ξ ∧ Measurable θ_T ∧
          LocallyIntegrableOn (fun x ↦ θ_T x • ξ x) Ω (μHE[k].restrict M) ∧
          (∀ᵐ x ∂μHE[k], x ∈ M →
            ∃ (z : ℤ) (m : ℕ), θ_T x = z ∧ (θ_V x : ℝ) = m ∧ z.natAbs % 2 = m % 2) ∧
          match k with
          | 0 => True
          | m + 1 => ∃ S : 𝓓((⟨Ω, hΩ⟩ : TopologicalSpace.Opens E), E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] ℝ,
              Distribution.IsIntegerRectifiableCurrentOn m ⟨Ω, hΩ⟩ S ∧
                (Distribution.rectifiableIntegrationCurrent ⟨Ω, hΩ⟩ M ξ θ_T) ∘L
                  TestFunction.extDerivCLM = (2 : ℝ) • S := by
  rw [isCyclicIntegralVarifoldOn_def]

/-- Every cyclic integral `k`-varifold on `Ω` is an integral `k`-varifold on `Ω`. -/
theorem IsCyclicIntegralVarifoldOn.isIntegralVarifoldOn {k : ℕ} {Ω : Set E}
    {V : Measure (E × (E →L[ℝ] E))} (hV : IsCyclicIntegralVarifoldOn k Ω V) :
    IsIntegralVarifoldOn k Ω V := by
  obtain ⟨hΩ, M, θ_V, Q, hMΩ, hMm, hMr, hθm, hθloc, hθpos, hθint, hQm, hQtan, hVeq, _⟩ :=
    isCyclicIntegralVarifoldOn_iff.mp hV
  have hQ_gr : ∀ᵐ x ∂μHE[k], x ∈ M → Q x ∈ projectionGrassmannian E k := by
    filter_upwards [hQtan] with x hx hxM
    obtain ⟨P, hP, hQP⟩ :=
      hx hxM; exact hQP ▸ starProjection_mem_projectionGrassmannian_iff.mpr hP.1
  have hvar : IsVarifoldOn k Ω V := by
    rw [hVeq]; exact isVarifoldOn_map_withDensity_of_witness hΩ hMΩ hMm hθloc hQm hQ_gr
  exact ⟨hvar, M, θ_V, Q, hMΩ, hMm, hMr, hθm, hθloc, hθpos, hθint, hQm, hQtan, hVeq⟩

/-- Every cyclic integral `k`-varifold on `Ω` is a `k`-varifold on `Ω`. -/
theorem IsCyclicIntegralVarifoldOn.isVarifoldOn {k : ℕ} {Ω : Set E}
    {V : Measure (E × (E →L[ℝ] E))} (hV : IsCyclicIntegralVarifoldOn k Ω V) : IsVarifoldOn k Ω V :=
  hV.isIntegralVarifoldOn.1

/-- The zero varifold is a cyclic integral `k`-varifold on every open set `Ω`. -/
theorem isCyclicIntegralVarifoldOn_zero (k : ℕ) {Ω : Set E} (hΩ : IsOpen Ω) :
    IsCyclicIntegralVarifoldOn k Ω (0 : Measure (E × (E →L[ℝ] E))) := by
  rw [isCyclicIntegralVarifoldOn_iff]
  refine ⟨hΩ, ∅, 0, fun _ ↦ 0, empty_subset _, MeasurableSet.empty,
    TauCeti.CountablyRectifiable.empty, measurable_zero, locallyIntegrableOn_zero,
    fun _ ↦ by simp, Eventually.of_forall fun _ h ↦ False.elim h, measurable_zero,
    Eventually.of_forall fun _ h ↦ False.elim h, by simp, 0, 0, measurable_zero,
    isSimpleUnitOrientationOn_empty_right k Ω 0, measurable_zero,
    by simpa using (locallyIntegrableOn_zero :
      LocallyIntegrableOn (fun _ : E ↦ (0 : ⋀[ℝ]^k E)) Ω (μHE[k].restrict ∅)),
    Eventually.of_forall fun _ h ↦ False.elim h, ?_⟩
  cases k with
  | zero => trivial
  | succ m => refine ⟨0, Distribution.isIntegerRectifiableCurrentOn_zero m ⟨Ω, hΩ⟩, ?_⟩; simp

/-- Cyclic integral `k`-Brakke flow on `I ⊆ ℝ`. -/
def IsCyclicIntegralBrakkeFlow (k : ℕ) (I : Set ℝ) (μ : ℝ → Measure E) : Prop :=
  IsIntegralBrakkeFlowOn k I μ ∧
    ∀ᵐ t ∂(volume.restrict I), ∃ V, IsCyclicIntegralVarifoldOn k univ V ∧ μ t = varifoldWeight k V

/-- Definitional unfolding of `MeasureTheory.IsCyclicIntegralBrakkeFlow`. -/
theorem isCyclicIntegralBrakkeFlow_def (k : ℕ) (I : Set ℝ) (μ : ℝ → Measure E) :
    IsCyclicIntegralBrakkeFlow k I μ = (IsIntegralBrakkeFlowOn k I μ ∧ ∀ᵐ t ∂(volume.restrict I),
      ∃ V, IsCyclicIntegralVarifoldOn k univ V ∧ μ t = varifoldWeight k V) := by
  rw [IsCyclicIntegralBrakkeFlow]

/-- Characterization of `MeasureTheory.IsCyclicIntegralBrakkeFlow`. -/
@[simp] theorem isCyclicIntegralBrakkeFlow_iff {k : ℕ} {I : Set ℝ} {μ : ℝ → Measure E} :
    IsCyclicIntegralBrakkeFlow k I μ ↔ IsIntegralBrakkeFlowOn k I μ ∧ ∀ᵐ t ∂(volume.restrict I),
      ∃ V, IsCyclicIntegralVarifoldOn k univ V ∧ μ t = varifoldWeight k V := by
  rw [isCyclicIntegralBrakkeFlow_def]

/-- Every cyclic integral Brakke flow is an integral Brakke flow. -/
theorem IsCyclicIntegralBrakkeFlow.isIntegralBrakkeFlowOn {k : ℕ} {I : Set ℝ} {μ : ℝ → Measure E}
    (hμ : IsCyclicIntegralBrakkeFlow k I μ) : IsIntegralBrakkeFlowOn k I μ := hμ.1

end CyclicVarifoldsAndFlows

end MeasureTheory
