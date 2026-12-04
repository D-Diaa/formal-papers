module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiRodrigues
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.ContinuousMap.Algebra

import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.List.Pairwise
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Projective Zonal Harmonics and the Jacobi Addition Theorem

This module develops abstract harmonic analysis on compact two-point homogeneous projective
harmonic spaces `CompactProjectiveHarmonicSpace X` with Fubini--Study metric taking values in
`[0, π / 2]`, rank-one projector embedding into a finite-dimensional real Hilbert space, and
Jacobi zonal measure with parameters `-1 / 2 ≤ β ≤ α`:

1. **Ball measures, two-sided power bounds, and symmetric-difference bound**: exact ball
   measure formula, center-independence, `r ^ (2 * α + 2)` power bounds on `[0, π / 2]` (plus
   global closed-ball upper/lower bounds), open-ball positivity, vanishing of continuous functions
   with zero `L^2` norm, and the ball symmetric-difference inequality.
2. **Polynomial filtration, spherical harmonics, and the Jacobi Addition Theorem**: finite
   dimensionality and Stone--Weierstrass density of the polynomial filtration, orthogonal harmonic
   subspaces `harmonicSpace n`, orthonormal bases, the Jacobi addition theorem identifying
   `∑ k, Y n k x * Y n k y` with
   `(projJacobiMult α β n / (jacobiPoly ℝ α β n).eval 1) *`
   `(jacobiPoly ℝ α β n).eval (cos (2 * dist x y))`,
   and the dimension formula `(Module.finrank ℝ (harmonicSpace n) : ℝ) = projJacobiMult α β n`.
3. **Parseval Hilbert-sum decomposition**: density of the harmonic subspaces in `Lp ℝ 2 σ` and
   the unconditional Parseval expansion `hasSum_harmonicL2_inner_mul_inner`. Spectral and
   equidistribution corollaries (positive definiteness, ball-counting variance, Weyl
   equidistribution, and uniform `sin (dist x y)` series) are developed in
   `PaperLib.Analysis.HarmonicAnalysis.ProjectiveZonalCorollaries`. All theorems use only the
   standard Lean axioms.

## Main declarations

* `ProjectiveZonal.CompactProjectiveHarmonicSpace`, `zonalConst`, `zonalConst_pos`,
  `dist_signFlip`, `nonempty_space`, `nontrivial_space`: axiomatic structure, normalizing constant,
  and sign-flip isometry.
* `measureReal_ball_eq`, `measureReal_closedBall_eq_ball`, `measureReal_ball_bounds`,
  `measureReal_closedBall_bounds`, `measureReal_ball_pos`, `eq_zero_of_integral_sq_eq_zero`,
  `measureReal_symmDiff_ball_le`: ball measure formulas, two-sided power bounds, and symmetric
  difference estimate.
* `integral_zonal_comp_cos_two_mul`, `integral_zonal_jacobiPoly_sq`: zonal change of variables
  and `L^2` norm of zonal Jacobi polynomials.
* `zonalPolyMap`, `coordFun`, `polySubmodule`, `zonalPolyMap_mem_polySubmodule`: polynomial
  filtration and its finite dimensionality.
* `toL2`, `polyL2Submodule`, `harmonicSpace`, `harmonicL2Submodule`, `harmonicBasis`,
  `harmonicSpace_reproducing`, `reproducingKernel`, `finrank_harmonicSpace_eq`,
  `additionTheorem`, `zonalPolyMap_jacobiPoly_mem_harmonicSpace`,
  `hasSum_harmonicL2_inner_mul_inner`: harmonic spaces, dimension formula, Jacobi addition
  theorem, and Parseval Hilbert-sum identity.
-/

public section

open Filter Finset MeasureTheory Metric Set
open scoped BigOperators ENNReal NNReal Polynomial InnerProductSpace Topology

namespace ProjectiveZonal

noncomputable section

/-- An abstract compact two-point homogeneous projective harmonic space `(X, d, σ)` with
Fubini--Study diameter `≤ π / 2`, rank-one projector embedding into a finite-dimensional real
inner-product space `E`, canonical geodesic `geodesic`, sign-flip symmetry `signFlip`, and
Jacobi zonal integration with parameters `-1 / 2 ≤ β ≤ α`. -/
structure CompactProjectiveHarmonicSpace (X : Type*)
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] where
  /-- Normalized invariant Borel probability measure on `X`. -/
  σ : Measure X
  /-- Proof that `σ` is a probability measure. -/
  [isProbabilityMeasure_σ : IsProbabilityMeasure σ]
  /-- Ambient finite-dimensional real inner-product space for the projector embedding. -/
  E : Type*
  /-- Normed additive group structure on `E`. -/
  [normedAddCommGroupE : NormedAddCommGroup E]
  /-- Real inner-product space structure on `E`. -/
  [innerProductSpaceE : InnerProductSpace ℝ E]
  /-- Finite dimensionality of `E`. -/
  [finiteDimensional_E : FiniteDimensional ℝ E]
  /-- Continuous injective rank-one projector embedding `X → E`. -/
  embed : X → E
  /-- Continuity of `embed`. -/
  continuous_embed : Continuous embed
  /-- Injectivity of `embed`. -/
  injective_embed : Function.Injective embed
  /-- Projector overlap identity `⟪embed x, embed y⟫ = cos²(dist x y)`. -/
  inner_embed_eq_cos_sq : ∀ x y : X, ⟪embed x, embed y⟫_ℝ = Real.cos (dist x y) ^ 2
  /-- Diameter bound `dist x y ≤ π / 2`. -/
  dist_le_pi_div_two : ∀ x y : X, dist x y ≤ Real.pi / 2
  /-- First Jacobi parameter `α`. -/
  α : ℝ
  /-- Second Jacobi parameter `β`. -/
  β : ℝ
  /-- Lower bound `-1 / 2 ≤ α`. -/
  neg_half_le_α : -1 / 2 ≤ α
  /-- Lower bound `-1 / 2 ≤ β`. -/
  neg_half_le_β : -1 / 2 ≤ β
  /-- Ordering `β ≤ α`. -/
  β_le_α : β ≤ α
  /-- Canonical unit-speed closed geodesic `ℝ → X`. -/
  geodesic : ℝ → X
  /-- Distance along `geodesic` from `0` to `θ ∈ [0, π / 2]`. -/
  dist_geodesic : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), dist (geodesic 0) (geodesic θ) = θ
  /-- First geodesic projector basis vector in `E`. -/
  e₀ : E
  /-- Second geodesic projector basis vector in `E`. -/
  e₁ : E
  /-- Off-diagonal geodesic tangent vector in `E`. -/
  e₂ : E
  /-- Exact trigonometric expansion of `embed (geodesic θ)`. -/
  embed_geodesic : ∀ θ : ℝ,
    embed (geodesic θ) =
      Real.cos θ ^ 2 • e₀ + Real.sin θ ^ 2 • e₁ + (Real.sin θ * Real.cos θ) • e₂
  /-- Geodesic sign-flip symmetry on `X`. -/
  signFlip : X ≃ X
  /-- Linear orthogonal extension of `signFlip` on `E`. -/
  signFlipLin : E ≃ₗᵢ[ℝ] E
  /-- Action of `signFlip` on `geodesic θ`. -/
  signFlip_geodesic : ∀ θ : ℝ, signFlip (geodesic θ) = geodesic (-θ)
  /-- Equivariance of `embed` under `signFlip` and `signFlipLin`. -/
  embed_signFlip : ∀ x : X, embed (signFlip x) = signFlipLin (embed x)
  /-- Two-point homogeneity by measure-preserving isometries extending linearly to `E`. -/
  twoPointHomogeneous : ∀ x₁ x₂ y₁ y₂ : X, dist x₁ x₂ = dist y₁ y₂ →
    ∃ (Φ : X ≃ X) (T : E ≃ₗᵢ[ℝ] E),
      Φ x₁ = y₁ ∧ Φ x₂ = y₂ ∧ (∀ a b, dist (Φ a) (Φ b) = dist a b) ∧
      MeasurePreserving Φ σ σ ∧ (∀ a, embed (Φ a) = T (embed a))
  /-- Zonal integral formula around an arbitrary center `y : X`. -/
  zonalIntegral : ∀ (y : X) {f : ℝ → ℝ}, Measurable f →
    (∃ C : ℝ, ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), |f θ| ≤ C) →
    ∫ x, f (dist y x) ∂σ =
      (2 * Real.Gamma (α + β + 2) / (Real.Gamma (α + 1) * Real.Gamma (β + 1))) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          f θ * Real.sin θ ^ (2 * α + 1) * Real.cos θ ^ (2 * β + 1)

attribute [scoped instance] CompactProjectiveHarmonicSpace.isProbabilityMeasure_σ
  CompactProjectiveHarmonicSpace.normedAddCommGroupE
  CompactProjectiveHarmonicSpace.innerProductSpaceE
  CompactProjectiveHarmonicSpace.finiteDimensional_E

namespace CompactProjectiveHarmonicSpace

section BasicParams

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable (S : CompactProjectiveHarmonicSpace X)

/-- Normalizing constant `2 * Γ(α + β + 2) / (Γ(α + 1) * Γ(β + 1))` in the zonal integral. -/
def zonalConst : ℝ :=
  2 * Real.Gamma (S.α + S.β + 2) / (Real.Gamma (S.α + 1) * Real.Gamma (S.β + 1))

/-- Definitional unfolding of `CompactProjectiveHarmonicSpace.zonalConst`. -/
theorem zonalConst_def : S.zonalConst =
    2 * Real.Gamma (S.α + S.β + 2) / (Real.Gamma (S.α + 1) * Real.Gamma (S.β + 1)) := by
  rw [zonalConst]

/-- Strict lower bound `-1 < S.α` derived from `-1 / 2 ≤ S.α`. -/
theorem neg_one_lt_α : -1 < S.α := by linarith [S.neg_half_le_α]

/-- Strict lower bound `-1 < S.β` derived from `-1 / 2 ≤ S.β`. -/
theorem neg_one_lt_β : -1 < S.β := by linarith [S.neg_half_le_β]

/-- Nonnegativity of the radial sine exponent `2 * S.α + 1`. -/
theorem two_mul_α_add_one_nonneg : 0 ≤ 2 * S.α + 1 := by linarith [S.neg_half_le_α]

/-- Nonnegativity of the radial cosine exponent `2 * S.β + 1`. -/
theorem two_mul_β_add_one_nonneg : 0 ≤ 2 * S.β + 1 := by linarith [S.neg_half_le_β]

/-- Strict positivity of the zonal normalizing constant `S.zonalConst`. -/
theorem zonalConst_pos : 0 < S.zonalConst := by
  have := Real.Gamma_pos_of_pos (by linarith [S.neg_half_le_α, S.neg_half_le_β] : 0 < S.α + S.β + 2)
  have := Real.Gamma_pos_of_pos (by linarith [S.neg_half_le_α] : 0 < S.α + 1)
  have := Real.Gamma_pos_of_pos (by linarith [S.neg_half_le_β] : 0 < S.β + 1)
  rw [zonalConst_def]; positivity

/-- The sign-flip bijection `S.signFlip` fixes `S.geodesic 0`. -/
theorem signFlip_geodesic_zero : S.signFlip (S.geodesic 0) = S.geodesic 0 := by
  simpa using S.signFlip_geodesic 0

include S in
private lemma cos_dist_nonneg (a b : X) : 0 ≤ Real.cos (dist a b) :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, dist_nonneg (x := a) (y := b)],
    S.dist_le_pi_div_two a b⟩

/-- The sign-flip bijection `S.signFlip` is an isometry of `X`. -/
theorem dist_signFlip (x y : X) : dist (S.signFlip x) (S.signFlip y) = dist x y := by
  have hcos : Real.cos (dist (S.signFlip x) (S.signFlip y)) ^ 2 = Real.cos (dist x y) ^ 2 := by
    rw [← S.inner_embed_eq_cos_sq, S.embed_signFlip, S.embed_signFlip,
      S.signFlipLin.inner_map_map, S.inner_embed_eq_cos_sq]
  have hle : ∀ a b : X, dist a b ∈ Set.Icc (0 : ℝ) Real.pi := fun a b ↦
    ⟨dist_nonneg, le_trans (S.dist_le_pi_div_two a b) (by linarith [Real.pi_pos])⟩
  exact Real.injOn_cos (hle _ _) (hle _ _)
    ((sq_eq_sq₀ (S.cos_dist_nonneg _ _) (S.cos_dist_nonneg _ _)).mp hcos)

/-- Distance from `S.geodesic 0` to `S.geodesic (-θ)` equals `θ` on `[0, π / 2]`. -/
theorem dist_geodesic_neg {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    dist (S.geodesic 0) (S.geodesic (-θ)) = θ := by
  rw [← S.signFlip_geodesic_zero, ← S.signFlip_geodesic θ, S.dist_signFlip, S.dist_geodesic θ hθ]

include S in
/-- A compact projective harmonic space is nonempty, witnessed by `S.geodesic 0`. -/
theorem nonempty_space : Nonempty X := ⟨S.geodesic 0⟩

include S in
/-- A compact projective harmonic space is nontrivial, witnessed by `S.geodesic 0` and
`S.geodesic (π / 2)`. -/
theorem nontrivial_space : Nontrivial X := ⟨⟨S.geodesic 0, S.geodesic (Real.pi / 2), fun h ↦ by
  have hd := congrArg (dist (S.geodesic 0)) h
  rw [dist_self, S.dist_geodesic (Real.pi / 2) ⟨(half_pos Real.pi_pos).le, le_rfl⟩] at hd
  linarith [Real.pi_pos]⟩⟩

private lemma sin_nonneg_Icc {θ : ℝ} (h : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) : 0 ≤ Real.sin θ :=
  Real.sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [h.2, Real.pi_pos])

private lemma cos_nonneg_Icc {θ : ℝ} (h : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) : 0 ≤ Real.cos θ :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [h.1, Real.pi_pos], h.2⟩

private lemma continuous_zonalWeight :
    Continuous (fun θ : ℝ ↦ Real.sin θ ^ (2 * S.α + 1) * Real.cos θ ^ (2 * S.β + 1)) :=
  (Real.continuous_sin.rpow_const fun _ ↦ Or.inr S.two_mul_α_add_one_nonneg).mul
    (Real.continuous_cos.rpow_const fun _ ↦ Or.inr S.two_mul_β_add_one_nonneg)

private lemma zonalWeight_nonneg {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    0 ≤ Real.sin θ ^ (2 * S.α + 1) * Real.cos θ ^ (2 * S.β + 1) :=
  mul_nonneg (Real.rpow_nonneg (sin_nonneg_Icc hθ) _) (Real.rpow_nonneg (cos_nonneg_Icc hθ) _)

private lemma integrable_cont {f : X → ℝ} (hf : Continuous f) : Integrable f S.σ :=
  integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

end BasicParams

/-! ### 1. Ball Measures, Two-Sided Power Bounds, and Symmetric Difference -/

section BallMeasures

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable (S : CompactProjectiveHarmonicSpace X)

private lemma intervalIntegral_indicator_mul_zonalWeight {s : Set ℝ} (hs : MeasurableSet s)
    {a b : ℝ} (hab : a ≤ b) (h1 : Set.Ioo a b ⊆ Set.Ioc 0 (Real.pi / 2) ∩ s)
    (h2 : Set.Ioc 0 (Real.pi / 2) ∩ s ⊆ Set.Icc a b) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), s.indicator (fun _ ↦ (1 : ℝ)) θ *
        Real.sin θ ^ (2 * S.α + 1) * Real.cos θ ^ (2 * S.β + 1) =
      ∫ θ in a..b, Real.sin θ ^ (2 * S.α + 1) * Real.cos θ ^ (2 * S.β + 1) := by
  have hfun : (fun θ : ℝ ↦ s.indicator (fun _ ↦ (1 : ℝ)) θ *
      Real.sin θ ^ (2 * S.α + 1) * Real.cos θ ^ (2 * S.β + 1)) =
      s.indicator (fun θ ↦ Real.sin θ ^ (2 * S.α + 1) * Real.cos θ ^ (2 * S.β + 1)) := by
    ext θ; by_cases h : θ ∈ s <;> simp [h]
  have hae : (Set.Ioc (0 : ℝ) (Real.pi / 2) ∩ s : Set ℝ) =ᵐ[volume] Set.Ioo a b :=
    MeasureTheory.ae_eq_set.mpr ⟨measure_mono_null (Set.sdiff_subset_sdiff_left h2)
      (by rw [Set.Icc_sdiff_Ioo_same hab]; exact Set.Finite.measure_zero (by simp) _),
      measure_mono_null (Set.sdiff_eq_empty.mpr h1 |>.subset) (by simp)⟩
  rw [hfun, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
    setIntegral_indicator hs, intervalIntegral.integral_of_le hab,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, Measure.restrict_congr_set hae]

private lemma measureReal_set_of_dist_eq (y : X) {s : Set ℝ} (hs : MeasurableSet s) :
    S.σ.real { x : X | dist y x ∈ s } = S.zonalConst * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      s.indicator (fun _ ↦ (1 : ℝ)) θ * Real.sin θ ^ (2 * S.α + 1) *
        Real.cos θ ^ (2 * S.β + 1) := by
  have hm : MeasurableSet { x : X | dist y x ∈ s } :=
    hs.preimage (continuous_dist.comp (continuous_const.prodMk continuous_id)).measurable
  rw [← mul_one (S.σ.real _), ← smul_eq_mul (b := (1 : ℝ)), ← integral_indicator_const _ hm,
    ← show (fun x : X ↦ s.indicator (fun _ ↦ (1 : ℝ)) (dist y x)) =
      Set.indicator { x : X | dist y x ∈ s } (fun _ ↦ (1 : ℝ)) from by ext x; simp [Set.indicator],
    S.zonalIntegral y (measurable_const.indicator hs) ⟨1, fun θ _ ↦ by
      by_cases h : θ ∈ s <;> simp [h]⟩, zonalConst_def]

/-- Exact formula for the `σ`-measure of an open ball `Metric.ball y r` for `r ∈ [0, π / 2]`. -/
theorem measureReal_ball_eq (y : X) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    S.σ.real (Metric.ball y r) = S.zonalConst *
      ∫ θ in (0 : ℝ)..r, Real.sin θ ^ (2 * S.α + 1) * Real.cos θ ^ (2 * S.β + 1) := by
  rw [show Metric.ball y r = { x : X | dist y x ∈ Set.Iio r } from by ext x; simp [dist_comm],
    measureReal_set_of_dist_eq S y measurableSet_Iio,
    intervalIntegral_indicator_mul_zonalWeight S measurableSet_Iio hr.1
      (fun θ hθ ↦ ⟨⟨hθ.1, (hθ.2.trans_le hr.2).le⟩, hθ.2⟩) (fun θ hθ ↦ ⟨hθ.1.1.le, hθ.2.le⟩)]

/-- Equality of the `σ`-measures of closed and open balls of the same radius `r`. -/
theorem measureReal_closedBall_eq_ball (y : X) (r : ℝ) :
    S.σ.real (Metric.closedBall y r) = S.σ.real (Metric.ball y r) := by
  by_cases hr0 : r ≤ 0
  · rw [Metric.ball_eq_empty.mpr hr0]
    rcases eq_or_lt_of_le hr0 with rfl | hlt
    · rw [measureReal_empty, show Metric.closedBall y 0 = { x : X | dist y x ∈ Set.Iic (0 : ℝ) }
          from by ext x; simp, measureReal_set_of_dist_eq S y measurableSet_Iic,
        intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
        setIntegral_eq_zero_of_forall_eq_zero (fun θ hθ ↦ by
          simp [Set.indicator_of_notMem (Set.notMem_Iic.mpr hθ.1)]), mul_zero]
    · rw [Metric.closedBall_eq_empty.mpr hlt]
  · push Not at hr0; by_cases hrpi : Real.pi / 2 < r
    · rw [show Metric.ball y r = Set.univ from by
          ext z; simp [lt_of_le_of_lt (S.dist_le_pi_div_two z y) hrpi],
        show Metric.closedBall y r = Set.univ from by
          ext z; simp [le_trans (S.dist_le_pi_div_two z y) hrpi.le]]
    · push Not at hrpi
      rw [show Metric.closedBall y r = { x : X | dist y x ∈ Set.Iic r } from by
          ext x; simp [dist_comm], measureReal_set_of_dist_eq S y measurableSet_Iic,
        measureReal_ball_eq S y ⟨hr0.le, hrpi⟩,
        intervalIntegral_indicator_mul_zonalWeight S measurableSet_Iic hr0.le
          (fun θ hθ ↦ ⟨⟨hθ.1, (hθ.2.trans_le hrpi).le⟩, hθ.2.le⟩) (fun θ hθ ↦ ⟨hθ.1.1.le, hθ.2⟩)]

private lemma integral_zonalWeight_ge {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ Real.pi / 4) :
    ((2 / Real.pi) ^ (2 * S.α + 1) * Real.cos (Real.pi / 4) ^ (2 * S.β + 1) / (2 * S.α + 2)) *
        a ^ (2 * S.α + 2) ≤
      ∫ θ in (0 : ℝ)..a, Real.sin θ ^ (2 * S.α + 1) * Real.cos θ ^ (2 * S.β + 1) := by
  have hc := cos_nonneg_Icc (θ := Real.pi / 4) ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hm : ∫ θ in (0 : ℝ)..a, ((2 / Real.pi) ^ (2 * S.α + 1) *
        Real.cos (Real.pi / 4) ^ (2 * S.β + 1)) * θ ^ (2 * S.α + 1) ≤
      ∫ θ in (0 : ℝ)..a, Real.sin θ ^ (2 * S.α + 1) * Real.cos θ ^ (2 * S.β + 1) := by
    refine intervalIntegral.integral_mono_on ha0 (((continuous_id'.rpow_const fun _ ↦
        Or.inr S.two_mul_α_add_one_nonneg).const_mul _).intervalIntegrable 0 a)
      (S.continuous_zonalWeight.intervalIntegrable 0 a) fun θ hθ ↦ ?_
    have hθI : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos])⟩
    have hps : (2 / Real.pi) ^ (2 * S.α + 1) * θ ^ (2 * S.α + 1) ≤ Real.sin θ ^ (2 * S.α + 1) := by
      rw [← Real.mul_rpow (by positivity) hθ.1]
      exact Real.rpow_le_rpow (mul_nonneg (by positivity) hθ.1)
        (Real.mul_le_sin hθ.1 (by linarith [hθI.2, Real.pi_pos])) S.two_mul_α_add_one_nonneg
    have hpc : Real.cos (Real.pi / 4) ^ (2 * S.β + 1) ≤ Real.cos θ ^ (2 * S.β + 1) :=
      Real.rpow_le_rpow hc (Real.strictAntiOn_cos.antitoneOn
        ⟨hθ.1, by linarith [Real.pi_pos, hθ.2]⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
        (hθ.2.trans ha)) S.two_mul_β_add_one_nonneg
    rw [mul_assoc, mul_comm (Real.cos (Real.pi / 4) ^ _), ← mul_assoc]
    exact mul_le_mul hps hpc (Real.rpow_nonneg hc _) (Real.rpow_nonneg (sin_nonneg_Icc hθI) _)
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith [S.neg_half_le_α])),
    show 2 * S.α + 1 + 1 = 2 * S.α + 2 by ring,
    Real.zero_rpow (by linarith [S.neg_half_le_α]), sub_zero] at hm
  exact hm.trans_eq' (by ring)

/-- Uniform two-sided `r ^ (2 * S.α + 2)` power bounds for `S.σ.real (Metric.ball y r)` on
`[0, π / 2]`. -/
theorem measureReal_ball_bounds :
    ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ 0 < c_hi ∧
      ∀ (y : X) {r : ℝ}, r ∈ Set.Icc (0 : ℝ) (Real.pi / 2) →
        c_lo * r ^ (2 * S.α + 2) ≤ S.σ.real (Metric.ball y r) ∧
          S.σ.real (Metric.ball y r) ≤ c_hi * r ^ (2 * S.α + 2) := by
  let c₁ := S.zonalConst * ((2 / Real.pi) ^ (2 * S.α + 1) *
    Real.cos (Real.pi / 4) ^ (2 * S.β + 1) / (2 * S.α + 2))
  have hcos : 0 < Real.cos (Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h2α : 0 < 2 * S.α + 2 := by linarith [S.neg_half_le_α]
  have hc1 : 0 < c₁ := mul_pos S.zonalConst_pos (div_pos (mul_pos
    (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hcos _)) h2α)
  refine ⟨c₁ * (2 : ℝ) ^ (-(2 * S.α + 2)), S.zonalConst / (2 * S.α + 2),
    mul_pos hc1 (Real.rpow_pos_of_pos zero_lt_two _), div_pos S.zonalConst_pos h2α, fun y r hr ↦ ?_⟩
  rw [measureReal_ball_eq S y hr]; constructor
  · by_cases hrq : r ≤ Real.pi / 4
    · have hge := mul_le_mul_of_nonneg_left (S.integral_zonalWeight_ge hr.1 hrq) S.zonalConst_pos.le
      have h2le := Real.rpow_le_one_of_one_le_of_nonpos (one_le_two : (1 : ℝ) ≤ 2)
        (by linarith [S.neg_half_le_α] : -(2 * S.α + 2) ≤ 0)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2le hc1.le)
        (Real.rpow_nonneg hr.1 _)).trans (by simpa [c₁, mul_assoc] using hge)
    · push Not at hrq
      have hsub := mul_le_mul_of_nonneg_left
        (S.integral_zonalWeight_ge (by positivity) le_rfl) S.zonalConst_pos.le
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (S.continuous_zonalWeight.intervalIntegrable 0 (Real.pi / 4))
        (S.continuous_zonalWeight.intervalIntegrable (Real.pi / 4) r)
      have htail : 0 ≤ ∫ θ in (Real.pi / 4)..r,
          Real.sin θ ^ (2 * S.α + 1) * Real.cos θ ^ (2 * S.β + 1) :=
        intervalIntegral.integral_nonneg hrq.le fun θ hθ ↦
          S.zonalWeight_nonneg ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.trans hr.2⟩
      have hrp : (2 : ℝ) ^ (-(2 * S.α + 2)) * r ^ (2 * S.α + 2) ≤
          (Real.pi / 4) ^ (2 * S.α + 2) := by
        have hp := Real.rpow_le_rpow (div_nonneg hr.1 zero_le_two)
          (by linarith [hr.2] : r / 2 ≤ Real.pi / 4) h2α.le
        rwa [div_eq_mul_inv, Real.mul_rpow hr.1 (by positivity), ← Real.rpow_neg_one,
          ← Real.rpow_mul zero_le_two, neg_one_mul, mul_comm] at hp
      calc (c₁ * (2 : ℝ) ^ (-(2 * S.α + 2))) * r ^ (2 * S.α + 2)
          = c₁ * ((2 : ℝ) ^ (-(2 * S.α + 2)) * r ^ (2 * S.α + 2)) := by ring
        _ ≤ c₁ * (Real.pi / 4) ^ (2 * S.α + 2) := mul_le_mul_of_nonneg_left hrp hc1.le
        _ ≤ S.zonalConst * ∫ θ in (0 : ℝ)..(Real.pi / 4), _ := by simpa [c₁, mul_assoc] using hsub
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) S.zonalConst_pos.le
  · have hm : ∫ θ in (0 : ℝ)..r, Real.sin θ ^ (2 * S.α + 1) * Real.cos θ ^ (2 * S.β + 1) ≤
        ∫ θ in (0 : ℝ)..r, θ ^ (2 * S.α + 1) := by
      refine intervalIntegral.integral_mono_on hr.1
        (S.continuous_zonalWeight.intervalIntegrable 0 r)
        ((continuous_id'.rpow_const fun _ ↦ Or.inr S.two_mul_α_add_one_nonneg).intervalIntegrable
          0 r) fun θ hθ ↦ ?_
      have hθI : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨hθ.1, hθ.2.trans hr.2⟩
      simpa using mul_le_mul (Real.rpow_le_rpow (sin_nonneg_Icc hθI) (Real.sin_le hθ.1)
          S.two_mul_α_add_one_nonneg) (Real.rpow_le_one (cos_nonneg_Icc hθI) (Real.cos_le_one θ)
          S.two_mul_β_add_one_nonneg) (Real.rpow_nonneg (cos_nonneg_Icc hθI) _)
        (Real.rpow_nonneg hθ.1 _)
    rw [integral_rpow (Or.inl (by linarith)), show 2 * S.α + 1 + 1 = 2 * S.α + 2 by ring,
      Real.zero_rpow h2α.ne', sub_zero] at hm
    exact (mul_le_mul_of_nonneg_left hm S.zonalConst_pos.le).trans_eq (by ring)

/-- Uniform lower power bound on `[0, π / 2]` and global upper power bound on `[0, ∞)` for
`S.σ.real (Metric.closedBall y r)`. -/
theorem measureReal_closedBall_bounds :
    ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ 0 < c_hi ∧
      (∀ (y : X) {r : ℝ}, 0 ≤ r → r ≤ Real.pi / 2 →
        c_lo * r ^ (2 * S.α + 2) ≤ S.σ.real (Metric.closedBall y r)) ∧
      (∀ (y : X) {r : ℝ}, 0 ≤ r →
        S.σ.real (Metric.closedBall y r) ≤ c_hi * r ^ (2 * S.α + 2)) := by
  obtain ⟨c_lo, c_hi, hlo, hhi, hb⟩ := S.measureReal_ball_bounds
  refine ⟨c_lo, max c_hi ((Real.pi / 2) ^ (-(2 * S.α + 2))), hlo, lt_of_lt_of_le hhi
    (le_max_left _ _), fun y r hr0 hrpi ↦ by rw [S.measureReal_closedBall_eq_ball]; exact
    (hb y ⟨hr0, hrpi⟩).1, fun y r hr0 ↦ ?_⟩
  by_cases hrpi : r ≤ Real.pi / 2
  · rw [S.measureReal_closedBall_eq_ball]
    exact (hb y ⟨hr0, hrpi⟩).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr0 _))
  · push Not at hrpi; have hpi : (0 : ℝ) < Real.pi / 2 := half_pos Real.pi_pos
    have h1 : (1 : ℝ) ≤ (Real.pi / 2) ^ (-(2 * S.α + 2)) * r ^ (2 * S.α + 2) := by
      rw [← show (Real.pi / 2) ^ (-(2 * S.α + 2)) * (Real.pi / 2) ^ (2 * S.α + 2) = 1 from by
        rw [← Real.rpow_add hpi, neg_add_cancel, Real.rpow_zero]]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpi.le hrpi.le
        (by linarith [S.neg_half_le_α])) (Real.rpow_nonneg hpi.le _)
    exact ((measureReal_mono (Set.subset_univ _)).trans_eq (by simp)).trans
      (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr0 _)))

/-- Strict positivity of `S.σ.real (Metric.ball y r)` for every `y : X` and `r > 0`. -/
theorem measureReal_ball_pos (y : X) {r : ℝ} (hr : 0 < r) : 0 < S.σ.real (Metric.ball y r) := by
  obtain ⟨c_lo, _, hlo, _, hb⟩ := S.measureReal_ball_bounds
  exact (mul_pos hlo (Real.rpow_pos_of_pos (lt_min hr (half_pos Real.pi_pos)) _)).trans_le
    ((hb y ⟨le_min hr.le (half_pos Real.pi_pos).le, min_le_right _ _⟩).1.trans
      (measureReal_mono (Metric.ball_subset_ball (min_le_left _ _))))

/-- A continuous function `f : C(X, ℝ)` with `∫ x, f x ^ 2 ∂S.σ = 0` vanishes identically. -/
theorem eq_zero_of_integral_sq_eq_zero {f : C(X, ℝ)} (hf : ∫ x, f x ^ 2 ∂S.σ = 0) : f = 0 := by
  ext y; by_contra hy; have hpos : 0 < f y ^ 2 := sq_pos_of_ne_zero hy
  have hcont : Continuous (fun x ↦ f x ^ 2) := f.continuous.pow 2
  obtain ⟨r, hr_pos, hr⟩ :=
    Metric.continuousAt_iff.mp hcont.continuousAt (f y ^ 2 / 2) (half_pos hpos)
  have hint := S.integrable_cont hcont
  have hle : (f y ^ 2 / 2) * S.σ.real (Metric.ball y r) ≤ ∫ x in Metric.ball y r, f x ^ 2 ∂S.σ := by
    rw [← show ∫ _ in Metric.ball y r, (f y ^ 2 / 2 : ℝ) ∂S.σ =
        (f y ^ 2 / 2) * S.σ.real (Metric.ball y r) by rw [setIntegral_const, smul_eq_mul, mul_comm]]
    refine setIntegral_mono_on (integrable_const _) hint.integrableOn
      measurableSet_ball fun x hx ↦ ?_
    have hdx := hr (by simpa [Metric.mem_ball, dist_comm] using hx)
    rw [Real.dist_eq, abs_sub_lt_iff] at hdx; linarith [hdx.2]
  linarith [setIntegral_le_integral (s := Metric.ball y r) hint
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
      mul_pos (half_pos hpos) (S.measureReal_ball_pos y hr_pos)]

/-- Upper bound on `S.σ.real (symmDiff (Metric.ball x r) (Metric.ball y r))` linear in
`dist x y`. -/
theorem measureReal_symmDiff_ball_le (x y : X) {r : ℝ} (hr : 0 ≤ r) :
    S.σ.real (symmDiff (Metric.ball x r) (Metric.ball y r)) ≤
      2 * S.zonalConst * dist x y * Real.sin (min r (Real.pi / 2)) ^ (2 * S.α + 1) := by
  by_cases hrpi : Real.pi / 2 < r
  · rw [show Metric.ball x r = Set.univ from by
        ext z; simp [lt_of_le_of_lt (S.dist_le_pi_div_two z x) hrpi],
      show Metric.ball y r = Set.univ from by
        ext z; simp [lt_of_le_of_lt (S.dist_le_pi_div_two z y) hrpi],
      symmDiff_self, Set.bot_eq_empty, measureReal_empty]
    have := Real.rpow_nonneg (sin_nonneg_Icc ⟨le_min hr (half_pos Real.pi_pos).le,
      min_le_right _ _⟩) (2 * S.α + 1)
    positivity [S.zonalConst_pos.le, dist_nonneg (x := x) (y := y)]
  · push Not at hrpi; rw [min_eq_left hrpi]
    have hsdiff : ∀ a b : X, S.σ.real (Metric.ball a r \ Metric.ball b r) ≤
          S.zonalConst * dist a b * Real.sin r ^ (2 * S.α + 1) := by
      intro a b; let l := max (0 : ℝ) (r - dist a b)
      have hl0 : 0 ≤ l := le_max_left _ _; have hlr : l ≤ r := max_le hr (sub_le_self r dist_nonneg)
      have hsub : Metric.ball a r \ Metric.ball b r ⊆ { z : X | dist a z ∈ Set.Ico l r } := by
        intro z hz; simp only [Set.mem_sdiff, Metric.mem_ball, not_lt, Set.mem_Ico] at hz ⊢
        have := hz.2.trans ((dist_triangle z a b).trans_eq (by rw [dist_comm z a, add_comm]))
        exact ⟨max_le dist_nonneg (by linarith), by simpa [dist_comm] using hz.1⟩
      have hsn : 0 ≤ Real.sin r ^ (2 * S.α + 1) := Real.rpow_nonneg (sin_nonneg_Icc ⟨hr, hrpi⟩) _
      have hint_le : ∫ θ in l..r, Real.sin θ ^ (2 * S.α + 1) * Real.cos θ ^ (2 * S.β + 1) ≤
          (r - l) * Real.sin r ^ (2 * S.α + 1) := by
        rw [← show ∫ _ in l..r, Real.sin r ^ (2 * S.α + 1) =
          (r - l) * Real.sin r ^ (2 * S.α + 1) by simp]
        refine intervalIntegral.integral_mono_on hlr
          (S.continuous_zonalWeight.intervalIntegrable l r) intervalIntegrable_const fun θ hθ ↦ ?_
        have hθI : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨hl0.trans hθ.1, hθ.2.trans hrpi⟩
        simpa using mul_le_mul (Real.rpow_le_rpow (sin_nonneg_Icc hθI)
            (Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos, hθI.1], hθI.2⟩
              ⟨by linarith [Real.pi_pos, hr], hrpi⟩ hθ.2) S.two_mul_α_add_one_nonneg)
          (Real.rpow_le_one (cos_nonneg_Icc hθI) (Real.cos_le_one θ) S.two_mul_β_add_one_nonneg)
          (Real.rpow_nonneg (cos_nonneg_Icc hθI) _) hsn
      have hlen : r - l ≤ dist a b := by have := le_max_right (0 : ℝ) (r - dist a b); linarith
      calc S.σ.real (Metric.ball a r \ Metric.ball b r)
          ≤ S.σ.real { z : X | dist a z ∈ Set.Ico l r } := measureReal_mono hsub
        _ = S.zonalConst * ∫ θ in l..r,
              Real.sin θ ^ (2 * S.α + 1) * Real.cos θ ^ (2 * S.β + 1) := by
            rw [measureReal_set_of_dist_eq S a measurableSet_Ico,
              intervalIntegral_indicator_mul_zonalWeight S measurableSet_Ico hlr
                (fun θ hθ ↦ ⟨⟨hl0.trans_lt hθ.1, (hθ.2.trans_le hrpi).le⟩, ⟨hθ.1.le, hθ.2⟩⟩)
                (fun θ hθ ↦ ⟨hθ.2.1, hθ.2.2.le⟩)]
        _ ≤ S.zonalConst * (dist a b * Real.sin r ^ (2 * S.α + 1)) := mul_le_mul_of_nonneg_left
            (hint_le.trans (mul_le_mul_of_nonneg_right hlen hsn)) S.zonalConst_pos.le
        _ = _ := by ring
    calc S.σ.real (symmDiff (Metric.ball x r) (Metric.ball y r))
        ≤ S.σ.real (Metric.ball x r \ Metric.ball y r) +
            S.σ.real (Metric.ball y r \ Metric.ball x r) := measureReal_union_le _ _
      _ ≤ _ := by have h := add_le_add (hsdiff x y) (hsdiff y x); rw [dist_comm y x] at h; linarith

end BallMeasures

/-! ### 2. Polynomial Filtration, Spherical Harmonics, and the Addition Theorem -/

section ZonalChangeOfVariables

private lemma ascPochhammer_eval_mul_gamma {x : ℝ} (hx : 0 < x) (k : ℕ) :
    (ascPochhammer ℝ k).eval x * Real.Gamma x = Real.Gamma (x + k) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity)]
    linear_combination (x + m) * ih

private lemma integral_jacobiPoly_sq_eq_div_projJacobiMult {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) :
    (2 * Real.Gamma (α + β + 2) / (Real.Gamma (α + 1) * Real.Gamma (β + 1)) *
        (2 : ℝ) ^ (-(α + β + 2))) *
      ∫ t in (-1 : ℝ)..1,
          (1 - t) ^ α * (1 + t) ^ β * ((Polynomial.jacobiPoly ℝ α β n).eval t) ^ 2 =
      ((Polynomial.jacobiPoly ℝ α β n).eval 1) ^ 2 / Polynomial.projJacobiMult α β n := by
  have hga := Real.Gamma_pos_of_pos (by linarith : 0 < α + 1)
  have hgb := Real.Gamma_pos_of_pos (by linarith : 0 < β + 1)
  have hgab := Real.Gamma_pos_of_pos (by linarith : 0 < α + β + 2)
  have h2 : (2 : ℝ) ^ (-(α + β + 2)) = (2 * (2 : ℝ) ^ (α + β + 1))⁻¹ := by
    rw [Real.rpow_neg zero_le_two, show α + β + 2 = (α + β + 1) + 1 by ring,
      Real.rpow_add zero_lt_two, Real.rpow_one, mul_comm]
  have h2p : (2 : ℝ) ^ (α + β + 1) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  cases n with
  | zero =>
    rw [Polynomial.integral_jacobiPoly_zero_sq hα hβ, ProbabilityTheory.beta,
      show α + 1 + (β + 1) = α + β + 2 by ring, h2]
    simp only [Polynomial.jacobiPoly_zero, Polynomial.eval_one, one_pow,
      Polynomial.projJacobiMult_zero, div_one]
    field_simp [hga.ne', hgb.ne', hgab.ne', h2p]
  | succ m =>
    rw [Polynomial.integral_jacobiPoly_sq hα hβ (m + 1) (Or.inl (Nat.succ_ne_zero m)),
      Polynomial.projJacobiMult_succ, Polynomial.eval_one_jacobiPoly_eq_ascPochhammer,
      show Real.Gamma (↑(m + 1) + α + 1) =
          (ascPochhammer ℝ (m + 1)).eval (α + 1) * Real.Gamma (α + 1)
        from by rw [ascPochhammer_eval_mul_gamma (by linarith)]; congr 1; ring,
      show Real.Gamma (↑(m + 1) + β + 1) =
          (ascPochhammer ℝ (m + 1)).eval (β + 1) * Real.Gamma (β + 1)
        from by rw [ascPochhammer_eval_mul_gamma (by linarith)]; congr 1; ring,
      show Real.Gamma (↑(m + 1) + α + β + 1) =
          (ascPochhammer ℝ m).eval (α + β + 2) * Real.Gamma (α + β + 2)
        from by rw [ascPochhammer_eval_mul_gamma (by linarith)]; congr 1; push_cast; ring, h2]
    have hpa := (ascPochhammer_pos (m + 1) (α + 1) (by linarith)).ne'
    have hpb := (ascPochhammer_pos (m + 1) (β + 1) (by linarith)).ne'
    have hpab := (ascPochhammer_pos m (α + β + 2) (by linarith)).ne'
    have hd : 2 * ((m : ℝ) + 1) + α + β + 1 ≠ 0 := by linarith
    push_cast; field_simp [hpa, hpb, hpab, hd, hga.ne', hgb.ne', hgab.ne', h2p,
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m) : (m.factorial : ℝ) ≠ 0),
      show ((m : ℝ) + 1) ≠ 0 by linarith]

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable (S : CompactProjectiveHarmonicSpace X)

/-- Zonal change of variables relating `∫ x, g (cos (2 * dist y x)) ∂S.σ` to the Jacobi
integral on `[-1, 1]`. -/
theorem integral_zonal_comp_cos_two_mul (y : X) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) :
    ∫ x, g (Real.cos (2 * dist y x)) ∂S.σ =
      (S.zonalConst * (2 : ℝ) ^ (-(S.α + S.β + 2))) *
        ∫ t in (-1 : ℝ)..1, (1 - t) ^ S.α * (1 + t) ^ S.β * g t := by
  let cl : ℝ → ℝ := fun t ↦ max (-1) (min 1 t)
  have hcm : ∀ t, cl t ∈ Set.Icc (-1 : ℝ) 1 :=
    fun t ↦ ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hcid : ∀ t ∈ Set.Icc (-1 : ℝ) 1, cl t = t :=
    fun t ht ↦ by dsimp [cl]; rw [min_eq_right ht.2, max_eq_right ht.1]
  have hcos : ∀ θ : ℝ, Real.cos (2 * θ) ∈ Set.Icc (-1 : ℝ) 1 :=
    fun θ ↦ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  simp_rw [← fun x ↦ congrArg g (hcid _ (hcos (dist y x)))]
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hg
  have hfm : Measurable (fun θ ↦ g (cl (Real.cos (2 * θ)))) :=
    ((hg.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hcm).comp
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).measurable
  rw [S.zonalIntegral y hfm ⟨C, fun θ _ ↦ by
    simpa only [Real.norm_eq_abs, hcid _ (hcos _)] using hC _ (hcos _)⟩, ← zonalConst_def]
  let φ : ℝ → ℝ := fun θ ↦ Real.cos (2 * θ); let φ' : ℝ → ℝ := fun θ ↦ -2 * Real.sin (2 * θ)
  have hd : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt φ (φ' θ) (Set.Ioo 0 (Real.pi / 2)) θ := fun θ _ ↦ by
    have h := ((Real.hasDerivAt_cos (2 * θ)).comp θ
      ((hasDerivAt_id θ).const_mul 2)).hasDerivWithinAt (s := Set.Ioo 0 (Real.pi / 2))
    convert h using 1 <;> [ext t; simp [φ', mul_comm]]; simp [φ]
  have hinj : Set.InjOn φ (Set.Ioo (0 : ℝ) (Real.pi / 2)) := fun θ₁ h₁ θ₂ h₂ heq ↦ by
    linarith [Real.injOn_cos ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
      ⟨by linarith [h₂.1], by linarith [h₂.2]⟩ heq]
  have himg : φ '' Set.Ioo (0 : ℝ) (Real.pi / 2) = Set.Ioo (-1 : ℝ) 1 := by
    ext t; constructor
    · rintro ⟨θ, hθ, rfl⟩
      have hsin : 0 < Real.sin (2 * θ) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
      exact abs_lt.mp
        ((sq_lt_one_iff_abs_lt_one _).mp (by nlinarith [Real.sin_sq_add_cos_sq (2 * θ)]))
    · rintro ⟨ht1, ht2⟩
      exact ⟨Real.arccos t / 2, ⟨div_pos (Real.arccos_pos.mpr ht2) zero_lt_two,
        by linarith [Real.arccos_lt_pi.mpr ht1]⟩,
        by dsimp [φ]; rw [mul_div_cancel₀ _ two_ne_zero, Real.cos_arccos ht1.le ht2.le]⟩
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd
    hinj (fun t : ℝ ↦ (1 - t) ^ S.α * (1 + t) ^ S.β * g t)
  rw [himg, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hsub
  rw [hsub]
  have hcongr : ∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2),
        |φ' θ| • ((1 - φ θ) ^ S.α * (1 + φ θ) ^ S.β * g (φ θ)) =
      ∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), (2 : ℝ) ^ (S.α + S.β + 2) *
        (g (cl (Real.cos (2 * θ))) * Real.sin θ ^ (2 * S.α + 1) * Real.cos θ ^ (2 * S.β + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have habs : |φ' θ| = 4 * Real.sin θ * Real.cos θ := by
      have : 0 < Real.sin (2 * θ) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
      dsimp only [φ']; rw [show -2 * Real.sin (2 * θ) = -(2 * Real.sin (2 * θ)) by ring, abs_neg,
        abs_of_pos (by positivity), Real.sin_two_mul]; ring
    have h1m : (1 - φ θ) ^ S.α = (2 : ℝ) ^ S.α * Real.sin θ ^ (2 * S.α) := by
      dsimp only [φ]; rw [show 1 - Real.cos (2 * θ) = 2 * Real.sin θ ^ 2 by
          rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq θ],
        Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast (Real.sin θ) 2,
        ← Real.rpow_mul hs.le, Nat.cast_ofNat, mul_comm 2 S.α]
    have h1p : (1 + φ θ) ^ S.β = (2 : ℝ) ^ S.β * Real.cos θ ^ (2 * S.β) := by
      dsimp only [φ]; rw [show 1 + Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 by
          rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq θ],
        Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast (Real.cos θ) 2,
        ← Real.rpow_mul hc.le, Nat.cast_ofNat, mul_comm 2 S.β]
    have h2 : (4 : ℝ) * ((2 : ℝ) ^ S.α * (2 : ℝ) ^ S.β) = (2 : ℝ) ^ (S.α + S.β + 2) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add (by norm_num),
        ← Real.rpow_add (by norm_num)]; congr 1; ring
    simp only [smul_eq_mul, habs, h1m, h1p, hcid _ (hcos _)]
    dsimp only [φ]
    rw [show (4 * Real.sin θ * Real.cos θ) * ((2 : ℝ) ^ S.α * Real.sin θ ^ (2 * S.α) *
          ((2 : ℝ) ^ S.β * Real.cos θ ^ (2 * S.β)) * g (Real.cos (2 * θ))) =
        (4 * ((2 : ℝ) ^ S.α * (2 : ℝ) ^ S.β)) * (g (Real.cos (2 * θ)) *
          (Real.sin θ ^ (2 * S.α) * Real.sin θ) * (Real.cos θ ^ (2 * S.β) * Real.cos θ)) by ring,
      h2]
    simp_rw [Real.rpow_add hs, Real.rpow_add hc, Real.rpow_one]
  rw [hcongr, integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
  have h2inv : (2 : ℝ) ^ (-(S.α + S.β + 2)) * (2 : ℝ) ^ (S.α + S.β + 2) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero]
  rw [mul_assoc S.zonalConst, ← mul_assoc ((2 : ℝ) ^ (-(S.α + S.β + 2))), h2inv, one_mul]

/-- Zonal `L^2(σ)` squared norm of
`x ↦ (Polynomial.jacobiPoly ℝ S.α S.β n).eval (cos (2 * dist y x))`. -/
theorem integral_zonal_jacobiPoly_sq (y : X) (n : ℕ) :
    ∫ x, ((Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * dist y x))) ^ 2 ∂S.σ =
      ((Polynomial.jacobiPoly ℝ S.α S.β n).eval 1) ^ 2 / Polynomial.projJacobiMult S.α S.β n := by
  have hg : ContinuousOn (fun t : ℝ ↦ ((Polynomial.jacobiPoly ℝ S.α S.β n).eval t) ^ 2)
      (Set.Icc (-1 : ℝ) 1) := ((Polynomial.continuous _).pow 2).continuousOn
  rw [S.integral_zonal_comp_cos_two_mul y hg, zonalConst_def]
  exact integral_jacobiPoly_sq_eq_div_projJacobiMult S.neg_one_lt_α S.neg_one_lt_β n

end ZonalChangeOfVariables

section ZonalPolyMap

variable {X : Type*} [MetricSpace X]

/-- Continuous zonal polynomial `x ↦ p.eval (Real.cos (2 * dist y x))` around `y : X`. -/
def zonalPolyMap (y : X) (p : ℝ[X]) : C(X, ℝ) :=
  ⟨fun x ↦ p.eval (Real.cos (2 * dist y x)),
    (Polynomial.continuous p).comp (Real.continuous_cos.comp (continuous_const.mul
      (continuous_const.dist continuous_id)))⟩

/-- Pointwise evaluation of `zonalPolyMap y p` at `x : X`. -/
@[simp]
theorem zonalPolyMap_apply (y : X) (p : ℝ[X]) (x : X) :
    zonalPolyMap y p x = p.eval (Real.cos (2 * dist y x)) := by rw [zonalPolyMap]; rfl

end ZonalPolyMap

section PolynomialFiltration

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable (S : CompactProjectiveHarmonicSpace X)

/-- Continuous coordinate linear functional `x ↦ ⟪v, S.embed x⟫` on `X`. -/
def coordFun (v : S.E) : C(X, ℝ) :=
  ⟨fun x ↦ ⟪v, S.embed x⟫_ℝ, continuous_const.inner S.continuous_embed⟩

/-- Pointwise evaluation of `S.coordFun v` at `x : X`. -/
@[simp]
theorem coordFun_apply (v : S.E) (x : X) : S.coordFun v x = ⟪v, S.embed x⟫_ℝ := by
  rw [coordFun]; rfl

/-- Submodule of polynomial functions of degree at most `n` in `S.embed`. -/
def polySubmodule (n : ℕ) : Submodule ℝ C(X, ℝ) :=
  Submodule.span ℝ { f : C(X, ℝ) | ∃ (m : ℕ) (_ : m ≤ n) (vs : Fin m → S.E),
    ∀ x : X, f x = ∏ i : Fin m, ⟪vs i, S.embed x⟫_ℝ }

/-- Definitional unfolding of `CompactProjectiveHarmonicSpace.polySubmodule`. -/
theorem polySubmodule_def (n : ℕ) :
    S.polySubmodule n = Submodule.span ℝ { f : C(X, ℝ) | ∃ (m : ℕ) (_ : m ≤ n) (vs : Fin m → S.E),
      ∀ x : X, f x = ∏ i : Fin m, ⟪vs i, S.embed x⟫_ℝ } := by rw [polySubmodule]

/-- Monotonicity of the polynomial filtration `S.polySubmodule`. -/
theorem monotone_polySubmodule : Monotone S.polySubmodule := fun _ _ hmn ↦ by
  rw [polySubmodule_def, polySubmodule_def]
  exact Submodule.span_mono fun _ ⟨m, hm, vs, h⟩ ↦ ⟨m, hm.trans hmn, vs, h⟩

/-- The constant function `1` belongs to `S.polySubmodule n` for every `n`. -/
theorem one_mem_polySubmodule (n : ℕ) : (1 : C(X, ℝ)) ∈ S.polySubmodule n := by
  rw [polySubmodule_def]; exact Submodule.subset_span ⟨0, Nat.zero_le n, Fin.elim0, fun _ ↦ by simp⟩

/-- Every coordinate linear functional `S.coordFun v` belongs to `S.polySubmodule 1`. -/
theorem coordFun_mem_polySubmodule_one (v : S.E) : S.coordFun v ∈ S.polySubmodule 1 := by
  rw [polySubmodule_def]; exact Submodule.subset_span ⟨1, le_rfl, fun _ ↦ v, fun _ ↦ by simp⟩

/-- Multiplicativity of the polynomial filtration:
`f ∈ S.polySubmodule m` and `g ∈ S.polySubmodule n` imply `f * g ∈ S.polySubmodule (m + n)`. -/
theorem mul_mem_polySubmodule {m n : ℕ} {f g : C(X, ℝ)}
    (hf : f ∈ S.polySubmodule m) (hg : g ∈ S.polySubmodule n) :
    f * g ∈ S.polySubmodule (m + n) := by
  rw [polySubmodule_def] at hf hg ⊢
  refine Submodule.span_induction (fun f₁ hf₁ ↦ ?_) (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact add_mem h₁ h₂)
    (fun c _ _ h ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h) hf
  refine Submodule.span_induction (fun g₁ hg₁ ↦ ?_) (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact add_mem h₁ h₂)
    (fun c _ _ h ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c h) hg
  rcases hf₁ with ⟨m₁, hm₁, vs₁, hf₁⟩; rcases hg₁ with ⟨m₂, hm₂, vs₂, hg₁⟩
  exact Submodule.subset_span ⟨m₁ + m₂, add_le_add hm₁ hm₂, Fin.append vs₁ vs₂, fun x ↦ by
    simp [ContinuousMap.mul_apply, hf₁ x, hg₁ x, Fin.prod_univ_add]⟩

/-- Degree-zero polynomial functions equal the span of `1`. -/
theorem polySubmodule_zero : S.polySubmodule 0 = Submodule.span ℝ {(1 : C(X, ℝ))} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (S.one_mem_polySubmodule 0)))
  rw [polySubmodule_def, Submodule.span_le]; rintro f ⟨m, hm, vs, hf⟩
  obtain rfl : m = 0 := Nat.le_zero.mp hm
  rw [show f = 1 from by ext x; simp [hf x]]; exact Submodule.subset_span rfl

/-- Finite dimensionality of `S.polySubmodule n` over `ℝ`. -/
instance instFiniteDimensionalPolySubmodule (n : ℕ) :
    FiniteDimensional ℝ (S.polySubmodule n) := by
  let b := stdOrthonormalBasis ℝ S.E
  let monom : { α : Fin (Module.finrank ℝ S.E) → Fin (n + 1) // ∑ j, (α j : ℕ) ≤ n } →
      C(X, ℝ) := fun α ↦
    ⟨fun x ↦ ∏ j, ⟪b j, S.embed x⟫_ℝ ^ (α.1 j : ℕ),
      continuous_finsetProd Finset.univ fun _ _ ↦ (continuous_const.inner S.continuous_embed).pow _⟩
  have hle : S.polySubmodule n ≤ Submodule.span ℝ (Set.range monom) := by
    rw [polySubmodule_def, Submodule.span_le]; rintro f ⟨m, hm, vs, hf⟩
    let prodBasis : (Fin m → Fin (Module.finrank ℝ S.E)) → C(X, ℝ) := fun σ ↦
      ⟨fun x ↦ ∏ i, ⟪b (σ i), S.embed x⟫_ℝ,
        continuous_finsetProd Finset.univ fun _ _ ↦ continuous_const.inner S.continuous_embed⟩
    have hf_eq : f = ∑ σ : Fin m → Fin (Module.finrank ℝ S.E),
        (∏ i, ⟪b (σ i), vs i⟫_ℝ) • prodBasis σ := by
      ext x; rw [hf x, ContinuousMap.coe_sum, Finset.sum_apply]
      have hc : ∀ i, ⟪vs i, S.embed x⟫_ℝ = ∑ j, ⟪b j, vs i⟫_ℝ * ⟪b j, S.embed x⟫_ℝ := fun i ↦ by
        conv_lhs => rw [← b.sum_repr' (vs i)]; simp [sum_inner, real_inner_smul_left]
      simp_rw [hc, Fintype.prod_sum]
      exact Finset.sum_congr rfl fun σ _ ↦ by simp [prodBasis, Finset.prod_mul_distrib]
    rw [hf_eq]; refine Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ _ ?_
    let αfun : Fin (Module.finrank ℝ S.E) → Fin (n + 1) := fun j ↦
      ⟨#{i : Fin m | σ i = j}, Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simpa))⟩
    have hα : ∑ j, (αfun j : ℕ) ≤ n := by
      have hc := Finset.card_eq_sum_card_fiberwise (f := σ) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
      simp only [Finset.card_univ, Fintype.card_fin] at hc; linarith [hc]
    have hp : prodBasis σ = monom ⟨αfun, hα⟩ := by
      ext x; simp only [prodBasis, monom, ContinuousMap.coe_mk]
      rw [← Finset.prod_fiberwise' Finset.univ σ (fun j ↦ ⟪b j, S.embed x⟫_ℝ)]
      exact Finset.prod_congr rfl fun j _ ↦ by simp [αfun]
    rw [hp]; exact Submodule.subset_span ⟨⟨αfun, hα⟩, rfl⟩
  have := FiniteDimensional.span_of_finite ℝ (Set.finite_range monom)
  exact Submodule.finiteDimensional_of_le hle

private lemma comp_mem_polySubmodule (n : ℕ) (Φ : X ≃ X) (T : S.E ≃ₗᵢ[ℝ] S.E)
    (hΦ : Continuous Φ) (hT : ∀ x, S.embed (Φ x) = T (S.embed x)) {f : C(X, ℝ)}
    (hf : f ∈ S.polySubmodule n) : f.comp ⟨Φ, hΦ⟩ ∈ S.polySubmodule n := by
  rw [polySubmodule_def] at hf ⊢
  refine Submodule.span_induction (fun g hg ↦ ?_) (by simp) (fun _ _ _ _ h₁ h₂ ↦ add_mem h₁ h₂)
    (fun c _ _ h ↦ Submodule.smul_mem _ c h) hf
  rcases hg with ⟨m, hm, vs, hg⟩
  refine Submodule.subset_span ⟨m, hm, fun i ↦ T.symm (vs i), fun x ↦ ?_⟩
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hg (Φ x), hT x]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [← T.apply_symm_apply (vs i), T.inner_map_map, T.apply_symm_apply]

private def polySubalgebra : Subalgebra ℝ C(X, ℝ) where
  carrier := (⨆ n : ℕ, S.polySubmodule n : Submodule ℝ C(X, ℝ))
  one_mem' := Submodule.mem_iSup_of_mem 0 (S.one_mem_polySubmodule 0)
  mul_mem' {f g} hf hg := by
    obtain ⟨m, hm⟩ := (Submodule.mem_iSup_of_directed S.polySubmodule
      S.monotone_polySubmodule.directed_le).mp hf
    obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed S.polySubmodule
      S.monotone_polySubmodule.directed_le).mp hg
    exact Submodule.mem_iSup_of_mem (m + n) (S.mul_mem_polySubmodule hm hn)
  add_mem' := Submodule.add_mem _; zero_mem' := Submodule.zero_mem _
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.mem_iSup_of_mem 0 (S.one_mem_polySubmodule 0))

private lemma polySubmodule_dense : (⨆ n : ℕ, S.polySubmodule n).topologicalClosure = ⊤ := by
  have hsep : S.polySubalgebra.SeparatesPoints := fun x y hxy ↦ by
    let v : S.E := S.embed x - S.embed y
    refine ⟨S.coordFun v, ⟨S.coordFun v, Submodule.mem_iSup_of_mem 1
      (S.coordFun_mem_polySubmodule_one v), rfl⟩, fun heq ↦ ?_⟩
    have h0 : ‖v‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_right, ← S.coordFun_apply v x,
        ← S.coordFun_apply v y, heq, sub_self]
    exact hxy (S.injective_embed (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))))
  have hcl := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    S.polySubalgebra hsep
  ext f; simp only [Submodule.mem_top, iff_true]
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  simpa [polySubalgebra, Subalgebra.topologicalClosure_coe] using
    (show (f : C(X, ℝ)) ∈ (S.polySubalgebra.topologicalClosure : Set C(X, ℝ)) by rw [hcl]; trivial)

/-- Membership of `zonalPolyMap y p` in `S.polySubmodule n` whenever `p.natDegree ≤ n`. -/
theorem zonalPolyMap_mem_polySubmodule (y : X) {p : ℝ[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    zonalPolyMap y p ∈ S.polySubmodule n := by
  have hX : zonalPolyMap y Polynomial.X ∈ S.polySubmodule 1 := by
    rw [show zonalPolyMap y Polynomial.X = (2 : ℝ) • S.coordFun (S.embed y) - 1 from by
        ext x; simp [S.inner_embed_eq_cos_sq, Real.cos_two_mul], sub_eq_add_neg]
    exact add_mem (Submodule.smul_mem _ _ (S.coordFun_mem_polySubmodule_one _))
      (neg_mem (S.one_mem_polySubmodule 1))
  have hpow : ∀ k : ℕ, zonalPolyMap y (Polynomial.X ^ k) ∈ S.polySubmodule k := fun k ↦ by
    induction k with
    | zero =>
      rw [show zonalPolyMap y (Polynomial.X ^ 0) = 1 from by ext x; simp]
      exact S.one_mem_polySubmodule 0
    | succ m ih =>
      rw [show zonalPolyMap y (Polynomial.X ^ (m + 1)) =
          zonalPolyMap y (Polynomial.X ^ m) * zonalPolyMap y Polynomial.X from by
        ext x; simp [pow_succ]]
      exact S.mul_mem_polySubmodule ih hX
  have hmap_sum : zonalPolyMap y p =
      ∑ i ∈ Finset.range (n + 1), p.coeff i • zonalPolyMap y (Polynomial.X ^ i) := by
    ext x; simp only [zonalPolyMap_apply, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul]
    conv_lhs =>
      rw [Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp),
        ← Polynomial.coe_evalRingHom, map_sum]
    simp
  rw [hmap_sum]
  exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
    (S.monotone_polySubmodule (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) (hpow i))

private lemma geodesic_inner_eq (v : S.E) (θ : ℝ) :
    ⟪v, S.embed (S.geodesic θ)⟫_ℝ = ((⟪v, S.e₀⟫_ℝ + ⟪v, S.e₁⟫_ℝ) / 2) +
      ((⟪v, S.e₀⟫_ℝ - ⟪v, S.e₁⟫_ℝ) / 2) * Real.cos (2 * θ) +
      (⟪v, S.e₂⟫_ℝ / 2) * Real.sin (2 * θ) := by
  rw [S.embed_geodesic θ, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_smul_right, show Real.cos θ ^ 2 = (1 + Real.cos (2 * θ)) / 2 from by
      rw [Real.cos_two_mul]; ring,
    show Real.sin θ ^ 2 = (1 - Real.cos (2 * θ)) / 2 from by
      rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq θ],
    show Real.sin θ * Real.cos θ = Real.sin (2 * θ) / 2 from by rw [Real.sin_two_mul]; ring]; ring

private lemma polySubmodule_geodesic_decomp (n : ℕ) {f : C(X, ℝ)} (hf : f ∈ S.polySubmodule n) :
    ∃ p q : ℝ[X], p.natDegree ≤ n ∧ (n = 0 → q = 0) ∧ q.natDegree ≤ n - 1 ∧
      ∀ θ : ℝ, f (S.geodesic θ) =
        p.eval (Real.cos (2 * θ)) + Real.sin (2 * θ) * q.eval (Real.cos (2 * θ)) := by
  rw [polySubmodule_def] at hf
  refine Submodule.span_induction (fun g hg ↦ ?_) ⟨0, 0, by simp, fun _ ↦ rfl, by simp,
      fun _ ↦ by simp⟩ (fun f₁ f₂ _ _ ⟨p₁, q₁, hp₁, hq₁0, hq₁, h₁⟩ ⟨p₂, q₂, hp₂, hq₂0, hq₂, h₂⟩ ↦
      ⟨p₁ + p₂, q₁ + q₂, Polynomial.natDegree_add_le_of_degree_le hp₁ hp₂,
        fun h ↦ by simp [hq₁0 h, hq₂0 h], Polynomial.natDegree_add_le_of_degree_le hq₁ hq₂,
        fun θ ↦ by simp only [ContinuousMap.add_apply, h₁ θ, h₂ θ, Polynomial.eval_add]; ring⟩)
    (fun c _ _ ⟨p₁, q₁, hp₁, hq₁0, hq₁, h₁⟩ ↦
      ⟨Polynomial.C c * p₁, Polynomial.C c * q₁, (Polynomial.natDegree_C_mul_le _ _).trans hp₁,
        fun h ↦ by simp [hq₁0 h], (Polynomial.natDegree_C_mul_le _ _).trans hq₁,
        fun θ ↦ by simp only [ContinuousMap.smul_apply, smul_eq_mul, h₁ θ, Polynomial.eval_mul,
          Polynomial.eval_C]; ring⟩) hf
  rcases hg with ⟨m, hm, vs, hg⟩
  have hprod : ∀ k : ℕ, ∀ (w : Fin k → S.E),
      ∃ p q : ℝ[X], p.natDegree ≤ k ∧ (k = 0 → q = 0) ∧ q.natDegree ≤ k - 1 ∧
        ∀ θ : ℝ, (∏ i : Fin k, ⟪w i, S.embed (S.geodesic θ)⟫_ℝ) =
          p.eval (Real.cos (2 * θ)) + Real.sin (2 * θ) * q.eval (Real.cos (2 * θ)) := by
    intro k w; induction k with
    | zero => exact ⟨1, 0, by simp, fun _ ↦ rfl, by simp, fun _ ↦ by simp⟩
    | succ k ihk =>
      obtain ⟨p₀, q₀, hp₀, hq₀z, hq₀, hev⟩ := ihk (fun i ↦ w i.castSucc)
      let v := w (Fin.last k)
      let a := (⟪v, S.e₀⟫_ℝ + ⟪v, S.e₁⟫_ℝ) / 2; let b := (⟪v, S.e₀⟫_ℝ - ⟪v, S.e₁⟫_ℝ) / 2
      let c := ⟪v, S.e₂⟫_ℝ / 2; let lin : ℝ[X] := Polynomial.C a + Polynomial.C b * Polynomial.X
      let p' := lin * p₀ + Polynomial.C c * (1 - Polynomial.X ^ 2) * q₀
      let q' := lin * q₀ + Polynomial.C c * p₀
      have hlin : lin.natDegree ≤ 1 := by dsimp [lin]; compute_degree!
      have hp'_deg : p'.natDegree ≤ k + 1 :=
        Polynomial.natDegree_add_le_of_degree_le ((Polynomial.natDegree_mul_le).trans (by omega))
          (by cases k with | zero => simp [hq₀z rfl] | succ j =>
            have : (Polynomial.C c * (1 - Polynomial.X ^ 2)).natDegree ≤ 2 := by compute_degree!
            exact (Polynomial.natDegree_mul_le).trans (by simp at hq₀; omega))
      have hq'_deg : q'.natDegree ≤ k := Polynomial.natDegree_add_le_of_degree_le
        (by cases k with | zero => simp [hq₀z rfl] | succ j =>
          exact (Polynomial.natDegree_mul_le).trans (by simp at hq₀; omega))
        ((Polynomial.natDegree_C_mul_le _ _).trans hp₀)
      refine ⟨p', q', hp'_deg, fun h ↦ absurd h (Nat.succ_ne_zero k), by simpa using hq'_deg,
        fun θ ↦ ?_⟩
      rw [Fin.prod_univ_castSucc, hev θ, S.geodesic_inner_eq v θ]
      have hs2 : Real.sin (2 * θ) ^ 2 = 1 - Real.cos (2 * θ) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (2 * θ)]
      simp only [p', q', lin, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, ← hs2]
      ring
  obtain ⟨p, q, hp, hq0, hqle, hev⟩ := hprod m vs
  exact ⟨p, q, hp.trans hm, fun hn0 ↦ hq0 (Nat.le_zero.mp (hn0 ▸ hm)),
    hqle.trans (Nat.sub_le_sub_right hm 1), fun θ ↦ by rw [hg (S.geodesic θ)]; exact hev θ⟩

private lemma eq_poly_cos_two_of_mem_polySubmodule_zonal {n : ℕ} {f : C(X, ℝ)}
    (hf : f ∈ S.polySubmodule n)
    (hzonal : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), f (S.geodesic (-θ)) = f (S.geodesic θ)) :
    ∃ Q : ℝ[X], Q.natDegree ≤ n ∧
      ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), f (S.geodesic θ) = Q.eval (Real.cos (2 * θ)) := by
  obtain ⟨p, _, hp, _, _, hev⟩ := S.polySubmodule_geodesic_decomp n hf
  refine ⟨p, hp, fun θ hθ ↦ ?_⟩
  have h1 := hev θ; have h2 := hev (-θ)
  rw [hzonal θ hθ, show 2 * (-θ) = -(2 * θ) by ring, Real.cos_neg, Real.sin_neg] at h2; linarith

end PolynomialFiltration

section HarmonicSpaces

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable (S : CompactProjectiveHarmonicSpace X)

/-- Continuous linear map embedding `C(X, ℝ)` into `Lp ℝ 2 S.σ`. -/
def toL2 : C(X, ℝ) →L[ℝ] Lp ℝ 2 S.σ := ContinuousMap.toLp 2 S.σ ℝ

/-- Definitional unfolding of `CompactProjectiveHarmonicSpace.toL2`. -/
theorem toL2_def : S.toL2 = ContinuousMap.toLp 2 S.σ ℝ := by rw [toL2]

/-- Injectivity of the canonical embedding `S.toL2 : C(X, ℝ) →L[ℝ] Lp ℝ 2 S.σ`. -/
theorem injective_toL2 : Function.Injective S.toL2 := by
  rw [injective_iff_map_eq_zero, toL2_def]; intro f hf
  have hc : (ContinuousMap.toLp (E := ℝ) 2 S.σ ℝ f : X → ℝ) =ᵐ[S.σ] f :=
    ContinuousMap.coeFn_toLp S.σ f
  have hz : (ContinuousMap.toLp (E := ℝ) 2 S.σ ℝ f : X → ℝ) =ᵐ[S.σ] (0 : X → ℝ) := by
    rw [hf]; exact Lp.coeFn_zero ℝ 2 S.σ
  exact S.eq_zero_of_integral_sq_eq_zero (by
    rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ))
      ((hc.symm.trans hz).mono fun x hx ↦ by simp [hx]), integral_zero])

/-- Identification of the `L^2(σ)` inner product `⟪S.toL2 f, S.toL2 g⟫_ℝ` with
`∫ x, f x * g x ∂S.σ`. -/
theorem inner_toL2 (f g : C(X, ℝ)) : ⟪S.toL2 f, S.toL2 g⟫_ℝ = ∫ x, f x * g x ∂S.σ := by
  rw [toL2_def, MeasureTheory.ContinuousMap.inner_toLp]; simp [mul_comm]

/-- Image of `polySubmodule n` inside `Lp ℝ 2 S.σ`. -/
def polyL2Submodule (n : ℕ) : Submodule ℝ (Lp ℝ 2 S.σ) :=
  (S.polySubmodule n).map S.toL2.toLinearMap

/-- Orthogonal spherical harmonic subspace `V_n ⊆ C(X, ℝ)` of degree `n`. -/
def harmonicSpace : ℕ → Submodule ℝ C(X, ℝ)
  | 0 => S.polySubmodule 0
  | n + 1 => S.polySubmodule (n + 1) ⊓ (S.polyL2Submodule n).orthogonal.comap S.toL2.toLinearMap

/-- Image of `harmonicSpace n` inside `Lp ℝ 2 S.σ`. -/
def harmonicL2Submodule : ℕ → Submodule ℝ (Lp ℝ 2 S.σ)
  | 0 => S.polyL2Submodule 0
  | n + 1 => S.polyL2Submodule (n + 1) ⊓ (S.polyL2Submodule n).orthogonal

/-- Identification of `S.harmonicSpace 0` with `S.polySubmodule 0`. -/
theorem harmonicSpace_zero : S.harmonicSpace 0 = S.polySubmodule 0 := by rw [harmonicSpace]

/-- Characterization of `S.harmonicSpace (n + 1)` as the `L^2`-orthogonal complement of
`S.polySubmodule n` inside `S.polySubmodule (n + 1)`. -/
theorem harmonicSpace_succ (n : ℕ) :
    S.harmonicSpace (n + 1) =
      S.polySubmodule (n + 1) ⊓ (S.polyL2Submodule n).orthogonal.comap S.toL2.toLinearMap := by
  rw [harmonicSpace]

/-- Inclusion `S.harmonicSpace n ≤ S.polySubmodule n`. -/
theorem harmonicSpace_le_polySubmodule (n : ℕ) : S.harmonicSpace n ≤ S.polySubmodule n := by
  cases n with
  | zero => rw [harmonicSpace_zero]
  | succ _ => rw [harmonicSpace_succ]; exact inf_le_left

/-- Integral characterization of membership in `S.harmonicSpace (n + 1)`. -/
theorem mem_harmonicSpace_succ_iff (n : ℕ) {f : C(X, ℝ)} :
    f ∈ S.harmonicSpace (n + 1) ↔
      f ∈ S.polySubmodule (n + 1) ∧ ∀ g ∈ S.polySubmodule n, ∫ x, g x * f x ∂S.σ = 0 := by
  rw [harmonicSpace_succ, Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_orthogonal]
  refine ⟨fun ⟨hf, ho⟩ ↦ ⟨hf, fun g hg ↦ by
      rw [← S.inner_toL2 g f]; exact ho (S.toL2 g) (Submodule.mem_map_of_mem hg)⟩,
    fun ⟨hf, ho⟩ ↦ ⟨hf, fun _ ⟨g, hg, hu⟩ ↦ by
      rw [← hu]; change ⟪S.toL2 g, S.toL2 f⟫_ℝ = 0; rw [S.inner_toL2]; exact ho g hg⟩⟩

/-- The `S.toL2`-image of `S.harmonicSpace n` equals `S.harmonicL2Submodule n`. -/
theorem map_toL2_harmonicSpace (n : ℕ) :
    (S.harmonicSpace n).map S.toL2.toLinearMap = S.harmonicL2Submodule n := by
  cases n with
  | zero => rw [harmonicSpace_zero, harmonicL2Submodule, polyL2Submodule]
  | succ m =>
    rw [harmonicSpace_succ, harmonicL2Submodule, polyL2Submodule]; ext u
    simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_comap,
      ContinuousLinearMap.coe_coe]
    exact ⟨fun ⟨f, ⟨hf1, hf2⟩, hfu⟩ ↦ ⟨⟨f, hf1, hfu⟩, hfu ▸ hf2⟩,
      fun ⟨⟨f, hf1, hfu⟩, hf2⟩ ↦ ⟨f, ⟨hf1, hfu.symm ▸ hf2⟩, hfu⟩⟩

/-- Finite dimensionality of `S.harmonicSpace n` over `ℝ`. -/
instance instFiniteDimensionalHarmonicSpace (n : ℕ) : FiniteDimensional ℝ (S.harmonicSpace n) :=
  Submodule.finiteDimensional_of_le (S.harmonicSpace_le_polySubmodule n)

/-- Finite dimensionality of `S.polyL2Submodule n` over `ℝ`. -/
instance instFiniteDimensionalPolyL2Submodule (n : ℕ) : FiniteDimensional ℝ (S.polyL2Submodule n) :=
  ((S.polySubmodule n).equivMapOfInjective S.toL2.toLinearMap S.injective_toL2).finiteDimensional

/-- Finite dimensionality of `S.harmonicL2Submodule n` over `ℝ`. -/
instance instFiniteDimensionalHarmonicL2Submodule (n : ℕ) :
    FiniteDimensional ℝ (S.harmonicL2Submodule n) := by
  rw [← S.map_toL2_harmonicSpace n]
  exact ((S.harmonicSpace n).equivMapOfInjective S.toL2.toLinearMap
    S.injective_toL2).finiteDimensional

private def harmonicIsoL2 (n : ℕ) : S.harmonicSpace n ≃ₗ[ℝ] S.harmonicL2Submodule n :=
  ((S.harmonicSpace n).equivMapOfInjective S.toL2.toLinearMap S.injective_toL2).trans
    (LinearEquiv.ofEq _ _ (S.map_toL2_harmonicSpace n))

/-- Equality of `ℝ`-dimensions of `S.harmonicL2Submodule n` and `S.harmonicSpace n`. -/
theorem finrank_harmonicL2Submodule_eq (n : ℕ) :
    Module.finrank ℝ (S.harmonicL2Submodule n) = Module.finrank ℝ (S.harmonicSpace n) :=
  (S.harmonicIsoL2 n).finrank_eq.symm

/-- Canonical `L^2(σ)`-orthonormal basis of `S.harmonicSpace n`. -/
def harmonicBasis (n : ℕ) (k : Fin (Module.finrank ℝ (S.harmonicSpace n))) : C(X, ℝ) :=
  ((S.harmonicIsoL2 n).symm ⟨(stdOrthonormalBasis ℝ (S.harmonicL2Submodule n)
    (Fin.cast (S.finrank_harmonicL2Submodule_eq n).symm k) : Lp ℝ 2 S.σ),
    Subtype.coe_prop _⟩).1

/-- Each canonical basis element `S.harmonicBasis n k` lies in `S.harmonicSpace n`. -/
theorem harmonicBasis_mem (n : ℕ) (k : Fin (Module.finrank ℝ (S.harmonicSpace n))) :
    S.harmonicBasis n k ∈ S.harmonicSpace n := ((S.harmonicIsoL2 n).symm _).2

/-- The image of `S.harmonicBasis n k` under `S.toL2` equals the standard orthonormal basis
element of `S.harmonicL2Submodule n`. -/
theorem toL2_harmonicBasis (n : ℕ) (k : Fin (Module.finrank ℝ (S.harmonicSpace n))) :
    S.toL2 (S.harmonicBasis n k) = (stdOrthonormalBasis ℝ (S.harmonicL2Submodule n)
      (Fin.cast (S.finrank_harmonicL2Submodule_eq n).symm k) : Lp ℝ 2 S.σ) :=
  congrArg Subtype.val ((S.harmonicIsoL2 n).apply_symm_apply _)

/-- `L^2(σ)`-orthonormality of the basis `S.harmonicBasis n`. -/
theorem integral_harmonicBasis_mul (n : ℕ) (k₁ k₂ : Fin (Module.finrank ℝ (S.harmonicSpace n))) :
    ∫ x, S.harmonicBasis n k₁ x * S.harmonicBasis n k₂ x ∂S.σ = if k₁ = k₂ then 1 else 0 := by
  rw [← S.inner_toL2, S.toL2_harmonicBasis, S.toL2_harmonicBasis]
  have ho := (stdOrthonormalBasis ℝ (S.harmonicL2Submodule n)).orthonormal
  change ⟪(stdOrthonormalBasis ℝ (S.harmonicL2Submodule n) _ : S.harmonicL2Submodule n),
    (stdOrthonormalBasis ℝ (S.harmonicL2Submodule n) _ : S.harmonicL2Submodule n)⟫_ℝ = _
  rw [orthonormal_iff_ite.mp ho]; simp [Fin.ext_iff]

/-- Reproducing expansion of any `f ∈ S.harmonicSpace n` in the orthonormal basis
`S.harmonicBasis n`. -/
theorem harmonicSpace_reproducing (n : ℕ) {f : C(X, ℝ)} (hf : f ∈ S.harmonicSpace n) (x : X) :
    f x = ∑ k : Fin (Module.finrank ℝ (S.harmonicSpace n)),
      (∫ y, f y * S.harmonicBasis n k y ∂S.σ) * S.harmonicBasis n k x := by
  let b := stdOrthonormalBasis ℝ (S.harmonicL2Submodule n)
  let e := Fin.cast (S.finrank_harmonicL2Submodule_eq n).symm
  let g : C(X, ℝ) := ∑ k : Fin (Module.finrank ℝ (S.harmonicSpace n)),
    (∫ y, f y * S.harmonicBasis n k y ∂S.σ) • S.harmonicBasis n k
  have hg_eq : f = g := S.injective_toL2 <| by
    have hfL2 : S.toL2 f ∈ S.harmonicL2Submodule n := by
      rw [← S.map_toL2_harmonicSpace n]; exact Submodule.mem_map_of_mem hf
    have hcoeff : ∀ k, ⟪b (e k), ⟨S.toL2 f, hfL2⟩⟫_ℝ = ∫ y, f y * S.harmonicBasis n k y ∂S.σ :=
      fun k ↦ by
        change ⟪(b (e k) : Lp ℝ 2 S.σ), S.toL2 f⟫_ℝ = _
        rw [← S.toL2_harmonicBasis n k, S.inner_toL2]
        exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ mul_comm _ _)
    have hsum : (⟨S.toL2 f, hfL2⟩ : S.harmonicL2Submodule n) =
        ∑ k, ⟪b (e k), ⟨S.toL2 f, hfL2⟩⟫_ℝ • b (e k) := by
      conv_lhs => rw [← b.sum_repr' ⟨S.toL2 f, hfL2⟩]
      exact (Fintype.sum_equiv (finCongr (S.finrank_harmonicL2Submodule_eq n).symm) _ _
        fun _ ↦ rfl).symm
    have hv := congrArg Subtype.val hsum; rw [Submodule.coe_sum] at hv
    change (⟨S.toL2 f, hfL2⟩ : S.harmonicL2Submodule n).1 = S.toL2 g
    rw [hv]; simp only [g, map_sum, map_smul, SetLike.val_smul, S.toL2_harmonicBasis]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hcoeff k]
  conv_lhs => rw [hg_eq]; simp [g]

/-- Reproducing kernel `R_n(x, y) = ∑ k, Y_{n,k}(x) Y_{n,k}(y)` of `S.harmonicSpace n`. -/
def reproducingKernel (n : ℕ) (x y : X) : ℝ :=
  ∑ k : Fin (Module.finrank ℝ (S.harmonicSpace n)), S.harmonicBasis n k x * S.harmonicBasis n k y

/-- Definitional unfolding of `CompactProjectiveHarmonicSpace.reproducingKernel`. -/
theorem reproducingKernel_def (n : ℕ) (x y : X) :
    S.reproducingKernel n x y =
      ∑ k : Fin (Module.finrank ℝ (S.harmonicSpace n)),
        S.harmonicBasis n k x * S.harmonicBasis n k y := by rw [reproducingKernel]

private lemma symm_equiv_props (Φ : X ≃ X) (T : S.E ≃ₗᵢ[ℝ] S.E)
    (hΦ_dist : ∀ a b, dist (Φ a) (Φ b) = dist a b)
    (hΦ_mp : MeasurePreserving Φ S.σ S.σ) (hT : ∀ a, S.embed (Φ a) = T (S.embed a)) :
    (∀ a b, dist (Φ.symm a) (Φ.symm b) = dist a b) ∧ MeasurePreserving Φ.symm S.σ S.σ ∧
      (∀ a, S.embed (Φ.symm a) = T.symm (S.embed a)) := by
  have hc := (Isometry.of_dist_eq hΦ_dist).continuous
  have hsd : ∀ a b, dist (Φ.symm a) (Φ.symm b) = dist a b := fun a b ↦ by
    rw [← hΦ_dist (Φ.symm a) (Φ.symm b), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine ⟨hsd, ⟨(Isometry.of_dist_eq hsd).continuous.measurable, ?_⟩, fun a ↦ ?_⟩
  · calc S.σ.map Φ.symm = (S.σ.map Φ).map Φ.symm := by rw [hΦ_mp.map_eq]
      _ = S.σ.map (Φ.symm ∘ Φ) :=
          Measure.map_map (Isometry.of_dist_eq hsd).continuous.measurable hc.measurable
      _ = S.σ := by simp [Function.comp_def]
  · apply T.injective; rw [← hT (Φ.symm a), Equiv.apply_symm_apply, T.apply_symm_apply]

private lemma comp_mem_harmonicSpace (n : ℕ) (Φ : X ≃ X) (T : S.E ≃ₗᵢ[ℝ] S.E)
    (hΦ_dist : ∀ a b, dist (Φ a) (Φ b) = dist a b) (hΦ_mp : MeasurePreserving Φ S.σ S.σ)
    (hT : ∀ a, S.embed (Φ a) = T (S.embed a)) {f : C(X, ℝ)} (hf : f ∈ S.harmonicSpace n) :
    f.comp ⟨Φ, (Isometry.of_dist_eq hΦ_dist).continuous⟩ ∈ S.harmonicSpace n := by
  have hc := (Isometry.of_dist_eq hΦ_dist).continuous
  obtain ⟨hsd, _, hTs⟩ := S.symm_equiv_props Φ T hΦ_dist hΦ_mp hT
  have hsc := (Isometry.of_dist_eq hsd).continuous
  cases n with
  | zero => rw [harmonicSpace_zero] at hf ⊢; exact S.comp_mem_polySubmodule 0 Φ T hc hT hf
  | succ m =>
    rw [mem_harmonicSpace_succ_iff] at hf ⊢
    refine ⟨S.comp_mem_polySubmodule (m + 1) Φ T hc hT hf.1, fun g hg ↦ ?_⟩
    have hmp : MeasurePreserving (⟨Φ, hc.measurable, hsc.measurable⟩ : X ≃ᵐ X) S.σ S.σ :=
      ⟨hc.measurable, hΦ_mp.map_eq⟩
    have hint : ∫ z, g (Φ.symm z) * f z ∂S.σ = 0 := by
      simpa using hf.2 (g.comp ⟨Φ.symm, hsc⟩) (S.comp_mem_polySubmodule m Φ.symm T.symm hsc hTs hg)
    rw [← hmp.integral_comp' (fun z ↦ g (Φ.symm z) * f z)] at hint
    simpa [Equiv.symm_apply_apply] using hint

private lemma reproducingKernel_invariant (n : ℕ) (Φ : X ≃ X) (T : S.E ≃ₗᵢ[ℝ] S.E)
    (hΦ_dist : ∀ a b, dist (Φ a) (Φ b) = dist a b)
    (hΦ_mp : MeasurePreserving Φ S.σ S.σ) (hT : ∀ a, S.embed (Φ a) = T (S.embed a)) (x y : X) :
    S.reproducingKernel n (Φ x) (Φ y) = S.reproducingKernel n x y := by
  obtain ⟨hsd, hs_mp, hTs⟩ := S.symm_equiv_props Φ T hΦ_dist hΦ_mp hT
  have hc := (Isometry.of_dist_eq hΦ_dist).continuous
  have hsc := (Isometry.of_dist_eq hsd).continuous
  have hmp : MeasurePreserving (⟨Φ, hc.measurable, hsc.measurable⟩ : X ≃ᵐ X) S.σ S.σ :=
    ⟨hc.measurable, hΦ_mp.map_eq⟩
  have hmp_i : MeasurePreserving (⟨Φ.symm, hsc.measurable, hc.measurable⟩ : X ≃ᵐ X) S.σ S.σ :=
    ⟨hsc.measurable, hs_mp.map_eq⟩
  let b := stdOrthonormalBasis ℝ (S.harmonicL2Submodule n)
  let e := Fin.cast (S.finrank_harmonicL2Submodule_eq n).symm
  let Z : Fin (Module.finrank ℝ (S.harmonicSpace n)) → C(X, ℝ) :=
    fun k ↦ (S.harmonicBasis n k).comp ⟨Φ, hc⟩
  let W : Fin (Module.finrank ℝ (S.harmonicSpace n)) → C(X, ℝ) :=
    fun i ↦ (S.harmonicBasis n i).comp ⟨Φ.symm, hsc⟩
  let c : Fin (Module.finrank ℝ (S.harmonicSpace n)) →
      Fin (Module.finrank ℝ (S.harmonicSpace n)) → ℝ :=
    fun k i ↦ ∫ z, Z k z * S.harmonicBasis n i z ∂S.σ
  have hZ : ∀ k a, Z k a = ∑ i, c k i * S.harmonicBasis n i a := fun k a ↦
    S.harmonicSpace_reproducing n
      (S.comp_mem_harmonicSpace n Φ T hΦ_dist hΦ_mp hT (S.harmonicBasis_mem n k)) a
  have hW_mem : ∀ i, S.toL2 (W i) ∈ S.harmonicL2Submodule n := fun i ↦ by
    rw [← S.map_toL2_harmonicSpace n]
    exact Submodule.mem_map_of_mem
      (S.comp_mem_harmonicSpace n Φ.symm T.symm hsd hs_mp hTs (S.harmonicBasis_mem n i))
  have hci : ∀ k i, c k i = ⟪b (e k), ⟨S.toL2 (W i), hW_mem i⟩⟫_ℝ := fun k i ↦ by
    have hint : ∫ z, S.harmonicBasis n k (Φ z) * S.harmonicBasis n i z ∂S.σ =
        ∫ w, S.harmonicBasis n k w * W i w ∂S.σ := by
      rw [← hmp.integral_comp' (fun w ↦ S.harmonicBasis n k w * W i w)]
      simp [W]
    change ∫ z, S.harmonicBasis n k (Φ z) * S.harmonicBasis n i z ∂S.σ =
      ⟪(b (e k) : Lp ℝ 2 S.σ), S.toL2 (W i)⟫_ℝ
    rw [hint, ← S.toL2_harmonicBasis n k, S.inner_toL2]
  have hco : ∀ i j, ∑ k, c k i * c k j = if i = j then 1 else 0 := fun i j ↦ by
    simp_rw [hci]
    have hse : ∑ k, ⟪b (e k), ⟨S.toL2 (W i), hW_mem i⟩⟫_ℝ *
          ⟪b (e k), ⟨S.toL2 (W j), hW_mem j⟩⟫_ℝ =
        ∑ m, ⟪⟨S.toL2 (W i), hW_mem i⟩, b m⟫_ℝ * ⟪b m, ⟨S.toL2 (W j), hW_mem j⟩⟫_ℝ :=
      Fintype.sum_equiv (finCongr (S.finrank_harmonicL2Submodule_eq n).symm) _ _
        (fun k ↦ congrArg₂ (· * ·) (real_inner_comm _ _) rfl)
    rw [hse, b.sum_inner_mul_inner ⟨S.toL2 (W i), hW_mem i⟩ ⟨S.toL2 (W j), hW_mem j⟩]
    rw [Submodule.coe_inner, S.inner_toL2]; dsimp only [W]
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    have hint : ∫ x, S.harmonicBasis n i (Φ.symm x) * S.harmonicBasis n j (Φ.symm x) ∂S.σ =
        ∫ z, S.harmonicBasis n i z * S.harmonicBasis n j z ∂S.σ := by
      simpa using hmp_i.integral_comp' (fun z ↦ S.harmonicBasis n i z * S.harmonicBasis n j z)
    exact hint.trans (S.integral_harmonicBasis_mul n i j)
  calc S.reproducingKernel n (Φ x) (Φ y)
      = ∑ k, Z k x * Z k y := rfl
    _ = ∑ k, ∑ i, ∑ j, (c k i * c k j) * (S.harmonicBasis n i x * S.harmonicBasis n j y) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [hZ k x, hZ k y, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i, ∑ j, (∑ k, c k i * c k j) * (S.harmonicBasis n i x * S.harmonicBasis n j y) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul]
    _ = S.reproducingKernel n x y := by
        simp_rw [hco, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true, reproducingKernel_def]

private lemma harmonicSpace_nontrivial (n : ℕ) : S.harmonicSpace n ≠ ⊥ := by
  cases n with
  | zero =>
    intro hbot; have h1 : (1 : C(X, ℝ)) ∈ (⊥ : Submodule ℝ C(X, ℝ)) :=
      hbot ▸ S.one_mem_polySubmodule 0
    have := S.nonempty_space; simp only [Submodule.mem_bot] at h1; exact one_ne_zero h1
  | succ m =>
    let g := zonalPolyMap (S.geodesic 0) (Polynomial.jacobiPoly ℝ S.α S.β (m + 1))
    have : CompleteSpace (S.polyL2Submodule m) := FiniteDimensional.completeSpace ℝ _
    let proj := (S.polyL2Submodule m).starProjection (S.toL2 g)
    obtain ⟨g', hg'_mem, hg'_eq⟩ := Submodule.mem_map.mp
      (by dsimp only [proj]; rw [Submodule.starProjection_apply]; exact SetLike.coe_mem _ :
        proj ∈ (S.polySubmodule m).map S.toL2.toLinearMap)
    have hsub_mem : g - g' ∈ S.harmonicSpace (m + 1) := by
      rw [harmonicSpace_succ, Submodule.mem_inf, Submodule.mem_comap]
      refine ⟨sub_mem (S.zonalPolyMap_mem_polySubmodule (S.geodesic 0)
        (Polynomial.natDegree_jacobiPoly_le ℝ S.α S.β (m + 1)))
        (S.monotone_polySubmodule (Nat.le_succ m) hg'_mem), ?_⟩
      change S.toL2 (g - g') ∈ (S.polyL2Submodule m).orthogonal
      rw [map_sub]; change S.toL2 g - S.toL2.toLinearMap g' ∈ _; rw [hg'_eq]
      exact Submodule.sub_starProjection_mem_orthogonal (S.toL2 g)
    intro hbot
    obtain ⟨Q, _, hQ⟩ := S.eq_poly_cos_two_of_mem_polySubmodule_zonal
      ((sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp (hbot ▸ hsub_mem))) ▸ hg'_mem) fun θ hθ ↦ by
        simp only [g, zonalPolyMap_apply, S.dist_geodesic_neg hθ, S.dist_geodesic θ hθ]
    have himg : ((fun θ : ℝ ↦ Real.cos (2 * θ)) '' Set.Ioo (0 : ℝ) (Real.pi / 2)).Infinite :=
      (Set.Ioo_infinite (half_pos Real.pi_pos)).image (fun θ₁ h₁ θ₂ h₂ heq ↦ by
        linarith [Real.injOn_cos ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
          ⟨by linarith [h₂.1], by linarith [h₂.2]⟩ heq])
    have hdeg := congrArg Polynomial.natDegree (sub_eq_zero.mp
      (Polynomial.eq_zero_of_infinite_isRoot (Polynomial.jacobiPoly ℝ S.α S.β (m + 1) - Q)
        (himg.mono (by
          rintro t ⟨θ, hθ, rfl⟩
          simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero]
          simpa [g, zonalPolyMap_apply, S.dist_geodesic θ ⟨hθ.1.le, hθ.2.le⟩] using
            hQ θ ⟨hθ.1.le, hθ.2.le⟩))))
    rw [Polynomial.natDegree_jacobiPoly_of_gt_neg_one S.neg_one_lt_α S.neg_one_lt_β (m + 1)] at hdeg
    omega

private lemma zonal_mem_harmonicSpace_eq (n : ℕ) {h : C(X, ℝ)} (hh_mem : h ∈ S.harmonicSpace n)
    (y : X) (hh_zonal : ∀ z₁ z₂ : X, dist y z₁ = dist y z₂ → h z₁ = h z₂) :
    ∃ c : ℝ, ∀ z : X, h z =
      c * (Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * dist y z)) := by
  cases n with
  | zero =>
    rw [harmonicSpace_zero, S.polySubmodule_zero, Submodule.mem_span_singleton] at hh_mem
    rcases hh_mem with ⟨c, hc⟩; exact ⟨c, fun z ↦ by rw [← hc]; simp [Polynomial.jacobiPoly_zero]⟩
  | succ m =>
    obtain ⟨Φ, T, hΦy, _, hΦd, hΦm, hT⟩ :=
      S.twoPointHomogeneous y y (S.geodesic 0) (S.geodesic 0) (by simp)
    obtain ⟨hsd, hsm, hTs⟩ := S.symm_equiv_props Φ T hΦd hΦm hT
    let h' : C(X, ℝ) := h.comp ⟨Φ.symm, (Isometry.of_dist_eq hsd).continuous⟩
    have hh'_mem := S.comp_mem_harmonicSpace (m + 1) Φ.symm T.symm hsd hsm hTs hh_mem
    have hdeq : ∀ z₁ z₂ : X, dist (S.geodesic 0) z₁ = dist (S.geodesic 0) z₂ → h' z₁ = h' z₂ :=
      fun z₁ z₂ hd ↦ hh_zonal (Φ.symm z₁) (Φ.symm z₂) (by
        rw [← hΦd y (Φ.symm z₁), ← hΦd y (Φ.symm z₂), hΦy, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply, hd])
    obtain ⟨Q, hQdeg, hQ⟩ := S.eq_poly_cos_two_of_mem_polySubmodule_zonal
      (S.harmonicSpace_le_polySubmodule _ hh'_mem) fun θ hθ ↦
      hdeq _ _ (by rw [S.dist_geodesic_neg hθ, S.dist_geodesic θ hθ])
    have hQa : ∀ z : X, h' z = Q.eval (Real.cos (2 * dist (S.geodesic 0) z)) := fun z ↦ by
      have hzI : dist (S.geodesic 0) z ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
        ⟨dist_nonneg, S.dist_le_pi_div_two _ _⟩
      rw [hdeq z (S.geodesic (dist (S.geodesic 0) z)) (S.dist_geodesic _ hzI).symm, hQ _ hzI]
    have hortho : ∀ q : ℝ[X], q.degree < ((m + 1 : ℕ) : WithBot ℕ) →
        ∫ t in (-1 : ℝ)..1, (1 - t) ^ S.α * (1 + t) ^ S.β * q.eval t * Q.eval t = 0 := by
      intro q hq
      have hqn : q.natDegree ≤ m := by
        by_cases hq0 : q = 0
        · simp [hq0]
        · rw [Polynomial.degree_eq_natDegree hq0] at hq
          exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hq)
      have h0 := ((S.mem_harmonicSpace_succ_iff m).mp hh'_mem).2 _
        (S.zonalPolyMap_mem_polySubmodule (S.geodesic 0) hqn)
      have hint : ∫ z, zonalPolyMap (S.geodesic 0) q z * h' z ∂S.σ =
          ∫ z, (q * Q).eval (Real.cos (2 * dist (S.geodesic 0) z)) ∂S.σ :=
        integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by simp [hQa z, Polynomial.eval_mul])
      rw [hint, S.integral_zonal_comp_cos_two_mul (S.geodesic 0)
        (Polynomial.continuous _).continuousOn] at h0
      have hc_pos : 0 < S.zonalConst * (2 : ℝ) ^ (-(S.α + S.β + 2)) :=
        mul_pos S.zonalConst_pos (Real.rpow_pos_of_pos zero_lt_two _)
      simpa [mul_assoc, Polynomial.eval_mul] using (mul_eq_zero.mp h0).resolve_left hc_pos.ne'
    obtain ⟨c, hc⟩ := Polynomial.eq_C_mul_jacobiPoly_of_ortho S.neg_one_lt_α S.neg_one_lt_β (m + 1)
      hQdeg hortho
    exact ⟨c, fun z ↦ by rw [show h z = h' (Φ z) from by simp [h'], hQa (Φ z), hc,
      Polynomial.eval_mul, Polynomial.eval_C, ← hΦy, hΦd y z]⟩

private lemma reproducingKernel_eq_zonal (n : ℕ) :
    ∃ c : ℝ, (∀ x y : X, S.reproducingKernel n x y =
        c * (Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * dist x y))) ∧
      c * (Polynomial.jacobiPoly ℝ S.α S.β n).eval 1 =
        (Module.finrank ℝ (S.harmonicSpace n) : ℝ) := by
  let y₀ := S.geodesic 0
  let R0 : C(X, ℝ) := ∑ k : Fin (Module.finrank ℝ (S.harmonicSpace n)),
    S.harmonicBasis n k y₀ • S.harmonicBasis n k
  have hR0_zonal : ∀ z₁ z₂ : X, dist y₀ z₁ = dist y₀ z₂ → R0 z₁ = R0 z₂ := fun z₁ z₂ hd ↦ by
    obtain ⟨Φ, T, h1, h2, hΦd, hΦm, hT⟩ := S.twoPointHomogeneous y₀ z₁ y₀ z₂ hd
    have heq := S.reproducingKernel_invariant n Φ T hΦd hΦm hT y₀ z₁
    rw [h1, h2] at heq; simpa [R0, reproducingKernel_def] using heq.symm
  obtain ⟨c, hc⟩ := S.zonal_mem_harmonicSpace_eq n
    (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (S.harmonicBasis_mem n k)) y₀ hR0_zonal
  refine ⟨c, fun x y ↦ ?_, ?_⟩
  · have hdxy : dist y₀ (S.geodesic (dist x y)) = dist x y :=
      S.dist_geodesic _ ⟨dist_nonneg, S.dist_le_pi_div_two x y⟩
    obtain ⟨Φ, T, h1, h2, hΦd, hΦm, hT⟩ := S.twoPointHomogeneous y₀ (S.geodesic (dist x y)) x y hdxy
    have hinv := S.reproducingKernel_invariant n Φ T hΦd hΦm hT y₀ (S.geodesic (dist x y))
    rw [h1, h2] at hinv; rw [hinv]
    simpa [R0, reproducingKernel_def, hdxy] using hc (S.geodesic (dist x y))
  · have hdiag : ∀ a : X, S.reproducingKernel n a a =
        c * (Polynomial.jacobiPoly ℝ S.α S.β n).eval 1 := fun a ↦ by
      obtain ⟨Φ, T, h1, _, hΦd, hΦm, hT⟩ := S.twoPointHomogeneous y₀ y₀ a a (by simp)
      rw [← h1, S.reproducingKernel_invariant n Φ T hΦd hΦm hT y₀ y₀]
      simpa [R0, reproducingKernel_def] using hc y₀
    have hint : ∫ a, S.reproducingKernel n a a ∂S.σ =
        (Module.finrank ℝ (S.harmonicSpace n) : ℝ) := by
      simp_rw [reproducingKernel_def]
      rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ S.integrable_cont
        (show Continuous fun a ↦ S.harmonicBasis n k a * S.harmonicBasis n k a from
          (S.harmonicBasis n k).continuous.mul (S.harmonicBasis n k).continuous)]
      simp_rw [S.integral_harmonicBasis_mul n]; simp
    rw [← hint, integral_congr_ae (Filter.Eventually.of_forall hdiag), integral_const]; simp

/-- Dimension formula
`(Module.finrank ℝ (S.harmonicSpace n) : ℝ) = Polynomial.projJacobiMult S.α S.β n`
for the degree-`n` spherical harmonic subspace. -/
theorem finrank_harmonicSpace_eq (n : ℕ) :
    (Module.finrank ℝ (S.harmonicSpace n) : ℝ) = Polynomial.projJacobiMult S.α S.β n := by
  have hd_pos : 0 < (Module.finrank ℝ (S.harmonicSpace n) : ℝ) := Nat.cast_pos.mpr
    (Module.finrank_pos_iff.mpr
      (Submodule.nontrivial_iff_ne_bot.mpr (S.harmonicSpace_nontrivial n)))
  obtain ⟨c, hR, hid1⟩ := S.reproducingKernel_eq_zonal n; let y₀ := S.geodesic 0
  let R0 : C(X, ℝ) := ∑ k : Fin (Module.finrank ℝ (S.harmonicSpace n)),
    S.harmonicBasis n k y₀ • S.harmonicBasis n k
  have hsq1 : ∫ z, S.reproducingKernel n y₀ z ^ 2 ∂S.σ =
      (Module.finrank ℝ (S.harmonicSpace n) : ℝ) := by
    have hL2 : ∫ z, S.reproducingKernel n y₀ z ^ 2 ∂S.σ = ⟪S.toL2 R0, S.toL2 R0⟫_ℝ := by
      rw [S.inner_toL2]; congr 1; ext z; simp [R0, reproducingKernel_def, sq]
    have hsum : ⟪S.toL2 R0, S.toL2 R0⟫_ℝ =
        ∑ k : Fin (Module.finrank ℝ (S.harmonicSpace n)), S.harmonicBasis n k y₀ ^ 2 := by
      simp only [R0, map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
        real_inner_smul_right, S.inner_toL2, S.integral_harmonicBasis_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← sq]
    rw [hL2, hsum, show ∑ k, S.harmonicBasis n k y₀ ^ 2 = S.reproducingKernel n y₀ y₀ by
      simp [reproducingKernel_def, sq], hR y₀ y₀, dist_self, mul_zero, Real.cos_zero, hid1]
  have hsq2 : ∫ z, S.reproducingKernel n y₀ z ^ 2 ∂S.σ =
      c ^ 2 * ((Polynomial.jacobiPoly ℝ S.α S.β n).eval 1) ^ 2 /
        Polynomial.projJacobiMult S.α S.β n := by
    simp_rw [hR y₀, mul_pow, integral_const_mul, S.integral_zonal_jacobiPoly_sq y₀ n]; ring
  have hm_pos := Polynomial.projJacobiMult_pos S.neg_one_lt_α S.neg_one_lt_β n
  have hid2 := hsq1.symm.trans hsq2; rw [← mul_pow, hid1] at hid2
  have hmul : (Module.finrank ℝ (S.harmonicSpace n) : ℝ) * Polynomial.projJacobiMult S.α S.β n =
      (Module.finrank ℝ (S.harmonicSpace n) : ℝ) ^ 2 := (eq_div_iff hm_pos.ne').mp hid2
  nlinarith

/-- Jacobi addition theorem expressing `∑ k, S.harmonicBasis n k x * S.harmonicBasis n k y`
in terms of `Polynomial.jacobiPoly ℝ S.α S.β n` at `cos (2 * dist x y)`. -/
theorem additionTheorem (n : ℕ) (x y : X) :
    ∑ k : Fin (Module.finrank ℝ (S.harmonicSpace n)),
        S.harmonicBasis n k x * S.harmonicBasis n k y =
      (Polynomial.projJacobiMult S.α S.β n / (Polynomial.jacobiPoly ℝ S.α S.β n).eval 1) *
        (Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * dist x y)) := by
  obtain ⟨c, hR, hid1⟩ := S.reproducingKernel_eq_zonal n
  rw [S.finrank_harmonicSpace_eq n] at hid1
  have hP1 := (Polynomial.eval_one_jacobiPoly_pos S.neg_one_lt_α S.β n).ne'
  rw [← reproducingKernel_def, hR x y, (eq_div_iff hP1).mpr hid1]

/-- Membership of the zonal Jacobi polynomial
`zonalPolyMap y (Polynomial.jacobiPoly ℝ S.α S.β n)` in `S.harmonicSpace n`. -/
theorem zonalPolyMap_jacobiPoly_mem_harmonicSpace (n : ℕ) (y : X) :
    zonalPolyMap y (Polynomial.jacobiPoly ℝ S.α S.β n) ∈ S.harmonicSpace n := by
  have hm_pos := (Polynomial.projJacobiMult_pos S.neg_one_lt_α S.neg_one_lt_β n).ne'
  have hP1 := (Polynomial.eval_one_jacobiPoly_pos S.neg_one_lt_α S.β n).ne'
  rw [show zonalPolyMap y (Polynomial.jacobiPoly ℝ S.α S.β n) =
      ((Polynomial.jacobiPoly ℝ S.α S.β n).eval 1 / Polynomial.projJacobiMult S.α S.β n) •
        ∑ k : Fin (Module.finrank ℝ (S.harmonicSpace n)),
          S.harmonicBasis n k y • S.harmonicBasis n k from by
    ext z; simp only [zonalPolyMap_apply, ContinuousMap.smul_apply, ContinuousMap.coe_sum,
      Finset.sum_apply, smul_eq_mul]; rw [S.additionTheorem n y z]; field_simp [hm_pos, hP1]]
  exact Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (S.harmonicBasis_mem n k))

private lemma polyL2Submodule_le_iSup_harmonicL2 (N : ℕ) :
    S.polyL2Submodule N ≤ ⨆ n : ℕ, S.harmonicL2Submodule n := by
  induction N with
  | zero => exact le_iSup S.harmonicL2Submodule 0
  | succ m ih =>
    have : CompleteSpace (S.polyL2Submodule m) := FiniteDimensional.completeSpace ℝ _
    have hsup := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection
      (Submodule.map_mono (S.monotone_polySubmodule (Nat.le_succ m)) :
        (S.polySubmodule m).map S.toL2.toLinearMap ≤
          (S.polySubmodule (m + 1)).map S.toL2.toLinearMap)
    change (S.polySubmodule (m + 1)).map S.toL2.toLinearMap ≤ _
    rw [← hsup]
    exact sup_le ih (le_trans (by rw [inf_comm]; rfl) (le_iSup S.harmonicL2Submodule (m + 1)))

private lemma orthogonalFamily_harmonicL2Submodule :
    OrthogonalFamily ℝ (fun n : ℕ ↦ S.harmonicL2Submodule n)
      (fun n : ℕ ↦ (S.harmonicL2Submodule n).subtypeₗᵢ) := by
  intro i j hij u v
  wlog hlt : i < j generalizing i j u v
  · rw [real_inner_comm]; exact this hij.symm v u (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hu : (u : Lp ℝ 2 S.σ) ∈ S.polyL2Submodule m := by
    have h1 : S.harmonicL2Submodule i ≤ S.polyL2Submodule i := by
      cases i with | zero => simp [harmonicL2Submodule] | succ _ => exact inf_le_left
    exact h1.trans (Submodule.map_mono (S.monotone_polySubmodule (Nat.lt_succ_iff.mp hlt))) u.2
  exact (Submodule.mem_inf.mp (v.2 : _ ∈ S.polyL2Submodule (m + 1) ⊓
    (S.polyL2Submodule m).orthogonal)).2 (u : Lp ℝ 2 S.σ) hu

private lemma iSup_harmonicL2Submodule_topologicalClosure :
    (⨆ n : ℕ, S.harmonicL2Submodule n).topologicalClosure = ⊤ := by
  refine eq_top_iff.mpr ((?_ : (⨆ n : ℕ, S.polyL2Submodule n).topologicalClosure = ⊤) ▸
    Submodule.topologicalClosure_mono (iSup_le S.polyL2Submodule_le_iSup_harmonicL2))
  rw [eq_top_iff]; rintro u _
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  have hd := ContinuousMap.toLp_denseRange (α := X) (E := ℝ) (𝕜 := ℝ) (μ := S.σ) (p := 2)
    (by norm_num)
  obtain ⟨_, ⟨f, rfl⟩, hf⟩ := Metric.mem_closure_iff.mp (hd.closure_range ▸ Set.mem_univ u)
    (ε / 2) (half_pos hε)
  have hf_cl : f ∈ (⨆ n : ℕ, S.polySubmodule n).topologicalClosure := by
    rw [S.polySubmodule_dense]; trivial
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hf_cl
  obtain ⟨p, hp, hpf⟩ := Metric.mem_closure_iff.mp hf_cl (ε / (2 * (‖S.toL2‖ + 1))) (by positivity)
  obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed S.polySubmodule
    S.monotone_polySubmodule.directed_le).mp hp
  refine ⟨S.toL2 p, Submodule.mem_iSup_of_mem n (Submodule.mem_map_of_mem hn), ?_⟩
  have hnorm : dist (S.toL2 f) (S.toL2 p) ≤ ‖S.toL2‖ * dist f p := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact S.toL2.le_opNorm _
  have hle : ‖S.toL2‖ * (ε / (2 * (‖S.toL2‖ + 1))) ≤ ε / 2 := by
    have hden : ‖S.toL2‖ + 1 ≠ 0 := by positivity
    rw [show ‖S.toL2‖ * (ε / (2 * (‖S.toL2‖ + 1))) = (‖S.toL2‖ / (‖S.toL2‖ + 1)) * (ε / 2)
      from by field_simp [hden]]
    exact (mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr
      (by linarith [norm_nonneg S.toL2])) (by positivity)).trans_eq (one_mul _)
  calc dist u (S.toL2 p) ≤ dist u (S.toL2 f) + dist (S.toL2 f) (S.toL2 p) := dist_triangle _ _ _
    _ < ε / 2 + ‖S.toL2‖ * (ε / (2 * (‖S.toL2‖ + 1))) :=
        add_lt_add_of_lt_of_le hf (hnorm.trans (mul_le_mul_of_nonneg_left hpf.le (norm_nonneg _)))
    _ ≤ ε := by linarith

/-- Parseval Hilbert-sum expansion of `⟪u, v⟫_ℝ` across the orthonormal harmonic bases
`(S.harmonicBasis n k)`. -/
theorem hasSum_harmonicL2_inner_mul_inner (u v : Lp ℝ 2 S.σ) :
    HasSum (fun n : ℕ ↦ ∑ k : Fin (Module.finrank ℝ (S.harmonicSpace n)),
        ⟪u, S.toL2 (S.harmonicBasis n k)⟫_ℝ * ⟪S.toL2 (S.harmonicBasis n k), v⟫_ℝ) ⟪u, v⟫_ℝ := by
  have : ∀ n : ℕ, CompleteSpace (S.harmonicL2Submodule n) := fun n ↦
    FiniteDimensional.completeSpace ℝ _
  have hhs : IsHilbertSum ℝ (fun n : ℕ ↦ S.harmonicL2Submodule n)
      (fun n : ℕ ↦ (S.harmonicL2Submodule n).subtypeₗᵢ) :=
    IsHilbertSum.mkInternal _ S.orthogonalFamily_harmonicL2Submodule
      (S.iSup_harmonicL2Submodule_topologicalClosure ▸ le_rfl)
  let E_iso := hhs.linearIsometryEquiv
  have hsum := lp.hasSum_inner (𝕜 := ℝ) (E_iso u) (E_iso v)
  rw [E_iso.inner_map_map] at hsum; refine hsum.congr_fun fun n ↦ ?_
  let b := stdOrthonormalBasis ℝ (S.harmonicL2Submodule n)
  let e := Fin.cast (S.finrank_harmonicL2Submodule_eq n).symm
  have hproj : ∀ (w : Lp ℝ 2 S.σ) (y : S.harmonicL2Submodule n),
      ⟪E_iso w n, y⟫_ℝ = ⟪w, (y : Lp ℝ 2 S.σ)⟫_ℝ := fun w y ↦ by
    calc ⟪E_iso w n, y⟫_ℝ = ⟪E_iso w, lp.single 2 n y⟫_ℝ :=
          (lp.inner_single_right (𝕜 := ℝ) n y (E_iso w)).symm
      _ = ⟪E_iso w, E_iso (E_iso.symm (lp.single 2 n y))⟫_ℝ := by rw [E_iso.apply_symm_apply]
      _ = ⟪w, E_iso.symm (lp.single 2 n y)⟫_ℝ := E_iso.inner_map_map _ _
      _ = ⟪w, (y : Lp ℝ 2 S.σ)⟫_ℝ := by rw [hhs.linearIsometryEquiv_symm_apply_single]; rfl
  have h1 : ∀ k, ⟪u, S.toL2 (S.harmonicBasis n k)⟫_ℝ = ⟪E_iso u n, b (e k)⟫_ℝ := fun k ↦ by
    rw [S.toL2_harmonicBasis n k]; exact (hproj u (b (e k))).symm
  have h2 : ∀ k, ⟪S.toL2 (S.harmonicBasis n k), v⟫_ℝ = ⟪b (e k), E_iso v n⟫_ℝ := fun k ↦
    calc ⟪S.toL2 (S.harmonicBasis n k), v⟫_ℝ = ⟪v, S.toL2 (S.harmonicBasis n k)⟫_ℝ :=
          real_inner_comm _ _
      _ = ⟪v, (b (e k) : Lp ℝ 2 S.σ)⟫_ℝ := by rw [S.toL2_harmonicBasis n k]
      _ = ⟪E_iso v n, b (e k)⟫_ℝ := (hproj v (b (e k))).symm
      _ = ⟪b (e k), E_iso v n⟫_ℝ := real_inner_comm _ _
  calc ∑ k : Fin (Module.finrank ℝ (S.harmonicSpace n)),
        ⟪u, S.toL2 (S.harmonicBasis n k)⟫_ℝ * ⟪S.toL2 (S.harmonicBasis n k), v⟫_ℝ
      = ∑ k : Fin (Module.finrank ℝ (S.harmonicSpace n)),
          ⟪E_iso u n, b (e k)⟫_ℝ * ⟪b (e k), E_iso v n⟫_ℝ :=
        Finset.sum_congr rfl fun k _ ↦ by rw [h1 k, h2 k]
    _ = ∑ m : Fin (Module.finrank ℝ (S.harmonicL2Submodule n)),
          ⟪E_iso u n, b m⟫_ℝ * ⟪b m, E_iso v n⟫_ℝ :=
        Fintype.sum_equiv (finCongr (S.finrank_harmonicL2Submodule_eq n).symm) _ _ fun _ ↦ rfl
    _ = ⟪E_iso u n, E_iso v n⟫_ℝ := b.sum_inner_mul_inner (E_iso u n) (E_iso v n)

end HarmonicSpaces

end CompactProjectiveHarmonicSpace

end

end ProjectiveZonal
