/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.FrozenMetric
public import PaperLib.Analysis.NonlinearPotentialPDE.NeumannPLaplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Geometry.Manifold.Boundary.Charts
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Measure
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Chart Pullback, Coordinate Metric, and Divergence Bridge for the Neumann `p`-Laplacian

Coordinate interface between weak/classical Neumann `p`-Laplace eigenfunctions on a compact smooth
Riemannian `(n + 1)`-manifold with smooth boundary `M` (`𝓡∂ (n + 1)`) and Euclidean metric
`p`-Laplace PDEs on balls in `EuclideanSpace ℝ (Fin (n + 1))`:
- `finBasisVolumeRatio`, `setLIntegral_riemannianVolume_eq_volume`,
  `setIntegral_riemannianVolume_eq_volume`: Haar ratio bridging `riemannianVolume` to `volume`.
- `chartCovec`, `chartMetricOp`, `exists_smooth_orthonormal_frame`,
  `exists_smooth_orthonormal_norm_rep`: coordinate covector, metric operator, and orthonormal frame.
- `exists_interior_chart_weakMetricPLaplace`, `pLaplaceBeltrami_eq_of_chart_div_eq`: interior
  weak-equation pullback and pointwise coordinate-divergence identification with `pLaplaceBeltrami`.
-/

public section

noncomputable section

open Bundle FiberBundle Filter MeasureTheory Metric Riemannian.Tensor Set Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold Matrix NNReal

namespace TauCeti.Manifold

/-! ### 1. Haar Measure Ratio and Borel--Cantelli Extraction -/

section HaarRatio

/-- Positive scalar ratio between `(Module.finBasis ℝ E).addHaar` and Lebesgue `volume`. -/
def finBasisVolumeRatio (n : ℕ) : ℝ :=
  |(stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (n + 1)))).toBasis.det
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1))))|⁻¹

/-- `finBasisVolumeRatio n` is strictly positive. -/
theorem finBasisVolumeRatio_pos (n : ℕ) : 0 < finBasisVolumeRatio n := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  exact inv_pos.mpr (abs_pos.mpr
    (((stdOrthonormalBasis ℝ E).toBasis.isUnit_det (Module.finBasis ℝ E)).ne_zero))

private theorem finBasis_addHaar_volume (n : ℕ) :
    (∀ s (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞),
      ∫⁻ y in s, f y ∂(Module.finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1)))).addHaar =
        ENNReal.ofReal (finBasisVolumeRatio n) * ∫⁻ y in s, f y) ∧
    (∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] s
        (f : EuclideanSpace ℝ (Fin (n + 1)) → F),
      ∫ y in s, f y ∂(Module.finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1)))).addHaar =
        finBasisVolumeRatio n • ∫ y in s, f y) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let b := Module.finBasis ℝ E; let o := stdOrthonormalBasis ℝ E; let d := o.toBasis.det b
  have habs : 0 < |d| := abs_pos.mpr ((o.toBasis.isUnit_det b).ne_zero)
  let c : ℝ≥0 := ⟨|d|⁻¹, inv_nonneg.mpr habs.le⟩
  have hvol : volume (parallelepiped b) = ENNReal.ofReal |d| := by
    rw [← o.addHaar_eq_volume, Measure.addHaar_parallelepiped]
  have hc_ofReal : (c : ℝ≥0∞) = ENNReal.ofReal (finBasisVolumeRatio n) :=
    (ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr habs.le)).symm
  have hnn : b.addHaar = c • (volume : Measure E) := by
    rw [Module.Basis.addHaar_eq_iff, smul_apply, ENNReal.smul_def, smul_eq_mul,
      Module.Basis.coe_parallelepiped, hvol, hc_ofReal, finBasisVolumeRatio,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr habs.le), inv_mul_cancel₀ habs.ne', ENNReal.ofReal_one]
  refine ⟨fun s f ↦ ?_, fun s f ↦ ?_⟩
  · rw [hnn, Measure.restrict_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
      hc_ofReal]
  · rw [hnn, Measure.restrict_smul, integral_smul_nnreal_measure]; rfl

private theorem borel_finBasis_addHaar_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (m₀ : MeasurableSpace E) (hB₀ : @BorelSpace E _ m₀)
    (m₁ : MeasurableSpace E) (hB₁ : @BorelSpace E _ m₁) :
    (∀ s (f : E → ℝ≥0∞),
      @lintegral E m₁ (@Measure.restrict E m₁ (@Module.Basis.addHaar _ E _ _ _ m₁ hB₁ b) s) f =
        @lintegral E m₀ (@Measure.restrict E m₀ (@Module.Basis.addHaar _ E _ _ _ m₀ hB₀ b) s) f) ∧
    (∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] s (f : E → F),
      @integral E F _ _ m₁
          (@Measure.restrict E m₁ (@Module.Basis.addHaar _ E _ _ _ m₁ hB₁ b) s) f =
        @integral E F _ _ m₀
          (@Measure.restrict E m₀ (@Module.Basis.addHaar _ E _ _ _ m₀ hB₀ b) s) f) := by
  obtain rfl : m₁ = m₀ := (@BorelSpace.measurable_eq E _ m₁ hB₁).trans
    (@BorelSpace.measurable_eq E _ m₀ hB₀).symm
  exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Borel--Cantelli extraction: if nonnegative integrable functions `d k` satisfy `∫ d k → 0`, then
there is a strictly increasing subsequence `k m` along which `d (k m) x → 0` for `μ`-a.e. `x`. -/
theorem exists_subseq_tendsto_ae_of_tendsto_integral_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {d : ℕ → α → ℝ} (hd0 : ∀ k x, 0 ≤ d k x) (hdi : ∀ k, Integrable (d k) μ)
    (hlim : Tendsto (fun k ↦ ∫ x, d k x ∂μ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ, Tendsto (fun m ↦ d (φ m) x) atTop (𝓝 0) := by
  have hstep : ∀ (N m : ℕ), ∃ k > N, ∫ x, d k x ∂μ < (1 / 2 : ℝ) ^ m := fun N m ↦ by
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hlim) ((1 / 2 : ℝ) ^ m) (by positivity)
    refine ⟨max K (N + 1), Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_right _ _), ?_⟩
    have h1 := hK (max K (N + 1)) (le_max_left _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (hd0 _))] at h1
  let chooseSeq : ℕ → ℕ := Nat.rec (hstep 0 0).choose (fun m prev ↦ (hstep prev (m + 1)).choose)
  have hmono : StrictMono chooseSeq := strictMono_nat_of_lt_succ fun m ↦
    (hstep (chooseSeq m) (m + 1)).choose_spec.1
  have hbound : ∀ m, ∫ x, d (chooseSeq m) x ∂μ < (1 / 2 : ℝ) ^ m := fun m ↦ by
    cases m with
    | zero => exact (hstep 0 0).choose_spec.2
    | succ m => exact (hstep (chooseSeq m) (m + 1)).choose_spec.2
  refine ⟨chooseSeq, hmono, ?_⟩
  have hlint_lt : ∀ m, ∫⁻ x, ENNReal.ofReal (d (chooseSeq m) x) ∂μ ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := fun m ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hdi _) (ae_of_all _ (hd0 _))]
    exact ENNReal.ofReal_le_ofReal (hbound m).le
  have hmeas : ∀ m, AEMeasurable (fun x ↦ ENNReal.ofReal (d (chooseSeq m) x)) μ := fun m ↦
    (hdi _).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have htsum_ne_top : ∫⁻ x, ∑' m, ENNReal.ofReal (d (chooseSeq m) x) ∂μ ≠ ⊤ := by
    rw [lintegral_tsum hmeas]
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal 2) ENNReal.ofReal_ne_top <|
      (tsum_le_tsum hlint_lt).trans_eq ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (summable_geometric_of_lt_one (by positivity) (by norm_num)),
      tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas) htsum_ne_top] with x hx
  exact ((NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hx.ne)).congr fun m ↦
    Real.coe_toNNReal _ (hd0 _ x)).tendsto_atTop_zero

/-- On any finite-measure set `s`, convergence in `L^p` (`1 < p`) implies convergence in `L^1`
without requiring measurability of the integrands. -/
theorem tendsto_setLIntegral_of_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) (hfin : μ s < ⊤) {p : ℝ} (hp : 1 < p)
    {F : ℕ → α → ℝ≥0∞} (hF : Tendsto (fun k ↦ ∫⁻ y in s, (F k y) ^ p ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫⁻ y in s, F k y ∂μ) atTop (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [ENNReal.tendsto_nhds_zero]; intro δ hδ
  rcases eq_or_ne δ ⊤ with rfl | hδtop; · exact Eventually.of_forall fun _ ↦ le_top
  have hδpos : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδtop
  let εr : ℝ := δ.toReal / (2 * ((μ s).toReal + 1))
  have hεr : 0 < εr := div_pos hδpos (by positivity)
  let ε : ℝ≥0∞ := ENNReal.ofReal εr; let Cε : ℝ≥0∞ := ENNReal.ofReal (εr ^ (1 - p))
  have hpt : ∀ k y, F k y ≤ ε + Cε * (F k y) ^ p := fun k y ↦ by
    rcases le_or_gt (F k y) ε with hle | hgt
    · exact hle.trans le_self_add
    · refine le_add_of_nonneg_of_le bot_le ?_
      rcases eq_or_ne (F k y) ⊤ with htop | hntop
      · rw [htop, ENNReal.top_rpow_of_pos hp0, ENNReal.mul_top
          (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hεr _)).ne']
      · have ht : 0 < (F k y).toReal :=
          ENNReal.toReal_pos ((ENNReal.ofReal_pos.mpr hεr).trans hgt).ne' hntop
        have hε_le : εr ≤ (F k y).toReal := by
          have := ENNReal.toReal_mono hntop hgt.le; rwa [ENNReal.toReal_ofReal hεr.le] at this
        have hr : (F k y).toReal ≤ εr ^ (1 - p) * (F k y).toReal ^ p := by
          have h1 := mul_le_mul_of_nonneg_left
            (Real.one_le_rpow ((one_le_div hεr).mpr hε_le) (sub_pos.mpr hp).le) ht.le
          rwa [mul_one, Real.div_rpow ht.le hεr.le, ← mul_div_assoc,
            ← Real.rpow_one_add' ht.le (by linarith), add_sub_cancel, div_eq_mul_inv,
            ← Real.rpow_neg hεr.le, neg_sub, mul_comm] at h1
        have hconv := ENNReal.ofReal_le_ofReal hr
        rwa [ENNReal.ofReal_mul (Real.rpow_nonneg hεr.le _),
          ← ENNReal.ofReal_rpow_of_nonneg ht.le hp0.le, ENNReal.ofReal_toReal hntop] at hconv
  have hmul_lim : Tendsto (fun k ↦ Cε * ∫⁻ y in s, (F k y) ^ p ∂μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hF (Or.inr ENNReal.ofReal_ne_top)
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp hmul_lim) _
    (ENNReal.ofReal_pos.mpr (half_pos hδpos))] with k hk
  have hint : ∫⁻ y in s, F k y ∂μ ≤ ε * μ s + Cε * ∫⁻ y in s, (F k y) ^ p ∂μ := by
    refine (setLIntegral_mono' hs fun y _ ↦ hpt k y).trans_eq ?_
    rw [lintegral_add_left measurable_const, setLIntegral_const,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hεv : ε * μ s ≤ ENNReal.ofReal (δ.toReal / 2) := by
    rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_mul hεr.le]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [εr]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [ENNReal.toReal_nonneg (a := μ s)]
  refine (hint.trans (add_le_add hεv hk)).trans_eq ?_
  rw [← ENNReal.ofReal_add (half_pos hδpos).le (half_pos hδpos).le, add_halves,
    ENNReal.ofReal_toReal hδtop]

end HaarRatio

/-! ### 2. Standard-Basis Coordinate Metric, Covector, and Orthonormal Frame -/

section ChartMetric

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

local instance instManifoldTopAddOne_NeumannChart :
    IsManifold (𝓡∂ (n + 1)) ((∞ : ℕ∞ω) + 1) M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

private abbrev stdBasisVec (i : Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  EuclideanSpace.single i (1 : ℝ)

private def stdChartFrame (α : M) (i : Fin (n + 1)) (x : M) :
    TangentSpace (𝓡∂ (n + 1)) x :=
  (trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
    (TangentSpace (𝓡∂ (n + 1))) α).symmL ℝ x (stdBasisVec i)

private def stdGramMatrix (α : M) (x : M) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.gram ℝ fun i ↦ stdChartFrame (n := n) (M := M) α i x

private def stdInvGramMatrix (α : M) (x : M) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (stdGramMatrix (n := n) (M := M) α x)⁻¹

omit [RiemannianBundle fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x] in
private lemma stdChartFrame_eq_sum_chartLocalFrame (α x : M) (i : Fin (n + 1)) :
    stdChartFrame (n := n) (M := M) α i x =
      ∑ k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))),
        (Module.finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1)))).repr (stdBasisVec i) k •
          chartLocalFrame (I := 𝓡∂ (n + 1)) α k x := by
  have hrepr : stdBasisVec i = ∑ k,
      (Module.finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1)))).repr (stdBasisVec i) k •
        Module.finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1))) k :=
    ((Module.finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1)))).sum_repr (stdBasisVec i)).symm
  dsimp only [stdChartFrame]; conv_lhs => rw [hrepr]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, chartLocalFrame_eq_symmL]

omit [RiemannianBundle fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x] in
private lemma linearIndependent_stdChartFrame (α : M) {x : M}
    (hx : x ∈ (extChartAt (𝓡∂ (n + 1)) α).source) :
    LinearIndependent ℝ fun i : Fin (n + 1) ↦ stdChartFrame (n := n) (M := M) α i x := by
  let T := trivializationAt (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace (𝓡∂ (n + 1))) α
  have hxb : x ∈ T.baseSet := by
    simpa only [T, TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := 𝓡∂ (n + 1))]
      using hx
  have hli : LinearIndependent ℝ (fun i : Fin (n + 1) ↦ stdBasisVec i) := by
    have h := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.linearIndependent
    convert h using 1; funext i; simp [stdBasisVec, EuclideanSpace.basisFun_apply]
  have hinj : Function.Injective (T.symmL ℝ x) := fun u v huv ↦ by
    simpa only [T.continuousLinearMapAt_symmL hxb] using congrArg (T.continuousLinearMapAt ℝ x) huv
  exact hli.map' (T.symmL ℝ x).toLinearMap (LinearMap.ker_eq_bot.mpr hinj)

private lemma stdGramMatrix_det_pos (α : M) {x : M}
    (hx : x ∈ (extChartAt (𝓡∂ (n + 1)) α).source) :
    0 < (stdGramMatrix (n := n) (M := M) α x).det := by
  have hpd : (stdGramMatrix (n := n) (M := M) α x).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun c hc ↦ ?_
    · ext i j; simp [stdGramMatrix, Matrix.gram_apply, real_inner_comm]
    · have hsum : dotProduct (star c) ((stdGramMatrix (n := n) (M := M) α x).mulVec c) =
          ‖∑ i, c i • stdChartFrame (n := n) (M := M) α i x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        simp only [dotProduct, Matrix.mulVec, stdGramMatrix, Matrix.gram_apply, star_trivial,
          inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum]
      exact sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦
        hc (funext (Fintype.linearIndependent_iff.mp
          (linearIndependent_stdChartFrame α hx) c h0)))
  exact hpd.det_pos

private lemma stdInvGramMatrix_mul (α : M) {x : M}
    (hx : x ∈ (extChartAt (𝓡∂ (n + 1)) α).source) :
    stdInvGramMatrix (n := n) (M := M) α x * stdGramMatrix (n := n) (M := M) α x = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (stdGramMatrix_det_pos α hx).ne')

private lemma stdInvGramMatrix_transpose (α : M) (x : M) :
    (stdInvGramMatrix (n := n) (M := M) α x)ᵀ = stdInvGramMatrix (n := n) (M := M) α x := by
  dsimp only [stdInvGramMatrix]; rw [Matrix.transpose_nonsing_inv]
  congr 1; ext i j; simp [stdGramMatrix, Matrix.gram_apply, real_inner_comm]

/-- The coordinate covector (dual representation in `EuclideanSpace ℝ (Fin (n + 1))`) of a tangent
vector `v : TangentSpace (𝓡∂ (n + 1)) x` in the preferred chart at `α`: its `i`-th entry is the
Riemannian inner product of `v` with the `i`-th standard coordinate vector. -/
def chartCovec (α : M) (x : M) (v : TangentSpace (𝓡∂ (n + 1)) x) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun i ↦ inner ℝ v (stdChartFrame (n := n) (M := M) α i x)

@[simp] theorem chartCovec_apply (α x : M) (v : TangentSpace (𝓡∂ (n + 1)) x) (i : Fin (n + 1)) :
    chartCovec (n := n) (M := M) α x v i =
      inner ℝ v ((trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
        (TangentSpace (𝓡∂ (n + 1))) α).symmL ℝ x (EuclideanSpace.single i (1 : ℝ))) := by
  dsimp [chartCovec, stdChartFrame, stdBasisVec]

@[simp] theorem chartCovec_zero (α x : M) : chartCovec (n := n) (M := M) α x 0 = 0 := by
  ext i; simp [chartCovec_apply]

@[simp] theorem chartCovec_add (α x : M) (v w : TangentSpace (𝓡∂ (n + 1)) x) :
    chartCovec (n := n) (M := M) α x (v + w) =
      chartCovec (n := n) (M := M) α x v + chartCovec (n := n) (M := M) α x w := by
  ext i; simp [chartCovec_apply, inner_add_left]

@[simp] theorem chartCovec_sub (α x : M) (v w : TangentSpace (𝓡∂ (n + 1)) x) :
    chartCovec (n := n) (M := M) α x (v - w) =
      chartCovec (n := n) (M := M) α x v - chartCovec (n := n) (M := M) α x w := by
  ext i; simp [chartCovec_apply, inner_sub_left]

@[simp] theorem chartCovec_smul (α x : M) (c : ℝ) (v : TangentSpace (𝓡∂ (n + 1)) x) :
    chartCovec (n := n) (M := M) α x (c • v) = c • chartCovec (n := n) (M := M) α x v := by
  ext i; simp [chartCovec_apply, real_inner_smul_left]

/-- Pairing `chartCovec α x v` with any vector `w` in `EuclideanSpace` equals the Riemannian inner
product of `v` with the pushed-forward vector `T.symmL ℝ x w`. -/
theorem inner_chartCovec_eq (α x : M) (v : TangentSpace (𝓡∂ (n + 1)) x)
    (w : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪chartCovec (n := n) (M := M) α x v, w⟫_ℝ =
      inner ℝ v ((trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
        (TangentSpace (𝓡∂ (n + 1))) α).symmL ℝ x w) := by
  have hw : w = ∑ i : Fin (n + 1), w i • stdBasisVec i := by
    ext j; simp [stdBasisVec, Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hw, map_sum, inner_sum]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, real_inner_smul_right, star_trivial, chartCovec_apply]

omit [RiemannianBundle fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x] in
private lemma mvfderiv_extChartAt_symmL (α : M) {x : M}
    (hx : x ∈ (extChartAt (𝓡∂ (n + 1)) α).source) (w : EuclideanSpace ℝ (Fin (n + 1))) :
    mvfderiv (𝓡∂ (n + 1)) (extChartAt (𝓡∂ (n + 1)) α) x
      ((trivializationAt (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace (𝓡∂ (n + 1))) α).symmL
        ℝ x w) = w := by
  have hxs : x ∈ (chartAt (EuclideanHalfSpace (n + 1)) α).source := by
    rwa [← extChartAt_source (I := 𝓡∂ (n + 1))]
  have hxb : x ∈ (trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
      (TangentSpace (𝓡∂ (n + 1))) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hxs
  rw [mvfderiv_apply_eq_mfderiv_apply]
  exact (congrArg (fun L : TangentSpace (𝓡∂ (n + 1)) x →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) ↦
      L ((trivializationAt (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace (𝓡∂ (n + 1))) α).symmL
        ℝ x w)) (TangentBundle.continuousLinearMapAt_trivializationAt hxs).symm).trans
    ((trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
      (TangentSpace (𝓡∂ (n + 1))) α).continuousLinearMapAt_symmL hxb w)

/-- Coordinate representation of `mgradient`: if `f =ᶠ[𝓝 x] F ∘ extChartAt (𝓡∂ (n + 1)) α` at a
point `x` in the chart source (interior or boundary) and `F` is differentiable at `φ x`, then
`chartCovec α x (mgradient (𝓡∂ (n + 1)) f x) = ∇ F (φ x)`. -/
theorem chartCovec_mgradient_eq_gradient (α : M) {x : M}
    (hx : x ∈ (extChartAt (𝓡∂ (n + 1)) α).source)
    {f : M → ℝ} {F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hF : DifferentiableAt ℝ F (extChartAt (𝓡∂ (n + 1)) α x))
    (heq : f =ᶠ[𝓝 x] F ∘ extChartAt (𝓡∂ (n + 1)) α) :
    chartCovec (n := n) (M := M) α x (mgradient (𝓡∂ (n + 1)) f x) =
      ∇ F (extChartAt (𝓡∂ (n + 1)) α x) := by
  have hxs : x ∈ (chartAt (EuclideanHalfSpace (n + 1)) α).source := by
    rwa [← extChartAt_source (I := 𝓡∂ (n + 1))]
  have hφd : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (extChartAt (𝓡∂ (n + 1)) α) x :=
    (contMDiffAt_extChartAt' (I := 𝓡∂ (n + 1)) (n := 1) hxs).mdifferentiableAt one_ne_zero
  have hgr : fderiv ℝ F (extChartAt (𝓡∂ (n + 1)) α x) =
      innerSL ℝ (∇ F (extChartAt (𝓡∂ (n + 1)) α x)) :=
    (hasGradientAt_iff_hasFDerivAt.mp hF.hasGradientAt).fderiv
  ext i
  rw [chartCovec_apply, inner_mgradient, heq.mvfderiv_eq,
    mvfderiv_comp_apply_of_differentiableAt hF hφd, mvfderiv_extChartAt_symmL α hx,
    hgr, innerSL_apply_apply, EuclideanSpace.inner_single_right]
  simp

/-- The standard-basis inverse metric operator `G(y) : E →L[ℝ] E` in the preferred chart at `α`,
satisfying `inner ℝ v w = ⟪G (φ x) (chartCovec α x v), chartCovec α x w⟫_ℝ`. -/
def chartMetricOp (α : M) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
    stdInvGramMatrix (n := n) (M := M) α ((extChartAt (𝓡∂ (n + 1)) α).symm y) i j •
      (innerSL ℝ (stdBasisVec j)).smulRight (stdBasisVec i)

private lemma chartMetricOp_apply (α : M) (y ξ : EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin (n + 1)) :
    chartMetricOp (n := n) (M := M) α y ξ i =
      ∑ j : Fin (n + 1),
        stdInvGramMatrix (n := n) (M := M) α ((extChartAt (𝓡∂ (n + 1)) α).symm y) i j * ξ j := by
  dsimp only [chartMetricOp]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    stdBasisVec, EuclideanSpace.inner_single_left, PiLp.ofLp_single, Pi.single_apply,
    starRingEnd_apply, star_one, one_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_ite_eq]; simp

/-- `chartMetricOp α y` is symmetric as a linear operator on `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem chartMetricOp_isSymmetric (α : M) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    (chartMetricOp (n := n) (M := M) α y).toLinearMap.IsSymmetric := by
  intro ξ η
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, ContinuousLinearMap.coe_coe, chartMetricOp_apply,
    star_trivial, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hsym := congrFun (congrFun (stdInvGramMatrix_transpose (n := n) (M := M) α
    ((extChartAt (𝓡∂ (n + 1)) α).symm y)) i) j
  simp only [Matrix.transpose_apply] at hsym; rw [hsym]; ring

private lemma chartCovec_symmL_chartMetricOp (α : M) {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : y ∈ (extChartAt (𝓡∂ (n + 1)) α).target) (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    chartCovec (n := n) (M := M) α ((extChartAt (𝓡∂ (n + 1)) α).symm y)
      ((trivializationAt (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace (𝓡∂ (n + 1))) α).symmL ℝ
        ((extChartAt (𝓡∂ (n + 1)) α).symm y) (chartMetricOp (n := n) (M := M) α y ξ)) = ξ := by
  let x := (extChartAt (𝓡∂ (n + 1)) α).symm y
  let T := trivializationAt (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace (𝓡∂ (n + 1))) α
  have hxs : x ∈ (extChartAt (𝓡∂ (n + 1)) α).source := (extChartAt (𝓡∂ (n + 1)) α).map_target hy
  ext j; rw [chartCovec_apply]
  set η := chartMetricOp (n := n) (M := M) α y ξ
  have hη : η = ∑ i : Fin (n + 1), η i • stdBasisVec i := by
    ext k; simp [stdBasisVec, Finset.sum_apply, Pi.single_apply]
  change inner ℝ (T.symmL ℝ x η) (stdChartFrame (n := n) (M := M) α j x) = ξ j
  conv_lhs => rw [hη, map_sum, sum_inner]
  have h1 : ∀ i, η i = ∑ k, stdInvGramMatrix (n := n) (M := M) α x k i * ξ k := fun i ↦ by
    simp only [η, chartMetricOp_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsym := congrFun (congrFun (stdInvGramMatrix_transpose (n := n) (M := M) α x) k) i
    simp only [Matrix.transpose_apply] at hsym; rw [hsym]
  have h2 := fun k ↦ congrFun (congrFun (stdInvGramMatrix_mul (n := n) (M := M) α hxs) k) j
  simp only [Matrix.mul_apply, Matrix.one_apply] at h2
  calc ∑ i, inner ℝ (T.symmL ℝ x (η i • stdBasisVec i)) (stdChartFrame (n := n) (M := M) α j x)
      = ∑ i, η i * stdGramMatrix (n := n) (M := M) α x i j :=
        Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, real_inner_smul_left]; rfl
    _ = ∑ k, ξ k * (∑ i, stdInvGramMatrix (n := n) (M := M) α x k i *
          stdGramMatrix (n := n) (M := M) α x i j) := by
        simp_rw [h1, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ k, ξ k * (if k = j then 1 else 0) := Finset.sum_congr rfl fun k _ ↦ by rw [h2 k]
    _ = ξ j := by simp

/-- Reconstructing any tangent vector `v` from its coordinate covector via `chartMetricOp`. -/
theorem symmL_chartMetricOp_chartCovec (α : M) {x : M}
    (hx : x ∈ (extChartAt (𝓡∂ (n + 1)) α).source) (v : TangentSpace (𝓡∂ (n + 1)) x) :
    (trivializationAt (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace (𝓡∂ (n + 1))) α).symmL ℝ x
        (chartMetricOp (n := n) (M := M) α (extChartAt (𝓡∂ (n + 1)) α x)
          (chartCovec (n := n) (M := M) α x v)) =
      v := by
  let T := trivializationAt (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace (𝓡∂ (n + 1))) α
  have hxb : x ∈ T.baseSet := by
    simpa only [T, TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := 𝓡∂ (n + 1))]
      using hx
  let b := T.basisAt (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis hxb
  refine InnerProductSpace.ext_inner_right_basis b fun j ↦ ?_
  have hbj : b j = stdChartFrame (n := n) (M := M) α j x := by
    simp [b, T, stdChartFrame, stdBasisVec, TauCeti.Manifold.basisAt_apply]
  rw [hbj]
  have hcov := chartCovec_symmL_chartMetricOp (n := n) (M := M) α
    ((extChartAt (𝓡∂ (n + 1)) α).map_source hx) (chartCovec (n := n) (M := M) α x v)
  rw [(extChartAt (𝓡∂ (n + 1)) α).left_inv hx] at hcov
  simpa only [chartCovec_apply, stdChartFrame, stdBasisVec] using
    congrArg (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦ ξ j) hcov

/-- Riemannian inner product in terms of `chartMetricOp` and `chartCovec`. -/
theorem inner_eq_chartMetricOp (α : M) {x : M}
    (hx : x ∈ (extChartAt (𝓡∂ (n + 1)) α).source) (v w : TangentSpace (𝓡∂ (n + 1)) x) :
    inner ℝ v w =
      ⟪chartMetricOp (n := n) (M := M) α (extChartAt (𝓡∂ (n + 1)) α x)
          (chartCovec (n := n) (M := M) α x v),
        chartCovec (n := n) (M := M) α x w⟫_ℝ := by
  symm
  rw [real_inner_comm, inner_chartCovec_eq, symmL_chartMetricOp_chartCovec α hx v, real_inner_comm]

/-- `p`-Laplace vector pairing in coordinates via `metricPLaplaceVec` and `chartMetricOp`. -/
theorem inner_pLaplaceVec_eq_metricPLaplaceVec (α : M) {x : M}
    (hx : x ∈ (extChartAt (𝓡∂ (n + 1)) α).source) (p : ℝ)
    (v w : TangentSpace (𝓡∂ (n + 1)) x) :
    inner ℝ (TauCeti.PDE.pLaplaceVec p v) w =
      ⟪TauCeti.PDE.metricPLaplaceVec p
          (chartMetricOp (n := n) (M := M) α (extChartAt (𝓡∂ (n + 1)) α x))
          (chartCovec (n := n) (M := M) α x v),
        chartCovec (n := n) (M := M) α x w⟫_ℝ := by
  have hnorm_sq : ‖v‖ ^ 2 =
      ⟪chartMetricOp (n := n) (M := M) α (extChartAt (𝓡∂ (n + 1)) α x)
          (chartCovec (n := n) (M := M) α x v),
        chartCovec (n := n) (M := M) α x v⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_chartMetricOp α hx v v]
  have hrpow : ‖v‖ ^ (p - 2) =
      ⟪chartMetricOp (n := n) (M := M) α (extChartAt (𝓡∂ (n + 1)) α x)
          (chartCovec (n := n) (M := M) α x v),
        chartCovec (n := n) (M := M) α x v⟫_ℝ ^ ((p - 2) / 2) := by
    rw [← hnorm_sq, ← Real.rpow_natCast ‖v‖ 2, ← Real.rpow_mul (norm_nonneg v)]; congr 1; ring
  rw [TauCeti.PDE.pLaplaceVec_def, TauCeti.PDE.metricPLaplaceVec_def,
    real_inner_smul_left, real_inner_smul_left, inner_eq_chartMetricOp α hx v w, hrpow]

section SmoothChartMetric

variable [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
  (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

local instance instContRiem1_NeumannChart :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓡∂ (n + 1)) (n := ∞) (F := EuclideanSpace ℝ (Fin (n + 1)))
    (V := fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)

omit [RiemannianBundle fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x] in
private lemma contMDiffOn_stdChartFrame (α : M) (i : Fin (n + 1)) :
    ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
      (fun x ↦ (⟨x, stdChartFrame (n := n) (M := M) α i x⟩ : TangentBundle (𝓡∂ (n + 1)) M))
      (extChartAt (𝓡∂ (n + 1)) α).source := by
  have hbase : (trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
      (TangentSpace (𝓡∂ (n + 1))) α).baseSet = (extChartAt (𝓡∂ (n + 1)) α).source := by
    rw [TangentBundle.trivializationAt_baseSet, extChartAt_source]
  have hsum : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
      (fun x ↦ (⟨x, ∑ k, (Module.finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1)))).repr
        (stdBasisVec i) k • chartLocalFrame (I := 𝓡∂ (n + 1)) α k x⟩ :
        TangentBundle (𝓡∂ (n + 1)) M))
      (extChartAt (𝓡∂ (n + 1)) α).source := by
    refine ContMDiffOn.sum_section fun k _ ↦ ContMDiffOn.smul_section contMDiffOn_const ?_
    have h := contMDiffOn_chartLocalFrame (I := 𝓡∂ (n + 1)) (n := (∞ : ℕ∞ω)) (M := M) α k
    rwa [hbase] at h
  exact hsum.congr fun x _ ↦ congrArg (TotalSpace.mk' _ x)
    (stdChartFrame_eq_sum_chartLocalFrame α x i)

private lemma contMDiffOn_stdGramMatrix_entry (α : M) (i j : Fin (n + 1)) :
    ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun x ↦ stdGramMatrix (n := n) (M := M) α x i j)
      (extChartAt (𝓡∂ (n + 1)) α).source :=
  ContMDiffOn.inner_bundle (IB := 𝓡∂ (n + 1)) (n := (∞ : ℕ∞ω))
    (F := EuclideanSpace ℝ (Fin (n + 1))) (E := fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)
    (contMDiffOn_stdChartFrame α i) (contMDiffOn_stdChartFrame α j)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x] in
private lemma contMDiffOn_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : M → Matrix ι ι ℝ} {s : Set M}
    (hA : ∀ i j, ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun x ↦ A x i j) s) :
    ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun x ↦ (A x).det) s := by
  have hexp : (fun x ↦ (A x).det) =
      fun x ↦ ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A x (σ i) i := by
    funext x; rw [Matrix.det_apply]; simp [Units.smul_def]
  rw [hexp]
  exact contMDiffOn_finsetSum fun σ _ ↦
    ContMDiffOn.mul contMDiffOn_const (contMDiffOn_finsetProd fun i _ ↦ hA (σ i) i)

private lemma contMDiffOn_stdInvGramMatrix_entry (α : M) (i j : Fin (n + 1)) :
    ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun x ↦ stdInvGramMatrix (n := n) (M := M) α x i j)
      (extChartAt (𝓡∂ (n + 1)) α).source := by
  have hdet := contMDiffOn_matrix_det (contMDiffOn_stdGramMatrix_entry (n := n) (M := M) α)
  have hadj : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) ∞
      (fun x ↦ (stdGramMatrix (n := n) (M := M) α x).adjugate i j)
      (extChartAt (𝓡∂ (n + 1)) α).source := by
    have hexp : (fun x ↦ (stdGramMatrix (n := n) (M := M) α x).adjugate i j) =
        fun x ↦ ((stdGramMatrix (n := n) (M := M) α x).updateRow j (Pi.single i (1 : ℝ))).det := by
      funext x; exact Matrix.adjugate_apply _ _ _
    rw [hexp]; refine contMDiffOn_matrix_det fun k l ↦ ?_
    by_cases hkj : k = j
    · subst k; simp only [Matrix.updateRow_self]; exact contMDiffOn_const
    · simp only [Matrix.updateRow_apply, hkj, ite_false]
      exact contMDiffOn_stdGramMatrix_entry α k l
  refine (ContMDiffOn.mul (hdet.inv₀ fun x hx ↦ (stdGramMatrix_det_pos α hx).ne') hadj).congr
    fun x _ ↦ ?_
  dsimp only [stdInvGramMatrix]; rw [Matrix.inv_def]
  simp only [Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv, Pi.mul_apply]

/-- `chartMetricOp α` is `C^∞` on the extended chart target. -/
theorem contDiffOn_chartMetricOp (α : M) :
    ContDiffOn ℝ ∞ (chartMetricOp (n := n) (M := M) α) (extChartAt (𝓡∂ (n + 1)) α).target :=
  ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
    (contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_stdInvGramMatrix_entry (n := n) (M := M) α i j).comp
        (contMDiffOn_extChartAt_symm (I := 𝓡∂ (n + 1)) α)
        (extChartAt (𝓡∂ (n + 1)) α).mapsTo_symm)).smul contDiffOn_const

/-- The coordinate volume density `y ↦ chartVolumeDensity α (φ.symm y)` is `C^∞` on the chart
target. -/
theorem contDiffOn_chartVolumeDensity_comp_symm (α : M) :
    ContDiffOn ℝ ∞ (fun y ↦ TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) α
        ((extChartAt (𝓡∂ (n + 1)) α).symm y))
      (extChartAt (𝓡∂ (n + 1)) α).target := by
  have hbase : (trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
      (TangentSpace (𝓡∂ (n + 1))) α).baseSet = (extChartAt (𝓡∂ (n + 1)) α).source := by
    rw [TangentBundle.trivializationAt_baseSet, extChartAt_source]
  have hmd := TauCeti.contMDiffOn_chartVolumeDensity (I := 𝓡∂ (n + 1)) (n := (∞ : ℕ∞ω)) (M := M) α
  rw [hbase] at hmd
  exact contMDiffOn_iff_contDiffOn.mp
    (hmd.comp (contMDiffOn_extChartAt_symm (I := 𝓡∂ (n + 1)) α)
      (extChartAt (𝓡∂ (n + 1)) α).mapsTo_symm)

/-- Uniform positivity of `chartVolumeDensity` and uniform ellipticity of `chartMetricOp` on any
compact subset of the chart target. -/
theorem exists_uniformBounds_chartMetric (α : M) {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡∂ (n + 1)) α).target) :
    ∃ (m_ρ M_ρ m_G M_G : ℝ), 0 < m_ρ ∧ m_ρ ≤ M_ρ ∧ 0 < m_G ∧ m_G ≤ M_G ∧
      (∀ y ∈ K, m_ρ ≤ TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) α
          ((extChartAt (𝓡∂ (n + 1)) α).symm y) ∧
        TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) α
          ((extChartAt (𝓡∂ (n + 1)) α).symm y) ≤ M_ρ) ∧
      (∀ y ∈ K, ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)),
        m_G * ‖ξ‖ ^ 2 ≤ ⟪chartMetricOp (n := n) (M := M) α y ξ, ξ⟫_ℝ ∧
          ⟪chartMetricOp (n := n) (M := M) α y ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let ρ : E → ℝ := fun y ↦
    TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) α ((extChartAt (𝓡∂ (n + 1)) α).symm y)
  let G : E → (E →L[ℝ] E) := chartMetricOp (n := n) (M := M) α
  let q : E × E → ℝ := fun p ↦ ⟪G p.1 p.2, p.2⟫_ℝ
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, 1, 1, 1, one_pos, le_rfl, one_pos, le_rfl,
      fun _ hy ↦ False.elim hy, fun _ hy _ ↦ False.elim hy⟩
  have hρc : ContinuousOn ρ K :=
    (contDiffOn_chartVolumeDensity_comp_symm (n := n) (M := M) α).continuousOn.mono hKt
  obtain ⟨y_min, hy_min, hρ_min⟩ := hK.exists_isMinOn hKne hρc
  obtain ⟨y_max, hy_max, hρ_max⟩ := hK.exists_isMaxOn hKne hρc
  have hmρ : 0 < ρ y_min := TauCeti.chartVolumeDensity_pos α <| by
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := 𝓡∂ (n + 1))]
    exact (extChartAt (𝓡∂ (n + 1)) α).map_target (hKt hy_min)
  let S : Set E := sphere (0 : E) 1
  have hSne : S.Nonempty := ⟨stdBasisVec 0, mem_sphere_zero_iff_norm.mpr <| by
    rw [show stdBasisVec 0 = PiLp.single 2 (0 : Fin (n + 1)) (1 : ℝ) from rfl, PiLp.norm_single]
    exact norm_one⟩
  have hGc : ContinuousOn (fun p : E × E ↦ G p.1) (K ×ˢ S) :=
    ((contDiffOn_chartMetricOp (n := n) (M := M) α).continuousOn.mono hKt).comp
      continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  have hq_cont : ContinuousOn q (K ×ˢ S) :=
    (hGc.clm_apply continuous_snd.continuousOn).inner continuous_snd.continuousOn
  obtain ⟨⟨y₁, ξ₁⟩, ⟨hy₁, hξ₁⟩, hq_min⟩ :=
    (hK.prod (isCompact_sphere (0 : E) 1)).exists_isMinOn (hKne.prod hSne) hq_cont
  obtain ⟨⟨y₂, ξ₂⟩, ⟨hy₂, hξ₂⟩, hq_max⟩ :=
    (hK.prod (isCompact_sphere (0 : E) 1)).exists_isMaxOn (hKne.prod hSne) hq_cont
  have hmG : 0 < q (y₁, ξ₁) := by
    let φ := extChartAt (𝓡∂ (n + 1)) α
    let w : TangentSpace (𝓡∂ (n + 1)) (φ.symm y₁) :=
      (trivializationAt E (TangentSpace (𝓡∂ (n + 1))) α).symmL ℝ (φ.symm y₁) (G y₁ ξ₁)
    have hcov_w : chartCovec (n := n) (M := M) α (φ.symm y₁) w = ξ₁ :=
      chartCovec_symmL_chartMetricOp (n := n) (M := M) α (hKt hy₁) ξ₁
    have hw_ne : w ≠ 0 := fun hw0 ↦ by
      have h1 : ‖ξ₁‖ = 1 := mem_sphere_zero_iff_norm.mp hξ₁
      rw [← hcov_w, hw0, chartCovec_zero, norm_zero] at h1; exact zero_ne_one h1
    have heq : q (y₁, ξ₁) = ‖w‖ ^ 2 := by
      dsimp only [q, G]
      rw [← real_inner_self_eq_norm_sq, inner_eq_chartMetricOp α (φ.map_target (hKt hy₁)) w w,
        φ.right_inv (hKt hy₁), hcov_w]
    rw [heq]; exact sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  refine ⟨ρ y_min, ρ y_max, q (y₁, ξ₁), q (y₂, ξ₂), hmρ, hρ_min hy_max, hmG, hq_min ⟨hy₂, hξ₂⟩,
    fun y hy ↦ ⟨hρ_min hy, hρ_max hy⟩, fun y hy ξ ↦ ?_⟩
  change q (y₁, ξ₁) * ‖ξ‖ ^ 2 ≤ ⟪G y ξ, ξ⟫_ℝ ∧ ⟪G y ξ, ξ⟫_ℝ ≤ q (y₂, ξ₂) * ‖ξ‖ ^ 2
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [map_zero]
  · have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hunit : (‖ξ‖⁻¹ • ξ) ∈ S := mem_sphere_zero_iff_norm.mpr <| by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hscal : q (y, ‖ξ‖⁻¹ • ξ) * ‖ξ‖ ^ 2 = ⟪G y ξ, ξ⟫_ℝ := by
      dsimp only [q]
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]
      have hmul : ∀ a b : ℝ, a ≠ 0 → a⁻¹ * (a⁻¹ * b) * a ^ 2 = b := fun a b ha ↦ by
        field_simp [ha]
      exact hmul ‖ξ‖ ⟪G y ξ, ξ⟫_ℝ hpos.ne'
    have hlo : q (y₁, ξ₁) ≤ q (y, ‖ξ‖⁻¹ • ξ) := hq_min ⟨hy, hunit⟩
    have hhi : q (y, ‖ξ‖⁻¹ • ξ) ≤ q (y₂, ξ₂) := hq_max ⟨hy, hunit⟩
    exact ⟨(mul_le_mul_of_nonneg_right hlo (sq_nonneg ‖ξ‖)).trans_eq hscal,
      hscal.symm.trans_le (mul_le_mul_of_nonneg_right hhi (sq_nonneg ‖ξ‖))⟩

/-- Smooth local Gram--Schmidt orthonormal frame on `(extChartAt (𝓡∂ (n + 1)) α).source`. -/
theorem exists_smooth_orthonormal_frame (α : M) :
    ∃ O : Fin (n + 1) → (x : M) → TangentSpace (𝓡∂ (n + 1)) x,
      (∀ i, ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
        (fun x ↦ (⟨x, O i x⟩ : TangentBundle (𝓡∂ (n + 1)) M))
        (extChartAt (𝓡∂ (n + 1)) α).source) ∧
      (∀ x ∈ (extChartAt (𝓡∂ (n + 1)) α).source,
        ∀ i j : Fin (n + 1), inner ℝ (O i x) (O j x) = if i = j then 1 else 0) := by
  let φ := extChartAt (𝓡∂ (n + 1)) α
  have hgs : ∀ k (hk : k ≤ n + 1), ∃ (O : Fin k → (x : M) → TangentSpace (𝓡∂ (n + 1)) x),
      (∀ i, ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
        (fun x ↦ (⟨x, O i x⟩ : TangentBundle (𝓡∂ (n + 1)) M)) φ.source) ∧
      (∀ x ∈ φ.source, ∀ i j : Fin k, inner ℝ (O i x) (O j x) = if i = j then 1 else 0) ∧
      (∀ x ∈ φ.source, ∀ i : Fin k, O i x ∈ Submodule.span ℝ (Set.range fun j : Fin k ↦
        stdChartFrame (n := n) (M := M) α ⟨j.1, lt_of_lt_of_le j.2 hk⟩ x)) := by
    intro k hk; induction k with
    | zero => exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun _ _ i ↦ Fin.elim0 i,
        fun _ _ i ↦ Fin.elim0 i⟩
    | succ k ih =>
      obtain ⟨O, hOcd, hOorth, hOspan⟩ := ih (Nat.le_of_succ_le hk)
      let ek : (x : M) → TangentSpace (𝓡∂ (n + 1)) x := stdChartFrame (n := n) (M := M) α ⟨k, hk⟩
      let w : (x : M) → TangentSpace (𝓡∂ (n + 1)) x := fun x ↦
        ek x - ∑ j : Fin k, inner ℝ (ek x) (O j x) • O j x
      have hw_ne : ∀ x ∈ φ.source, w x ≠ 0 := fun x hx hw0 ↦ by
        have hmem : ek x ∈ Submodule.span ℝ (Set.range fun j : Fin k ↦
            stdChartFrame (n := n) (M := M) α ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩ x) :=
          (sub_eq_zero.mp hw0) ▸ Submodule.sum_mem _ fun j _ ↦
            Submodule.smul_mem _ _ (hOspan x hx j)
        refine (linearIndependent_iff_notMem_span.mp
          (linearIndependent_stdChartFrame (n := n) (M := M) α hx)) ⟨k, hk⟩
          (Submodule.span_mono ?_ hmem)
        rintro _ ⟨j, rfl⟩
        exact ⟨⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩,
          by simp [Fin.ext_iff, Nat.ne_of_lt j.2], rfl⟩
      have hw_cd : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
          (fun x ↦ (⟨x, w x⟩ : TangentBundle (𝓡∂ (n + 1)) M)) φ.source :=
        (contMDiffOn_stdChartFrame (n := n) (M := M) α ⟨k, hk⟩).sub_section
          (ContMDiffOn.sum_section fun j _ ↦ (ContMDiffOn.inner_bundle (IB := 𝓡∂ (n + 1))
            (n := (∞ : ℕ∞ω)) (F := EuclideanSpace ℝ (Fin (n + 1)))
            (E := fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)
            (contMDiffOn_stdChartFrame (n := n) (M := M) α ⟨k, hk⟩) (hOcd j)).smul_section (hOcd j))
      have hnorm_cd : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun x ↦ (‖w x‖)⁻¹) φ.source := by
        have hsq := ContMDiffOn.inner_bundle (IB := 𝓡∂ (n + 1)) (n := (∞ : ℕ∞ω))
          (F := EuclideanSpace ℝ (Fin (n + 1))) (E := fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)
          hw_cd hw_cd
        have hrt : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun x ↦ Real.sqrt (inner ℝ (w x) (w x)))
            φ.source := fun x hx ↦ (Real.contDiffAt_sqrt (by
              rw [real_inner_self_eq_norm_sq]
              exact (sq_pos_of_pos (norm_pos_iff.mpr (hw_ne x hx))).ne')
              ).contMDiffAt.comp_contMDiffWithinAt x (hsq x hx)
        exact (hrt.inv₀ fun x hx ↦ by
          rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
          exact (norm_pos_iff.mpr (hw_ne x hx)).ne').congr fun x _ ↦ by
            rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
      let ok : (x : M) → TangentSpace (𝓡∂ (n + 1)) x := fun x ↦ (‖w x‖)⁻¹ • w x
      let O' : Fin (k + 1) → (x : M) → TangentSpace (𝓡∂ (n + 1)) x := Fin.snoc O ok
      refine ⟨O', fun i ↦ ?_, fun x hx i j ↦ ?_, fun x hx i ↦ ?_⟩
      · refine Fin.lastCases ?_ (fun j ↦ by simpa only [O', Fin.snoc_castSucc] using hOcd j) i
        simp only [O', Fin.snoc_last]; exact (hnorm_cd.smul_section hw_cd).congr fun _ _ ↦ rfl
      · have hw_orth : ∀ j : Fin k, inner ℝ (w x) (O j x) = 0 := fun j ↦ by
          simp only [w, inner_sub_left, sum_inner, real_inner_smul_left, hOorth x hx,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
        have hok_norm : inner ℝ (ok x) (ok x) = 1 := by
          dsimp only [ok]
          rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
          have hpos := (norm_pos_iff.mpr (hw_ne x hx)).ne'; field_simp [hpos]
        refine Fin.lastCases
          (Fin.lastCases (by simp only [O', Fin.snoc_last, ite_true]; exact hok_norm)
            (fun j' ↦ by simp only [O', Fin.snoc_last, Fin.snoc_castSucc, ok, real_inner_smul_left,
              hw_orth j', mul_zero, (Fin.castSucc_lt_last j').ne', ite_false]) j)
          (fun i' ↦ Fin.lastCases (by
              simp only [O', Fin.snoc_last, Fin.snoc_castSucc, ok, real_inner_smul_right,
                (Fin.castSucc_lt_last i').ne, ite_false]
              rw [real_inner_comm, hw_orth i', mul_zero])
            (fun j' ↦ by
              simpa only [O', Fin.snoc_castSucc, Fin.castSucc_inj] using hOorth x hx i' j') j) i
      · refine Fin.lastCases ?_ (fun i' ↦ by
          simp only [O', Fin.snoc_castSucc]
          exact Submodule.span_mono (by rintro _ ⟨m, rfl⟩; exact ⟨m.castSucc, rfl⟩)
            (hOspan x hx i')) i
        simp only [O', Fin.snoc_last, ok]
        refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨Fin.last k, rfl⟩)
          (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
            (Submodule.span_mono (by rintro _ ⟨m, rfl⟩; exact ⟨m.castSucc, rfl⟩) (hOspan x hx j))))
  obtain ⟨O, hOcd, hOorth, -⟩ := hgs (n + 1) le_rfl; exact ⟨O, hOcd, hOorth⟩

/-- Smooth local orthonormal representation `‖v‖ = ‖L (φ x) (chartCovec α x v)‖` (singularity-free
at `v = 0`) on `(extChartAt (𝓡∂ (n + 1)) α).target`. -/
theorem exists_smooth_orthonormal_norm_rep (α : M) :
    ∃ L : EuclideanSpace ℝ (Fin (n + 1)) →
        (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))),
      ContDiffOn ℝ ∞ L (extChartAt (𝓡∂ (n + 1)) α).target ∧
      ∀ {x : M}, x ∈ (extChartAt (𝓡∂ (n + 1)) α).source →
        ∀ v : TangentSpace (𝓡∂ (n + 1)) x,
          ‖v‖ = ‖L (extChartAt (𝓡∂ (n + 1)) α x) (chartCovec (n := n) (M := M) α x v)‖ := by
  let φ := extChartAt (𝓡∂ (n + 1)) α
  let T := trivializationAt (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace (𝓡∂ (n + 1))) α
  obtain ⟨O, hOcd, hOorth⟩ := exists_smooth_orthonormal_frame (n := n) (M := M) α
  let b : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun i y ↦ T.continuousLinearMapAt ℝ (φ.symm y) (O i (φ.symm y))
  have hb_cd : ∀ i : Fin (n + 1), ContDiffOn ℝ ∞ (b i) φ.target := fun i ↦ by
    have htriv : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
        (fun x ↦ (T ⟨x, O i x⟩).2) φ.source := by
      have hbase : T.baseSet = φ.source := by
        rw [TangentBundle.trivializationAt_baseSet, extChartAt_source]
      have h1 := (T.contMDiffOn_section_iff (IB := 𝓡∂ (n + 1)) (n := (∞ : ℕ∞ω))
        (s := fun x ↦ O i x) T.open_baseSet (by simp)).mp (hbase ▸ hOcd i)
      rwa [hbase] at h1
    refine (contMDiffOn_iff_contDiffOn.mp (htriv.comp
      (contMDiffOn_extChartAt_symm (I := 𝓡∂ (n + 1)) α) φ.mapsTo_symm)).congr fun y hy ↦ ?_
    exact T.continuousLinearMapAt_apply_of_mem ℝ (by
      simpa only [T, TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := 𝓡∂ (n + 1))]
        using φ.map_target hy) (O i (φ.symm y))
  let L : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :=
    fun y ↦ ∑ i : Fin (n + 1), (innerSL ℝ (b i y)).smulRight (stdBasisVec i)
  refine ⟨L, ContDiffOn.sum fun i _ ↦ ?_, fun {x} hx v ↦ ?_⟩
  · exact (((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin (n + 1)))
      (EuclideanSpace ℝ (Fin (n + 1)))).flip (stdBasisVec i)).comp
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).toContinuousLinearMap
      ).contDiff.comp_contDiffOn (hb_cd i)
  · have hxb : x ∈ T.baseSet := by
      simpa only [T, TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := 𝓡∂ (n + 1))]
        using hx
    have hcoord : ∀ i : Fin (n + 1),
        L (φ x) (chartCovec (n := n) (M := M) α x v) i = inner ℝ v (O i x) := fun i ↦ by
      dsimp only [L]
      simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        stdBasisVec, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, ite_true]
      rw [real_inner_comm, inner_chartCovec_eq]
      dsimp only [b]; rw [φ.left_inv hx, T.symmL_continuousLinearMapAt hxb]
    have hon : Orthonormal ℝ (fun i ↦ O i x) := orthonormal_iff_ite.mpr (hOorth x hx)
    have hfr : Module.finrank ℝ (TangentSpace (𝓡∂ (n + 1)) x) = n + 1 := by
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1; simp
    let ob : OrthonormalBasis (Fin (n + 1)) ℝ (TangentSpace (𝓡∂ (n + 1)) x) :=
      OrthonormalBasis.mk hon (by
        have hsp := (basisOfLinearIndependentOfCardEqFinrank hon.linearIndependent
          (by simp [hfr])).span_eq
        rw [coe_basisOfLinearIndependentOfCardEqFinrank] at hsp; exact le_of_eq hsp.symm)
    have hnorm_sq : ‖v‖ ^ 2 = ∑ i : Fin (n + 1), (inner ℝ v (O i x)) ^ 2 := by
      simpa only [ob, OrthonormalBasis.coe_mk, real_inner_comm v]
        using (ob.sum_sq_inner_right v).symm
    have hL_sq : ‖L (φ x) (chartCovec (n := n) (M := M) α x v)‖ ^ 2 =
        ∑ i : Fin (n + 1), (inner ℝ v (O i x)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hcoord i, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg v, norm_nonneg (L (φ x) (chartCovec (n := n) (M := M) α x v)),
      hnorm_sq, hL_sq]

end SmoothChartMetric

end ChartMetric

/-! ### 3. Interior Chart Pullback of Weak Neumann `p`-Laplace Eigenpairs -/

section InteriorPullback

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [CompactSpace M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M]

local instance instContRiem2_NeumannChart :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓡∂ (n + 1)) (n := ∞) (F := EuclideanSpace ℝ (Fin (n + 1)))
    (V := fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)

omit [CompactSpace M] [RiemannianBundle fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x] [MeasurableSpace M] [BorelSpace M] in
/-- Every interior point `x₀ ∉ ∂M` admits `R > 0` with `closedBall (φ x₀) R ⊆ φ.target`. -/
theorem exists_closedBall_subset_extChartAt_target_of_notMem_boundary {x₀ : M}
    (hx₀ : x₀ ∉ (𝓡∂ (n + 1)).boundary M) :
    ∃ R > 0, closedBall (extChartAt (𝓡∂ (n + 1)) x₀ x₀) R ⊆
      (extChartAt (𝓡∂ (n + 1)) x₀).target := by
  have hint : (𝓡∂ (n + 1)).IsInteriorPoint x₀ := by
    by_contra h
    exact hx₀ (((𝓡∂ (n + 1)).isBoundaryPoint_iff_not_isInteriorPoint x₀).mpr h)
  have hnhds := TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
    (k := (∞ : ℕ∞ω)) (by simp) x₀ (mem_extChartAt_source x₀) hint
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hnhds
  exact ⟨r / 2, half_pos hr, (closedBall_subset_ball (half_lt_self hr)).trans hsub⟩

section VolumeBridge

/-- Coordinate `lintegral` against `riemannianVolume` expressed directly via Lebesgue `volume`. -/
theorem setLIntegral_riemannianVolume_eq_volume {α : M} {s : Set M}
    (hs : s ⊆ (chartAt (EuclideanHalfSpace (n + 1)) α).source) (hs' : MeasurableSet s)
    (f : M → ℝ≥0∞) :
    ∫⁻ x in s, f x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M =
      ENNReal.ofReal (finBasisVolumeRatio n) *
        ∫⁻ y in (extChartAt (𝓡∂ (n + 1)) α) '' s,
          ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) α
            ((extChartAt (𝓡∂ (n + 1)) α).symm y)) *
          f ((extChartAt (𝓡∂ (n + 1)) α).symm y) := by
  rw [TauCeti.setLIntegral_riemannianVolume_of_subset hs hs']
  let b := Module.finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1)))
  exact ((borel_finBasis_addHaar_congr.{0, 0, 0} b inferInstance inferInstance
    TauCeti.extChartAtMeasurableSpaceE TauCeti.extChartAtBorelSpaceE).1 _ _).trans
    ((finBasis_addHaar_volume.{0} n).1 _ _)

/-- Coordinate Bochner `integral` against `riemannianVolume` expressed directly via `volume`. -/
theorem setIntegral_riemannianVolume_eq_volume {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {α : M} {s : Set M}
    (hs : s ⊆ (chartAt (EuclideanHalfSpace (n + 1)) α).source) (hs' : MeasurableSet s)
    (f : M → F) :
    ∫ x in s, f x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M =
      finBasisVolumeRatio n •
        ∫ y in (extChartAt (𝓡∂ (n + 1)) α) '' s,
          TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) α ((extChartAt (𝓡∂ (n + 1)) α).symm y) •
            f ((extChartAt (𝓡∂ (n + 1)) α).symm y) := by
  rw [TauCeti.setIntegral_riemannianVolume_of_subset hs hs']
  let b := Module.finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1)))
  exact ((borel_finBasis_addHaar_congr b inferInstance inferInstance
    TauCeti.extChartAtMeasurableSpaceE TauCeti.extChartAtBorelSpaceE).2 _ _).trans
    ((finBasis_addHaar_volume n).2 _ _)

/-- Coordinate `lintegral` bound against `riemannianVolume` expressed directly via `volume`. -/
theorem setLIntegral_comp_extChartAt_symm_le_volume (α : M)
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U)
    (hUt : U ⊆ (extChartAt (𝓡∂ (n + 1)) α).target) {m : ℝ} (hm : 0 < m)
    (hρ : ∀ y ∈ U, m ≤ TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) α
      ((extChartAt (𝓡∂ (n + 1)) α).symm y)) (f : M → ℝ≥0∞) :
    ∫⁻ y in U, f ((extChartAt (𝓡∂ (n + 1)) α).symm y) ≤
      ENNReal.ofReal ((finBasisVolumeRatio n)⁻¹ * m⁻¹) *
        ∫⁻ x, f x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M := by
  have hc := finBasisVolumeRatio_pos n
  have h1 := TauCeti.setLIntegral_comp_extChartAt_symm_le_mul_lintegral (I := 𝓡∂ (n + 1))
    (M := M) α hU hUt hm hρ f
  let b := Module.finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1)))
  have hbridge := ((borel_finBasis_addHaar_congr.{0, 0, 0} b inferInstance inferInstance
    TauCeti.extChartAtMeasurableSpaceE TauCeti.extChartAtBorelSpaceE).1 U
    (fun y ↦ f ((extChartAt (𝓡∂ (n + 1)) α).symm y))).trans ((finBasis_addHaar_volume.{0} n).1 U _)
  have h2 : ENNReal.ofReal (finBasisVolumeRatio n) *
      ∫⁻ y in U, f ((extChartAt (𝓡∂ (n + 1)) α).symm y) ≤
      ENNReal.ofReal m⁻¹ * ∫⁻ x, f x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M :=
    hbridge.symm.trans_le h1
  have h3 := mul_le_mul_of_nonneg_left h2
    (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (finBasisVolumeRatio n)⁻¹)
  rwa [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), inv_mul_cancel₀ hc.ne',
    ENNReal.ofReal_one, one_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)] at h3

end VolumeBridge

/-- Push an a.e. property from the Riemannian volume on `M` into any open subset `U` of a chart
target on which `chartVolumeDensity ∘ φ.symm` has a positive lower bound. -/
theorem ae_comp_extChartAt_symm_of_ae (α : M) {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU_open : IsOpen U) (hU_t : U ⊆ (extChartAt (𝓡∂ (n + 1)) α).target)
    {m_ρ : ℝ} (hmρ : 0 < m_ρ)
    (hρ_lo : ∀ y ∈ U, m_ρ ≤ TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) α
      ((extChartAt (𝓡∂ (n + 1)) α).symm y))
    {P : M → Prop} (hP : ∀ᵐ x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M), P x) :
    ∀ᵐ y ∂volume.restrict U, P ((extChartAt (𝓡∂ (n + 1)) α).symm y) := by
  let φ := extChartAt (𝓡∂ (n + 1)) α
  let sm := toMeasurable (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) {x | ¬P x}
  have hm_meas : MeasurableSet sm := measurableSet_toMeasurable _ _
  have hm0 : TauCeti.riemannianVolume (𝓡∂ (n + 1)) M sm = 0 := by
    rw [measure_toMeasurable]; exact hP
  have hle := setLIntegral_comp_extChartAt_symm_le_volume α hU_open hU_t hmρ hρ_lo
    (sm.indicator fun _ ↦ (1 : ℝ≥0∞))
  rw [lintegral_indicator hm_meas, setLIntegral_one, hm0, mul_zero] at hle
  have hcont_sub : Continuous (U.domRestrict φ.symm) :=
    continuousOn_iff_continuous_domRestrict.mp ((continuousOn_extChartAt_symm α).mono hU_t)
  have hpre_meas : MeasurableSet (U ∩ φ.symm ⁻¹' sm) := by
    have h1 := (MeasurableEmbedding.subtype_coe hU_open.measurableSet).measurableSet_image.mpr
      (hcont_sub.measurable hm_meas)
    convert h1 using 1; ext y; simp [Set.domRestrict, and_comm]
  have hpre_eq : (volume.restrict U) (φ.symm ⁻¹' sm) =
      ∫⁻ y in U, (sm.indicator fun _ ↦ (1 : ℝ≥0∞)) (φ.symm y) := by
    rw [Measure.restrict_apply' hU_open.measurableSet, inter_comm, ← setLIntegral_one,
      ← lintegral_indicator hpre_meas, ← lintegral_indicator hU_open.measurableSet]
    congr 1; ext y; by_cases hy : y ∈ U <;> by_cases hb : φ.symm y ∈ sm <;> simp [hy, hb]
  rw [ae_iff]
  exact measure_mono_null
    (fun y hy ↦ subset_toMeasurable (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) {x | ¬P x} hy)
    (hpre_eq.trans (le_antisymm hle bot_le))

/-- Pulling back a `HasWeakMGradientLp` pair `(u, g)` onto a coordinate ball
`closedBall y₀ R ⊆ (extChartAt (𝓡∂ (n + 1)) α).target` yields a `W^{1,p}` function on `ball y₀ R`
whose value and gradient agree a.e. with `u ∘ φ.symm` and `chartCovec α (φ.symm ·) g`. -/
theorem exists_W1p_pullback_ball {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (α : M) {y₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hsub : closedBall y₀ R ⊆ (extChartAt (𝓡∂ (n + 1)) α).target)
    {u : M → ℝ} {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hg : HasWeakMGradientLp (𝓡∂ (n + 1)) p u g) :
    let Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball y₀ R, isOpen_ball⟩
    ∃ uW : W1p volume Ω (ENNReal.ofReal p),
      W1p.value uW =ᵐ[volume.restrict (ball y₀ R)]
        (fun y ↦ u ((extChartAt (𝓡∂ (n + 1)) α).symm y)) ∧
      W1p.gradient uW =ᵐ[volume.restrict (ball y₀ R)]
        (fun y ↦ chartCovec (n := n) (M := M) α ((extChartAt (𝓡∂ (n + 1)) α).symm y)
          (g ((extChartAt (𝓡∂ (n + 1)) α).symm y))) := by
  intro Ω
  let φ := extChartAt (𝓡∂ (n + 1)) α; let E := EuclideanSpace ℝ (Fin (n + 1))
  have hp0 : 0 < p := zero_lt_one.trans hp
  let c_h : ℝ := finBasisVolumeRatio n
  obtain ⟨m_ρ, _, m_G, _, hmρ, _, hmG, _, hρb, hGb⟩ :=
    exists_uniformBounds_chartMetric (n := n) (M := M) α (isCompact_closedBall y₀ R) hsub
  obtain ⟨hu_lp, hg_lp, uSeq, huSeq, hint_u, hint_g, hconv_u, hconv_g⟩ :=
    (hasWeakMGradientLp_iff (𝓡∂ (n + 1)) p u g).mp hg
  have hball_t : ball y₀ R ⊆ φ.target := ball_subset_closedBall.trans hsub
  let C_cov : ℝ := (Real.sqrt m_G)⁻¹
  have hCcov_pos : 0 < C_cov := inv_pos.mpr (Real.sqrt_pos.mpr hmG)
  have hcov_le : ∀ y ∈ closedBall y₀ R, ∀ v : TangentSpace (𝓡∂ (n + 1)) (φ.symm y),
      ‖chartCovec (n := n) (M := M) α (φ.symm y) v‖ ≤ C_cov * ‖v‖ := fun y hy v ↦ by
    have h1 := (hGb y hy (chartCovec (n := n) (M := M) α (φ.symm y) v)).1
    have h2 := inner_eq_chartMetricOp α (φ.map_target (hsub hy)) v v
    change inner ℝ v v = ⟪chartMetricOp (n := n) (M := M) α (φ (φ.symm y)) _, _⟫_ℝ at h2
    rw [φ.right_inv (hsub hy)] at h2; rw [← h2, real_inner_self_eq_norm_sq] at h1
    have hsq := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul hmG.le, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsq
    exact (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hmG)).mpr hsq
  have hvol_le : ∀ f : M → ℝ≥0∞, ∫⁻ y in ball y₀ R, f (φ.symm y) ≤
      ENNReal.ofReal (c_h⁻¹ * m_ρ⁻¹) * ∫⁻ x, f x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
    setLIntegral_comp_extChartAt_symm_le_volume α isOpen_ball hball_t hmρ
      (fun y hy ↦ (hρb y (ball_subset_closedBall hy)).1)
  obtain ⟨seq, -, hseq_ae⟩ := exists_subseq_tendsto_ae_of_tendsto_integral_rpow
    (fun k x ↦ add_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (norm_nonneg _) p))
    (fun k ↦ (hint_u k).add (hint_g k))
    (by simpa only [add_zero] using (hconv_u.add hconv_g).congr fun k ↦
      (integral_add (hint_u k) (hint_g k)).symm)
  have hnull := ae_comp_extChartAt_symm_of_ae α isOpen_ball hball_t hmρ
    (fun y hy ↦ (hρb y (ball_subset_closedBall hy)).1) hseq_ae
  let uk : ℕ → E → ℝ := fun k y ↦ uSeq k (φ.symm y)
  let uE : E → ℝ := fun y ↦ u (φ.symm y)
  let gE : E → E := fun y ↦ chartCovec (n := n) (M := M) α (φ.symm y) (g (φ.symm y))
  have huk_cd : ∀ k, ContDiffOn ℝ 1 (uk k) (ball y₀ R) := fun k ↦
    contMDiffOn_iff_contDiffOn.mp (((huSeq k).contMDiffOn (s := Set.univ)).comp
      ((contMDiffOn_extChartAt_symm (I := 𝓡∂ (n + 1)) α).mono hball_t) (fun _ _ ↦ Set.mem_univ _))
  have huk_grad : ∀ k, ∀ y ∈ ball y₀ R, ∇ (uk k) y =
      chartCovec (n := n) (M := M) α (φ.symm y) (mgradient (𝓡∂ (n + 1)) (uSeq k) (φ.symm y)) :=
    fun k y hy ↦ by
      have hxs : φ.symm y ∈ φ.source := φ.map_target (hball_t hy)
      have hright : φ (φ.symm y) = y := φ.right_inv (hball_t hy)
      have hdiff : DifferentiableAt ℝ (uk k) (φ (φ.symm y)) := by
        rw [hright]; exact ((huk_cd k).differentiableOn one_ne_zero y hy).differentiableAt
          (isOpen_ball.mem_nhds hy)
      have hcg := chartCovec_mgradient_eq_gradient α (f := uSeq k) hxs hdiff <| by
        filter_upwards [(isOpen_extChartAt_source α).mem_nhds hxs] with z hz
        dsimp only [uk, Function.comp_apply]; rw [φ.left_inv hz]
      change _ = ∇ (uk k) (φ (φ.symm y)) at hcg; rw [hright] at hcg; exact hcg.symm
  have huE_meas : AEStronglyMeasurable uE (volume.restrict (ball y₀ R)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun m ↦ (huk_cd (seq m)).continuousOn.aestronglyMeasurable measurableSet_ball) ?_
    filter_upwards [hnull] with y hy
    have h1 := squeeze_zero (fun m ↦ Real.rpow_nonneg (abs_nonneg _) p)
      (fun m ↦ le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) p)) hy
    have h2 : Tendsto (fun m ↦ |uk (seq m) y - uE y|) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ hp0.ne',
        Real.rpow_one, Real.zero_rpow (inv_ne_zero hp0.ne')] using
        (Real.continuous_rpow_const (q := p⁻¹) (inv_nonneg.mpr hp0.le)).continuousAt.tendsto.comp h1
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using h2)
  have hgE_meas : AEStronglyMeasurable gE (volume.restrict (ball y₀ R)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun m ↦ ((InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
        ((huk_cd (seq m)).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)).aestronglyMeasurable
        measurableSet_ball) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, hnull] with y hyB hy
    have h1 := squeeze_zero (fun m ↦ Real.rpow_nonneg (norm_nonneg _) p)
      (fun m ↦ le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) p)) hy
    have h2 : Tendsto (fun m ↦ ‖mgradient (𝓡∂ (n + 1)) (uSeq (seq m)) (φ.symm y) -
        g (φ.symm y)‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hp0.ne',
        Real.rpow_one, Real.zero_rpow (inv_ne_zero hp0.ne')] using
        (Real.continuous_rpow_const (q := p⁻¹) (inv_nonneg.mpr hp0.le)).continuousAt.tendsto.comp h1
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (by simpa [mul_zero] using h2.const_mul C_cov))
    change ‖∇ (uk (seq m)) y - gE y‖ ≤ _
    rw [huk_grad (seq m) y hyB, ← chartCovec_sub]; exact hcov_le y (ball_subset_closedBall hyB) _
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hrpow_mul : ∀ a b : ℝ, 0 ≤ b → a ≤ C_cov * b →
      ENNReal.ofReal a ^ p ≤ ENNReal.ofReal (C_cov ^ p) * ENNReal.ofReal b ^ p := fun a b hb h ↦ by
    refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) hp0.le).trans_eq ?_
    rw [ENNReal.ofReal_mul hCcov_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_nonneg hCcov_pos.le hp0.le]
  have huE_lp : MemLp uE (ENNReal.ofReal p) (volume.restrict (ball y₀ R)) := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne ENNReal.ofReal_ne_top
      huE_meas]
    have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne ENNReal.ofReal_ne_top
      hu_lp.aestronglyMeasurable).mp hu_lp.eLpNorm_lt_top
    simp only [ENNReal.toReal_ofReal hp0.le] at hlt ⊢
    exact (hvol_le (fun x ↦ ‖u x‖ₑ ^ p)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt)
  have hgE_lp : MemLp gE (ENNReal.ofReal p) (volume.restrict (ball y₀ R)) := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne ENNReal.ofReal_ne_top
      hgE_meas]
    have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne ENNReal.ofReal_ne_top
      hg_lp.aestronglyMeasurable).mp hg_lp.eLpNorm_lt_top
    simp only [ENNReal.toReal_ofReal hp0.le, eNorm_norm] at hlt ⊢
    have hmono : ∫⁻ y in ball y₀ R, ‖gE y‖ₑ ^ p ≤
        ENNReal.ofReal (C_cov ^ p) * ∫⁻ y in ball y₀ R, ‖g (φ.symm y)‖ₑ ^ p := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono_ae' measurableSet_ball (ae_of_all _ fun y hy ↦ ?_)
      simpa only [ofReal_norm] using hrpow_mul _ _ (norm_nonneg _)
        (hcov_le y (ball_subset_closedBall hy) _)
    exact hmono.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((hvol_le (fun x ↦ ‖g x‖ₑ ^ p)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt)))
  have htu_lp : Tendsto (fun k ↦ ∫⁻ y in ball y₀ R, ‖uk k y - uE y‖ₑ ^ p) atTop (𝓝 0) := by
    have hlim_u : Tendsto (fun k ↦ ENNReal.ofReal (c_h⁻¹ * m_ρ⁻¹) * ENNReal.ofReal
        (∫ x, |uSeq k x - u x| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using ENNReal.Tendsto.const_mul
        (a := ENNReal.ofReal (c_h⁻¹ * m_ρ⁻¹))
        ((ENNReal.continuous_ofReal.tendsto 0).comp hconv_u) (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_u (fun _ ↦ bot_le)
      fun k ↦ (hvol_le (fun x ↦ ‖uSeq k x - u x‖ₑ ^ p)).trans_eq ?_
    rw [ofReal_integral_eq_lintegral_ofReal (hint_u k)
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
    congr 1; exact lintegral_congr fun x ↦ by
      rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  have htg_lp : Tendsto (fun k ↦ ∫⁻ y in ball y₀ R,
      ‖innerSL ℝ (∇ (uk k) y) - innerSL ℝ (gE y)‖ₑ ^ p) atTop (𝓝 0) := by
    have hlim_g : Tendsto (fun k ↦ (ENNReal.ofReal (C_cov ^ p) * ENNReal.ofReal (c_h⁻¹ * m_ρ⁻¹)) *
        ENNReal.ofReal (∫ x, ‖mgradient (𝓡∂ (n + 1)) (uSeq k) x - g x‖ ^ p
          ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using ENNReal.Tendsto.const_mul
        (a := ENNReal.ofReal (C_cov ^ p) * ENNReal.ofReal (c_h⁻¹ * m_ρ⁻¹))
        ((ENNReal.continuous_ofReal.tendsto 0).comp hconv_g)
        (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_g
      (fun _ ↦ bot_le) fun k ↦ ?_
    have hle1 : ∫⁻ y in ball y₀ R, ‖innerSL ℝ (∇ (uk k) y) - innerSL ℝ (gE y)‖ₑ ^ p ≤
        ENNReal.ofReal (C_cov ^ p) * ∫⁻ y in ball y₀ R,
          ‖mgradient (𝓡∂ (n + 1)) (uSeq k) (φ.symm y) - g (φ.symm y)‖ₑ ^ p := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono_ae' measurableSet_ball (ae_of_all _ fun y hy ↦ ?_)
      have h1 : ‖innerSL ℝ (∇ (uk k) y) - innerSL ℝ (gE y)‖ ≤
          C_cov * ‖mgradient (𝓡∂ (n + 1)) (uSeq k) (φ.symm y) - g (φ.symm y)‖ := by
        rw [← map_sub, innerSL_apply_norm, huk_grad k y hy, ← chartCovec_sub]
        exact hcov_le y (ball_subset_closedBall hy) _
      simpa only [ofReal_norm] using hrpow_mul _ _ (norm_nonneg _) h1
    have heq : ∫⁻ x, ‖mgradient (𝓡∂ (n + 1)) (uSeq k) x - g x‖ₑ ^ p
          ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) =
        ENNReal.ofReal (∫ x, ‖mgradient (𝓡∂ (n + 1)) (uSeq k) x - g x‖ ^ p
          ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hint_g k)
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
      exact lintegral_congr fun x ↦ by
        rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    rw [mul_assoc, ← heq]
    exact hle1.trans (mul_le_mul_of_nonneg_left
      (hvol_le (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (uSeq k) x - g x‖ₑ ^ p)) bot_le)
  have : IsFiniteMeasure (volume.restrict (ball y₀ R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hweak : HasWeakFDerivOn volume Ω uE (fun y ↦ innerSL ℝ (gE y)) :=
    hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub
      (IntegrableOn.locallyIntegrableOn (huE_lp.integrable (Fact.out : 1 ≤ ENNReal.ofReal p)))
      (fun v ↦ IntegrableOn.locallyIntegrableOn <|
        ((hgE_lp.integrable (Fact.out : 1 ≤ ENNReal.ofReal p)).norm.mul_const ‖v‖).mono'
          (hgE_meas.inner aestronglyMeasurable_const)
          (ae_of_all _ fun y ↦ by
            rw [innerSL_apply_apply, Real.norm_eq_abs]; exact abs_real_inner_le_norm (gE y) v))
      (fun k ↦ hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := Ω) (huk_cd k))
      (tendsto_setLIntegral_of_rpow measurableSet_ball measure_ball_lt_top hp htu_lp)
      (tendsto_setLIntegral_of_rpow measurableSet_ball measure_ball_lt_top hp htg_lp)
  refine ⟨W1p.mk (huE_lp.toLp uE) (hgE_lp.toLp gE)
    ((hweak.congr_ae huE_lp.coeFn_toLp.symm).congr_ae_deriv ?_),
    by rw [W1p.value_mk]; exact huE_lp.coeFn_toLp,
    by rw [W1p.gradient_mk]; exact hgE_lp.coeFn_toLp⟩
  filter_upwards [hgE_lp.coeFn_toLp] with y hy; rw [hy]

/-- Pulling back a weak Neumann `p`-Laplace eigenpair onto any coordinate ball
`closedBall y₀ R ⊆ (extChartAt (𝓡∂ (n + 1)) α).target` yields a `W^{1,p}` weak solution of the
Euclidean metric `p`-Laplace equation on `ball y₀ R`. -/
theorem exists_interior_chart_weakMetricPLaplace [T2Space M] {p lam : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (α : M) {y₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hsub : closedBall y₀ R ⊆ (extChartAt (𝓡∂ (n + 1)) α).target)
    {u : M → ℝ} {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (heig : IsWeakNeumannPLaplaceEigenpair (𝓡∂ (n + 1)) p lam u g) :
    let Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball y₀ R, isOpen_ball⟩
    let ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y ↦
      TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) α ((extChartAt (𝓡∂ (n + 1)) α).symm y)
    ∃ uW : W1p volume Ω (ENNReal.ofReal p),
      W1p.value uW =ᵐ[volume.restrict (ball y₀ R)]
        (fun y ↦ u ((extChartAt (𝓡∂ (n + 1)) α).symm y)) ∧
      W1p.gradient uW =ᵐ[volume.restrict (ball y₀ R)]
        (fun y ↦ chartCovec (n := n) (M := M) α ((extChartAt (𝓡∂ (n + 1)) α).symm y)
          (g ((extChartAt (𝓡∂ (n + 1)) α).symm y))) ∧
      ∀ ψ : 𝓓(Ω, ℝ),
        ∫ y in ball y₀ R,
            ⟪ρ y • TauCeti.PDE.metricPLaplaceVec p (chartMetricOp (n := n) (M := M) α y)
                (W1p.gradient uW y),
              ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y⟫_ℝ =
          ∫ y in ball y₀ R, (lam * ρ y * signedPower p (W1p.value uW y)) * ψ y := by
  intro Ω ρ
  let φ := extChartAt (𝓡∂ (n + 1)) α; let E := EuclideanSpace ℝ (Fin (n + 1))
  obtain ⟨hg, hweak_eig⟩ := (isWeakNeumannPLaplaceEigenpair_iff (𝓡∂ (n + 1)) p lam u g).mp heig
  obtain ⟨uW, huW_val, huW_grad⟩ := exists_W1p_pullback_ball hp α hsub hg
  have hball_t : ball y₀ R ⊆ φ.target := ball_subset_closedBall.trans hsub
  refine ⟨uW, huW_val, huW_grad, fun ψ ↦ ?_⟩
  obtain ⟨ψM, hψM_cd, -, hψM_supp, hψM_eq⟩ :=
    TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq (I := 𝓡∂ (n + 1)) (n := 1) (c := α)
      (ψ.contDiff.of_le (by simp)) ψ.hasCompactSupport (ψ.tsupport_subset.trans hball_t)
  have hweak_M := (hweak_eig ψM (mgradient (𝓡∂ (n + 1)) ψM)
    (hasWeakMGradientLp_of_contMDiff (zero_lt_one.trans hp) hψM_cd)).2.2
  let U : Set M := φ.source ∩ φ ⁻¹' ball y₀ R
  have hU_sub : U ⊆ (chartAt (EuclideanHalfSpace (n + 1)) α).source := by
    rw [← extChartAt_source (I := 𝓡∂ (n + 1))]; exact inter_subset_left
  have hU_open : IsOpen U := isOpen_extChartAt_preimage' α isOpen_ball
  have hU_img : φ '' U = ball y₀ R := by
    rw [PartialEquiv.image_source_inter_eq', PartialEquiv.target_inter_inv_preimage_preimage,
      inter_eq_right.mpr hball_t]
  have hψM_zero_off : ∀ x, x ∉ U → ψM x = 0 ∧ mgradient (𝓡∂ (n + 1)) ψM x = 0 := fun x hxU ↦ by
    have hnot : x ∉ tsupport ψM := fun hx ↦ hxU <| by
      obtain ⟨y, hy, rfl⟩ := hψM_supp hx
      have hyB : y ∈ ball y₀ R := ψ.tsupport_subset hy
      refine ⟨φ.map_target (hball_t hyB), ?_⟩
      change φ (φ.symm y) ∈ ball y₀ R; rwa [φ.right_inv (hball_t hyB)]
    exact ⟨image_eq_zero_of_notMem_tsupport hnot,
      mgradient_eq_zero_iff.mpr ((notMem_tsupport_iff_eventuallyEq.mp hnot).mvfderiv_eq.trans
        mvfderiv_zero)⟩
  have hL_eq : ∫ x, inner ℝ (TauCeti.PDE.pLaplaceVec p (g x)) (mgradient (𝓡∂ (n + 1)) ψM x)
        ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) =
      ∫ x in U, inner ℝ (TauCeti.PDE.pLaplaceVec p (g x)) (mgradient (𝓡∂ (n + 1)) ψM x)
        ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [(hψM_zero_off x hx).2, inner_zero_right]).symm
  have hR_eq : ∫ x, signedPower p (u x) * ψM x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) =
      ∫ x in U, signedPower p (u x) * ψM x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [(hψM_zero_off x hx).1, mul_zero]).symm
  rw [hL_eq, hR_eq, setIntegral_riemannianVolume_eq_volume hU_sub hU_open.measurableSet,
    setIntegral_riemannianVolume_eq_volume hU_sub hU_open.measurableSet, hU_img] at hweak_M
  simp only [smul_eq_mul] at hweak_M
  have hcancel : ∫ y in ball y₀ R, ρ y * inner ℝ (TauCeti.PDE.pLaplaceVec p (g (φ.symm y)))
        (mgradient (𝓡∂ (n + 1)) ψM (φ.symm y)) =
      lam * ∫ y in ball y₀ R, ρ y * (signedPower p (u (φ.symm y)) * ψM (φ.symm y)) :=
    mul_left_cancel₀ (finBasisVolumeRatio_pos n).ne' (by linarith)
  have hgrad_ψM : ∀ y ∈ ball y₀ R,
      chartCovec (n := n) (M := M) α (φ.symm y) (mgradient (𝓡∂ (n + 1)) ψM (φ.symm y)) =
        ∇ (ψ : E → ℝ) y := fun y hy ↦ by
    have hxs : φ.symm y ∈ φ.source := φ.map_target (hball_t hy)
    have hright : φ (φ.symm y) = y := φ.right_inv (hball_t hy)
    have hcg := chartCovec_mgradient_eq_gradient α (f := ψM) hxs
      (ψ.contDiff.differentiable (by simp)).differentiableAt <| by
        filter_upwards [(isOpen_extChartAt_source α).mem_nhds hxs] with z hz
        have h1 := hψM_eq (φ z) (φ.map_source hz)
        change ψM (φ.symm (φ z)) = ψ (φ z) at h1
        rw [φ.left_inv hz] at h1; exact h1
    change _ = ∇ (ψ : E → ℝ) (φ (φ.symm y)) at hcg; rw [hright] at hcg; exact hcg
  have hLHS : ∫ y in ball y₀ R,
        ⟪ρ y • TauCeti.PDE.metricPLaplaceVec p (chartMetricOp (n := n) (M := M) α y)
            (W1p.gradient uW y),
          ∇ (ψ : E → ℝ) y⟫_ℝ =
      ∫ y in ball y₀ R, ρ y * inner ℝ (TauCeti.PDE.pLaplaceVec p (g (φ.symm y)))
        (mgradient (𝓡∂ (n + 1)) ψM (φ.symm y)) := by
    refine setIntegral_congr_ae measurableSet_ball ?_
    filter_upwards [(ae_restrict_iff' measurableSet_ball).mp huW_grad] with y hyG hyB
    have h2 := inner_pLaplaceVec_eq_metricPLaplaceVec α (φ.map_target (hball_t hyB)) p
      (g (φ.symm y)) (mgradient (𝓡∂ (n + 1)) ψM (φ.symm y))
    change inner ℝ _ _ = ⟪TauCeti.PDE.metricPLaplaceVec p
      (chartMetricOp (n := n) (M := M) α (φ (φ.symm y))) _, _⟫_ℝ at h2
    rw [φ.right_inv (hball_t hyB)] at h2
    rw [hyG hyB, real_inner_smul_left, ← hgrad_ψM y hyB, ← h2]
  have hRHS : ∫ y in ball y₀ R, (lam * ρ y * signedPower p (W1p.value uW y)) * ψ y =
      lam * ∫ y in ball y₀ R, ρ y * (signedPower p (u (φ.symm y)) * ψM (φ.symm y)) := by
    rw [← integral_const_mul]; refine setIntegral_congr_ae measurableSet_ball ?_
    filter_upwards [(ae_restrict_iff' measurableSet_ball).mp huW_val] with y hyV hyB
    rw [hyV hyB, hψM_eq y (hball_t hyB)]; ring
  rw [hLHS, hRHS, hcancel]

/-- Transfer a.e. equality from coordinate charts back to the Riemannian volume on a measurable
subset `s ⊆ (extChartAt (𝓡∂ (n + 1)) α).source`. -/
theorem ae_restrict_of_ae_comp_extChartAt_symm (α : M) {s : Set M}
    (hs : s ⊆ (extChartAt (𝓡∂ (n + 1)) α).source) (hsm : MeasurableSet s)
    {P : M → Prop}
    (hP : ∀ᵐ y ∂volume.restrict ((extChartAt (𝓡∂ (n + 1)) α) '' s),
      P ((extChartAt (𝓡∂ (n + 1)) α).symm y)) :
    ∀ᵐ x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict s, P x := by
  let φ := extChartAt (𝓡∂ (n + 1)) α
  have hs_chart : s ⊆ (chartAt (EuclideanHalfSpace (n + 1)) α).source := by
    rwa [← extChartAt_source (I := 𝓡∂ (n + 1))]
  let smY := toMeasurable (volume.restrict (φ '' s)) {y | ¬P (φ.symm y)}
  have hsmY_meas : MeasurableSet smY := measurableSet_toMeasurable _ _
  have hsmY0 : (volume.restrict (φ '' s)) smY = 0 := by rw [measure_toMeasurable]; exact hP
  have hcont_sub : Continuous (s.domRestrict φ) :=
    continuousOn_iff_continuous_domRestrict.mp ((continuousOn_extChartAt α).mono hs)
  have hpre_meas : MeasurableSet (s ∩ φ ⁻¹' smY) := by
    have h1 := (MeasurableEmbedding.subtype_coe hsm).measurableSet_image.mpr
      (hcont_sub.measurable hsmY_meas)
    convert h1 using 1; ext x; simp [Set.domRestrict, and_comm]
  have hvol_zero : TauCeti.riemannianVolume (𝓡∂ (n + 1)) M (s ∩ φ ⁻¹' smY) = 0 := by
    rw [← setLIntegral_one, setLIntegral_riemannianVolume_eq_volume
      (inter_subset_left.trans hs_chart) hpre_meas]
    have himg_sub : φ '' (s ∩ φ ⁻¹' smY) ⊆ (φ '' s) ∩ smY := by
      rintro y ⟨x, ⟨hxs, hxsm⟩, rfl⟩; exact ⟨⟨x, hxs, rfl⟩, hxsm⟩
    have hnull_img : volume (φ '' (s ∩ φ ⁻¹' smY)) = 0 :=
      measure_mono_null himg_sub <| by
        rw [inter_comm, ← Measure.restrict_apply hsmY_meas]; exact hsmY0
    rw [Measure.restrict_eq_zero.mpr hnull_img, lintegral_zero_measure, mul_zero]
  have hsub_bad : s ∩ {x | ¬P x} ⊆ s ∩ φ ⁻¹' smY := fun x ⟨hxs, hnx⟩ ↦
    ⟨hxs, subset_toMeasurable _ _ (by change ¬P (φ.symm (φ x)); rwa [φ.left_inv (hs hxs)])⟩
  rw [ae_iff, Measure.restrict_apply' hsm]
  exact measure_mono_null (by rwa [inter_comm]) hvol_zero

end InteriorPullback

/-! ### 4. Pointwise `pLaplaceBeltrami` and Coordinate Divergence Bridge -/

section DivergenceBridge

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

local instance instContRiem3_NeumannChart :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓡∂ (n + 1)) (n := ∞) (F := EuclideanSpace ℝ (Fin (n + 1)))
    (V := fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)

local instance instManifoldTwo_NeumannChart : IsManifold (𝓡∂ (n + 1)) (1 + 1) M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

/-- At any point `x` where `v` is `C²` and `mgradient v x ≠ 0`, the Riemannian divergence of
`pLaplaceVec p (mgradient v)` equals `pLaplaceBeltrami p v x`. -/
theorem divergence_pLaplaceVec_mgradient_eq_pLaplaceBeltrami {p : ℝ} {v : M → ℝ} {x : M}
    (hv : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v x) (hg : mgradient (𝓡∂ (n + 1)) v x ≠ 0) :
    divergence (𝓡∂ (n + 1)) (fun z ↦ TauCeti.PDE.pLaplaceVec p (mgradient (𝓡∂ (n + 1)) v z)) x =
      pLaplaceBeltrami (𝓡∂ (n + 1)) p v x := by
  let g : (z : M) → TangentSpace (𝓡∂ (n + 1)) z := mgradient (𝓡∂ (n + 1)) v
  let s : M → ℝ := fun z ↦ inner ℝ (g z) (g z)
  let h : M → ℝ := fun z ↦ s z ^ ((p - 2) / 2)
  have hg_cd : ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1
      (fun z ↦ (⟨z, g z⟩ : TangentBundle (𝓡∂ (n + 1)) M)) x :=
    contMDiffAt_mgradient (I := 𝓡∂ (n + 1)) (n := 1) (by simpa only [one_add_one_eq_two] using hv)
  have hg_md := hg_cd.mdifferentiableAt one_ne_zero
  have hs_pos : 0 < s x := by
    change 0 < inner ℝ (g x) (g x); rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hg)
  have hs_md : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) s x :=
    (ContMDiffAt.inner_bundle (IB := 𝓡∂ (n + 1)) (n := 1) (F := EuclideanSpace ℝ (Fin (n + 1)))
      (E := fun z : M ↦ TangentSpace (𝓡∂ (n + 1)) z) hg_cd hg_cd).mdifferentiableAt one_ne_zero
  have hpow_d : HasDerivAt (fun t : ℝ ↦ t ^ ((p - 2) / 2))
      (((p - 2) / 2) * s x ^ ((p - 2) / 2 - 1)) (s x) := by
    simpa [mul_comm] using Real.hasDerivAt_rpow_const (x := s x) (p := (p - 2) / 2)
      (Or.inl hs_pos.ne')
  have hh_md : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) h x :=
    hpow_d.differentiableAt.mdifferentiableAt.comp x hs_md
  have h_eq : (fun z ↦ TauCeti.PDE.pLaplaceVec p (g z)) = (h • g) := by
    funext z
    have hs_eq : s z = ‖g z‖ ^ (2 : ℝ) := by
      dsimp only [s]; rw [real_inner_self_eq_norm_sq, Real.rpow_two]
    change TauCeti.PDE.pLaplaceVec p (g z) = h z • g z; dsimp only [h]
    rw [TauCeti.PDE.pLaplaceVec_def, hs_eq, ← Real.rpow_mul (norm_nonneg (g z))]
    congr 1; congr 1; ring
  rw [h_eq, divergence_smul_function (𝓡∂ (n + 1)) h g x hh_md hg_md]
  have hds : mvfderiv (𝓡∂ (n + 1)) s x (g x) = 2 * hessian (𝓡∂ (n + 1)) v x (g x) (g x) := by
    have hmc := (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection
      (𝓡∂ (n + 1)) (M := M)).isMetricCompatible.mvfderiv_inner_eq
      (extend (EuclideanSpace ℝ (Fin (n + 1))) (g x)) hg_md hg_md
    simp only [extend_apply_self] at hmc
    change mvfderiv (𝓡∂ (n + 1)) (fun z ↦ inner ℝ (g z) (g z)) x (g x) = _
    rw [hmc, real_inner_comm (g x), ← two_mul, hessian_def, real_inner_comm]
  have hdh : mvfderiv (𝓡∂ (n + 1)) h x (g x) =
      ((p - 2) / 2) * s x ^ ((p - 2) / 2 - 1) * mvfderiv (𝓡∂ (n + 1)) s x (g x) := by
    have hcomp := mvfderiv_comp_apply_of_differentiableAt hpow_d.differentiableAt hs_md (g x)
    rw [hpow_d.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      mul_comm] at hcomp
    exact hcomp
  rw [hdh, hds, ← laplaceBeltrami_def, pLaplaceBeltrami_def]
  have hnorm_pos : 0 < ‖g x‖ := norm_pos_iff.mpr hg
  have hsx : s x = ‖g x‖ ^ (2 : ℝ) := by
    change inner ℝ (g x) (g x) = _; rw [real_inner_self_eq_norm_sq, Real.rpow_two]
  have hpow1 : h x = ‖g x‖ ^ (p - 2) := by
    dsimp only [h]; rw [hsx, ← Real.rpow_mul hnorm_pos.le]; congr 1; ring
  have hpow2 : s x ^ ((p - 2) / 2 - 1) = ‖g x‖ ^ (p - 2) / ‖g x‖ ^ 2 := by
    rw [hsx, ← Real.rpow_mul hnorm_pos.le, ← Real.rpow_natCast ‖g x‖ 2, ← Real.rpow_sub hnorm_pos]
    congr 1; ring
  rw [hpow1, hpow2]
  change ‖g x‖ ^ (p - 2) * laplaceBeltrami (𝓡∂ (n + 1)) v x +
      (p - 2) / 2 * (‖g x‖ ^ (p - 2) / ‖g x‖ ^ 2) * (2 * hessian (𝓡∂ (n + 1)) v x (g x) (g x)) =
    ‖g x‖ ^ (p - 2) * (laplaceBeltrami (𝓡∂ (n + 1)) v x +
      (p - 2) * (hessian (𝓡∂ (n + 1)) v x (g x) (g x) / ‖g x‖ ^ 2))
  ring

/-- At an interior point `x ∈ φ.source \ ∂M` where `v` is `C²` with `mgradient v x ≠ 0` and
`v =ᶠ[𝓝 x] vE ∘ extChartAt (𝓡∂ (n + 1)) α`, the coordinate divergence-form equation implies the
pointwise classical equation `pLaplaceBeltrami (𝓡∂ (n + 1)) p v x = -lam * signedPower p (v x)`. -/
theorem pLaplaceBeltrami_eq_of_chart_div_eq {p lam : ℝ} (α : M) {x : M}
    (hx : x ∈ (extChartAt (𝓡∂ (n + 1)) α).source) (hint : x ∉ (𝓡∂ (n + 1)).boundary M)
    {v : M → ℝ} {vE : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hv : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v x) (hg : mgradient (𝓡∂ (n + 1)) v x ≠ 0)
    (hv_eq : v =ᶠ[𝓝 x] vE ∘ extChartAt (𝓡∂ (n + 1)) α)
    (hvE_cd : ContDiffAt ℝ 2 vE (extChartAt (𝓡∂ (n + 1)) α x))
    (hdiv : ∑ i : Fin (n + 1),
        fderiv ℝ (fun y ↦
          ⟪TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) α ((extChartAt (𝓡∂ (n + 1)) α).symm y) •
            TauCeti.PDE.metricPLaplaceVec p (chartMetricOp (n := n) (M := M) α y) (∇ vE y),
            EuclideanSpace.single i (1 : ℝ)⟫_ℝ)
          (extChartAt (𝓡∂ (n + 1)) α x) (EuclideanSpace.single i (1 : ℝ)) =
        -lam * TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) α x * signedPower p (v x)) :
    pLaplaceBeltrami (𝓡∂ (n + 1)) p v x = -lam * signedPower p (v x) := by
  let φ := extChartAt (𝓡∂ (n + 1)) α
  let T := trivializationAt (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace (𝓡∂ (n + 1))) α
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let b := Module.finBasis ℝ E
  have hxs : x ∈ (chartAt (EuclideanHalfSpace (n + 1)) α).source := by
    rwa [← extChartAt_source (I := 𝓡∂ (n + 1))]
  have hxb : x ∈ T.baseSet := by simpa only [T, TangentBundle.trivializationAt_baseSet] using hxs
  have hρ_pos : 0 < TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) α x :=
    TauCeti.chartVolumeDensity_pos α hxb
  let X : (z : M) → TangentSpace (𝓡∂ (n + 1)) z :=
    fun z ↦ TauCeti.PDE.pLaplaceVec p (mgradient (𝓡∂ (n + 1)) v z)
  have hg_cd : ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1
      (fun z ↦ (⟨z, mgradient (𝓡∂ (n + 1)) v z⟩ : TangentBundle (𝓡∂ (n + 1)) M)) x :=
    contMDiffAt_mgradient (I := 𝓡∂ (n + 1)) (n := 1) (by simpa only [one_add_one_eq_two] using hv)
  have hh_cd : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 1
      (fun z ↦ (inner ℝ (mgradient (𝓡∂ (n + 1)) v z) (mgradient (𝓡∂ (n + 1)) v z)) ^ ((p - 2) / 2))
      x := by
    have hs_pos : 0 < inner ℝ (mgradient (𝓡∂ (n + 1)) v x) (mgradient (𝓡∂ (n + 1)) v x) := by
      rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hg)
    exact (Real.contDiffAt_rpow_const (n := 1) (p := (p - 2) / 2)
      (Or.inl hs_pos.ne')).contMDiffAt.comp x (ContMDiffAt.inner_bundle (IB := 𝓡∂ (n + 1)) (n := 1)
        (F := E) (E := fun z : M ↦ TangentSpace (𝓡∂ (n + 1)) z) hg_cd hg_cd)
  have hX_md : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent
      (fun z ↦ (⟨z, X z⟩ : TangentBundle (𝓡∂ (n + 1)) M)) x := by
    have hX_eq : (fun z ↦ (⟨z, X z⟩ : TangentBundle (𝓡∂ (n + 1)) M)) =
        fun z ↦ TotalSpace.mk' E z
          ((inner ℝ (mgradient (𝓡∂ (n + 1)) v z) (mgradient (𝓡∂ (n + 1)) v z)) ^ ((p - 2) / 2) •
            mgradient (𝓡∂ (n + 1)) v z) := by
      funext z; refine congrArg (TotalSpace.mk' E z) ?_
      have hsq : inner ℝ (mgradient (𝓡∂ (n + 1)) v z) (mgradient (𝓡∂ (n + 1)) v z) =
          ‖mgradient (𝓡∂ (n + 1)) v z‖ ^ (2 : ℝ) := by
        rw [real_inner_self_eq_norm_sq, Real.rpow_two]
      simp only [X, TauCeti.PDE.pLaplaceVec_def, hsq, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; congr 1; ring
    rw [hX_eq]; exact (hh_cd.smul_section hg_cd).mdifferentiableAt one_ne_zero
  let F : E → E := fun y ↦ TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) α (φ.symm y) •
    TauCeti.PDE.metricPLaplaceVec p (chartMetricOp (n := n) (M := M) α y) (∇ vE y)
  have ht_nhds : φ.target ∈ 𝓝 (φ x) :=
    TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint (k := (∞ : ℕ∞ω))
      (by simp) α hx (by
        by_contra h; exact hint (((𝓡∂ (n + 1)).isBoundaryPoint_iff_not_isInteriorPoint x).mpr h))
  have hF_diff : DifferentiableAt ℝ F (φ x) := by
    have hρd : ContDiffAt ℝ 1 (fun y ↦ TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) α (φ.symm y))
        (φ x) := ((contDiffOn_chartVolumeDensity_comp_symm (n := n) (M := M) α).of_le
        (by simp)).contDiffAt ht_nhds
    have hGd : ContDiffAt ℝ 1 (chartMetricOp (n := n) (M := M) α) (φ x) :=
      ((contDiffOn_chartMetricOp (n := n) (M := M) α).of_le (by simp)).contDiffAt ht_nhds
    have hgd : ContDiffAt ℝ 1 (∇ vE) (φ x) :=
      ((InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp (φ x)
        (hvE_cd.fderiv_right (m := 1) (by norm_num))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hq_pos : 0 < ⟪chartMetricOp (n := n) (M := M) α (φ x) (∇ vE (φ x)), ∇ vE (φ x)⟫_ℝ := by
      rw [← chartCovec_mgradient_eq_gradient α hx (hvE_cd.differentiableAt (by norm_num)) hv_eq,
        ← inner_eq_chartMetricOp α hx, real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hg)
    have hpow_at : ContDiffAt ℝ 1 (fun t : ℝ ↦ t ^ ((p - 2) / 2))
        ⟪chartMetricOp (n := n) (M := M) α (φ x) (∇ vE (φ x)), ∇ vE (φ x)⟫_ℝ :=
      Real.contDiffAt_rpow_const (Or.inl hq_pos.ne')
    have hpowd := ContDiffAt.comp (φ x) hpow_at ((hGd.clm_apply hgd).inner ℝ hgd)
    have hvec : ContDiffAt ℝ 1 (fun y ↦ TauCeti.PDE.metricPLaplaceVec p
        (chartMetricOp (n := n) (M := M) α y) (∇ vE y)) (φ x) :=
      (hpowd.smul (hGd.clm_apply hgd)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ TauCeti.PDE.metricPLaplaceVec_def p _ _)
    exact (hρd.smul hvec).differentiableAt one_ne_zero
  have hev_F : ∀ᶠ z in 𝓝 x, ∀ k : Fin (Module.finrank ℝ E),
      TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) α z *
        T.localFrameCoeff (𝓡∂ (n + 1)) b k z (X z) = b.repr (F (φ z)) k := by
    have hvE_diff_ev : ∀ᶠ y in 𝓝 (φ x), DifferentiableAt ℝ vE y :=
      (hvE_cd.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
    have hφ_cont : ContinuousAt φ x :=
      (continuousOn_extChartAt α).continuousAt ((isOpen_extChartAt_source α).mem_nhds hx)
    filter_upwards [(isOpen_extChartAt_source α).mem_nhds hx,
      hφ_cont.eventually hvE_diff_ev, hv_eq.eventually_nhds] with z hzs hzd hzeq k
    have hzb : z ∈ T.baseSet := by
      simpa only [T, TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := 𝓡∂ (n + 1))]
        using hzs
    have hcov := chartCovec_mgradient_eq_gradient α hzs hzd hzeq
    have hX_coord : T.continuousLinearMapAt ℝ z (X z) =
        TauCeti.PDE.metricPLaplaceVec p (chartMetricOp (n := n) (M := M) α (φ z)) (∇ vE (φ z)) := by
      have hmg : mgradient (𝓡∂ (n + 1)) v z =
          T.symmL ℝ z (chartMetricOp (n := n) (M := M) α (φ z) (∇ vE (φ z))) := by
        rw [← hcov]; exact (symmL_chartMetricOp_chartCovec α hzs _).symm
      have hnorm : ‖mgradient (𝓡∂ (n + 1)) v z‖ ^ (p - 2) =
          ⟪chartMetricOp (n := n) (M := M) α (φ z) (∇ vE (φ z)), ∇ vE (φ z)⟫_ℝ ^ ((p - 2) / 2) := by
        rw [← hcov, ← inner_eq_chartMetricOp α hzs, real_inner_self_eq_norm_sq,
          ← Real.rpow_natCast ‖mgradient (𝓡∂ (n + 1)) v z‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; ring
      dsimp only [X]
      rw [TauCeti.PDE.pLaplaceVec_def, TauCeti.PDE.metricPLaplaceVec_def, hnorm, map_smul, hmg,
        T.continuousLinearMapAt_symmL hzb]
    have hrepr_eq : (T.basisAt b hzb).repr (X z) k =
        b.repr (T.continuousLinearMapAt ℝ z (X z)) k := by
      let v0 := T.continuousLinearMapAt ℝ z (X z)
      have hsum : X z = ∑ j, b.repr v0 j • T.basisAt b hzb j := by
        calc X z = T.symmL ℝ z v0 := (T.symmL_continuousLinearMapAt (R := ℝ) hzb (X z)).symm
          _ = T.symmL ℝ z (∑ j, b.repr v0 j • b j) := by rw [b.sum_repr v0]
          _ = ∑ j, b.repr v0 j • T.basisAt b hzb j := by
              rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
                rw [map_smul, TauCeti.Manifold.basisAt_apply]
      conv_lhs => rw [hsum]
      simp [map_sum, map_smul, Module.Basis.repr_self, v0]
    rw [Trivialization.localFrameCoeff_apply_of_mem_baseSet T b hzb, hrepr_eq, hX_coord]
    simp only [F, φ.left_inv hzs, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hφd : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, E) φ x :=
    (contMDiffAt_extChartAt' (I := 𝓡∂ (n + 1)) (n := 1) hxs).mdifferentiableAt one_ne_zero
  have hsum_b : ∑ k : Fin (Module.finrank ℝ E),
      mvfderiv (𝓡∂ (n + 1)) (fun z ↦ TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) α z *
        T.localFrameCoeff (𝓡∂ (n + 1)) b k z (X z)) x (chartLocalFrame (I := 𝓡∂ (n + 1)) α k x) =
      LinearMap.trace ℝ E (fderiv ℝ F (φ x)).toLinearMap := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let projk : E →L[ℝ] ℝ := (b.coord k).toContinuousLinearMap
    have hk_ev : (fun z ↦ TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) α z *
        T.localFrameCoeff (𝓡∂ (n + 1)) b k z (X z)) =ᶠ[𝓝 x] (projk ∘ F) ∘ φ :=
      hev_F.mono fun z hz ↦ hz k
    rw [hk_ev.mvfderiv_eq, chartLocalFrame_eq_symmL,
      mvfderiv_comp_apply_of_differentiableAt (projk.differentiableAt.comp (φ x) hF_diff) hφd,
      mvfderiv_extChartAt_symmL α hx, (projk.hasFDerivAt.comp (φ x) hF_diff.hasFDerivAt).fderiv]
    simp [projk, LinearMap.toMatrix_apply]; rfl
  have htrace_std : LinearMap.trace ℝ E (fderiv ℝ F (φ x)).toLinearMap =
      ∑ i : Fin (n + 1), fderiv ℝ (fun y ↦ ⟪F y, stdBasisVec i⟫_ℝ) (φ x) (stdBasisVec i) := by
    let ob := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
    rw [LinearMap.trace_eq_matrix_trace ℝ ob.toBasis, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfd_i : fderiv ℝ (fun y ↦ ⟪F y, stdBasisVec i⟫_ℝ) (φ x) =
        (innerSL ℝ (stdBasisVec i)).comp (fderiv ℝ F (φ x)) := by
      rw [show (fun y ↦ ⟪F y, stdBasisVec i⟫_ℝ) = (innerSL ℝ (stdBasisVec i)) ∘ F from
        funext fun y ↦ (real_inner_comm (F y) (stdBasisVec i)).symm]
      exact ((innerSL ℝ (stdBasisVec i)).hasFDerivAt.comp (φ x) hF_diff.hasFDerivAt).fderiv
    rw [hfd_i, ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]
    simp [ob, stdBasisVec, LinearMap.toMatrix_apply, EuclideanSpace.inner_single_right]
  refine mul_left_cancel₀ hρ_pos.ne' ?_
  rw [← divergence_pLaplaceVec_mgradient_eq_pLaplaceBeltrami hv hg,
    TauCeti.chartVolumeDensity_mul_divergence (I := 𝓡∂ (n + 1)) α hxb hX_md, hsum_b, htrace_std]
  dsimp only [F, stdBasisVec]; rw [hdiv]; ring

end DivergenceBridge

end TauCeti.Manifold
