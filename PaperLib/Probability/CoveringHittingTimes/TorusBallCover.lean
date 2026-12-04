module

public import PaperLib.Geometry.Riemannian.FlatTorus
public import PaperLib.Probability.BrownianMotion.BesselProcess

import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-!
# Flat-Torus Geodesic Distance, Cubes, and Brownian Ball Cover Times

On the `d`-dimensional unit flat torus `UnitAddTorus (Fin d) = Fin d → AddCircle (1 : ℝ)`, the
default product metric `dist` is the `L^∞` box distance rather than the Riemannian Euclidean
distance induced by `UnitAddTorus.flatMetric d`. This module introduces the canonical `L^2`
geodesic distance `PaperLib.UnitAddTorus.torusDist`, proves its exact compatibility with embedded
Euclidean balls `UnitAddTorus.torusBall` at all radii, defines closed `L^∞` torus cubes
`PaperLib.UnitAddTorus.torusCube` with their Haar volume formula, and develops the pathwise and
stochastic theory of Brownian ball cover times on `UnitAddTorus (Fin d)`, all under standard Lean
axioms:

1. **Flat-torus `L^2` distance and `L^∞` cubes**: `PaperLib.UnitAddTorus.torusDist` (`dist` in
   `WithLp 2`), symmetry, triangle inequality, translation invariance, exact ball identity
   `{z | torusDist x₀ z < r} = UnitAddTorus.torusBall x₀ r` for all `r : ℝ`, diameter bound
   `torusDist x y ≤ Real.sqrt d / 2`, and closed `L^∞` cubes `PaperLib.UnitAddTorus.torusCube`
   with Haar volume `ENNReal.ofReal (side ^ d)` for `0 ≤ side ≤ 1`.
2. **Torus Brownian motion and ball cover times**:
   `PaperLib.ProbabilityTheory.torusBrownianProcess`,
   `PaperLib.ProbabilityTheory.torusPointCoverTime`,
   `PaperLib.ProbabilityTheory.torusSubsetCoverTime`, and
   `PaperLib.ProbabilityTheory.torusCoverTime`, with monotonicity in sets, antotonicity in radii,
   union identities, vanishing above the torus covering radius `Real.sqrt d / 2`, and pointwise
   invariance of `torusCoverTime` under arbitrary random initial positions
   `X₀ : Ω → UnitAddTorus (Fin d)`.
3. **Measurability on compact target sets**: Borel measurability (`Measurable` and `AEMeasurable`)
   of `torusSubsetCoverTime` and `torusCoverTime` for compact target sets `K` along sample-path
   continuous processes via finite `(1 / (m + 1))`-nets and rational times.
4. **Almost-sure finiteness for torus Brownian motion**: for every `d : ℕ`, `0 < ε`, arbitrary
   initial state `X₀ : Ω → UnitAddTorus (Fin d)`, and `IsIndepBrownian W P`,
   `∀ᵐ ω ∂P, torusCoverTime (torusBrownianProcess X₀ W) ε ω < ⊤`, proved via independent
   unit-time Gaussian increments hitting finite torus nets.

## Main declarations

* `PaperLib.UnitAddTorus.torusDist`, `PaperLib.UnitAddTorus.setOf_torusDist_lt_eq_torusBall`,
  `PaperLib.UnitAddTorus.torusDist_le_sqrt_div_two`: flat-torus `L^2` distance, compatibility with
  `UnitAddTorus.torusBall`, and global diameter bound.
* `PaperLib.UnitAddTorus.torusCube`, `PaperLib.UnitAddTorus.volume_torusCube`: closed `L^∞` torus
  cubes and Haar volume `side ^ d`.
* `PaperLib.ProbabilityTheory.torusBrownianProcess`,
  `PaperLib.ProbabilityTheory.torusPointCoverTime`,
  `PaperLib.ProbabilityTheory.torusSubsetCoverTime`,
  `PaperLib.ProbabilityTheory.torusCoverTime`: torus Brownian process and ball cover times.
* `PaperLib.ProbabilityTheory.torusCoverTime_torusBrownianProcess_eq_zero_start`: pointwise
  invariance of full-torus cover times under arbitrary initial positions.
* `PaperLib.ProbabilityTheory.measurable_torusSubsetCoverTime`,
  `PaperLib.ProbabilityTheory.measurable_torusCoverTime`,
  `PaperLib.ProbabilityTheory.aemeasurable_torusSubsetCoverTime_torusBrownianProcess`,
  `PaperLib.ProbabilityTheory.aemeasurable_torusCoverTime_torusBrownianProcess`: measurability on
  compact target sets.
* `PaperLib.ProbabilityTheory.torusCoverTime_torusBrownianProcess_ae_lt_top`: almost-sure
  finiteness of torus Brownian cover times.

## References

* A. Dembo, Y. Peres, J. Rosen, and O. Zeitouni, *Cover times for Brownian motion and random walks
  in two dimensions*, Ann. of Math. (2) **160** (2004), no. 2, 433–464,
  `doi:10.4007/annals.2004.160.433`.
* D. Belius, *Gumbel fluctuations for cover times in the discrete torus*, Probab. Theory Related
  Fields **157** (2013), no. 3–4, 635–689, `doi:10.1007/s00440-012-0467-7`.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  `doi:10.1007/978-3-030-61871-1`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open UnitAddTorus
  (continuous_ofEuclidean isOpen_torusBall measurableSet_torusBall mem_torusBall_iff
    mem_torusBall_self ofEuclidean ofEuclidean_apply torusBall torusBall_mono)
open scoped ENNReal NNReal Topology

namespace PaperLib.UnitAddTorus

/-! ### 1. Flat-Torus `L^2` Geodesic Distance and Closed `L^∞` Cubes -/

section MetricAndCubes

variable {d : ℕ}

/-- Canonical `L^2` Riemannian distance on `UnitAddTorus (Fin d)`, defined as the `WithLp 2`
distance `dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) = √(∑ i, dist (x i) (y i) ^ 2)`. -/
def torusDist (x y : UnitAddTorus (Fin d)) : ℝ :=
  dist (WithLp.toLp 2 x) (WithLp.toLp 2 y)

/-- Definitional unfolding of `UnitAddTorus.torusDist`. -/
theorem torusDist_def (x y : UnitAddTorus (Fin d)) :
    torusDist x y = dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) := by
  rfl

/-- `torusDist` vanishes on identical points. -/
@[simp]
theorem torusDist_self (x : UnitAddTorus (Fin d)) : torusDist x x = 0 := by
  simp [torusDist_def]

/-- `torusDist` is symmetric. -/
theorem torusDist_comm (x y : UnitAddTorus (Fin d)) : torusDist x y = torusDist y x := by
  rw [torusDist_def, torusDist_def, dist_comm]

/-- `torusDist` is nonnegative. -/
theorem torusDist_nonneg (x y : UnitAddTorus (Fin d)) : 0 ≤ torusDist x y := by
  rw [torusDist_def]
  exact dist_nonneg

/-- Triangle inequality for `torusDist`. -/
theorem torusDist_triangle (x y z : UnitAddTorus (Fin d)) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  rw [torusDist_def, torusDist_def, torusDist_def]
  exact dist_triangle _ _ _

/-- `torusDist` is invariant under left translation on the additive group `UnitAddTorus (Fin d)`. -/
@[simp]
theorem torusDist_add_left (a x y : UnitAddTorus (Fin d)) :
    torusDist (a + x) (a + y) = torusDist x y := by
  rw [torusDist_def, torusDist_def, dist_eq_norm, dist_eq_norm]
  congr 1
  ext i
  simp

/-- `torusDist` is invariant under right translation on `UnitAddTorus (Fin d)`. -/
@[simp]
theorem torusDist_add_right (x y a : UnitAddTorus (Fin d)) :
    torusDist (x + a) (y + a) = torusDist x y := by
  rw [add_comm x a, add_comm y a, torusDist_add_left]

/-- `torusDist` is jointly continuous on `UnitAddTorus (Fin d) × UnitAddTorus (Fin d)`. -/
theorem continuous_torusDist :
    Continuous (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ↦ torusDist p.1 p.2) := by
  have hL : Continuous (WithLp.toLp 2 : UnitAddTorus (Fin d) → WithLp 2 (UnitAddTorus (Fin d))) :=
    (PiLp.continuous_toLp 2 fun _ : Fin d ↦ UnitAddCircle)
  exact continuous_dist.comp ((hL.comp continuous_fst).prodMk (hL.comp continuous_snd))

/-- Explicit squared-coordinate formula `torusDist x y = √(∑ i, ‖x i - y i‖ ^ 2)`. -/
theorem torusDist_eq_sqrt_sum (x y : UnitAddTorus (Fin d)) :
    torusDist x y = Real.sqrt (∑ i : Fin d, ‖x i - y i‖ ^ 2) := by
  rw [torusDist_def, dist_eq_norm, PiLp.norm_eq_of_L2]
  rfl

/-- Quotient norm bound `‖(t : UnitAddCircle)‖ ≤ |t|` for every `t : ℝ`. -/
private theorem norm_coe_unitAddCircle_le (t : ℝ) : ‖(t : UnitAddCircle)‖ ≤ |t| := by
  simpa [UnitAddCircle.norm_eq] using round_le t 0

/-- **Exact ball compatibility**: for every center `x₀ : UnitAddTorus (Fin d)` and every radius
`r : ℝ`, the open `torusDist` ball `{z | torusDist x₀ z < r}` equals `UnitAddTorus.torusBall x₀ r`.
-/
theorem setOf_torusDist_lt_eq_torusBall (x₀ : UnitAddTorus (Fin d)) (r : ℝ) :
    {z : UnitAddTorus (Fin d) | torusDist x₀ z < r} = torusBall x₀ r := by
  ext z
  simp only [Set.mem_ofPred_eq, mem_torusBall_iff]
  constructor
  · intro hlt
    let y : Fin d → ℝ := fun i ↦ (QuotientAddGroup.mk_surjective ((z - x₀) i)).choose
    have hy : ∀ i : Fin d, (y i : UnitAddCircle) = (z - x₀) i := fun i ↦
      (QuotientAddGroup.mk_surjective ((z - x₀) i)).choose_spec
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ y i - round (y i)
    refine ⟨v, ?_, ?_⟩
    · have hv_norm : ‖v‖ = torusDist x₀ z := by
        rw [torusDist_comm, torusDist_eq_sqrt_sum, EuclideanSpace.norm_eq]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 : ‖z i - x₀ i‖ = |y i - round (y i)| := by
          rw [← Pi.sub_apply, ← hy i, UnitAddCircle.norm_eq]
        have h2 : ‖v.ofLp i‖ = |y i - round (y i)| := by
          simp [v, Real.norm_eq_abs]
        rw [h2, h1]
      rwa [hv_norm]
    · ext i
      have hcast : ((y i - round (y i) : ℝ) : UnitAddCircle) = (y i : UnitAddCircle) := by
        rw [QuotientAddGroup.mk_sub]
        have hzero : ((round (y i) : ℝ) : UnitAddCircle) = 0 :=
          (QuotientAddGroup.eq_zero_iff _).mpr ⟨round (y i), by simp⟩
        simp [hzero]
      simp [v, ofEuclidean_apply, hcast, hy i]
  · rintro ⟨v, hv, rfl⟩
    have hle : torusDist x₀ (x₀ + ofEuclidean d v) ≤ ‖v‖ := by
      rw [torusDist_comm, torusDist_eq_sqrt_sum, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
      have hi : ‖(x₀ + ofEuclidean d v) i - x₀ i‖ ≤ |v.ofLp i| := by
        simpa [ofEuclidean_apply] using norm_coe_unitAddCircle_le (v.ofLp i)
      simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) hi 2
    exact hle.trans_lt hv

/-- Pointwise membership equivalence `z ∈ torusBall x₀ r ↔ torusDist x₀ z < r`. -/
theorem mem_torusBall_iff_torusDist_lt {x₀ z : UnitAddTorus (Fin d)} {r : ℝ} :
    z ∈ torusBall x₀ r ↔ torusDist x₀ z < r := by
  rw [← setOf_torusDist_lt_eq_torusBall, Set.mem_ofPred_eq]

/-- Global diameter bound on `UnitAddTorus (Fin d)`: `torusDist x y ≤ √d / 2` for all `x, y`. -/
theorem torusDist_le_sqrt_div_two (x y : UnitAddTorus (Fin d)) :
    torusDist x y ≤ Real.sqrt d / 2 := by
  rw [torusDist_eq_sqrt_sum]
  have hsum : ∑ i : Fin d, ‖x i - y i‖ ^ 2 ≤ (d : ℝ) * (1 / 2 : ℝ) ^ 2 := by
    calc ∑ i : Fin d, ‖x i - y i‖ ^ 2
        ≤ ∑ _ : Fin d, (1 / 2 : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hhalf : ‖x i - y i‖ ≤ 1 / 2 := by
            simpa using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := x i - y i)
          exact pow_le_pow_left₀ (norm_nonneg _) hhalf 2
      _ = (d : ℝ) * (1 / 2 : ℝ) ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin d, ‖x i - y i‖ ^ 2)
      ≤ Real.sqrt ((d : ℝ) * (1 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * (1 / 2) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by norm_num)]
    _ = Real.sqrt d / 2 := by ring

/-- Closed `L^∞` cube on `UnitAddTorus (Fin d)` with center `c` and side length `side`:
`{x | ∀ i, dist (x i) (c i) ≤ side / 2}`. -/
def torusCube (c : UnitAddTorus (Fin d)) (side : ℝ) : Set (UnitAddTorus (Fin d)) :=
  {x | ∀ i : Fin d, dist (x i) (c i) ≤ side / 2}

/-- Definitional unfolding of `PaperLib.UnitAddTorus.torusCube`. -/
theorem torusCube_def (c : UnitAddTorus (Fin d)) (side : ℝ) :
    torusCube c side = {x | ∀ i : Fin d, dist (x i) (c i) ≤ side / 2} := by
  rfl

/-- Membership characterization for `PaperLib.UnitAddTorus.torusCube`. -/
theorem mem_torusCube_iff {c x : UnitAddTorus (Fin d)} {side : ℝ} :
    x ∈ torusCube c side ↔ ∀ i : Fin d, dist (x i) (c i) ≤ side / 2 :=
  Iff.rfl

/-- Product-of-closed-balls representation of `torusCube`. -/
theorem torusCube_eq_univ_pi (c : UnitAddTorus (Fin d)) (side : ℝ) :
    torusCube c side = Set.univ.pi fun i : Fin d ↦ Metric.closedBall (c i) (side / 2) := by
  ext x
  simp [torusCube_def, Metric.mem_closedBall]

/-- Every `torusCube c side` is closed in `UnitAddTorus (Fin d)`. -/
theorem isClosed_torusCube (c : UnitAddTorus (Fin d)) (side : ℝ) :
    IsClosed (torusCube c side) := by
  rw [torusCube_eq_univ_pi]
  exact isClosed_set_pi fun _ _ ↦ Metric.isClosed_closedBall

/-- Every `torusCube c side` is compact in `UnitAddTorus (Fin d)`. -/
theorem isCompact_torusCube (c : UnitAddTorus (Fin d)) (side : ℝ) :
    IsCompact (torusCube c side) :=
  (isClosed_torusCube c side).isCompact

/-- Every `torusCube c side` is Borel measurable. -/
theorem measurableSet_torusCube (c : UnitAddTorus (Fin d)) (side : ℝ) :
    MeasurableSet (torusCube c side) :=
  (isClosed_torusCube c side).measurableSet

/-- The center `c` belongs to `torusCube c side` whenever `0 ≤ side`. -/
theorem mem_torusCube_self (c : UnitAddTorus (Fin d)) {side : ℝ} (hside : 0 ≤ side) :
    c ∈ torusCube c side := fun _ ↦ by
  simp [div_nonneg hside zero_le_two]

/-- `torusCube c side` is monotone in `side`. -/
theorem torusCube_mono (c : UnitAddTorus (Fin d)) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    torusCube c s₁ ⊆ torusCube c s₂ := fun _ hx i ↦
  (hx i).trans (by linarith)

/-- Haar volume of a closed ball of radius `side / 2` in `UnitAddCircle` for `0 ≤ side ≤ 1`. -/
private lemma volume_closedBall_unitAddCircle (u : UnitAddCircle) {side : ℝ}
    (h0 : 0 ≤ side) (h1 : side ≤ 1) :
    volume (Metric.closedBall u (side / 2)) = ENNReal.ofReal side := by
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · rw [AddCircle.closedBall_eq_univ_of_half_period_le (1 : ℝ) one_ne_zero u (by norm_num)]
    simp
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective u
    have hmp := UnitAddCircle.measurePreserving_mk (x - 1 / 2)
    have hmk_meas : Measurable ((↑) : ℝ → UnitAddCircle) :=
      (AddCircle.continuous_mk' 1).measurable
    rw [← hmp.map_eq, Measure.map_apply hmk_meas Metric.isClosed_closedBall.measurableSet,
      Measure.restrict_apply (Metric.isClosed_closedBall.measurableSet.preimage hmk_meas)]
    let s : Set ℝ := Set.Ioc (x - 1 / 2) (x - 1 / 2 + 1)
    have hs_sub : s ⊆ Metric.closedBall x (|(1 : ℝ)| / 2) := fun y hy ↦ by
      rw [Real.closedBall_eq_Icc]
      exact ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩
    have hpre := AddCircle.coe_real_preimage_closedBall_inter_eq (p := (1 : ℝ))
      (x := x) (ε := side / 2) s hs_sub
    have hlt_half : side / 2 < |(1 : ℝ)| / 2 := by norm_num; linarith
    rw [ite_eq_left hlt_half] at hpre
    have hinter : Metric.closedBall x (side / 2) ∩ s =
        Set.Icc (x - side / 2) (x + side / 2) := by
      rw [Real.closedBall_eq_Icc]
      refine Set.inter_eq_left.mpr fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [hpre, hinter, Real.volume_Icc]
    congr 1
    ring

/-- **Haar volume of `torusCube`**: for `0 ≤ side ≤ 1`,
`volume (torusCube c side) = ENNReal.ofReal (side ^ d)`. -/
theorem volume_torusCube (c : UnitAddTorus (Fin d)) {side : ℝ}
    (h0 : 0 ≤ side) (h1 : side ≤ 1) :
    volume (torusCube c side) = ENNReal.ofReal (side ^ d) := by
  rw [torusCube_eq_univ_pi, MeasureTheory.volume_pi_pi]
  simp_rw [volume_closedBall_unitAddCircle _ h0 h1]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow h0]

end MetricAndCubes

end PaperLib.UnitAddTorus

namespace PaperLib.ProbabilityTheory

/-! ### 2. Torus Brownian Motion and Ball Cover Time Definitions & Structural Laws -/

section CoverTimeDefs

variable {d : ℕ} {Ω : Type*}

/-- Canonical `d`-dimensional Brownian motion on `UnitAddTorus (Fin d)` starting from
`X₀ : Ω → UnitAddTorus (Fin d)` and driven by `W : Fin d → ℝ≥0 → Ω → ℝ`:
`t ↦ X₀ ω + UnitAddTorus.ofEuclidean d (WithLp.toLp 2 fun i ↦ W i t ω)`. -/
def torusBrownianProcess (X₀ : Ω → UnitAddTorus (Fin d)) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : UnitAddTorus (Fin d) :=
  X₀ ω + ofEuclidean d (WithLp.toLp 2 fun i ↦ W i t ω)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.torusBrownianProcess`. -/
theorem torusBrownianProcess_def (X₀ : Ω → UnitAddTorus (Fin d)) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    torusBrownianProcess X₀ W t ω =
      X₀ ω + ofEuclidean d (WithLp.toLp 2 fun i ↦ W i t ω) := by
  rfl

/-- Coordinate evaluation of `torusBrownianProcess`. -/
@[simp]
theorem torusBrownianProcess_apply (X₀ : Ω → UnitAddTorus (Fin d)) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) (i : Fin d) :
    torusBrownianProcess X₀ W t ω i = X₀ ω i + (W i t ω : UnitAddCircle) := by
  rw [torusBrownianProcess_def, Pi.add_apply, ofEuclidean_apply]

/-- Additive shift identity `torusBrownianProcess X₀ W t ω = X₀ ω + torusBrownianProcess 0 W t ω`.
-/
theorem torusBrownianProcess_eq_add_zero_start (X₀ : Ω → UnitAddTorus (Fin d))
    (W : Fin d → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    torusBrownianProcess X₀ W t ω = X₀ ω + torusBrownianProcess 0 W t ω := by
  ext i
  simp

/-- Path continuity of `torusBrownianProcess` whenever each coordinate path `W i · ω` is
continuous. -/
theorem continuous_torusBrownianProcess_of_continuous (X₀ : Ω → UnitAddTorus (Fin d))
    {W : Fin d → ℝ≥0 → Ω → ℝ} {ω : Ω} (hW : ∀ i : Fin d, Continuous (fun t : ℝ≥0 ↦ W i t ω)) :
    Continuous (fun t : ℝ≥0 ↦ torusBrownianProcess X₀ W t ω) := by
  refine continuous_const.add ((continuous_ofEuclidean d).comp ?_)
  exact (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).comp (continuous_pi hW)

/-- Extended first hitting time `τ_ε(x) ∈ ℝ≥0∞` of the open geodesic ball
`UnitAddTorus.torusBall x ε` by a torus-valued process `X : ℝ≥0 → Ω → UnitAddTorus (Fin d)`. -/
def torusPointCoverTime (X : ℝ≥0 → Ω → UnitAddTorus (Fin d)) (x : UnitAddTorus (Fin d))
    (ε : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : X t ω ∈ torusBall x ε), (t : ℝ≥0∞)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.torusPointCoverTime`. -/
theorem torusPointCoverTime_def (X : ℝ≥0 → Ω → UnitAddTorus (Fin d)) (x : UnitAddTorus (Fin d))
    (ε : ℝ) (ω : Ω) :
    torusPointCoverTime X x ε ω =
      ⨅ (t : ℝ≥0) (_ : X t ω ∈ torusBall x ε), (t : ℝ≥0∞) := by
  rfl

/-- Extended subset `ε`-cover time `C_ε(S) = ⨆ x ∈ S, τ_ε(x) ∈ ℝ≥0∞` of a target subset
`S : Set (UnitAddTorus (Fin d))`. -/
def torusSubsetCoverTime (X : ℝ≥0 → Ω → UnitAddTorus (Fin d)) (S : Set (UnitAddTorus (Fin d)))
    (ε : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ x ∈ S, torusPointCoverTime X x ε ω

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.torusSubsetCoverTime`. -/
theorem torusSubsetCoverTime_def (X : ℝ≥0 → Ω → UnitAddTorus (Fin d))
    (S : Set (UnitAddTorus (Fin d))) (ε : ℝ) (ω : Ω) :
    torusSubsetCoverTime X S ε ω = ⨆ x ∈ S, torusPointCoverTime X x ε ω := by
  rfl

/-- Extended full-torus `ε`-cover time `C_ε = C_ε(Set.univ) ∈ ℝ≥0∞`. -/
def torusCoverTime (X : ℝ≥0 → Ω → UnitAddTorus (Fin d)) (ε : ℝ) (ω : Ω) : ℝ≥0∞ :=
  torusSubsetCoverTime X Set.univ ε ω

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.torusCoverTime`. -/
theorem torusCoverTime_def (X : ℝ≥0 → Ω → UnitAddTorus (Fin d)) (ε : ℝ) (ω : Ω) :
    torusCoverTime X ε ω = torusSubsetCoverTime X Set.univ ε ω := by
  rfl

/-- The cover time of the empty target set vanishes. -/
@[simp]
theorem torusSubsetCoverTime_empty (X : ℝ≥0 → Ω → UnitAddTorus (Fin d)) (ε : ℝ) (ω : Ω) :
    torusSubsetCoverTime X ∅ ε ω = 0 := by
  simp [torusSubsetCoverTime_def]

/-- The subset cover time of a singleton `{x}` equals `torusPointCoverTime X x ε ω`. -/
@[simp]
theorem torusSubsetCoverTime_singleton (X : ℝ≥0 → Ω → UnitAddTorus (Fin d))
    (x : UnitAddTorus (Fin d)) (ε : ℝ) (ω : Ω) :
    torusSubsetCoverTime X {x} ε ω = torusPointCoverTime X x ε ω := by
  simp [torusSubsetCoverTime_def]

/-- `torusSubsetCoverTime` is monotone with respect to target set inclusion `S₁ ⊆ S₂`. -/
theorem torusSubsetCoverTime_mono_set (X : ℝ≥0 → Ω → UnitAddTorus (Fin d))
    {S₁ S₂ : Set (UnitAddTorus (Fin d))} (hS : S₁ ⊆ S₂) (ε : ℝ) (ω : Ω) :
    torusSubsetCoverTime X S₁ ε ω ≤ torusSubsetCoverTime X S₂ ε ω := by
  rw [torusSubsetCoverTime_def, torusSubsetCoverTime_def]
  exact iSup₂_le fun x hx ↦ le_biSup (fun y ↦ torusPointCoverTime X y ε ω) (hS hx)

/-- Binary union law: `torusSubsetCoverTime X (S₁ ∪ S₂) ε ω` is the supremum of the two subset
cover times. -/
theorem torusSubsetCoverTime_union (X : ℝ≥0 → Ω → UnitAddTorus (Fin d))
    (S₁ S₂ : Set (UnitAddTorus (Fin d))) (ε : ℝ) (ω : Ω) :
    torusSubsetCoverTime X (S₁ ∪ S₂) ε ω =
      torusSubsetCoverTime X S₁ ε ω ⊔ torusSubsetCoverTime X S₂ ε ω := by
  simp only [torusSubsetCoverTime_def, iSup_union]

/-- `torusPointCoverTime` is antitone in the ball radius `ε₁ ≤ ε₂`. -/
theorem torusPointCoverTime_anti_radius (X : ℝ≥0 → Ω → UnitAddTorus (Fin d))
    (x : UnitAddTorus (Fin d)) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (ω : Ω) :
    torusPointCoverTime X x ε₂ ω ≤ torusPointCoverTime X x ε₁ ω := by
  rw [torusPointCoverTime_def, torusPointCoverTime_def]
  refine le_iInf₂ fun t ht ↦ iInf₂_le t (torusBall_mono x hε ht)

/-- `torusSubsetCoverTime` is antitone in the ball radius `ε₁ ≤ ε₂`. -/
theorem torusSubsetCoverTime_anti_radius (X : ℝ≥0 → Ω → UnitAddTorus (Fin d))
    (S : Set (UnitAddTorus (Fin d))) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (ω : Ω) :
    torusSubsetCoverTime X S ε₂ ω ≤ torusSubsetCoverTime X S ε₁ ω := by
  rw [torusSubsetCoverTime_def, torusSubsetCoverTime_def]
  exact iSup₂_mono fun x _ ↦ torusPointCoverTime_anti_radius X x hε ω

/-- Exact vanishing above the torus covering radius: if `√d / 2 < ε`, then a single `ε`-ball around
`X 0 ω` already covers `UnitAddTorus (Fin d)` at `t = 0`, so `torusCoverTime X ε ω = 0`. -/
theorem torusCoverTime_of_sqrt_div_two_lt (X : ℝ≥0 → Ω → UnitAddTorus (Fin d)) {ε : ℝ}
    (hε : Real.sqrt d / 2 < ε) (ω : Ω) :
    torusCoverTime X ε ω = 0 := by
  rw [torusCoverTime_def, torusSubsetCoverTime_def]
  refine nonpos_iff_eq_zero.mp (iSup₂_le fun x _ ↦ ?_)
  rw [torusPointCoverTime_def]
  have hmem : X 0 ω ∈ torusBall x ε := by
    rw [PaperLib.UnitAddTorus.mem_torusBall_iff_torusDist_lt]
    exact (PaperLib.UnitAddTorus.torusDist_le_sqrt_div_two x (X 0 ω)).trans_lt hε
  exact (iInf₂_le (0 : ℝ≥0) hmem).trans_eq ENNReal.coe_zero

/-- **Pointwise initial-position invariance**: for EVERY initial map `X₀ : Ω → UnitAddTorus (Fin d)`
and every `ω : Ω`, `torusCoverTime (torusBrownianProcess X₀ W) ε ω` equals the zero-start cover time
`torusCoverTime (torusBrownianProcess 0 W) ε ω`. -/
theorem torusCoverTime_torusBrownianProcess_eq_zero_start (X₀ : Ω → UnitAddTorus (Fin d))
    (W : Fin d → ℝ≥0 → Ω → ℝ) (ε : ℝ) (ω : Ω) :
    torusCoverTime (torusBrownianProcess X₀ W) ε ω =
      torusCoverTime (torusBrownianProcess 0 W) ε ω := by
  simp only [torusCoverTime_def, torusSubsetCoverTime_def, Set.mem_univ, iSup_true]
  have hpt : ∀ x : UnitAddTorus (Fin d),
      torusPointCoverTime (torusBrownianProcess X₀ W) x ε ω =
        torusPointCoverTime (torusBrownianProcess 0 W) (x - X₀ ω) ε ω := by
    intro x
    simp only [torusPointCoverTime_def, PaperLib.UnitAddTorus.mem_torusBall_iff_torusDist_lt,
      torusBrownianProcess_eq_add_zero_start X₀ W _ ω]
    have hdist : ∀ t : ℝ≥0,
        PaperLib.UnitAddTorus.torusDist x (X₀ ω + torusBrownianProcess 0 W t ω) =
          PaperLib.UnitAddTorus.torusDist (x - X₀ ω) (torusBrownianProcess 0 W t ω) :=
      fun t ↦ by
        calc PaperLib.UnitAddTorus.torusDist x (X₀ ω + torusBrownianProcess 0 W t ω)
            = PaperLib.UnitAddTorus.torusDist (X₀ ω + (x - X₀ ω))
                (X₀ ω + torusBrownianProcess 0 W t ω) := by
              congr 1; abel
          _ = PaperLib.UnitAddTorus.torusDist (x - X₀ ω) (torusBrownianProcess 0 W t ω) :=
              PaperLib.UnitAddTorus.torusDist_add_left _ _ _
    simp_rw [hdist]
  simp_rw [hpt]
  exact (Equiv.subRight (X₀ ω)).iSup_comp (g := fun y ↦
    torusPointCoverTime (torusBrownianProcess 0 W) y ε ω)

end CoverTimeDefs

/-! ### 3. Borel Measurability of Compact-Target Subset Cover Times -/

section Measurability

variable {d : ℕ} {Ω : Type*}

/-- Finite `δ`-net inside a compact subset `K : Set (UnitAddTorus (Fin d))`. -/
private lemma exists_finset_torusDist_net {K : Set (UnitAddTorus (Fin d))} (hK : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset (UnitAddTorus (Fin d)), (↑F : Set (UnitAddTorus (Fin d))) ⊆ K ∧
      ∀ x ∈ K, ∃ z ∈ F, PaperLib.UnitAddTorus.torusDist x z < δ := by
  classical
  obtain ⟨F_sub, hcov⟩ := hK.elim_finite_subcover
    (fun z : K ↦ torusBall z.1 δ)
    (fun z ↦ isOpen_torusBall z.1 δ)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, mem_torusBall_self x hδ⟩)
  refine ⟨F_sub.image Subtype.val, ?_, fun x hx ↦ ?_⟩
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨y, _, rfl⟩
    exact y.2
  · obtain ⟨z, hzF, hxz⟩ := Set.mem_iUnion₂.mp (hcov hx)
    rw [PaperLib.UnitAddTorus.mem_torusBall_iff_torusDist_lt,
      PaperLib.UnitAddTorus.torusDist_comm] at hxz
    exact ⟨z.1, Finset.mem_image_of_mem Subtype.val hzF, hxz⟩

/-- Deterministic characterization of `∀ x ∈ K, ∃ t ∈ Icc 0 S, X t ω ∈ torusBall x ε` for a
compact target set `K` and continuous path `t ↦ X t ω` via a countable sequence of finite nets and
rational times. -/
private lemma forall_mem_compact_exists_hit_iff {K : Set (UnitAddTorus (Fin d))}
    (F : ℕ → Finset (UnitAddTorus (Fin d)))
    (hFK : ∀ m, (↑(F m) : Set (UnitAddTorus (Fin d))) ⊆ K)
    (hFnet : ∀ m, ∀ x ∈ K, ∃ z ∈ F m, PaperLib.UnitAddTorus.torusDist x z < 1 / (m + 1 : ℝ))
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) (S : ℝ≥0)
    {γ : ℝ≥0 → UnitAddTorus (Fin d)} (hγ : Continuous γ) :
    (∀ x ∈ K, ∃ t ∈ Set.Icc (0 : ℝ≥0) S, γ t ∈ torusBall x ε) ↔
      ∃ m : ℕ, 1 / (m + 1 : ℝ) < ε ∧
        ∀ z ∈ F m, ∃ r : ℚ, 0 ≤ r ∧ Real.toNNReal r ≤ S ∧
          γ (Real.toNNReal r) ∈ torusBall z (ε - 1 / (m + 1 : ℝ)) := by
  constructor
  · intro hhit
    let U : ℕ → Set (UnitAddTorus (Fin d)) := fun k ↦
      ⋃ (r : ℚ) (_ : 0 ≤ r ∧ Real.toNNReal r ≤ S),
        torusBall (γ (Real.toNNReal r)) (ε - 2 / (k + 1 : ℝ))
    have hU_open : ∀ k, IsOpen (U k) := fun k ↦
      isOpen_iUnion fun r ↦ isOpen_iUnion fun _ ↦ isOpen_torusBall _ _
    have hU_mono : Monotone U := fun k₁ k₂ hk x hx ↦ by
      obtain ⟨r, hr_mem⟩ := Set.mem_iUnion.mp hx
      obtain ⟨hr, hx_ball⟩ := Set.mem_iUnion.mp hr_mem
      refine Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨hr, ?_⟩⟩
      refine torusBall_mono _ ?_ hx_ball
      have hdiv : 2 / (k₂ + 1 : ℝ) ≤ 2 / (k₁ + 1 : ℝ) :=
        div_le_div_of_nonneg_left zero_le_two (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hk 1)
      linarith
    have hK_cov : K ⊆ ⋃ k : ℕ, U k := by
      intro x hx
      obtain ⟨t, htS, hxt⟩ := hhit x hx
      rw [PaperLib.UnitAddTorus.mem_torusBall_iff_torusDist_lt] at hxt
      let δ : ℝ := ε - PaperLib.UnitAddTorus.torusDist x (γ t)
      have hδ : 0 < δ := sub_pos.mpr hxt
      obtain ⟨k, hk⟩ := exists_nat_gt (4 / δ)
      have hk_bound : 2 / (k + 1 : ℝ) < δ / 2 := by
        have hpos_k : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ hpos_k]
        have h1 : 4 < (k : ℝ) * δ := (div_lt_iff₀ hδ).mp hk
        linarith
      have hopen_s : IsOpen (γ ⁻¹' torusBall (γ t) (δ / 2)) :=
        (isOpen_torusBall (γ t) (δ / 2)).preimage hγ
      have ht_mem : t ∈ γ ⁻¹' torusBall (γ t) (δ / 2) :=
        mem_torusBall_self (γ t) (half_pos hδ)
      obtain ⟨r, hr0, hrS, hrt⟩ : ∃ r : ℚ, 0 ≤ r ∧ Real.toNNReal r ≤ S ∧
          PaperLib.UnitAddTorus.torusDist (γ (Real.toNNReal r)) (γ t) < δ / 2 := by
        by_cases hS0 : S = 0
        · have ht0 : t = 0 := le_antisymm (htS.2.trans_eq hS0) (by simp)
          subst ht0 hS0
          refine ⟨0, le_rfl, by simp, ?_⟩
          simpa using half_pos hδ
        · obtain ⟨η, hη_pos, hball⟩ := Metric.isOpen_iff.mp hopen_s t ht_mem
          by_cases ht_zero : t = 0
          · subst ht_zero
            let b : ℝ := min (S : ℝ) η
            have hb_pos : 0 < b := lt_min (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hS0)) hη_pos
            obtain ⟨r, hr0_lt, hrb⟩ := exists_rat_btwn hb_pos
            have hr0 : (0 : ℚ) ≤ r := by exact_mod_cast hr0_lt.le
            have hr_nn : (Real.toNNReal r : ℝ) = (r : ℝ) :=
              Real.coe_toNNReal _ (by exact_mod_cast hr0)
            have hrS : Real.toNNReal r ≤ S := by
              rw [← NNReal.coe_le_coe, hr_nn]
              exact hrb.le.trans (min_le_left _ _)
            have hin_ball : γ (Real.toNNReal r) ∈ torusBall (γ 0) (δ / 2) := by
              apply hball
              rw [Metric.mem_ball, NNReal.dist_eq, hr_nn, NNReal.coe_zero, sub_zero,
                abs_of_pos (by exact_mod_cast hr0_lt)]
              exact hrb.trans_le (min_le_right _ _)
            rw [PaperLib.UnitAddTorus.mem_torusBall_iff_torusDist_lt,
              PaperLib.UnitAddTorus.torusDist_comm] at hin_ball
            exact ⟨r, hr0, hrS, hin_ball⟩
          · let a : ℝ := max 0 ((t : ℝ) - η / 2)
            have ha_lt : a < (t : ℝ) := max_lt (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht_zero))
              (by linarith)
            obtain ⟨r, har, hrt_lt⟩ := exists_rat_btwn ha_lt
            have hr_real_nn : 0 ≤ (r : ℝ) := (le_max_left _ _).trans har.le
            have hr0 : (0 : ℚ) ≤ r := by exact_mod_cast hr_real_nn
            have hr_nn : (Real.toNNReal r : ℝ) = (r : ℝ) := Real.coe_toNNReal _ hr_real_nn
            have hrS : Real.toNNReal r ≤ S := by
              rw [← NNReal.coe_le_coe, hr_nn]
              exact hrt_lt.le.trans htS.2
            have hin_ball : γ (Real.toNNReal r) ∈ torusBall (γ t) (δ / 2) := by
              apply hball
              rw [Metric.mem_ball, NNReal.dist_eq, hr_nn, abs_sub_lt_iff]
              have hge : (t : ℝ) - η / 2 ≤ a := le_max_right _ _
              exact ⟨by linarith, by linarith⟩
            rw [PaperLib.UnitAddTorus.mem_torusBall_iff_torusDist_lt,
              PaperLib.UnitAddTorus.torusDist_comm] at hin_ball
            exact ⟨r, hr0, hrS, hin_ball⟩
      refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨⟨hr0, hrS⟩, ?_⟩⟩⟩
      rw [PaperLib.UnitAddTorus.mem_torusBall_iff_torusDist_lt]
      have htri := PaperLib.UnitAddTorus.torusDist_triangle (γ (Real.toNNReal r)) (γ t) x
      rw [PaperLib.UnitAddTorus.torusDist_comm (γ t) x] at htri
      dsimp [δ] at hrt hk_bound
      linarith
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
      have hlt_ε : 1 / (k + 1 : ℝ) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
        linarith
      refine ⟨k, hlt_ε, fun z hz ↦ False.elim (Set.notMem_empty z (hFK k hz))⟩
    · obtain ⟨F_idx, hsub_U⟩ := hK.elim_finite_subcover U hU_open hK_cov
      let k₀ : ℕ := F_idx.sup id
      have hK_Uk₀ : K ⊆ U k₀ := fun x hx ↦ by
        obtain ⟨j, hjF, hxj⟩ := Set.mem_iUnion₂.mp (hsub_U hx)
        exact hU_mono (Finset.le_sup (f := id) hjF) hxj
      obtain ⟨x₀, hx₀K⟩ := hKne
      obtain ⟨r₀, hr₀_mem⟩ := Set.mem_iUnion.mp (hK_Uk₀ hx₀K)
      obtain ⟨_, hball₀⟩ := Set.mem_iUnion.mp hr₀_mem
      rw [PaperLib.UnitAddTorus.mem_torusBall_iff_torusDist_lt] at hball₀
      have hrad_pos : 0 < ε - 2 / (k₀ + 1 : ℝ) :=
        (PaperLib.UnitAddTorus.torusDist_nonneg _ _).trans_lt hball₀
      have hlt_ε : 1 / (k₀ + 1 : ℝ) < ε := by
        have : 1 / (k₀ + 1 : ℝ) < 2 / (k₀ + 1 : ℝ) :=
          div_lt_div_of_pos_right one_lt_two (by positivity)
        linarith
      refine ⟨k₀, hlt_ε, fun z hz ↦ ?_⟩
      obtain ⟨r, hr_mem⟩ := Set.mem_iUnion.mp (hK_Uk₀ (hFK k₀ hz))
      obtain ⟨⟨hr0, hrS⟩, hzr⟩ := Set.mem_iUnion.mp hr_mem
      refine ⟨r, hr0, hrS, ?_⟩
      rw [PaperLib.UnitAddTorus.mem_torusBall_iff_torusDist_lt] at hzr ⊢
      rw [PaperLib.UnitAddTorus.torusDist_comm]
      have : 1 / (k₀ + 1 : ℝ) ≤ 2 / (k₀ + 1 : ℝ) :=
        div_le_div_of_nonneg_right one_le_two (by positivity)
      linarith
  · rintro ⟨m, _hm_lt, hm_hit⟩ x hx
    obtain ⟨z, hzF, hxz⟩ := hFnet m x hx
    obtain ⟨r, _hr0, hrS, hrz⟩ := hm_hit z hzF
    refine ⟨Real.toNNReal r, ⟨by simp, hrS⟩, ?_⟩
    rw [PaperLib.UnitAddTorus.mem_torusBall_iff_torusDist_lt] at hrz ⊢
    have htri := PaperLib.UnitAddTorus.torusDist_triangle x z (γ (Real.toNNReal r))
    linarith

/-- **Borel measurability of `torusSubsetCoverTime`**: for a compact target set
`K : Set (UnitAddTorus (Fin d))`, `0 < ε`, and a process `X : ℝ≥0 → Ω → UnitAddTorus (Fin d)` with
measurable evaluations `∀ t, Measurable (X t)` and continuous sample paths
`∀ ω, Continuous (fun t ↦ X t ω)`, `torusSubsetCoverTime X K ε` is Borel measurable. -/
theorem measurable_torusSubsetCoverTime [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → UnitAddTorus (Fin d)} (hX_meas : ∀ t : ℝ≥0, Measurable (X t))
    (hX_cont : ∀ ω : Ω, Continuous (fun t : ℝ≥0 ↦ X t ω))
    {K : Set (UnitAddTorus (Fin d))} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    Measurable (torusSubsetCoverTime X K ε) := by
  have hnet : ∀ m : ℕ, ∃ F : Finset (UnitAddTorus (Fin d)),
      (↑F : Set (UnitAddTorus (Fin d))) ⊆ K ∧
        ∀ x ∈ K, ∃ z ∈ F, PaperLib.UnitAddTorus.torusDist x z < 1 / (m + 1 : ℝ) :=
    fun m ↦ exists_finset_torusDist_net hK (by positivity)
  choose F hFK hFnet using hnet
  refine measurable_of_Iio fun b ↦ ?_
  have heq : torusSubsetCoverTime X K ε ⁻¹' Set.Iio b =
      ⋃ (p : ℚ) (_ : 0 ≤ p ∧ (Real.toNNReal p : ℝ≥0∞) < b)
        (m : ℕ) (_ : 1 / (m + 1 : ℝ) < ε),
        ⋂ z ∈ F m,
          ⋃ (r : ℚ) (_ : 0 ≤ r ∧ Real.toNNReal r ≤ Real.toNNReal p),
            X (Real.toNNReal r) ⁻¹' torusBall z (ε - 1 / (m + 1 : ℝ)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_iInter, exists_prop]
    constructor
    · intro hlt
      obtain ⟨p, hp0, hcov_lt, hpb⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hlt
      have hhit : ∀ x ∈ K, ∃ t ∈ Set.Icc (0 : ℝ≥0) (Real.toNNReal p),
          X t ω ∈ torusBall x ε := by
        intro x hx
        have hx_lt : torusPointCoverTime X x ε ω < (Real.toNNReal p : ℝ≥0∞) :=
          (le_biSup (fun y ↦ torusPointCoverTime X y ε ω) hx).trans_lt hcov_lt
        rw [torusPointCoverTime_def, iInf_lt_iff] at hx_lt
        obtain ⟨t, ht_lt⟩ := hx_lt
        rw [iInf_lt_iff] at ht_lt
        obtain ⟨hmem, ht_p⟩ := ht_lt
        exact ⟨t, ⟨by simp, ENNReal.coe_le_coe.mp ht_p.le⟩, hmem⟩
      obtain ⟨m, hm_ε, hm_hit⟩ :=
        (forall_mem_compact_exists_hit_iff F hFK hFnet hK hε (Real.toNNReal p) (hX_cont ω)).mp hhit
      exact ⟨p, ⟨hp0, hpb⟩, m, hm_ε, fun z hz ↦
        let ⟨r, hr0, hrp, hrz⟩ := hm_hit z hz
        ⟨r, ⟨hr0, hrp⟩, hrz⟩⟩
    · rintro ⟨p, ⟨hp0, hpb⟩, m, hm_ε, hm_hit⟩
      have hhit : ∀ x ∈ K, ∃ t ∈ Set.Icc (0 : ℝ≥0) (Real.toNNReal p),
          X t ω ∈ torusBall x ε :=
        (forall_mem_compact_exists_hit_iff F hFK hFnet hK hε (Real.toNNReal p) (hX_cont ω)).mpr
          ⟨m, hm_ε, fun z hz ↦
            let ⟨r, ⟨hr0, hrp⟩, hrz⟩ := hm_hit z hz
            ⟨r, hr0, hrp, hrz⟩⟩
      have hle_p : torusSubsetCoverTime X K ε ω ≤ (Real.toNNReal p : ℝ≥0∞) := by
        rw [torusSubsetCoverTime_def]
        refine iSup₂_le fun x hx ↦ ?_
        obtain ⟨t, ht_p, hxt⟩ := hhit x hx
        exact (iInf₂_le t hxt).trans (ENNReal.coe_le_coe.mpr ht_p.2)
      exact hle_p.trans_lt hpb
  rw [heq]
  refine MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦
      Finset.measurableSet_biInter (F m) fun z _ ↦
        MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun _ ↦
          (measurableSet_torusBall z _).preimage (hX_meas (Real.toNNReal r))

/-- Borel measurability of the full-torus cover time `torusCoverTime X ε` for `0 < ε`. -/
theorem measurable_torusCoverTime [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → UnitAddTorus (Fin d)} (hX_meas : ∀ t : ℝ≥0, Measurable (X t))
    (hX_cont : ∀ ω : Ω, Continuous (fun t : ℝ≥0 ↦ X t ω)) {ε : ℝ} (hε : 0 < ε) :
    Measurable (torusCoverTime X ε) :=
  measurable_torusSubsetCoverTime hX_meas hX_cont isCompact_univ hε

/-- **`AEMeasurable` compact-subset cover time for `torusBrownianProcess`**: under
`IsIndepBrownian W P` and `AEMeasurable X₀ P`, the subset cover time
`torusSubsetCoverTime (torusBrownianProcess X₀ W) K ε` is `P`-almost-everywhere measurable for
every compact `K` and `0 < ε`. -/
theorem aemeasurable_torusSubsetCoverTime_torusBrownianProcess [MeasurableSpace Ω]
    {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    {X₀ : Ω → UnitAddTorus (Fin d)} (hX₀ : AEMeasurable X₀ P)
    {K : Set (UnitAddTorus (Fin d))} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    AEMeasurable (torusSubsetCoverTime (torusBrownianProcess X₀ W) K ε) P := by
  have := hW.1.isProbabilityMeasure
  have hnet : ∀ m : ℕ, ∃ F : Finset (UnitAddTorus (Fin d)),
      (↑F : Set (UnitAddTorus (Fin d))) ⊆ K ∧
        ∀ x ∈ K, ∃ z ∈ F, PaperLib.UnitAddTorus.torusDist x z < 1 / (m + 1 : ℝ) :=
    fun m ↦ exists_finset_torusDist_net hK (by positivity)
  choose F hFK hFnet using hnet
  have hae_cont : ∀ᵐ ω ∂P,
      Continuous (fun t : ℝ≥0 ↦ torusBrownianProcess X₀ W t ω) := by
    filter_upwards [ae_all_iff.mpr hW.ae_continuous] with ω hω
    exact continuous_torusBrownianProcess_of_continuous X₀ hω
  have hX_aemeas : ∀ t : ℝ≥0, AEMeasurable (torusBrownianProcess X₀ W t) P := fun t ↦ by
    have hvec : AEMeasurable (fun ω ↦ WithLp.toLp 2 fun i : Fin d ↦ W i t ω) P :=
      (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).measurable.comp_aemeasurable
        (AEMeasurable.of_eval fun i ↦ (hW.1.coord i).aemeasurable t)
    exact hX₀.add ((continuous_ofEuclidean d).measurable.comp_aemeasurable hvec)
  refine (nullMeasurable_of_Iio (μ := P) fun b ↦ ?_).aemeasurable
  let E : Set Ω :=
    ⋃ (p : ℚ) (_ : 0 ≤ p ∧ (Real.toNNReal p : ℝ≥0∞) < b)
      (m : ℕ) (_ : 1 / (m + 1 : ℝ) < ε),
      ⋂ z ∈ F m,
        ⋃ (r : ℚ) (_ : 0 ≤ r ∧ Real.toNNReal r ≤ Real.toNNReal p),
          torusBrownianProcess X₀ W (Real.toNNReal r) ⁻¹'
            torusBall z (ε - 1 / (m + 1 : ℝ))
  have hE_null : NullMeasurableSet E P :=
    NullMeasurableSet.iUnion fun p ↦ NullMeasurableSet.iUnion fun _ ↦
      NullMeasurableSet.iUnion fun m ↦ NullMeasurableSet.iUnion fun _ ↦
        NullMeasurableSet.biInter (F m).countable_toSet fun z _ ↦
          NullMeasurableSet.iUnion fun r ↦ NullMeasurableSet.iUnion fun _ ↦
            (hX_aemeas (Real.toNNReal r)).nullMeasurable
              (measurableSet_torusBall z _)
  refine hE_null.congr (hae_cont.mono fun ω hcont ↦ ?_)
  simp only [E, Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_iInter, exists_prop]
  constructor
  · rintro ⟨p, ⟨hp0, hpb⟩, m, hm_ε, hm_hit⟩
    have hhit :=
      (forall_mem_compact_exists_hit_iff F hFK hFnet hK hε (Real.toNNReal p) hcont).mpr
        ⟨m, hm_ε, fun z hz ↦
          let ⟨r, ⟨hr0, hrp⟩, hrz⟩ := hm_hit z hz
          ⟨r, hr0, hrp, hrz⟩⟩
    have hle_p : torusSubsetCoverTime (torusBrownianProcess X₀ W) K ε ω ≤
        (Real.toNNReal p : ℝ≥0∞) := by
      rw [torusSubsetCoverTime_def]
      refine iSup₂_le fun x hx ↦ ?_
      obtain ⟨t, ht_p, hxt⟩ := hhit x hx
      exact (iInf₂_le t hxt).trans (ENNReal.coe_le_coe.mpr ht_p.2)
    exact hle_p.trans_lt hpb
  · intro hlt
    obtain ⟨p, hp0, hcov_lt, hpb⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hlt
    have hhit : ∀ x ∈ K, ∃ t ∈ Set.Icc (0 : ℝ≥0) (Real.toNNReal p),
        torusBrownianProcess X₀ W t ω ∈ torusBall x ε := by
      intro x hx
      have hx_lt : torusPointCoverTime (torusBrownianProcess X₀ W) x ε ω <
          (Real.toNNReal p : ℝ≥0∞) :=
        (le_biSup (fun y ↦ torusPointCoverTime (torusBrownianProcess X₀ W) y ε ω) hx).trans_lt
          hcov_lt
      rw [torusPointCoverTime_def, iInf_lt_iff] at hx_lt
      obtain ⟨t, ht_lt⟩ := hx_lt
      rw [iInf_lt_iff] at ht_lt
      obtain ⟨hmem, ht_p⟩ := ht_lt
      exact ⟨t, ⟨by simp, ENNReal.coe_le_coe.mp ht_p.le⟩, hmem⟩
    obtain ⟨m, hm_ε, hm_hit⟩ :=
      (forall_mem_compact_exists_hit_iff F hFK hFnet hK hε (Real.toNNReal p) hcont).mp hhit
    exact ⟨p, ⟨hp0, hpb⟩, m, hm_ε, fun z hz ↦
      let ⟨r, hr0, hrp, hrz⟩ := hm_hit z hz
      ⟨r, ⟨hr0, hrp⟩, hrz⟩⟩

/-- `AEMeasurable` full-torus cover time `torusCoverTime (torusBrownianProcess X₀ W) ε` for ANY
initial map `X₀ : Ω → UnitAddTorus (Fin d)` (not even required measurable) and `0 < ε`. -/
theorem aemeasurable_torusCoverTime_torusBrownianProcess [MeasurableSpace Ω]
    {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    (X₀ : Ω → UnitAddTorus (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    AEMeasurable (torusCoverTime (torusBrownianProcess X₀ W) ε) P := by
  have heq : torusCoverTime (torusBrownianProcess X₀ W) ε =
      torusSubsetCoverTime (torusBrownianProcess 0 W) Set.univ ε :=
    funext fun ω ↦ torusCoverTime_torusBrownianProcess_eq_zero_start X₀ W ε ω
  rw [heq]
  exact aemeasurable_torusSubsetCoverTime_torusBrownianProcess hW aemeasurable_const
    isCompact_univ hε

end Measurability

/-! ### 4. Almost-Sure Finiteness of Torus Brownian Cover Times -/

section AlmostSureFiniteness

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Half-open grid cell `((↑) : ℝ → UnitAddCircle) '' Ico (m / M) ((m + 1) / M)` is Borel
measurable in `UnitAddCircle`. -/
private lemma measurableSet_coe_image_Ico {M : ℕ} (hM : 0 < M) (m : Fin M) :
    MeasurableSet (((↑) : ℝ → UnitAddCircle) ''
      Set.Ico ((m : ℝ) / M) (((m : ℕ) + 1 : ℝ) / M)) := by
  have hlt : ((m : ℝ) / M) < (((m : ℕ) + 1 : ℝ) / M) := by
    refine div_lt_div_of_pos_right ?_ (Nat.cast_pos.mpr hM)
    exact_mod_cast Nat.lt_succ_self (m : ℕ)
  have hsplit : Set.Ico ((m : ℝ) / M) (((m : ℕ) + 1 : ℝ) / M) =
      {(m : ℝ) / M} ∪ Set.Ioo ((m : ℝ) / M) (((m : ℕ) + 1 : ℝ) / M) := by
    ext t
    simp only [Set.mem_Ico, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).imp Eq.symm fun h ↦ ⟨h, h2⟩,
      fun h ↦ h.elim (fun heq ↦ ⟨heq.ge, heq ▸ hlt⟩) fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩⟩
  rw [hsplit, Set.image_union, Set.image_singleton]
  exact (measurableSet_singleton _).union
    (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).measurableSet

/-- Pairwise disjointness of the `M` half-open circle cells across `m : Fin M` (`0 < M`). -/
private lemma disjoint_coe_image_Ico {M : ℕ} (hM : 0 < M) {m₁ m₂ : Fin M} (hne : m₁ ≠ m₂) :
    Disjoint (((↑) : ℝ → UnitAddCircle) '' Set.Ico ((m₁ : ℝ) / M) (((m₁ : ℕ) + 1 : ℝ) / M))
      (((↑) : ℝ → UnitAddCircle) '' Set.Ico ((m₂ : ℝ) / M) (((m₂ : ℕ) + 1 : ℝ) / M)) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hIco₁ : t₁ ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    refine ⟨(div_nonneg (Nat.cast_nonneg _) hM_pos.le).trans ht₁.1, ?_⟩
    rw [zero_add]
    exact ht₁.2.trans_le ((div_le_one hM_pos).mpr (by exact_mod_cast m₁.isLt))
  have hIco₂ : t₂ ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    refine ⟨(div_nonneg (Nat.cast_nonneg _) hM_pos.le).trans ht₂.1, ?_⟩
    rw [zero_add]
    exact ht₂.2.trans_le ((div_le_one hM_pos).mpr (by exact_mod_cast m₂.isLt))
  have ht_eq : t₁ = t₂ := (AddCircle.coe_eq_coe_iff_of_mem_Ico hIco₁ hIco₂).mp heq.symm
  subst ht_eq
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hle : (((m₁ : ℕ) + 1 : ℝ) / M) ≤ ((m₂ : ℝ) / M) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlt) hM_pos.le
    linarith [ht₁.2, ht₂.1]
  · have hle : (((m₂ : ℕ) + 1 : ℝ) / M) ≤ ((m₁ : ℝ) / M) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hgt) hM_pos.le
    linarith [ht₂.2, ht₁.1]

/-- Coverage of `UnitAddCircle` by the `M` half-open cells (`0 < M`). -/
private lemma mem_iUnion_coe_image_Ico {M : ℕ} (hM : 0 < M) (u : UnitAddCircle) :
    ∃ m : Fin M, u ∈ ((↑) : ℝ → UnitAddCircle) ''
      Set.Ico ((m : ℝ) / M) (((m : ℕ) + 1 : ℝ) / M) := by
  obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico u
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let k : ℕ := ⌊t * M⌋₊
  have hk_lt : k < M := by
    rw [Nat.floor_lt (mul_nonneg ht.1 hM_pos.le)]
    nlinarith [ht.2]
  refine ⟨⟨k, hk_lt⟩, t, ⟨?_, ?_⟩, rfl⟩
  · rw [div_le_iff₀ hM_pos]
    exact Nat.floor_le (mul_nonneg ht.1 hM_pos.le)
  · rw [lt_div_iff₀ hM_pos]
    exact Nat.lt_floor_add_one (t * M)

/-- Independence of the `(N + 1)`-th unit-time increment `ΔW N` from the integer-time history
`(W · 0, ..., W · N)` under `IsIndepPreBrownian W P`. -/
private lemma indepFun_increment_history {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepPreBrownian W P) (N : ℕ) :
    IndepFun (fun ω (j : Fin (N + 1)) (i : Fin d) ↦ W i (j : ℝ≥0) ω)
      (fun ω (i : Fin d) ↦ W i ((N : ℝ≥0) + 1) ω - W i (N : ℝ≥0) ω) P := by
  have := hW.isProbabilityMeasure
  have hind : IndepFun
      (fun ω (p : Fin (N + 1) × Fin d) ↦ W p.2 (p.1 : ℝ≥0) ω)
      (fun ω (i : Fin d) ↦ W i ((N : ℝ≥0) + 1) ω - W i (N : ℝ≥0) ω) P := by
    apply IsGaussianProcess.indepFun_of_covariance_eq_zero
    · refine hW.isGaussianProcess_uncurry.of_isGaussianProcess (Sum.rec (fun p ↦ ?_) fun i ↦ ?_)
      · exact ⟨{(p.2, (p.1 : ℝ≥0))},
          { toFun x := x ⟨(p.2, (p.1 : ℝ≥0)), by simp⟩
            map_add' _ _ := by simp
            map_smul' _ _ := by simp }, fun _ ↦ by simp⟩
      · classical
        exact ⟨{(i, (N : ℝ≥0) + 1), (i, (N : ℝ≥0))},
          { toFun x := x ⟨(i, (N : ℝ≥0) + 1), by simp⟩ - x ⟨(i, (N : ℝ≥0)), by simp⟩
            map_add' _ _ := by simp; abel
            map_smul' _ _ := by simp; ring }, fun _ ↦ by simp⟩
    · exact fun p ↦ (hW.coord p.2).aemeasurable (p.1 : ℝ≥0)
    · exact fun i ↦ ((hW.coord i).aemeasurable ((N : ℝ≥0) + 1)).sub
        ((hW.coord i).aemeasurable (N : ℝ≥0))
    · intro p i
      rw [covariance_fun_sub_right
        (by simpa only [pow_one] using (hW.coord p.2).memLp_pow_eval (p.1 : ℝ≥0) 1 (by simp))
        (by simpa only [pow_one] using (hW.coord i).memLp_pow_eval ((N : ℝ≥0) + 1) 1 (by simp))
        (by simpa only [pow_one] using (hW.coord i).memLp_pow_eval (N : ℝ≥0) 1 (by simp))]
      by_cases hij : p.2 = i
      · have hpN : ((p.1 : ℕ) : ℝ≥0) ≤ (N : ℝ≥0) := by exact_mod_cast Nat.le_of_lt_succ p.1.isLt
        have hpN1 : ((p.1 : ℕ) : ℝ≥0) ≤ (N : ℝ≥0) + 1 :=
          hpN.trans (le_add_of_nonneg_right zero_le_one)
        rw [hij, (hW.coord i).covariance_eval, (hW.coord i).covariance_eval,
          min_eq_left hpN1, min_eq_left hpN, sub_self]
      · rw [hW.covariance_eval_of_ne hij, hW.covariance_eval_of_ne hij, sub_self]
  exact hind.comp
    (Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦ measurable_pi_apply (j, i))
    measurable_id

/-- Single-point almost-sure hitting at positive integer times: for every `z : UnitAddTorus (Fin d)`
and `0 < r`, `∀ᵐ ω ∂P, ∃ k : ℕ, torusBrownianProcess 0 W (k + 1) ω ∈ torusBall z r`. -/
private lemma ae_exists_nat_hit_torusBall {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepPreBrownian W P) (z : UnitAddTorus (Fin d)) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, ∃ k : ℕ, torusBrownianProcess 0 W ((k : ℝ≥0) + 1) ω ∈ torusBall z r := by
  have := hW.isProbabilityMeasure
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (Real.sqrt d / r)
  let M : ℕ := M₀ + 1
  have hM_pos : 0 < M := Nat.succ_pos M₀
  have hM_real : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hgrid_rad : Real.sqrt d / M < r := by
    rw [div_lt_iff₀ hM_real]
    have h1 : Real.sqrt d < (M₀ : ℝ) * r := (div_lt_iff₀ hr).mp hM₀
    have h2 : (M₀ : ℝ) < M := by exact_mod_cast Nat.lt_succ_self M₀
    nlinarith
  -- Torus grid cells `T_α` and Euclidean increment boxes `Q_α` for `α : Fin d → Fin M`
  let cell : Fin M → Set UnitAddCircle := fun m ↦
    ((↑) : ℝ → UnitAddCircle) '' Set.Ico ((m : ℝ) / M) (((m : ℕ) + 1 : ℝ) / M)
  let Tbox : (Fin d → Fin M) → Set (UnitAddTorus (Fin d)) := fun α ↦
    Set.univ.pi fun i : Fin d ↦ cell (α i)
  let Qbox : (Fin d → Fin M) → Set (Fin d → ℝ) := fun α ↦
    Set.univ.pi fun i : Fin d ↦ Set.Icc ((α i : ℝ) / M) ((((α i : ℕ) + 1 : ℝ)) / M)
  have hT_meas : ∀ α, MeasurableSet (Tbox α) := fun α ↦
    MeasurableSet.univ_pi fun i ↦ measurableSet_coe_image_Ico hM_pos (α i)
  have hQ_meas : ∀ α, MeasurableSet (Qbox α) := fun α ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hT_disj : Pairwise fun α₁ α₂ : Fin d → Fin M ↦ Disjoint (Tbox α₁) (Tbox α₂) := by
    intro α₁ α₂ hne
    obtain ⟨i, hi⟩ : ∃ i, α₁ i ≠ α₂ i := Function.ne_iff.mp hne
    refine Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
    exact Set.disjoint_left.mp (disjoint_coe_image_Ico hM_pos hi)
      (hu₁ i (Set.mem_univ i)) (hu₂ i (Set.mem_univ i))
  have hT_cov : ∀ u : UnitAddTorus (Fin d), ∃ α : Fin d → Fin M, u ∈ Tbox α := fun u ↦ by
    choose α hα using fun i : Fin d ↦ mem_iUnion_coe_image_Ico hM_pos (u i)
    exact ⟨α, fun i _ ↦ hα i⟩
  -- Uniform strictly positive Gaussian mass lower bound across all `α : Fin d → Fin M`
  let γd : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hQ_pos : ∀ α : Fin d → Fin M, 0 < γd.real (Qbox α) := fun α ↦ by
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    refine Finset.prod_pos fun i _ ↦ ?_
    change 0 < (gaussianReal 0 1).real (Set.Icc ((α i : ℝ) / M) ((((α i : ℕ) + 1 : ℝ)) / M))
    have hlt_i : ((α i : ℝ) / M) < ((((α i : ℕ) + 1 : ℝ)) / M) :=
      div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self (α i : ℕ)) hM_real
    have hIoc : 0 < (gaussianReal 0 1).real
        (Set.Ioc ((α i : ℝ) / M) ((((α i : ℕ) + 1 : ℝ)) / M)) := by
      rw [measureReal_def]
      refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Ioc]
      refine pos_iff_ne_zero.mp ((setLIntegral_pos_iff (measurable_gaussianPDF 0 1)).mpr ?_)
      rw [support_gaussianPDF one_ne_zero, Set.univ_inter, Real.volume_Ioc]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt_i)
    exact hIoc.trans_le (measureReal_mono Set.Ioc_subset_Icc_self)
  obtain ⟨α₀, _, hα₀_min⟩ := Finset.exists_min_image Finset.univ (fun α ↦ γd.real (Qbox α))
    ⟨fun _ ↦ ⟨0, hM_pos⟩, Finset.mem_univ _⟩
  let p_min : ℝ := γd.real (Qbox α₀)
  have hp_pos : 0 < p_min := hQ_pos α₀
  have hp_le_one : p_min ≤ 1 := measureReal_le_one
  -- Geometric decay of miss events `miss N`
  let miss : ℕ → Set Ω := fun N ↦
    {ω | ∀ k < N, torusBrownianProcess 0 W ((k : ℝ≥0) + 1) ω ∉ torusBall z r}
  have hmiss_step : ∀ N : ℕ, P.real (miss (N + 1)) ≤ (1 - p_min) * P.real (miss N) := by
    intro N
    let H : Ω → Fin (N + 1) → Fin d → ℝ := fun ω j i ↦ W i (j : ℝ≥0) ω
    let Δ : Ω → Fin d → ℝ := fun ω i ↦ W i ((N : ℝ≥0) + 1) ω - W i (N : ℝ≥0) ω
    have hind := indepFun_increment_history hW N
    have hΔ_law : HasLaw Δ γd P := by
      refine (hW.iIndepFun_sub (N : ℝ≥0) ((N : ℝ≥0) + 1)).hasLaw_pi fun i ↦ ?_
      have hsub := (hW.coord i).hasLaw_sub_of_le
        (le_add_of_nonneg_right zero_le_one : (N : ℝ≥0) ≤ (N : ℝ≥0) + 1)
      rw [add_tsub_cancel_left] at hsub
      exact hsub.congr (Filter.Eventually.of_forall fun _ ↦ (Pi.sub_apply _ _ _).symm)
    -- Express `miss N` and the `α`-partition pieces as preimages under `H`
    let projH : (Fin (N + 1) → Fin d → ℝ) → Fin (N + 1) → UnitAddTorus (Fin d) :=
      fun h j ↦ ofEuclidean d (WithLp.toLp 2 (h j))
    have hprojH_meas : Measurable projH :=
      Measurable.of_eval fun j ↦ (continuous_ofEuclidean d).measurable.comp
        ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).measurable.comp (measurable_pi_apply j))
    let S_N : Set (Fin (N + 1) → Fin d → ℝ) :=
      ⋂ k : Fin N, {h | projH h ⟨k.1 + 1, Nat.succ_lt_succ k.isLt⟩ ∉ torusBall z r}
    have hSN_meas : MeasurableSet S_N :=
      MeasurableSet.iInter fun k ↦
        (measurableSet_torusBall z r).compl.preimage ((measurable_pi_apply _).comp hprojH_meas)
    have hmiss_eq : miss N = H ⁻¹' S_N := by
      ext ω
      simp only [miss, S_N, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iInter]
      refine ⟨fun h k ↦ ?_, fun h k hk ↦ ?_⟩
      · simpa [projH, H, torusBrownianProcess_def, Nat.cast_add, Nat.cast_one] using h k.1 k.isLt
      · simpa [projH, H, torusBrownianProcess_def, Nat.cast_add, Nat.cast_one] using h ⟨k, hk⟩
    let S_α : (Fin d → Fin M) → Set (Fin (N + 1) → Fin d → ℝ) := fun α ↦
      S_N ∩ {h | z - projH h (Fin.last N) ∈ Tbox α}
    have hSα_meas : ∀ α, MeasurableSet (S_α α) := fun α ↦
      hSN_meas.inter ((hT_meas α).preimage
        (measurable_const.sub ((measurable_pi_apply (Fin.last N)).comp hprojH_meas)))
    -- Notice `miss (N + 1) ⊆ ⋃ α, (H ⁻¹' S_α α ∩ Δ ⁻¹' (Qbox α)ᶜ)`
    have hsub_next : miss (N + 1) ⊆ ⋃ α : Fin d → Fin M, (H ⁻¹' S_α α ∩ Δ ⁻¹' (Qbox α)ᶜ) := by
      intro ω hω
      have hωN : ω ∈ miss N := fun k hk ↦ hω k (Nat.lt_succ_of_lt hk)
      have hω_last : torusBrownianProcess 0 W ((N : ℝ≥0) + 1) ω ∉ torusBall z r :=
        hω N (Nat.lt_succ_self N)
      rw [hmiss_eq] at hωN
      obtain ⟨α, hα⟩ := hT_cov (z - projH (H ω) (Fin.last N))
      rw [Set.mem_iUnion]
      refine ⟨α, ⟨hωN, hα⟩, ?_⟩
      intro hΔQ
      apply hω_last
      rw [PaperLib.UnitAddTorus.mem_torusBall_iff_torusDist_lt]
      have hstep_eq : torusBrownianProcess 0 W ((N : ℝ≥0) + 1) ω =
          projH (H ω) (Fin.last N) + ofEuclidean d (WithLp.toLp 2 (Δ ω)) := by
        ext i
        simp [torusBrownianProcess_apply, projH, H, Δ, Fin.last, QuotientAddGroup.mk_sub]
      rw [hstep_eq]
      have hdist_le : PaperLib.UnitAddTorus.torusDist z
          (projH (H ω) (Fin.last N) + ofEuclidean d (WithLp.toLp 2 (Δ ω))) ≤
          Real.sqrt d / M := by
        have h1 : PaperLib.UnitAddTorus.torusDist z
            (projH (H ω) (Fin.last N) + ofEuclidean d (WithLp.toLp 2 (Δ ω))) =
            PaperLib.UnitAddTorus.torusDist (z - projH (H ω) (Fin.last N))
              (ofEuclidean d (WithLp.toLp 2 (Δ ω))) := by
          calc PaperLib.UnitAddTorus.torusDist z
                (projH (H ω) (Fin.last N) + ofEuclidean d (WithLp.toLp 2 (Δ ω)))
              = PaperLib.UnitAddTorus.torusDist
                  (projH (H ω) (Fin.last N) + (z - projH (H ω) (Fin.last N)))
                  (projH (H ω) (Fin.last N) + ofEuclidean d (WithLp.toLp 2 (Δ ω))) := by
                congr 1; abel
            _ = _ := PaperLib.UnitAddTorus.torusDist_add_left _ _ _
        rw [h1, PaperLib.UnitAddTorus.torusDist_eq_sqrt_sum]
        have hsum_le : ∑ i : Fin d,
            ‖(z - projH (H ω) (Fin.last N)) i -
              (ofEuclidean d (WithLp.toLp 2 (Δ ω))) i‖ ^ 2 ≤
            (d : ℝ) * (1 / (M : ℝ)) ^ 2 := by
          calc ∑ i : Fin d, _
              ≤ ∑ _ : Fin d, (1 / (M : ℝ)) ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                obtain ⟨t_i, ht_i, hcoe_i⟩ := hα i (Set.mem_univ i)
                have hΔ_i := hΔQ i (Set.mem_univ i)
                have hnorm_i : ‖(z - projH (H ω) (Fin.last N)) i -
                    (ofEuclidean d (WithLp.toLp 2 (Δ ω))) i‖ ≤ 1 / (M : ℝ) := by
                  rw [← hcoe_i, ofEuclidean_apply, ← QuotientAddGroup.mk_sub]
                  refine (PaperLib.UnitAddTorus.norm_coe_unitAddCircle_le _).trans ?_
                  change |t_i - Δ ω i| ≤ 1 / (M : ℝ)
                  rw [abs_sub_le_iff]
                  have hlen : (((α i : ℕ) + 1 : ℝ)) / M - ((α i : ℝ) / M) = 1 / (M : ℝ) := by
                    field_simp [hM_real.ne']
                    ring
                  exact ⟨by linarith [ht_i.2.le, hΔ_i.1], by linarith [ht_i.1, hΔ_i.2]⟩
                exact pow_le_pow_left₀ (norm_nonneg _) hnorm_i 2
            _ = (d : ℝ) * (1 / (M : ℝ)) ^ 2 := by simp
        calc Real.sqrt (∑ i : Fin d, _)
            ≤ Real.sqrt ((d : ℝ) * (1 / (M : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsum_le
          _ = Real.sqrt d * (1 / (M : ℝ)) := by
              rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]
          _ = Real.sqrt d / M := by ring
      exact hdist_le.trans_lt hgrid_rad
    -- Sum independent piece probabilities
    have hdisj_H : Pairwise fun α₁ α₂ : Fin d → Fin M ↦
        Disjoint (H ⁻¹' S_α α₁) (H ⁻¹' S_α α₂) := fun α₁ α₂ hne ↦
      Set.disjoint_left.mpr fun ω h₁ h₂ ↦
        Set.disjoint_left.mp (hT_disj hne) h₁.2 h₂.2
    have hunion_H : (⋃ α : Fin d → Fin M, H ⁻¹' S_α α) = miss N := by
      rw [hmiss_eq]
      ext ω
      simp only [Set.mem_iUnion, Set.mem_preimage, S_α, Set.mem_inter_iff]
      exact ⟨fun ⟨_, hSN, _⟩ ↦ hSN, fun hSN ↦
        let ⟨α, hα⟩ := hT_cov (z - projH (H ω) (Fin.last N))
        ⟨α, hSN, hα⟩⟩
    calc P.real (miss (N + 1))
        ≤ P.real (⋃ α : Fin d → Fin M, (H ⁻¹' S_α α ∩ Δ ⁻¹' (Qbox α)ᶜ)) :=
          measureReal_mono hsub_next
      _ = P.real (⋃ α ∈ (Finset.univ : Finset (Fin d → Fin M)),
            (H ⁻¹' S_α α ∩ Δ ⁻¹' (Qbox α)ᶜ)) := by simp
      _ ≤ ∑ α : Fin d → Fin M, P.real (H ⁻¹' S_α α ∩ Δ ⁻¹' (Qbox α)ᶜ) :=
          measureReal_biUnion_finset_le Finset.univ _
      _ = ∑ α : Fin d → Fin M, P.real (H ⁻¹' S_α α) * P.real (Δ ⁻¹' (Qbox α)ᶜ) := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          have hm := hind.measure_inter_preimage_eq_mul (S_α α) (Qbox α)ᶜ
            (hSα_meas α) (hQ_meas α).compl
          rw [measureReal_def, measureReal_def, measureReal_def, hm, ENNReal.toReal_mul]
      _ ≤ ∑ α : Fin d → Fin M, P.real (H ⁻¹' S_α α) * (1 - p_min) := by
          refine Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
          have hΔ_prob : P.real (Δ ⁻¹' (Qbox α)ᶜ) = 1 - γd.real (Qbox α) := by
            have h1 : P.real (Δ ⁻¹' Qbox α) = γd.real (Qbox α) :=
              hΔ_law.measureReal_eq (hQ_meas α)
            have hnull_Q : NullMeasurableSet (Δ ⁻¹' Qbox α) P :=
              hΔ_law.aemeasurable.nullMeasurable (hQ_meas α)
            rw [Set.preimage_compl, measureReal_compl₀ hnull_Q, probReal_univ, h1]
          rw [hΔ_prob]
          have hmin : p_min ≤ γd.real (Qbox α) := hα₀_min α (Finset.mem_univ α)
          linarith
      _ = (1 - p_min) * ∑ α : Fin d → Fin M, P.real (H ⁻¹' S_α α) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = (1 - p_min) * P.real (miss N) := by
          congr 1
          -- Partition `miss N` into disjoint measurable preimages
          have hH_aemeas : AEMeasurable H P :=
            AEMeasurable.of_eval fun j ↦
              AEMeasurable.of_eval fun i ↦ (hW.coord i).aemeasurable (j : ℝ≥0)
          have hnull_α : ∀ α, NullMeasurableSet (H ⁻¹' S_α α) P := fun α ↦
            hH_aemeas.nullMeasurable (hSα_meas α)
          have hbi : miss N =
              ⋃ α ∈ (Finset.univ : Finset (Fin d → Fin M)), H ⁻¹' S_α α := by
            rw [← hunion_H]
            simp
          rw [hbi, measureReal_biUnion_finset₀ (fun α₁ _ α₂ _ hne ↦ (hdisj_H hne).aedisjoint)
            (fun α _ ↦ hnull_α α)]
  -- Bound `P.real (miss N) ≤ (1 - p_min) ^ N` by induction
  have hmiss_pow : ∀ N : ℕ, P.real (miss N) ≤ (1 - p_min) ^ N := by
    intro N
    induction N with
    | zero =>
      simp only [pow_zero]
      exact measureReal_le_one
    | succ N ih =>
      rw [pow_succ']
      exact (hmiss_step N).trans (mul_le_mul_of_nonneg_left ih (by linarith))
  -- Conclude `P {ω | ∀ k : ℕ, ... ∉ torusBall z r} = 0`
  let miss_all : Set Ω :=
    {ω | ∀ k : ℕ, torusBrownianProcess 0 W ((k : ℝ≥0) + 1) ω ∉ torusBall z r}
  have hsub_all : ∀ N : ℕ, miss_all ⊆ miss N := fun N ω hω k _ ↦ hω k
  have hreal_zero : P.real miss_all = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    have hpow_lim : Tendsto (fun N : ℕ ↦ (1 - p_min) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
    exact ge_of_tendsto hpow_lim (Filter.Eventually.of_forall fun N ↦
      (measureReal_mono (μ := P) (hsub_all N)).trans (hmiss_pow N))
  have hnull_all : P miss_all = 0 := by
    rw [measureReal_def] at hreal_zero
    exact ((ENNReal.toReal_eq_zero_iff _).mp hreal_zero).resolve_right (measure_ne_top P miss_all)
  have heq_miss : {ω | ¬∃ k : ℕ,
      torusBrownianProcess 0 W ((k : ℝ≥0) + 1) ω ∈ torusBall z r} = miss_all := by
    ext ω
    simp [miss_all]
  rw [ae_iff, heq_miss]
  exact hnull_all

/-- **Almost-sure finiteness of the torus Brownian cover time**: for every dimension `d : ℕ`,
every radius `0 < ε`, every initial map `X₀ : Ω → UnitAddTorus (Fin d)`, and any
`IsIndepBrownian W P`, `∀ᵐ ω ∂P, torusCoverTime (torusBrownianProcess X₀ W) ε ω < ⊤`. -/
theorem torusCoverTime_torusBrownianProcess_ae_lt_top
    {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    (X₀ : Ω → UnitAddTorus (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, torusCoverTime (torusBrownianProcess X₀ W) ε ω < ⊤ := by
  have := hW.1.isProbabilityMeasure
  obtain ⟨F, -, hFnet⟩ :=
    exists_finset_torusDist_net (K := (Set.univ : Set (UnitAddTorus (Fin d))))
      isCompact_univ (half_pos hε)
  have hae_F : ∀ᵐ ω ∂P, ∀ z ∈ F, ∃ k : ℕ,
      torusBrownianProcess 0 W ((k : ℝ≥0) + 1) ω ∈ torusBall z (ε / 2) :=
    (eventually_all_finset F).mpr fun z _ ↦ ae_exists_nat_hit_torusBall hW.1 z (half_pos hε)
  refine hae_F.mono fun ω hω ↦ ?_
  rw [torusCoverTime_torusBrownianProcess_eq_zero_start]
  choose k_of hk_of using fun z : F ↦ hω z.1 z.2
  let K_max : ℕ := Finset.univ.sup k_of
  have hle : torusCoverTime (torusBrownianProcess 0 W) ε ω ≤
      (((K_max : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞) := by
    rw [torusCoverTime_def, torusSubsetCoverTime_def]
    refine iSup₂_le fun x _ ↦ ?_
    obtain ⟨z, hzF, hxz⟩ := hFnet x (Set.mem_univ x)
    let kz : ℕ := k_of ⟨z, hzF⟩
    have hhit_z : torusBrownianProcess 0 W ((kz : ℝ≥0) + 1) ω ∈ torusBall z (ε / 2) :=
      hk_of ⟨z, hzF⟩
    have hhit_x : torusBrownianProcess 0 W ((kz : ℝ≥0) + 1) ω ∈ torusBall x ε := by
      rw [PaperLib.UnitAddTorus.mem_torusBall_iff_torusDist_lt] at hhit_z ⊢
      have htri := PaperLib.UnitAddTorus.torusDist_triangle x z
        (torusBrownianProcess 0 W ((kz : ℝ≥0) + 1) ω)
      linarith
    have hkz_le : ((kz : ℝ≥0) + 1) ≤ ((K_max : ℝ≥0) + 1) := by
      refine add_le_add_left ?_ 1
      exact_mod_cast Finset.le_sup (f := k_of) (Finset.mem_univ (⟨z, hzF⟩ : F))
    exact (iInf₂_le (((kz : ℝ≥0) + 1)) hhit_x).trans (ENNReal.coe_le_coe.mpr hkz_le)
  exact hle.trans_lt ENNReal.coe_lt_top

-- General `d`-dimensional non-vacuity check on `piGluedWienerProcess (Fin d)`
example (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Measurable (torusCoverTime
      (torusBrownianProcess 0 (piGluedWienerProcess (Fin d))) ε) ∧
    (∀ᵐ ω ∂(piGluedWienerMeasure (Fin d)),
      torusCoverTime (torusBrownianProcess 0 (piGluedWienerProcess (Fin d))) ε ω < ⊤) ∧
    torusCoverTime (torusBrownianProcess 0 (piGluedWienerProcess (Fin d)))
      (Real.sqrt d / 2 + 1) = 0 := by
  have hmeas_proc : ∀ t : ℝ≥0,
      Measurable (torusBrownianProcess 0 (piGluedWienerProcess (Fin d)) t) := fun t ↦ by
    refine measurable_const.add ((continuous_ofEuclidean d).measurable.comp ?_)
    refine (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).measurable.comp
      (Measurable.of_eval fun i ↦ ?_)
    exact (measurable_gluedWienerProcess t).comp (measurable_pi_apply i)
  have hcont_proc : ∀ ω : Fin d → ℕ → C(unitInterval, ℝ),
      Continuous (fun t : ℝ≥0 ↦ torusBrownianProcess 0 (piGluedWienerProcess (Fin d)) t ω) :=
    fun ω ↦ continuous_torusBrownianProcess_of_continuous 0
      (fun i ↦ continuous_gluedWienerProcess (ω i))
  refine ⟨measurable_torusCoverTime hmeas_proc hcont_proc hε,
    torusCoverTime_torusBrownianProcess_ae_lt_top
      (isIndepBrownian_piGluedWienerProcess (Fin d)) 0 hε, ?_⟩
  funext ω
  exact torusCoverTime_of_sqrt_div_two_lt _ (lt_add_one _) ω

end AlmostSureFiniteness

end PaperLib.ProbabilityTheory
