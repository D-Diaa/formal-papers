module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff

import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.HausdorffDimension
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Coordinate Splitting, Ahlfors–David Regularity, and Uniform Rectifiability

This module establishes the foundational metric-measure and Euclidean definitions and permanence
properties for quantitative rectifiability:

1. **Coordinate splitting and horizontal hyperplane slices**: `EuclideanSpace.snocCoords`,
   `EuclideanSpace.initCoords`, the linear bijection `EuclideanSpace.snocCoordsLinearEquiv`,
   horizontal-slice isometries (`EuclideanSpace.isometry_snocCoords_const`,
   `EuclideanSpace.range_snocCoords_const`, `EuclideanSpace.isClosed_hyperplaneSlice`), sharp
   Lipschitz / anti-Lipschitz graph bounds, and all-dimension Euclidean Hausdorff ball scaling
   (`MeasureTheory.hausdorffMeasure_ball_euclidean`).
2. **Ahlfors–David regularity and uniform rectifiability**: `MeasureTheory.IsADRegularSetWith`,
   `MeasureTheory.IsADRegularSet`, `MeasureTheory.IsUniformlyRectifiableSetWith`, and
   `MeasureTheory.IsUniformlyRectifiableSet`, with parameter monotonicity, positive-diameter
   constant bounds ($1 \le C$ and $\theta \le C$), invariance under closed-range isometric
   embeddings and isometric equivalences, local finiteness of $\mathcal{H}^d \llcorner_E$, and
   bounded-set finiteness on proper metric spaces.
3. **Extreme dimension regimes**: Hausdorff vanishing above the ambient dimension ($m < d$),
   counting-measure formulas and proper-space finiteness at $d = 0$, and unconditional equivalence
   of Ahlfors–David regularity and uniform rectifiability at $d = 0$ and $d = m$.

## Main declarations
* `EuclideanSpace.snocCoords`, `EuclideanSpace.initCoords`,
  `EuclideanSpace.snocCoordsLinearEquiv`, `EuclideanSpace.isometry_snocCoords_const`,
  `EuclideanSpace.lipschitzWith_snocCoords`
* `MeasureTheory.hausdorffMeasure_ball_euclidean`, `MeasureTheory.hausdorffMeasure_unitBall_pos`,
  `MeasureTheory.hausdorffMeasure_unitBall_lt_top`
* `MeasureTheory.IsADRegularSetWith`, `MeasureTheory.IsADRegularSet`,
  `MeasureTheory.IsUniformlyRectifiableSetWith`, `MeasureTheory.IsUniformlyRectifiableSet`
* `MeasureTheory.IsADRegularSetWith.one_le_of_ediam_pos`,
  `MeasureTheory.IsUniformlyRectifiableSetWith.theta_le_of_ediam_pos`,
  `MeasureTheory.IsADRegularSetWith.isometry_image`,
  `MeasureTheory.IsUniformlyRectifiableSetWith.isometry_image`,
  `MeasureTheory.IsADRegularSetWith.isLocallyFiniteMeasure_restrict`,
  `MeasureTheory.IsADRegularSetWith.measure_restrict_lt_top_of_isBounded`
* `MeasureTheory.IsADRegularSetWith.finite_of_zero`,
  `MeasureTheory.isUniformlyRectifiableSet_zero_iff_isADRegularSet`,
  `MeasureTheory.isUniformlyRectifiableSet_self_dim_iff_isADRegularSet`
-/

@[expose] public section
open Set Filter Metric MeasureTheory Measure TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Coordinate splitting on Euclidean space -/

namespace EuclideanSpace
section Coords
variable {n : ℕ}

/-- Append a final real coordinate `t` to `u : EuclideanSpace ℝ (Fin n)`. -/
def snocCoords (u : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) t)

/-- Project `x : EuclideanSpace ℝ (Fin (n + 1))` onto its first `n` coordinates. -/
def initCoords (x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Fin.init (WithLp.ofLp x))

/-- Definitional expansion of `EuclideanSpace.snocCoords`. -/
theorem snocCoords_def (u : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    u.snocCoords t = WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) t) := rfl

/-- Definitional expansion of `EuclideanSpace.initCoords`. -/
theorem initCoords_def (x : EuclideanSpace ℝ (Fin (n + 1))) :
    x.initCoords = WithLp.toLp 2 (Fin.init (WithLp.ofLp x)) := rfl

/-- The first $n$ coordinates of `u.snocCoords t` recover `u`. -/
@[simp, grind =] theorem snocCoords_castSucc (u : EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : Fin n) :
    u.snocCoords t i.castSucc = u i := by simp [snocCoords]

/-- The last coordinate of `u.snocCoords t` is `t`. -/
@[simp, grind =] theorem snocCoords_last (u : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    u.snocCoords t (Fin.last n) = t := by simp [snocCoords]

/-- Coordinate evaluation of `EuclideanSpace.initCoords`. -/
@[simp, grind =] theorem initCoords_apply (x : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    x.initCoords i = x i.castSucc := rfl

/-- Projecting `u.snocCoords t` onto its first $n$ coordinates recovers `u`. -/
@[simp, grind =] theorem initCoords_snocCoords (u : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (u.snocCoords t).initCoords = u := by ext i; simp

/-- Recombining `x.initCoords` with the final coordinate `x (Fin.last n)` recovers `x`. -/
@[simp, grind =] theorem snocCoords_initCoords_last (x : EuclideanSpace ℝ (Fin (n + 1))) :
    x.initCoords.snocCoords (x (Fin.last n)) = x :=
  PiLp.ext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i

/-- Appending $0$ to the zero vector in $\mathbb{R}^n$ yields the zero vector in
$\mathbb{R}^{n+1}$. -/
@[simp] theorem snocCoords_zero_zero : (0 : EuclideanSpace ℝ (Fin n)).snocCoords 0 = 0 :=
  PiLp.ext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i

/-- Additivity of `EuclideanSpace.snocCoords` in both arguments. -/
theorem snocCoords_add (u v : EuclideanSpace ℝ (Fin n)) (t s : ℝ) :
    (u + v).snocCoords (t + s) = u.snocCoords t + v.snocCoords s :=
  PiLp.ext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i

/-- Subtraction compatibility of `EuclideanSpace.snocCoords`. -/
theorem snocCoords_sub (u v : EuclideanSpace ℝ (Fin n)) (t s : ℝ) :
    (u - v).snocCoords (t - s) = u.snocCoords t - v.snocCoords s :=
  PiLp.ext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i

/-- Scalar-multiplication compatibility of `EuclideanSpace.snocCoords`. -/
theorem snocCoords_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (c • u).snocCoords (c * t) = c • u.snocCoords t :=
  PiLp.ext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i

/-- Additivity of `EuclideanSpace.initCoords`. -/
theorem initCoords_add (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    (x + y).initCoords = x.initCoords + y.initCoords := rfl

/-- Subtraction compatibility of `EuclideanSpace.initCoords`. -/
theorem initCoords_sub (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    (x - y).initCoords = x.initCoords - y.initCoords := rfl

/-- Scalar-multiplication compatibility of `EuclideanSpace.initCoords`. -/
theorem initCoords_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (c • x).initCoords = c • x.initCoords := rfl

/-- Pythagorean norm identity $\lVert (u, t) \rVert^2 = \lVert u \rVert^2 + t^2$. -/
theorem norm_sq_snocCoords (u : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ‖u.snocCoords t‖ ^ 2 = ‖u‖ ^ 2 + t ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]; simp

/-- Pythagorean squared-distance identity for `EuclideanSpace.snocCoords`. -/
theorem dist_sq_snocCoords (u v : EuclideanSpace ℝ (Fin n)) (t s : ℝ) :
    dist (u.snocCoords t) (v.snocCoords s) ^ 2 = dist u v ^ 2 + (t - s) ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, ← snocCoords_sub, norm_sq_snocCoords]

/-- The projection `EuclideanSpace.initCoords` is norm-nonincreasing. -/
theorem norm_initCoords_le (x : EuclideanSpace ℝ (Fin (n + 1))) : ‖x.initCoords‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hx : ‖x‖ ^ 2 = ‖x.initCoords‖ ^ 2 + x (Fin.last n) ^ 2 := by
    conv_lhs => rw [← snocCoords_initCoords_last x]
    exact norm_sq_snocCoords x.initCoords (x (Fin.last n))
  linarith [sq_nonneg (x (Fin.last n))]

/-- The projection `EuclideanSpace.initCoords` is $1$-Lipschitz. -/
theorem lipschitzWith_initCoords : LipschitzWith 1 (initCoords (n := n)) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← initCoords_sub]
    exact norm_initCoords_le (x - y)

/-- For any $\varphi : \mathbb{R}^n \to \mathbb{R}$, the graph map $u \mapsto (u, \varphi(u))$ is
$1$-anti-Lipschitz. -/
theorem antilipschitzWith_snocCoords (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    AntilipschitzWith 1 (fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords (φ u)) :=
  AntilipschitzWith.of_le_mul_dist fun u v ↦ by
    simpa [initCoords_snocCoords] using
      lipschitzWith_initCoords.dist_le_mul (u.snocCoords (φ u)) (v.snocCoords (φ v))

/-- If $\varphi : \mathbb{R}^n \to \mathbb{R}$ is $M$-Lipschitz, then $u \mapsto (u, \varphi(u))$ is
$\sqrt{1 + M^2}$-Lipschitz. -/
theorem lipschitzWith_snocCoords {M : ℝ≥0} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : LipschitzWith M φ) :
    LipschitzWith (Real.toNNReal (Real.sqrt (1 + (M : ℝ) ^ 2)))
      (fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords (φ u)) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  have hsqrt_nn : 0 ≤ Real.sqrt (1 + (M : ℝ) ^ 2) := Real.sqrt_nonneg _
  rw [Real.coe_toNNReal _ hsqrt_nn, ← sq_le_sq₀ dist_nonneg (mul_nonneg hsqrt_nn dist_nonneg),
    dist_sq_snocCoords, mul_pow, Real.sq_sqrt (by positivity)]
  have hd : |φ u - φ v| ≤ (M : ℝ) * dist u v := by simpa [Real.dist_eq] using hφ.dist_le_mul u v
  have hφ_sq : (φ u - φ v) ^ 2 ≤ (M : ℝ) ^ 2 * dist u v ^ 2 :=
    (sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) hd 2).trans_eq (mul_pow _ _ 2))
  linarith

end Coords

/-- Orthogonal coordinate splitting $(\mathbb{R}^n \times \mathbb{R}) \simeq_{\mathbb{R}}
\mathbb{R}^{n+1}$ mapping $(u, t)$ to `u.snocCoords t` with inverse
$x \mapsto (x.\mathrm{initCoords}, x_n)$. -/
def snocCoordsLinearEquiv (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun p := p.1.snocCoords p.2
  map_add' p q := snocCoords_add p.1 q.1 p.2 q.2
  map_smul' c p := by
    simpa only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using
      snocCoords_smul c p.1 p.2
  invFun x := (x.initCoords, x (Fin.last n))
  left_inv p := Prod.ext (initCoords_snocCoords p.1 p.2) (snocCoords_last p.1 p.2)
  right_inv x := snocCoords_initCoords_last x

/-- Forward evaluation formula for `EuclideanSpace.snocCoordsLinearEquiv`. -/
@[simp, grind =] theorem snocCoordsLinearEquiv_apply (n : ℕ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    snocCoordsLinearEquiv n p = p.1.snocCoords p.2 := rfl

/-- Inverse evaluation formula for `EuclideanSpace.snocCoordsLinearEquiv`. -/
@[simp, grind =] theorem snocCoordsLinearEquiv_symm_apply (n : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (snocCoordsLinearEquiv n).symm x = (x.initCoords, x (Fin.last n)) := rfl

/-- For every fixed height $t \in \mathbb{R}$, the horizontal slice map
$u \mapsto (u, t)$ from $\mathbb{R}^n$ to $\mathbb{R}^{n+1}$ is an isometry. -/
theorem isometry_snocCoords_const (n : ℕ) (t : ℝ) :
    Isometry (fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords t) :=
  Isometry.of_dist_eq fun u v ↦ by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg]; simp [dist_sq_snocCoords]

/-- The range of the horizontal slice embedding $u \mapsto (u, t)$ is the affine hyperplane
$\{x \in \mathbb{R}^{n+1} \mid x_n = t\}$. -/
theorem range_snocCoords_const (n : ℕ) (t : ℝ) :
    Set.range (fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords t) =
      {x : EuclideanSpace ℝ (Fin (n + 1)) | x (Fin.last n) = t} := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨x.initCoords, ?_⟩⟩
  · rintro ⟨u, rfl⟩; exact snocCoords_last u t
  · rw [← hx]; exact snocCoords_initCoords_last x

/-- For every fixed height $t \in \mathbb{R}$, the horizontal hyperplane slice
$\{x \in \mathbb{R}^{n+1} \mid x_n = t\}$ is closed in $\mathbb{R}^{n+1}$. -/
theorem isClosed_hyperplaneSlice (n : ℕ) (t : ℝ) :
    IsClosed {x : EuclideanSpace ℝ (Fin (n + 1)) | x (Fin.last n) = t} :=
  isClosed_eq (PiLp.continuous_apply 2 _ (Fin.last n)) continuous_const

end EuclideanSpace

/-! ### Euclidean Hausdorff measure of balls -/

namespace MeasureTheory
section EuclideanBalls

/-- Translation and scaling formula for $d$-dimensional Hausdorff measure of open balls in
`EuclideanSpace ℝ (Fin d)`, valid across all dimensions $d \in \mathbb{N}$. -/
theorem hausdorffMeasure_ball_euclidean (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 < r) : μH[d] (Metric.ball x r) =
      ENNReal.ofReal (r ^ d) * μH[d] (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  simpa only [finrank_euclideanSpace_fin] using addHaar_ball_of_pos (μH[d]) x hr

/-- The unit ball in `EuclideanSpace ℝ (Fin d)` has positive $d$-dimensional Hausdorff measure. -/
theorem hausdorffMeasure_unitBall_pos (d : ℕ) :
    0 < μH[d] (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  measure_ball_pos (μH[d]) 0 zero_lt_one

/-- The unit ball in `EuclideanSpace ℝ (Fin d)` has finite $d$-dimensional Hausdorff measure. -/
theorem hausdorffMeasure_unitBall_lt_top (d : ℕ) :
    μH[d] (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) < ⊤ :=
  measure_ball_lt_top

end EuclideanBalls

/-! ### Ahlfors–David regularity and uniform rectifiability -/

private lemma exists_pos_scale_le_ediam {X : Type*} [MetricSpace X] {E : Set X}
    (h : Metric.ediam E ≠ 0) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ENNReal.ofReal r₀ ≤ Metric.ediam E := by
  by_cases htop : Metric.ediam E = ⊤
  · exact ⟨1, zero_lt_one, by simp [htop]⟩
  · refine ⟨(Metric.ediam E).toReal / 2, half_pos (ENNReal.toReal_pos h htop), ?_⟩
    exact (ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)).trans_eq
      (ENNReal.ofReal_toReal htop)

section ADRAndUR
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Quantitative $d$-dimensional Ahlfors–David regularity with constant $C > 0$: $E \subseteq X$ is
closed, has $\mathcal{H}^d(E) \ne 0$, and satisfies $C^{-1} r^d \le \mathcal{H}^d(E \cap B(x, r))
\le C r^d$ for all $x \in E$ and $0 < r \le \mathrm{diam}(E)$. -/
def IsADRegularSetWith (d : ℕ) (C : ℝ) (E : Set X) : Prop :=
  IsClosed E ∧ μH[d] E ≠ 0 ∧ 0 < C ∧
    (∀ ⦃x : X⦄, x ∈ E → ∀ ⦃r : ℝ⦄, 0 < r → ENNReal.ofReal r ≤ Metric.ediam E →
      ENNReal.ofReal (C⁻¹ * r ^ d) ≤ μH[d] (E ∩ Metric.ball x r)) ∧
    (∀ ⦃x : X⦄, x ∈ E → ∀ ⦃r : ℝ⦄, 0 < r → ENNReal.ofReal r ≤ Metric.ediam E →
      μH[d] (E ∩ Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ d))

/-- Definitional characterization of `MeasureTheory.IsADRegularSetWith`. -/
@[simp, grind =] theorem isADRegularSetWith_iff {d : ℕ} {C : ℝ} {E : Set X} :
    IsADRegularSetWith d C E ↔ IsClosed E ∧ μH[d] E ≠ 0 ∧ 0 < C ∧
      (∀ ⦃x : X⦄, x ∈ E → ∀ ⦃r : ℝ⦄, 0 < r → ENNReal.ofReal r ≤ Metric.ediam E →
        ENNReal.ofReal (C⁻¹ * r ^ d) ≤ μH[d] (E ∩ Metric.ball x r)) ∧
      (∀ ⦃x : X⦄, x ∈ E → ∀ ⦃r : ℝ⦄, 0 < r → ENNReal.ofReal r ≤ Metric.ediam E →
        μH[d] (E ∩ Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ d)) := Iff.rfl

section ADRProjections
variable {d : ℕ} {C : ℝ} {E : Set X}

/-- Every $(d, C)$-Ahlfors–David regular set is closed. -/
theorem IsADRegularSetWith.isClosed (hE : IsADRegularSetWith d C E) : IsClosed E := hE.1

/-- Every $(d, C)$-Ahlfors–David regular set has nonzero $d$-dimensional Hausdorff measure. -/
theorem IsADRegularSetWith.hausdorffMeasure_ne_zero (hE : IsADRegularSetWith d C E) :
    μH[d] E ≠ 0 := hE.2.1

/-- The regularity constant $C$ in `MeasureTheory.IsADRegularSetWith` is strictly positive. -/
theorem IsADRegularSetWith.pos_constant (hE : IsADRegularSetWith d C E) : 0 < C := hE.2.2.1

/-- Lower $d$-dimensional ball-measure bound for a $(d, C)$-Ahlfors–David regular set. -/
theorem IsADRegularSetWith.lower_bound (hE : IsADRegularSetWith d C E) {x : X} (hx : x ∈ E)
    {r : ℝ} (hr : 0 < r) (hr_diam : ENNReal.ofReal r ≤ Metric.ediam E) :
    ENNReal.ofReal (C⁻¹ * r ^ d) ≤ μH[d] (E ∩ Metric.ball x r) := hE.2.2.2.1 hx hr hr_diam

/-- Upper $d$-dimensional ball-measure bound for a $(d, C)$-Ahlfors–David regular set. -/
theorem IsADRegularSetWith.upper_bound (hE : IsADRegularSetWith d C E) {x : X} (hx : x ∈ E)
    {r : ℝ} (hr : 0 < r) (hr_diam : ENNReal.ofReal r ≤ Metric.ediam E) :
    μH[d] (E ∩ Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ d) := hE.2.2.2.2 hx hr hr_diam

/-- Every $(d, C)$-Ahlfors–David regular set is nonempty. -/
theorem IsADRegularSetWith.nonempty (hE : IsADRegularSetWith d C E) : E.Nonempty :=
  nonempty_of_measure_ne_zero hE.hausdorffMeasure_ne_zero

/-- Every $d$-ADR set with $d \ge 1$ has strictly positive extended diameter. -/
theorem IsADRegularSetWith.ediam_pos (hE : IsADRegularSetWith d C E) (hd : 1 ≤ d) :
    0 < Metric.ediam E := by
  refine pos_iff_ne_zero.mpr fun hzero ↦ hE.hausdorffMeasure_ne_zero ?_
  obtain ⟨x₀, hx₀⟩ := hE.nonempty
  have hsub : E ⊆ {x₀} := fun y hy ↦
    edist_le_zero.mp ((Metric.edist_le_ediam_of_mem hy hx₀).trans_eq hzero)
  have := Measure.nullSingletonClass_hausdorff X (Nat.cast_pos.mpr hd)
  exact measure_mono_null hsub (measure_singleton x₀)

/-- Restricting $d$-dimensional Hausdorff measure to a $d$-ADR set yields a locally finite Borel
measure on $X$. -/
theorem IsADRegularSetWith.isLocallyFiniteMeasure_restrict (hE : IsADRegularSetWith d C E) :
    IsLocallyFiniteMeasure (μH[d].restrict E) := by
  refine ⟨fun x ↦ ?_⟩
  by_cases hx : x ∈ E
  · by_cases hzero : Metric.ediam E = 0
    · refine ⟨Set.univ, univ_mem, ?_⟩
      have hsub : E ⊆ {x} := fun y hy ↦
        edist_le_zero.mp ((Metric.edist_le_ediam_of_mem hy hx).trans_eq hzero)
      rw [Measure.restrict_apply_univ]
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · refine (measure_mono hsub).trans_lt ?_
        rw [Nat.cast_zero, TauCeti.hausdorffMeasure_zero_eq_count, count_singleton]
        exact ENNReal.one_lt_top
      · have := Measure.nullSingletonClass_hausdorff X (Nat.cast_pos.mpr hd_pos)
        rw [measure_mono_null hsub (measure_singleton x)]; exact ENNReal.zero_lt_top
    · obtain ⟨r₀, hr₀, hr₀_diam⟩ := exists_pos_scale_le_ediam hzero
      refine ⟨Metric.ball x r₀, Metric.ball_mem_nhds x hr₀, ?_⟩
      rw [Measure.restrict_apply measurableSet_ball, inter_comm]
      exact (hE.upper_bound hx hr₀ hr₀_diam).trans_lt ENNReal.ofReal_lt_top
  · refine ⟨Eᶜ, hE.isClosed.isOpen_compl.mem_nhds hx, ?_⟩
    rw [Measure.restrict_apply hE.isClosed.isOpen_compl.measurableSet, compl_inter_self,
      measure_empty]
    exact ENNReal.zero_lt_top

end ADRProjections

/-- Monotonicity of `MeasureTheory.IsADRegularSetWith` in the regularity constant $C_1 \le C_2$. -/
theorem IsADRegularSetWith.mono {d : ℕ} {C₁ C₂ : ℝ} {E : Set X}
    (hE : IsADRegularSetWith d C₁ E) (hC : C₁ ≤ C₂) : IsADRegularSetWith d C₂ E := by
  refine ⟨hE.isClosed, hE.hausdorffMeasure_ne_zero, hE.pos_constant.trans_le hC,
    fun x hx r hr hr_diam ↦ ?_, fun x hx r hr hr_diam ↦ ?_⟩
  · exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (inv_anti₀ hE.pos_constant hC) (pow_nonneg hr.le d))).trans (hE.lower_bound hx hr hr_diam)
  · exact (hE.upper_bound hx hr hr_diam).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hC (pow_nonneg hr.le d)))

/-- Every $(d, C)$-Ahlfors–David regular set with strictly positive extended diameter satisfies
$1 \le C$. -/
theorem IsADRegularSetWith.one_le_of_ediam_pos {d : ℕ} {C : ℝ} {E : Set X}
    (hE : IsADRegularSetWith d C E) (hdiam : 0 < Metric.ediam E) : 1 ≤ C := by
  obtain ⟨x, hx⟩ := hE.nonempty
  obtain ⟨r₀, hr₀, hr₀_diam⟩ := exists_pos_scale_le_ediam hdiam.ne'
  have hC_pos : 0 < C := hE.pos_constant
  have hrd_pos : 0 < r₀ ^ d := pow_pos hr₀ d
  have hle : ENNReal.ofReal (C⁻¹ * r₀ ^ d) ≤ ENNReal.ofReal (C * r₀ ^ d) :=
    (hE.lower_bound hx hr₀ hr₀_diam).trans (hE.upper_bound hx hr₀ hr₀_diam)
  have hreal : C⁻¹ * r₀ ^ d ≤ C * r₀ ^ d :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_pos.le hrd_pos.le)).mp hle
  have hinv : C⁻¹ ≤ C := le_of_mul_le_mul_right hreal hrd_pos
  have hsq : 1 ≤ C * C := by
    calc (1 : ℝ) = C * C⁻¹ := (mul_inv_cancel₀ hC_pos.ne').symm
      _ ≤ C * C := mul_le_mul_of_nonneg_left hinv hC_pos.le
  nlinarith

/-- On a proper metric Borel space, restricting $\mathcal{H}^d$ to a $(d, C)$-Ahlfors–David regular
set assigns finite measure to every bounded subset. -/
theorem IsADRegularSetWith.measure_restrict_lt_top_of_isBounded [ProperSpace X] {d : ℕ} {C : ℝ}
    {E B : Set X} (hE : IsADRegularSetWith d C E) (hB : Bornology.IsBounded B) :
    (μH[d].restrict E) B < ⊤ := by
  have := hE.isLocallyFiniteMeasure_restrict
  exact (measure_mono subset_closure).trans_lt hB.isCompact_closure.measure_lt_top

/-- Isometric embeddings with closed range preserve `MeasureTheory.IsADRegularSetWith` with
constant $C$. -/
theorem IsADRegularSetWith.isometry_image {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {d : ℕ} {C : ℝ} {E : Set X} (hE : IsADRegularSetWith d C E) {Φ : X → Y}
    (hΦ : Isometry Φ) (hΦc : IsClosed (Set.range Φ)) :
    IsADRegularSetWith d C (Φ '' E) := by
  have hclosed : IsClosed (Φ '' E) :=
    (⟨hΦ.isEmbedding, hΦc⟩ : Topology.IsClosedEmbedding Φ).isClosedMap E hE.isClosed
  have hmeas_ball (x : X) (r : ℝ) :
      μH[d] (Φ '' E ∩ Metric.ball (Φ x) r) = μH[d] (E ∩ Metric.ball x r) := by
    rw [← Set.image_inter_preimage, hΦ.preimage_ball x r,
      hΦ.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg d))]
  refine ⟨hclosed, ?_, hE.pos_constant, ?_, ?_⟩
  · rw [hΦ.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg d))]
    exact hE.hausdorffMeasure_ne_zero
  · rintro _ ⟨x, hx, rfl⟩ r hr hr_diam
    rw [hΦ.ediam_image] at hr_diam; rw [hmeas_ball]; exact hE.lower_bound hx hr hr_diam
  · rintro _ ⟨x, hx, rfl⟩ r hr hr_diam
    rw [hΦ.ediam_image] at hr_diam; rw [hmeas_ball]; exact hE.upper_bound hx hr hr_diam

/-- Isometric equivalences preserve `MeasureTheory.IsADRegularSetWith` with constant $C$. -/
theorem IsADRegularSetWith.isometryEquiv_image {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {d : ℕ} {C : ℝ} {E : Set X} (hE : IsADRegularSetWith d C E) (R : X ≃ᵢ Y) :
    IsADRegularSetWith d C (R '' E) :=
  hE.isometry_image R.isometry (by simp [Set.range_eq_univ.mpr R.surjective])

/-- Existential $d$-dimensional Ahlfors–David regularity: $E \subseteq X$ satisfies
`MeasureTheory.IsADRegularSetWith d C E` for some $C > 0$. -/
def IsADRegularSet (d : ℕ) (E : Set X) : Prop := ∃ C : ℝ, IsADRegularSetWith d C E

/-- Definitional characterization of `MeasureTheory.IsADRegularSet`. -/
@[simp, grind =] theorem isADRegularSet_iff {d : ℕ} {E : Set X} :
    IsADRegularSet d E ↔ ∃ C : ℝ, IsADRegularSetWith d C E := Iff.rfl

/-- Every $d$-dimensional Ahlfors–David regular set is closed. -/
theorem IsADRegularSet.isClosed {d : ℕ} {E : Set X} (hE : IsADRegularSet d E) : IsClosed E :=
  hE.choose_spec.isClosed

/-- Every $d$-dimensional Ahlfors–David regular set is nonempty. -/
theorem IsADRegularSet.nonempty {d : ℕ} {E : Set X} (hE : IsADRegularSet d E) : E.Nonempty :=
  hE.choose_spec.nonempty

/-- Every $d$-dimensional Ahlfors–David regular set has nonzero $d$-dimensional Hausdorff
measure. -/
theorem IsADRegularSet.hausdorffMeasure_ne_zero {d : ℕ} {E : Set X} (hE : IsADRegularSet d E) :
    μH[d] E ≠ 0 := hE.choose_spec.hausdorffMeasure_ne_zero

/-- Restricting $\mathcal{H}^d$ to a $d$-ADR set yields a locally finite measure. -/
theorem IsADRegularSet.isLocallyFiniteMeasure_restrict {d : ℕ} {E : Set X}
    (hE : IsADRegularSet d E) : IsLocallyFiniteMeasure (μH[d].restrict E) :=
  let ⟨_, hC⟩ := hE; hC.isLocallyFiniteMeasure_restrict

/-- On a proper metric Borel space, restricting $\mathcal{H}^d$ to a $d$-Ahlfors–David regular set
assigns finite measure to every bounded subset. -/
theorem IsADRegularSet.measure_restrict_lt_top_of_isBounded [ProperSpace X] {d : ℕ} {E B : Set X}
    (hE : IsADRegularSet d E) (hB : Bornology.IsBounded B) :
    (μH[d].restrict E) B < ⊤ :=
  let ⟨_, hC⟩ := hE; hC.measure_restrict_lt_top_of_isBounded hB

/-- Isometric embeddings with closed range preserve `MeasureTheory.IsADRegularSet`. -/
theorem IsADRegularSet.isometry_image {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {d : ℕ} {E : Set X} (hE : IsADRegularSet d E) {Φ : X → Y} (hΦ : Isometry Φ)
    (hΦc : IsClosed (Set.range Φ)) :
    IsADRegularSet d (Φ '' E) := let ⟨C, hC⟩ := hE; ⟨C, hC.isometry_image hΦ hΦc⟩

/-- Isometric equivalences preserve `MeasureTheory.IsADRegularSet`. -/
theorem IsADRegularSet.isometryEquiv_image {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {d : ℕ} {E : Set X} (hE : IsADRegularSet d E) (R : X ≃ᵢ Y) :
    IsADRegularSet d (R '' E) :=
  hE.isometry_image R.isometry (by simp [Set.range_eq_univ.mpr R.surjective])

/-- Quantitative uniform $d$-rectifiability with parameters $(C, \theta, M)$: $E \subseteq X$ is
$(d, C)$-ADR and for every $x \in E$ and $0 < r \le \mathrm{diam}(E)$ there exists an $M$-Lipschitz
map $g : B_{\mathbb{R}^d}(0, r) \to X$ with
$\mathcal{H}^d(E \cap B(x, r) \cap g(B(0, r))) \ge \theta r^d$. -/
def IsUniformlyRectifiableSetWith (d : ℕ) (C θ : ℝ) (M : ℝ≥0) (E : Set X) : Prop :=
  IsADRegularSetWith d C E ∧ 0 < θ ∧ 0 < (M : ℝ) ∧
    ∀ ⦃x : X⦄, x ∈ E → ∀ ⦃r : ℝ⦄, 0 < r → ENNReal.ofReal r ≤ Metric.ediam E →
      ∃ g : EuclideanSpace ℝ (Fin d) → X, LipschitzOnWith M g (Metric.ball 0 r) ∧
        ENNReal.ofReal (θ * r ^ d) ≤ μH[d] (E ∩ Metric.ball x r ∩ g '' Metric.ball 0 r)

/-- Definitional characterization of `MeasureTheory.IsUniformlyRectifiableSetWith`. -/
@[simp, grind =] theorem isUniformlyRectifiableSetWith_iff {d : ℕ} {C θ : ℝ} {M : ℝ≥0} {E : Set X} :
    IsUniformlyRectifiableSetWith d C θ M E ↔ IsADRegularSetWith d C E ∧ 0 < θ ∧ 0 < (M : ℝ) ∧
      ∀ ⦃x : X⦄, x ∈ E → ∀ ⦃r : ℝ⦄, 0 < r → ENNReal.ofReal r ≤ Metric.ediam E →
        ∃ g : EuclideanSpace ℝ (Fin d) → X, LipschitzOnWith M g (Metric.ball 0 r) ∧
          ENNReal.ofReal (θ * r ^ d) ≤ μH[d] (E ∩ Metric.ball x r ∩ g '' Metric.ball 0 r) :=
  Iff.rfl

section URProjections
variable {d : ℕ} {C θ : ℝ} {M : ℝ≥0} {E : Set X}

/-- Every $(d, C, \theta, M)$-uniformly rectifiable set is $(d, C)$-Ahlfors–David regular. -/
theorem IsUniformlyRectifiableSetWith.isADRegularSetWith
    (hE : IsUniformlyRectifiableSetWith d C θ M E) : IsADRegularSetWith d C E := hE.1

/-- The measure-fraction parameter $\theta$ in `MeasureTheory.IsUniformlyRectifiableSetWith` is
strictly positive. -/
theorem IsUniformlyRectifiableSetWith.theta_pos
    (hE : IsUniformlyRectifiableSetWith d C θ M E) : 0 < θ := hE.2.1

/-- The Lipschitz constant parameter $M$ in `MeasureTheory.IsUniformlyRectifiableSetWith` is
strictly positive. -/
theorem IsUniformlyRectifiableSetWith.lip_pos
    (hE : IsUniformlyRectifiableSetWith d C θ M E) : 0 < (M : ℝ) := hE.2.2.1

/-- Extract a local $M$-Lipschitz parametrization from $B_{\mathbb{R}^d}(0, r)$ covering at least
$\theta r^d$ of $\mathcal{H}^d(E \cap B(x, r))$ at any admissible center and radius. -/
theorem IsUniformlyRectifiableSetWith.exists_lipschitz_piece
    (hE : IsUniformlyRectifiableSetWith d C θ M E) {x : X} (hx : x ∈ E) {r : ℝ} (hr : 0 < r)
    (hr_diam : ENNReal.ofReal r ≤ Metric.ediam E) :
    ∃ g : EuclideanSpace ℝ (Fin d) → X, LipschitzOnWith M g (Metric.ball 0 r) ∧
      ENNReal.ofReal (θ * r ^ d) ≤ μH[d] (E ∩ Metric.ball x r ∩ g '' Metric.ball 0 r) :=
  hE.2.2.2 hx hr hr_diam

end URProjections

/-- Parameter monotonicity for `MeasureTheory.IsUniformlyRectifiableSetWith`: enlarging $C$ and $M$
and shrinking $\theta > 0$ preserves quantitative uniform rectifiability. -/
theorem IsUniformlyRectifiableSetWith.mono {d : ℕ} {C₁ C₂ θ₁ θ₂ : ℝ} {M₁ M₂ : ℝ≥0} {E : Set X}
    (hE : IsUniformlyRectifiableSetWith d C₁ θ₁ M₁ E) (hC : C₁ ≤ C₂) (hθ_pos : 0 < θ₂)
    (hθ : θ₂ ≤ θ₁) (hM : M₁ ≤ M₂) : IsUniformlyRectifiableSetWith d C₂ θ₂ M₂ E := by
  refine ⟨hE.isADRegularSetWith.mono hC, hθ_pos,
    hE.lip_pos.trans_le (NNReal.coe_le_coe.mpr hM), fun x hx r hr hr_diam ↦ ?_⟩
  obtain ⟨g, hg, hmeas⟩ := hE.exists_lipschitz_piece hx hr hr_diam
  exact ⟨g, hg.weaken hM, (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hθ (pow_nonneg hr.le d))).trans hmeas⟩

/-- Every $(d, C, \theta, M)$-uniformly rectifiable set with strictly positive extended diameter
satisfies $\theta \le C$. -/
theorem IsUniformlyRectifiableSetWith.theta_le_of_ediam_pos {d : ℕ} {C θ : ℝ} {M : ℝ≥0}
    {E : Set X} (hE : IsUniformlyRectifiableSetWith d C θ M E)
    (hdiam : 0 < Metric.ediam E) : θ ≤ C := by
  obtain ⟨x, hx⟩ := hE.isADRegularSetWith.nonempty
  obtain ⟨r₀, hr₀, hr₀_diam⟩ := exists_pos_scale_le_ediam hdiam.ne'
  obtain ⟨g, -, hpiece⟩ := hE.exists_lipschitz_piece hx hr₀ hr₀_diam
  have hC_pos : 0 < C := hE.isADRegularSetWith.pos_constant
  have hrd_pos : 0 < r₀ ^ d := pow_pos hr₀ d
  have hle : ENNReal.ofReal (θ * r₀ ^ d) ≤ ENNReal.ofReal (C * r₀ ^ d) :=
    hpiece.trans ((measure_mono inter_subset_left).trans
      (hE.isADRegularSetWith.upper_bound hx hr₀ hr₀_diam))
  have hreal : θ * r₀ ^ d ≤ C * r₀ ^ d :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_pos.le hrd_pos.le)).mp hle
  exact le_of_mul_le_mul_right hreal hrd_pos

/-- Isometric embeddings with closed range preserve `MeasureTheory.IsUniformlyRectifiableSetWith`
with identical parameters $(C, \theta, M)$. -/
theorem IsUniformlyRectifiableSetWith.isometry_image {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {d : ℕ} {C θ : ℝ} {M : ℝ≥0} {E : Set X}
    (hE : IsUniformlyRectifiableSetWith d C θ M E) {Φ : X → Y} (hΦ : Isometry Φ)
    (hΦc : IsClosed (Set.range Φ)) :
    IsUniformlyRectifiableSetWith d C θ M (Φ '' E) := by
  refine ⟨hE.isADRegularSetWith.isometry_image hΦ hΦc, hE.theta_pos, hE.lip_pos, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ r hr hr_diam
  rw [hΦ.ediam_image] at hr_diam
  obtain ⟨g, hg, hmeas⟩ := hE.exists_lipschitz_piece hx hr hr_diam
  refine ⟨Φ ∘ g,
    by simpa only [one_mul] using hΦ.lipschitzWith.comp_lipschitzOnWith hg, ?_⟩
  rw [Set.image_comp, ← Set.image_inter_preimage, hΦ.preimage_ball x r,
    ← Set.image_inter hΦ.injective, hΦ.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg d))]
  exact hmeas

/-- Isometric equivalences preserve `MeasureTheory.IsUniformlyRectifiableSetWith`. -/
theorem IsUniformlyRectifiableSetWith.isometryEquiv_image {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {d : ℕ} {C θ : ℝ} {M : ℝ≥0} {E : Set X}
    (hE : IsUniformlyRectifiableSetWith d C θ M E) (R : X ≃ᵢ Y) :
    IsUniformlyRectifiableSetWith d C θ M (R '' E) :=
  hE.isometry_image R.isometry (by simp [Set.range_eq_univ.mpr R.surjective])

/-- Existential uniform $d$-rectifiability: $E \subseteq X$ satisfies
`MeasureTheory.IsUniformlyRectifiableSetWith d C θ M E` for some $(C, \theta, M)$. -/
def IsUniformlyRectifiableSet (d : ℕ) (E : Set X) : Prop :=
  ∃ (C θ : ℝ) (M : ℝ≥0), IsUniformlyRectifiableSetWith d C θ M E

/-- Definitional characterization of `MeasureTheory.IsUniformlyRectifiableSet`. -/
@[simp, grind =] theorem isUniformlyRectifiableSet_iff {d : ℕ} {E : Set X} :
    IsUniformlyRectifiableSet d E ↔
      ∃ (C θ : ℝ) (M : ℝ≥0), IsUniformlyRectifiableSetWith d C θ M E := Iff.rfl

/-- Every uniformly $d$-rectifiable set is $d$-dimensional Ahlfors–David regular. -/
theorem IsUniformlyRectifiableSet.isADRegularSet {d : ℕ} {E : Set X}
    (hE : IsUniformlyRectifiableSet d E) : IsADRegularSet d E :=
  let ⟨C, _, _, h⟩ := hE; ⟨C, h.isADRegularSetWith⟩

/-- Isometric embeddings with closed range preserve `MeasureTheory.IsUniformlyRectifiableSet`. -/
theorem IsUniformlyRectifiableSet.isometry_image {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {d : ℕ} {E : Set X}
    (hE : IsUniformlyRectifiableSet d E) {Φ : X → Y} (hΦ : Isometry Φ)
    (hΦc : IsClosed (Set.range Φ)) :
    IsUniformlyRectifiableSet d (Φ '' E) :=
  let ⟨C, θ, M, h⟩ := hE; ⟨C, θ, M, h.isometry_image hΦ hΦc⟩

/-- Isometric equivalences preserve `MeasureTheory.IsUniformlyRectifiableSet`. -/
theorem IsUniformlyRectifiableSet.isometryEquiv_image {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {d : ℕ} {E : Set X}
    (hE : IsUniformlyRectifiableSet d E) (R : X ≃ᵢ Y) :
    IsUniformlyRectifiableSet d (R '' E) :=
  hE.isometry_image R.isometry (by simp [Set.range_eq_univ.mpr R.surjective])

end ADRAndUR

/-! ### Extreme dimension regimes ($m < d$, $d = 0$, and $d = m$) -/
section ExtremeDimensions

/-- Above the ambient dimension ($m < d$), every subset $E \subseteq \mathbb{R}^m$ has
$d$-dimensional Hausdorff measure zero. -/
theorem hausdorffMeasure_eq_zero_of_ambient_lt {m d : ℕ} (hmd : m < d)
    (E : Set (EuclideanSpace ℝ (Fin m))) : μH[d] E = 0 := by
  have hlt : dimH E < ((d : ℝ≥0) : ℝ≥0∞) := by
    refine (dimH_mono (subset_univ E)).trans_lt ?_
    rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]; exact_mod_cast hmd
  simpa using hausdorffMeasure_of_dimH_lt (d := (d : ℝ≥0)) hlt

/-- No subset of $\mathbb{R}^m$ is $d$-dimensional Ahlfors–David regular when $m < d$. -/
theorem not_isADRegularSet_of_ambient_lt {m d : ℕ} (hmd : m < d)
    (E : Set (EuclideanSpace ℝ (Fin m))) : ¬ IsADRegularSet d E := fun h ↦
  h.hausdorffMeasure_ne_zero (hausdorffMeasure_eq_zero_of_ambient_lt hmd E)

/-- No subset of $\mathbb{R}^m$ is uniformly $d$-rectifiable when $m < d$. -/
theorem not_isUniformlyRectifiableSet_of_ambient_lt {m d : ℕ} (hmd : m < d)
    (E : Set (EuclideanSpace ℝ (Fin m))) : ¬ IsUniformlyRectifiableSet d E := fun h ↦
  not_isADRegularSet_of_ambient_lt hmd E h.isADRegularSet

/-- On any metric Borel space, the $0$-dimensional Hausdorff measure of a finite set equals its
cardinality via `TauCeti.hausdorffMeasure_zero_eq_count`. -/
theorem hausdorffMeasure_zero_finset {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (F : Finset X) : μH[(0 : ℝ)] (F : Set X) = F.card := by
  rw [TauCeti.hausdorffMeasure_zero_eq_count, Measure.count_apply_finset]

/-- On any metric Borel space, restricting $0$-dimensional Hausdorff measure to a finite set $F$
yields the finite sum of Dirac masses $\sum_{a \in F} \delta_a$. -/
theorem hausdorffMeasure_zero_restrict_finset {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (F : Finset X) :
    (μH[((0 : ℕ) : ℝ)] : Measure X).restrict (F : Set X) = ∑ a ∈ F, Measure.dirac a := by
  classical
  rw [Nat.cast_zero, TauCeti.hausdorffMeasure_zero_eq_count]
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq,
      Measure.restrict_union (disjoint_singleton_left.mpr ha) s.measurableSet,
      Finset.sum_insert ha, ← ih, Measure.restrict_singleton, count_singleton, one_smul]

/-- Every $0$-dimensional Ahlfors–David regular set in a proper metric Borel space is finite. -/
theorem IsADRegularSetWith.finite_of_zero {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {C : ℝ} {E : Set X}
    (hE : IsADRegularSetWith 0 C E) : E.Finite := by
  classical
  by_contra hinf
  rw [Set.not_finite] at hinf
  by_cases htop : Metric.ediam E = ⊤
  · obtain ⟨x₀, hx₀⟩ := hE.nonempty
    obtain ⟨F, hFE, hF_card⟩ := hinf.exists_subset_card_eq (Nat.floor C + 2)
    let R : ℝ := 1 + ∑ y ∈ F, dist y x₀
    have hR_pos : 0 < R :=
      add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
    have hFB : (F : Set X) ⊆ E ∩ Metric.ball x₀ R := fun y hy ↦
      ⟨hFE hy, mem_ball.mpr (by
        have := Finset.single_le_sum (f := fun z ↦ dist z x₀) (fun _ _ ↦ dist_nonneg)
          (Finset.mem_coe.mp hy)
        dsimp [R]; linarith)⟩
    have hcard_le : ((F.card : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal C :=
      (hausdorffMeasure_zero_finset F).symm.trans_le ((measure_mono hFB).trans
        (by simpa using hE.upper_bound hx₀ hR_pos (by simp [htop])))
    have hreal : (F.card : ℝ) ≤ C := by
      simpa [ENNReal.toReal_ofReal hE.pos_constant.le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hcard_le
    rw [hF_card] at hreal; push_cast at hreal; linarith [Nat.lt_floor_add_one C]
  · have hcomp : IsCompact E := Metric.isCompact_of_isClosed_isBounded hE.isClosed
      (Metric.isBounded_iff_ediam_ne_top.mpr htop)
    have : IsLocallyFiniteMeasure (μH[(0 : ℕ)].restrict E) := hE.isLocallyFiniteMeasure_restrict
    have hfin : μH[(0 : ℝ)] E < ⊤ := by
      simpa [Measure.restrict_apply_self] using hcomp.measure_lt_top (μ := μH[(0 : ℕ)].restrict E)
    rw [TauCeti.hausdorffMeasure_zero_eq_count, count_apply_infinite hinf] at hfin
    exact not_top_lt hfin

/-- Every $0$-dimensional Ahlfors–David regular set in a metric Borel space is uniformly
$0$-rectifiable with explicit constants $(C, 1, 1)$. -/
theorem IsADRegularSetWith.isUniformlyRectifiableSetWith_zero {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {C : ℝ} {E : Set X}
    (hE : IsADRegularSetWith 0 C E) : IsUniformlyRectifiableSetWith 0 C 1 1 E := by
  refine ⟨hE, zero_lt_one, by simp, fun x hx r hr _ ↦
    ⟨fun _ ↦ x, ((LipschitzWith.const x).weaken zero_le_one).lipschitzOnWith, ?_⟩⟩
  have hmem : x ∈ E ∩ Metric.ball x r ∩
      (fun _ : EuclideanSpace ℝ (Fin 0) ↦ x) '' Metric.ball 0 r :=
    ⟨⟨hx, mem_ball_self hr⟩, 0, mem_ball_self hr, rfl⟩
  rw [Nat.cast_zero]
  exact (by simp [TauCeti.hausdorffMeasure_zero_eq_count] :
    ENNReal.ofReal (1 * r ^ 0) = μH[(0 : ℝ)] ({x} : Set X)).trans_le
    (measure_mono (singleton_subset_iff.mpr hmem))

/-- At dimension $0$, uniform rectifiability coincides with $0$-dimensional Ahlfors–David
regularity on every metric Borel space. -/
theorem isUniformlyRectifiableSet_zero_iff_isADRegularSet {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {E : Set X} :
    IsUniformlyRectifiableSet 0 E ↔ IsADRegularSet 0 E :=
  ⟨fun h ↦ h.isADRegularSet, fun ⟨_, hC⟩ ↦ ⟨_, _, _, hC.isUniformlyRectifiableSetWith_zero⟩⟩

/-- In top dimension $d = m$, every $m$-dimensional Ahlfors–David regular set
$E \subseteq \mathbb{R}^m$ is uniformly $m$-rectifiable with explicit constants $(C, C^{-1}, 1)$. -/
theorem IsADRegularSetWith.isUniformlyRectifiableSetWith_self_dim {m : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin m))} (hE : IsADRegularSetWith m C E) :
    IsUniformlyRectifiableSetWith m C C⁻¹ 1 E := by
  refine ⟨hE, inv_pos.mpr hE.pos_constant, by simp, fun x hx r hr hr_diam ↦
    ⟨fun v ↦ x + v, (isometry_add_left x).lipschitzWith.lipschitzOnWith, ?_⟩⟩
  have himg : (fun v : EuclideanSpace ℝ (Fin m) ↦ x + v) '' Metric.ball 0 r = Metric.ball x r := by
    simp
  rw [himg, inter_assoc, inter_self]; exact hE.lower_bound hx hr hr_diam

/-- In top dimension $d = m$, uniform $m$-rectifiability on $\mathbb{R}^m$ coincides with
$m$-dimensional Ahlfors–David regularity. -/
theorem isUniformlyRectifiableSet_self_dim_iff_isADRegularSet {m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} :
    IsUniformlyRectifiableSet m E ↔ IsADRegularSet m E :=
  ⟨fun h ↦ h.isADRegularSet, fun ⟨_, hC⟩ ↦ ⟨_, _, _, hC.isUniformlyRectifiableSetWith_self_dim⟩⟩

end ExtremeDimensions
end MeasureTheory
