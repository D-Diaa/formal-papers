module

public import PaperLib.Geometry.Euclidean.ReachEstimates
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Global Chordal Deviation and Tangent-Chord Reach Inequalities for Curves

Global second-order normal deviation bounds without cutoff, sharp chord-tangent inner-product
reach inequalities, regular smooth curve tangency criteria, and unit-circle sharpness and
counterexample witnesses in real inner product spaces (`Metric` namespace).

## Main declarations

- `Metric.norm_sub_starProjection_le_sq_div_of_le_federerReachEdist`,
  `Metric.infDist_mk'_le_sq_div_of_le_federerReachEdist`: global quadratic normal-deviation
  bounds $\|(q - p) - P_W(q - p)\| \le \|q - p\|^2 / (2 R)$ without a $\mathrm{dist}(p, q) < R$
  cutoff, together with bilateral-tangent and `medialReachEdist` corollaries.
- `Metric.inner_tangent_sq_ge_of_le_federerReachEdist`,
  `Metric.inner_unit_tangent_sq_ge_of_le_federerReachEdist`,
  `Metric.inner_tangent_ne_zero_of_le_federerReachEdist`: sharp lower bound on
  $\langle v', q - p \rangle^2$ in terms of $\|q - p\| / (2 R)$, its unit-normalized form, and
  strict non-orthogonality of velocity and chords of length strictly below $2 R$.
- `Metric.isBilateralTangentSubspace_of_hasDerivAt_retraction`,
  `Metric.isBilateralTangentSubspace_of_hasDerivAt_nhds`,
  `Metric.isBilateralTangentSubspace_of_hasDerivAt_injOn`,
  `Metric.isBilateralTangentSubspace_of_contDiff_two_injOn`,
  `Metric.isBilateralTangentSubspace_range_of_isInducing`: sufficient geometric criteria
  identifying `Submodule.span ℝ {v'}` as a bilateral tangent subspace via regular local
  curve charts, retractions, or embeddings.
- `Metric.inner_curve_chord_sq_ge_of_le_federerReachEdist`,
  `Metric.inner_curve_chord_ne_zero_of_le_federerReachEdist`,
  `Metric.inner_curve_chord_sq_ge_of_hasDerivAt_retraction`,
  `Metric.inner_curve_chord_ne_zero_of_hasDerivAt_retraction`,
  `Metric.inner_deriv_chord_sq_ge_of_contDiff_two_injOn`,
  `Metric.inner_deriv_chord_ne_zero_of_contDiff_two_injOn`,
  `Metric.inner_deriv_chord_sq_ge_of_contDiff_two_isEmbedding`,
  `Metric.inner_deriv_chord_ne_zero_of_contDiff_two_isEmbedding`: curve chord-velocity
  specializations for $\gamma(s) - \gamma(t)$.
- `Metric.unitCircle_normalized_inner_tangent_witness`,
  `Metric.unitCircle_unnormalized_inner_tangent_counterexample`,
  `Metric.exists_unnormalized_inner_tangent_false`,
  `Metric.parabola_isBilateralTangentSubspace_witness`: unit-circle sharpness witness,
  necessity-of-normalization counterexample, and embedded smooth curve non-vacuity witness.
-/

public section

open Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Metric

/-! ### Global quadratic chordal-normal deviation bounds -/

section GlobalTangentDeviation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Global quadratic normal-deviation bound from a subspace $W$ whose orthogonal complement lies
in Federer's normal cone $N(S, p)$: for $p, q \in S$ and
$\mathrm{ENNReal.ofReal}(R) \le \mathrm{reach}_{\mathrm{e}}(S)$ ($R > 0$), without any
$d(p, q) < R$ cutoff, $\|(q - p) - P_W(q - p)\| \le \|q - p\|^2 / (2 R)$. -/
theorem norm_sub_starProjection_le_sq_div_of_le_federerReachEdist {S : Set V}
    {W : Submodule ℝ V} [W.HasOrthogonalProjection] {p q : V} {R : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ federerReachEdist S) (hp : p ∈ S) (hq : q ∈ S)
    (hW : (Wᗮ : Set V) ⊆ federerNormalCone S p) :
    ‖(q - p) - W.starProjection (q - p)‖ ≤ ‖q - p‖ ^ 2 / (2 * R) := by
  set u : V := W.starProjection (q - p)
  set v : V := (q - p) - u
  by_cases hv0 : ‖v‖ = 0
  · rw [hv0]
    positivity
  have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
  have hv_orth : v ∈ Wᗮ := W.sub_starProjection_mem_orthogonal (q - p)
  have huv_zero : ⟪v, u⟫ = 0 :=
    W.starProjection_inner_eq_zero (q - p) u (W.starProjection_apply_mem _)
  have hvqp : ⟪v, q - p⟫ = ‖v‖ ^ 2 := by
    have hsplit : q - p = u + v := by simp [v]
    rw [hsplit, inner_add_right, huv_zero, zero_add, real_inner_self_eq_norm_sq]
  have hinner := (ofReal_le_federerReachEdist_iff_inner_le hR).mp hreach p hp q hq v (hW hv_orth)
  rw [hvqp] at hinner
  have hmul : 2 * R * ‖v‖ ^ 2 ≤ ‖v‖ * ‖q - p‖ ^ 2 := by
    have hRle := mul_le_mul_of_nonneg_left hinner hR.le
    rw [show R * ((‖v‖ / R) * ‖q - p‖ ^ 2) = ‖v‖ * ‖q - p‖ ^ 2 by field_simp [hR.ne']] at hRle
    linarith
  have hlin : 2 * R * ‖v‖ ≤ ‖q - p‖ ^ 2 := by
    rw [show 2 * R * ‖v‖ ^ 2 = (2 * R * ‖v‖) * ‖v‖ by ring,
      show ‖v‖ * ‖q - p‖ ^ 2 = ‖q - p‖ ^ 2 * ‖v‖ by ring] at hmul
    exact le_of_mul_le_mul_right hmul hv_pos
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

/-- Global quadratic normal-deviation bound at a point where $W$ is a bilateral tangent subspace
to $S$. -/
theorem norm_sub_starProjection_le_sq_div_of_isBilateralTangentSubspace {S : Set V}
    {W : Submodule ℝ V} [W.HasOrthogonalProjection] {p q : V} {R : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ federerReachEdist S) (hp : p ∈ S) (hq : q ∈ S)
    (hW : IsBilateralTangentSubspace S p W) :
    ‖(q - p) - W.starProjection (q - p)‖ ≤ ‖q - p‖ ^ 2 / (2 * R) :=
  norm_sub_starProjection_le_sq_div_of_le_federerReachEdist hR hreach hp hq
    hW.federerNormalCone_eq.symm.subset

/-- Global quadratic normal-deviation bound in a proper real inner product space stated in terms
of `medialReachEdist` for a closed subset $S$. -/
theorem norm_sub_starProjection_le_sq_div_of_le_medialReachEdist [ProperSpace V] {S : Set V}
    (hS : IsClosed S) {W : Submodule ℝ V} [W.HasOrthogonalProjection] {p q : V} {R : ℝ}
    (hR : 0 < R) (hreach : ENNReal.ofReal R ≤ medialReachEdist S) (hp : p ∈ S) (hq : q ∈ S)
    (hW : (Wᗮ : Set V) ⊆ federerNormalCone S p) :
    ‖(q - p) - W.starProjection (q - p)‖ ≤ ‖q - p‖ ^ 2 / (2 * R) :=
  norm_sub_starProjection_le_sq_div_of_le_federerReachEdist hR
    (medialReachEdist_eq_federerReachEdist hS ▸ hreach) hp hq hW

/-- Global affine tangent-plane quadratic distance bound without cutoff: for $p, q \in S$ and
$\mathrm{ENNReal.ofReal}(R) \le \mathrm{reach}_{\mathrm{e}}(S)$ ($R > 0$),
$d(q, p + W) \le \|q - p\|^2 / (2 R)$. -/
theorem infDist_mk'_le_sq_div_of_le_federerReachEdist {S : Set V} {W : Submodule ℝ V}
    [W.HasOrthogonalProjection] {p q : V} {R : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ federerReachEdist S) (hp : p ∈ S) (hq : q ∈ S)
    (hW : (Wᗮ : Set V) ⊆ federerNormalCone S p) :
    infDist q (AffineSubspace.mk' p W : Set V) ≤ ‖q - p‖ ^ 2 / (2 * R) := by
  rw [infDist_mk'_eq_norm_sub_starProjection]
  exact norm_sub_starProjection_le_sq_div_of_le_federerReachEdist hR hreach hp hq hW

/-- Global affine tangent-plane quadratic distance bound at a point where $W$ is a bilateral
tangent subspace to $S$. -/
theorem infDist_mk'_le_sq_div_of_isBilateralTangentSubspace {S : Set V} {W : Submodule ℝ V}
    [W.HasOrthogonalProjection] {p q : V} {R : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ federerReachEdist S) (hp : p ∈ S) (hq : q ∈ S)
    (hW : IsBilateralTangentSubspace S p W) :
    infDist q (AffineSubspace.mk' p W : Set V) ≤ ‖q - p‖ ^ 2 / (2 * R) :=
  infDist_mk'_le_sq_div_of_le_federerReachEdist hR hreach hp hq
    hW.federerNormalCone_eq.symm.subset

/-- Global affine tangent-plane quadratic distance bound in a proper real inner product space
stated in terms of `medialReachEdist` for a closed subset $S$. -/
theorem infDist_mk'_le_sq_div_of_le_medialReachEdist [ProperSpace V] {S : Set V}
    (hS : IsClosed S) {W : Submodule ℝ V} [W.HasOrthogonalProjection] {p q : V} {R : ℝ}
    (hR : 0 < R) (hreach : ENNReal.ofReal R ≤ medialReachEdist S) (hp : p ∈ S) (hq : q ∈ S)
    (hW : (Wᗮ : Set V) ⊆ federerNormalCone S p) :
    infDist q (AffineSubspace.mk' p W : Set V) ≤ ‖q - p‖ ^ 2 / (2 * R) :=
  infDist_mk'_le_sq_div_of_le_federerReachEdist hR
    (medialReachEdist_eq_federerReachEdist hS ▸ hreach) hp hq hW

end GlobalTangentDeviation

/-! ### Sharp tangent inner-product reach inequality -/

section SharpTangentInnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Sharp tangent inner-product reach inequality: if the orthogonal complement of $\mathbb{R} v'$
lies in Federer's normal cone $N(S, p)$, $p, q \in S$, and
$\mathrm{ENNReal.ofReal}(R) \le \mathrm{reach}_{\mathrm{e}}(S)$ ($R > 0$), then
$\|v'\|^2 \|q - p\|^2 \bigl(1 - (\|q - p\| / (2 R))^2\bigr) \le \langle v', q - p \rangle^2$. -/
theorem inner_tangent_sq_ge_of_le_federerReachEdist {S : Set V} {p q v' : V} {R : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ federerReachEdist S) (hp : p ∈ S) (hq : q ∈ S)
    (hv' : ((Submodule.span ℝ {v'})ᗮ : Set V) ⊆ federerNormalCone S p) :
    ‖v'‖ ^ 2 * ‖q - p‖ ^ 2 * (1 - (‖q - p‖ / (2 * R)) ^ 2) ≤ ⟪v', q - p⟫ ^ 2 := by
  by_cases hv0 : v' = 0
  · simp [hv0]
  have hv_pos : 0 < ‖v'‖ := norm_pos_iff.mpr hv0
  set W : Submodule ℝ V := Submodule.span ℝ {v'}
  set u : V := W.starProjection (q - p)
  set v : V := (q - p) - u
  have huv_zero : ⟪v, u⟫ = 0 :=
    W.starProjection_inner_eq_zero (q - p) u (W.starProjection_apply_mem _)
  have hpyth : ‖q - p‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    have hsplit : q - p = u + v := by simp [v]
    rw [hsplit, norm_add_sq_real, real_inner_comm v u, huv_zero, mul_zero, add_zero]
  have hv_le := norm_sub_starProjection_le_sq_div_of_le_federerReachEdist hR hreach hp hq hv'
  have hv_sq : ‖v‖ ^ 2 ≤ (‖q - p‖ ^ 2 / (2 * R)) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg v, show 0 ≤ ‖q - p‖ ^ 2 / (2 * R) by positivity]) hv_le
  have hu_ge : ‖q - p‖ ^ 2 * (1 - (‖q - p‖ / (2 * R)) ^ 2) ≤ ‖u‖ ^ 2 := by
    have hsub_eq : ‖q - p‖ ^ 2 * (1 - (‖q - p‖ / (2 * R)) ^ 2) =
        ‖q - p‖ ^ 2 - (‖q - p‖ ^ 2 / (2 * R)) ^ 2 := by ring
    linarith
  have hu_norm_sq : ‖u‖ ^ 2 = ⟪v', q - p⟫ ^ 2 / ‖v'‖ ^ 2 := by
    have hu_eq : u = (⟪v', q - p⟫ / ‖v'‖ ^ 2) • v' :=
      Submodule.starProjection_singleton ℝ (q - p)
    rw [hu_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hv_pos.ne']
  rw [hu_norm_sq, le_div_iff₀ (sq_pos_of_pos hv_pos)] at hu_ge
  linarith

/-- Sharp tangent inner-product reach inequality when $\mathbb{R} v'$ is a bilateral tangent
subspace to $S$ at $p$. -/
theorem inner_tangent_sq_ge_of_isBilateralTangentSubspace {S : Set V} {p q v' : V} {R : ℝ}
    (hR : 0 < R) (hreach : ENNReal.ofReal R ≤ federerReachEdist S) (hp : p ∈ S) (hq : q ∈ S)
    (hv' : IsBilateralTangentSubspace S p (Submodule.span ℝ {v'})) :
    ‖v'‖ ^ 2 * ‖q - p‖ ^ 2 * (1 - (‖q - p‖ / (2 * R)) ^ 2) ≤ ⟪v', q - p⟫ ^ 2 :=
  inner_tangent_sq_ge_of_le_federerReachEdist hR hreach hp hq
    hv'.federerNormalCone_eq.symm.subset

/-- Sharp tangent inner-product reach inequality in a proper real inner product space stated in
terms of `medialReachEdist` for a closed subset $S$. -/
theorem inner_tangent_sq_ge_of_le_medialReachEdist [ProperSpace V] {S : Set V} (hS : IsClosed S)
    {p q v' : V} {R : ℝ} (hR : 0 < R) (hreach : ENNReal.ofReal R ≤ medialReachEdist S)
    (hp : p ∈ S) (hq : q ∈ S)
    (hv' : ((Submodule.span ℝ {v'})ᗮ : Set V) ⊆ federerNormalCone S p) :
    ‖v'‖ ^ 2 * ‖q - p‖ ^ 2 * (1 - (‖q - p‖ / (2 * R)) ^ 2) ≤ ⟪v', q - p⟫ ^ 2 :=
  inner_tangent_sq_ge_of_le_federerReachEdist hR
    (medialReachEdist_eq_federerReachEdist hS ▸ hreach) hp hq hv'

/-- Unit-normalized tangent-chord inner-product reach inequality: when $v' \ne 0$ and $q \ne p$,
$1 - (\|q - p\| / (2 R))^2 \le \langle \|v'\|^{-1} v', \|q - p\|^{-1} (q - p) \rangle^2$. -/
theorem inner_unit_tangent_sq_ge_of_le_federerReachEdist {S : Set V} {p q v' : V} {R : ℝ}
    (hR : 0 < R) (hreach : ENNReal.ofReal R ≤ federerReachEdist S) (hp : p ∈ S) (hq : q ∈ S)
    (hv' : ((Submodule.span ℝ {v'})ᗮ : Set V) ⊆ federerNormalCone S p)
    (hv'_ne : v' ≠ 0) (hqp : q ≠ p) :
    1 - (‖q - p‖ / (2 * R)) ^ 2 ≤ ⟪‖v'‖⁻¹ • v', ‖q - p‖⁻¹ • (q - p)⟫ ^ 2 := by
  have hv_pos : 0 < ‖v'‖ := norm_pos_iff.mpr hv'_ne
  have hqp_pos : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqp)
  have hineq := inner_tangent_sq_ge_of_le_federerReachEdist hR hreach hp hq hv'
  have hnorm_inner :
      ⟪‖v'‖⁻¹ • v', ‖q - p‖⁻¹ • (q - p)⟫ ^ 2 =
        ⟪v', q - p⟫ ^ 2 / (‖v'‖ ^ 2 * ‖q - p‖ ^ 2) := by
    rw [real_inner_smul_left, real_inner_smul_right]
    field_simp [hv_pos.ne', hqp_pos.ne']
  rw [hnorm_inner, le_div_iff₀ (mul_pos (sq_pos_of_pos hv_pos) (sq_pos_of_pos hqp_pos))]
  linarith

/-- Unit-normalized tangent-chord inner-product reach inequality at a point where
$\mathbb{R} v'$ is a bilateral tangent subspace to $S$. -/
theorem inner_unit_tangent_sq_ge_of_isBilateralTangentSubspace {S : Set V} {p q v' : V} {R : ℝ}
    (hR : 0 < R) (hreach : ENNReal.ofReal R ≤ federerReachEdist S) (hp : p ∈ S) (hq : q ∈ S)
    (hv' : IsBilateralTangentSubspace S p (Submodule.span ℝ {v'}))
    (hv'_ne : v' ≠ 0) (hqp : q ≠ p) :
    1 - (‖q - p‖ / (2 * R)) ^ 2 ≤ ⟪‖v'‖⁻¹ • v', ‖q - p‖⁻¹ • (q - p)⟫ ^ 2 :=
  inner_unit_tangent_sq_ge_of_le_federerReachEdist hR hreach hp hq
    hv'.federerNormalCone_eq.symm.subset hv'_ne hqp

/-- Unit-normalized tangent-chord inner-product reach inequality in terms of `medialReachEdist`
for a closed subset $S$ of a proper real inner product space. -/
theorem inner_unit_tangent_sq_ge_of_le_medialReachEdist [ProperSpace V] {S : Set V}
    (hS : IsClosed S) {p q v' : V} {R : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ medialReachEdist S) (hp : p ∈ S) (hq : q ∈ S)
    (hv' : ((Submodule.span ℝ {v'})ᗮ : Set V) ⊆ federerNormalCone S p)
    (hv'_ne : v' ≠ 0) (hqp : q ≠ p) :
    1 - (‖q - p‖ / (2 * R)) ^ 2 ≤ ⟪‖v'‖⁻¹ • v', ‖q - p‖⁻¹ • (q - p)⟫ ^ 2 :=
  inner_unit_tangent_sq_ge_of_le_federerReachEdist hR
    (medialReachEdist_eq_federerReachEdist hS ▸ hreach) hp hq hv' hv'_ne hqp

/-- Velocity-chord non-orthogonality below $2 R$: if $v' \ne 0$ and $0 < \|q - p\| < 2 R$, then
$\langle v', q - p \rangle \ne 0$. -/
theorem inner_tangent_ne_zero_of_le_federerReachEdist {S : Set V} {p q v' : V} {R : ℝ}
    (hR : 0 < R) (hreach : ENNReal.ofReal R ≤ federerReachEdist S) (hp : p ∈ S) (hq : q ∈ S)
    (hv' : ((Submodule.span ℝ {v'})ᗮ : Set V) ⊆ federerNormalCone S p)
    (hv'_ne : v' ≠ 0) (hpos : 0 < ‖q - p‖) (hlt : ‖q - p‖ < 2 * R) :
    ⟪v', q - p⟫ ≠ 0 := by
  have hv_pos : 0 < ‖v'‖ := norm_pos_iff.mpr hv'_ne
  have hdiv_lt : ‖q - p‖ / (2 * R) < 1 := (div_lt_one (by positivity)).mpr hlt
  have hsq_lt : (‖q - p‖ / (2 * R)) ^ 2 < 1 := by
    nlinarith [norm_nonneg (q - p), show 0 ≤ ‖q - p‖ / (2 * R) by positivity]
  have hlhs_pos : 0 < ‖v'‖ ^ 2 * ‖q - p‖ ^ 2 * (1 - (‖q - p‖ / (2 * R)) ^ 2) :=
    mul_pos (mul_pos (sq_pos_of_pos hv_pos) (sq_pos_of_pos hpos)) (sub_pos.mpr hsq_lt)
  have hineq := inner_tangent_sq_ge_of_le_federerReachEdist hR hreach hp hq hv'
  intro hzero
  rw [hzero, zero_pow two_ne_zero] at hineq
  linarith

/-- Velocity-chord non-orthogonality below $2 R$ at a bilateral tangent line. -/
theorem inner_tangent_ne_zero_of_isBilateralTangentSubspace {S : Set V} {p q v' : V} {R : ℝ}
    (hR : 0 < R) (hreach : ENNReal.ofReal R ≤ federerReachEdist S) (hp : p ∈ S) (hq : q ∈ S)
    (hv' : IsBilateralTangentSubspace S p (Submodule.span ℝ {v'}))
    (hv'_ne : v' ≠ 0) (hpos : 0 < ‖q - p‖) (hlt : ‖q - p‖ < 2 * R) :
    ⟪v', q - p⟫ ≠ 0 :=
  inner_tangent_ne_zero_of_le_federerReachEdist hR hreach hp hq
    hv'.federerNormalCone_eq.symm.subset hv'_ne hpos hlt

/-- Velocity-chord non-orthogonality below $2 R$ in terms of `medialReachEdist` for a closed
subset $S$ of a proper real inner product space. -/
theorem inner_tangent_ne_zero_of_le_medialReachEdist [ProperSpace V] {S : Set V}
    (hS : IsClosed S) {p q v' : V} {R : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ medialReachEdist S) (hp : p ∈ S) (hq : q ∈ S)
    (hv' : ((Submodule.span ℝ {v'})ᗮ : Set V) ⊆ federerNormalCone S p)
    (hv'_ne : v' ≠ 0) (hpos : 0 < ‖q - p‖) (hlt : ‖q - p‖ < 2 * R) :
    ⟪v', q - p⟫ ≠ 0 :=
  inner_tangent_ne_zero_of_le_federerReachEdist hR
    (medialReachEdist_eq_federerReachEdist hS ▸ hreach) hp hq hv' hv'_ne hpos hlt

end SharpTangentInnerProduct

/-! ### One-dimensional curve specialization and smooth chart tangency -/

section CurveCoverHelpers

private noncomputable def curveCoverRadius {V : Type*} [NormedAddCommGroup V] (S : Set V)
    (p : V) (γ : ℝ → V) (t₀ : ℝ)
    (hcov : ∀ n : ℕ, ∃ r > 0, Metric.ball p r ∩ S ⊆ γ '' Metric.ball t₀ ((n : ℝ) + 1)⁻¹) :
    ℕ → ℝ
  | 0 => min (Classical.choose (hcov 0)) 1
  | n + 1 =>
    min (Classical.choose (hcov (n + 1)))
      (min (curveCoverRadius S p γ t₀ hcov n / 2) (((n + 1 : ℕ) : ℝ) + 1)⁻¹)

private lemma curveCoverRadius_pos {V : Type*} [NormedAddCommGroup V] (S : Set V) (p : V)
    (γ : ℝ → V) (t₀ : ℝ)
    (hcov : ∀ n : ℕ, ∃ r > 0, Metric.ball p r ∩ S ⊆ γ '' Metric.ball t₀ ((n : ℝ) + 1)⁻¹)
    (n : ℕ) : 0 < curveCoverRadius S p γ t₀ hcov n := by
  induction n with
  | zero => exact lt_min (Classical.choose_spec (hcov 0)).1 zero_lt_one
  | succ n ih =>
    exact lt_min (Classical.choose_spec (hcov (n + 1))).1 (lt_min (half_pos ih) (by positivity))

private lemma curveCoverRadius_le_inv {V : Type*} [NormedAddCommGroup V] (S : Set V) (p : V)
    (γ : ℝ → V) (t₀ : ℝ)
    (hcov : ∀ n : ℕ, ∃ r > 0, Metric.ball p r ∩ S ⊆ γ '' Metric.ball t₀ ((n : ℝ) + 1)⁻¹)
    (n : ℕ) : curveCoverRadius S p γ t₀ hcov n ≤ ((n : ℝ) + 1)⁻¹ := by
  cases n with
  | zero => simp [curveCoverRadius]
  | succ n => exact (min_le_right _ _).trans (min_le_right _ _)

private lemma curveCoverRadius_antitone {V : Type*} [NormedAddCommGroup V] (S : Set V) (p : V)
    (γ : ℝ → V) (t₀ : ℝ)
    (hcov : ∀ n : ℕ, ∃ r > 0, Metric.ball p r ∩ S ⊆ γ '' Metric.ball t₀ ((n : ℝ) + 1)⁻¹) :
    Antitone (curveCoverRadius S p γ t₀ hcov) :=
  antitone_nat_of_succ_le fun n ↦
    (min_le_right _ _).trans
      ((min_le_left _ _).trans (half_le_self (curveCoverRadius_pos S p γ t₀ hcov n).le))

private lemma curveCoverRadius_subset {V : Type*} [NormedAddCommGroup V] (S : Set V) (p : V)
    (γ : ℝ → V) (t₀ : ℝ)
    (hcov : ∀ n : ℕ, ∃ r > 0, Metric.ball p r ∩ S ⊆ γ '' Metric.ball t₀ ((n : ℝ) + 1)⁻¹)
    (n : ℕ) :
    Metric.ball p (curveCoverRadius S p γ t₀ hcov n) ∩ S ⊆
      γ '' Metric.ball t₀ ((n : ℝ) + 1)⁻¹ := by
  cases n with
  | zero =>
    refine (inter_subset_inter_left S (Metric.ball_subset_ball (min_le_left _ _))).trans ?_
    simpa using (Classical.choose_spec (hcov 0)).2
  | succ n =>
    refine (inter_subset_inter_left S (Metric.ball_subset_ball (min_le_left _ _))).trans ?_
    simpa using (Classical.choose_spec (hcov (n + 1))).2

end CurveCoverHelpers

section CurveTangentSpecialization

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma range_smulRight_one_eq_span (v' : V) :
    LinearMap.range (((1 : ℝ →L[ℝ] ℝ).smulRight v').toLinearMap) = Submodule.span ℝ {v'} := by
  ext w
  simp [LinearMap.mem_range, Submodule.mem_span_singleton]

/-- Bilateral tangent line from a regular differentiable curve with a continuous local retraction
on $S$: if $\gamma$ has nonzero derivative $v'$ at $t_0$ with $\gamma(t_0) = p$, takes values in
$S$ near $t_0$, and admits $\psi \colon V \to \mathbb{R}$ continuous within $S$ at $p$ with
$\psi(p) = t_0$ and $\gamma(\psi(y)) = y$ near $p$ in $S$, then $\mathrm{Tan}^+(S, p) =
\mathbb{R} v'$. -/
theorem isBilateralTangentSubspace_of_hasDerivAt_retraction {S : Set V} {p v' : V} {γ : ℝ → V}
    {t₀ : ℝ} (hγ : HasDerivAt γ v' t₀) (hp : γ t₀ = p) (hv' : v' ≠ 0)
    (hmem : ∀ᶠ t in 𝓝 t₀, γ t ∈ S) {ψ : V → ℝ} (hψ : ContinuousWithinAt ψ S p)
    (hψp : ψ p = t₀) (hret : ∀ᶠ y in 𝓝[S] p, γ (ψ y) = y) :
    IsBilateralTangentSubspace S p (Submodule.span ℝ {v'}) := by
  rw [isBilateralTangentSubspace_iff]
  refine Subset.antisymm ?_ ?_
  · intro w hw
    by_cases hw0 : w = 0
    · subst hw0; exact Submodule.zero_mem _
    rcases exists_fun_of_mem_tangentConeAt hw with ⟨α, l, hl, c, d, hd₀, hds, hcd⟩
    have hc_real : Tendsto (fun n ↦ (c n : ℝ) • d n) l (𝓝 w) := by
      simpa only [NNReal.smul_def] using hcd
    have hpd_nhds : Tendsto (fun n ↦ p + d n) l (𝓝 p) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := p)).add hd₀
    have hpd_within : Tendsto (fun n ↦ p + d n) l (𝓝[S] p) :=
      tendsto_nhdsWithin_iff.mpr ⟨hpd_nhds, hds⟩
    have ht_tend : Tendsto (fun n ↦ ψ (p + d n)) l (𝓝 t₀) :=
      (hψp ▸ hψ.tendsto).comp hpd_within
    have hret_ev : ∀ᶠ n in l, γ (ψ (p + d n)) = p + d n := hpd_within.eventually hret
    have hcd_ne : ∀ᶠ n in l, (c n : ℝ) • d n ≠ 0 :=
      hc_real.eventually (isOpen_ne.mem_nhds hw0)
    have hd_ne : ∀ᶠ n in l, d n ≠ 0 :=
      hcd_ne.mono fun n hn hd ↦ hn (by simp [hd])
    have ht_ne : ∀ᶠ n in l, ψ (p + d n) ≠ t₀ := by
      filter_upwards [hret_ev, hd_ne] with n hn_ret hn_d heq
      apply hn_d
      have h1 : p + d n = p := by rw [← hn_ret, heq, hp]
      exact add_left_cancel (by simpa only [add_zero] using h1)
    have hslope : Tendsto (fun n ↦ slope γ t₀ (ψ (p + d n))) l (𝓝 v') :=
      hγ.tendsto_slope.comp (tendsto_nhdsWithin_iff.mpr ⟨ht_tend, ht_ne⟩)
    let u : α → V := fun n ↦ (ψ (p + d n) - t₀)⁻¹ • d n
    let a : α → ℝ := fun n ↦ (c n : ℝ) * (ψ (p + d n) - t₀)
    have hu_eq : (fun n ↦ slope γ t₀ (ψ (p + d n))) =ᶠ[l] u := by
      filter_upwards [hret_ev] with n hn
      simp only [slope_def_module, hn, hp, add_sub_cancel_left, u]
    have hu_tend : Tendsto u l (𝓝 v') := hslope.congr' hu_eq
    have hau_eq : (fun n ↦ a n • u n) =ᶠ[l] fun n ↦ (c n : ℝ) • d n := by
      filter_upwards [ht_ne] with n hn
      have hne : ψ (p + d n) - t₀ ≠ 0 := sub_ne_zero.mpr hn
      dsimp [a, u]
      rw [smul_smul, show (c n : ℝ) * (ψ (p + d n) - t₀) * (ψ (p + d n) - t₀)⁻¹ = (c n : ℝ) by
        field_simp [hne]]
    have hau_tend : Tendsto (fun n ↦ a n • u n) l (𝓝 w) := hc_real.congr' hau_eq.symm
    have hinner_num : Tendsto (fun n ↦ ⟪a n • u n, v'⟫) l (𝓝 ⟪w, v'⟫) :=
      ((continuous_id (X := V)).inner continuous_const).tendsto w |>.comp hau_tend
    have hinner_den : Tendsto (fun n ↦ ⟪u n, v'⟫) l (𝓝 (‖v'‖ ^ 2)) := by
      have hcont : Continuous fun x : V ↦ ⟪x, v'⟫ :=
        Continuous.inner (𝕜 := ℝ) continuous_id continuous_const
      rw [← real_inner_self_eq_norm_sq]
      exact (hcont.tendsto v').comp hu_tend
    have hv_sq_ne : ‖v'‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hv')).ne'
    have hden_ne : ∀ᶠ n in l, ⟪u n, v'⟫ ≠ 0 :=
      hinner_den.eventually (isOpen_ne.mem_nhds hv_sq_ne)
    have ha_eq : (fun n ↦ ⟪a n • u n, v'⟫ / ⟪u n, v'⟫) =ᶠ[l] a := by
      filter_upwards [hden_ne] with n hn
      rw [real_inner_smul_left, mul_div_cancel_right₀ _ hn]
    have ha_tend : Tendsto a l (𝓝 (⟪w, v'⟫ / ‖v'‖ ^ 2)) :=
      (hinner_num.div hinner_den hv_sq_ne).congr' ha_eq
    have hlim_smul : Tendsto (fun n ↦ a n • u n) l (𝓝 ((⟪w, v'⟫ / ‖v'‖ ^ 2) • v')) :=
      ha_tend.smul hu_tend
    have hw_eq : w = (⟪w, v'⟫ / ‖v'‖ ^ 2) • v' := tendsto_nhds_unique hau_tend hlim_smul
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨⟪w, v'⟫ / ‖v'‖ ^ 2, hw_eq.symm⟩
  · rw [← range_smulRight_one_eq_span v']
    exact range_fderiv_subset_posTangentConeAt hγ.hasFDerivAt hp hmem

/-- Bilateral tangent line from a regular differentiable curve locally covering a neighborhood of
$p$ in $S$: if $\gamma$ has nonzero derivative $v'$ at $t_0$ with $\gamma(t_0) = p$, maps points
near $t_0$ into $S$, and $\mathcal{N}_S(p) \le \gamma_* \mathcal{N}(t_0)$, then
$\mathrm{Tan}^+(S, p) = \mathbb{R} v'$. -/
theorem isBilateralTangentSubspace_of_hasDerivAt_nhds {S : Set V} {p v' : V} {γ : ℝ → V}
    {t₀ : ℝ} (hγ : HasDerivAt γ v' t₀) (hp : γ t₀ = p) (hv' : v' ≠ 0)
    (hmem : ∀ᶠ t in 𝓝 t₀, γ t ∈ S) (hcov : 𝓝[S] p ≤ map γ (𝓝 t₀)) :
    IsBilateralTangentSubspace S p (Submodule.span ℝ {v'}) := by
  classical
  have hcov_ball : ∀ n : ℕ, ∃ r > 0, Metric.ball p r ∩ S ⊆
      γ '' Metric.ball t₀ ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    have hball_nhds : Metric.ball t₀ ((n : ℝ) + 1)⁻¹ ∈ 𝓝 t₀ :=
      Metric.ball_mem_nhds t₀ (by positivity)
    have himg : γ '' Metric.ball t₀ ((n : ℝ) + 1)⁻¹ ∈ 𝓝[S] p :=
      hcov (mem_map.mpr (mem_of_superset hball_nhds
        (subset_preimage_image γ (Metric.ball t₀ ((n : ℝ) + 1)⁻¹))))
    exact Metric.mem_nhdsWithin_iff.mp himg
  let rSeq := curveCoverRadius S p γ t₀ hcov_ball
  have hr_pos := curveCoverRadius_pos S p γ t₀ hcov_ball
  have hr_inv := curveCoverRadius_le_inv S p γ t₀ hcov_ball
  have hr_anti := curveCoverRadius_antitone S p γ t₀ hcov_ball
  have hr_sub := curveCoverRadius_subset S p γ t₀ hcov_ball
  have hψ_ex : ∀ y : V, ∃ t : ℝ,
      (y = p → t = t₀) ∧
      (∀ m : ℕ, y ∈ Metric.ball p (rSeq m) ∩ S → t ∈ Metric.ball t₀ ((m : ℝ) + 1)⁻¹ ∧ γ t = y) :=
    fun y ↦ by
      by_cases hy0 : y ∈ Metric.ball p (rSeq 0) ∩ S ∧ y ≠ p
      · let K : Set ℕ := {n : ℕ | y ∈ Metric.ball p (rSeq n)}
        have hK_ne : K.Nonempty := ⟨0, hy0.1.1⟩
        have hK_bdd : BddAbove K := by
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt (dist_pos.mpr hy0.2)
          rw [one_div] at hN
          refine ⟨N, fun n hn ↦ ?_⟩
          by_contra! hgt
          have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt.le
          have hle : rSeq n ≤ ((N : ℝ) + 1)⁻¹ :=
            (hr_inv n).trans (inv_anti₀ (by positivity) (by linarith))
          have hdist : dist y p < rSeq n := hn
          linarith
        let k := sSup K
        obtain ⟨t, ht_ball, hty⟩ := hr_sub k ⟨Nat.sSup_mem hK_ne hK_bdd, hy0.1.2⟩
        refine ⟨t, fun hyp ↦ False.elim (hy0.2 hyp), fun m hm ↦ ?_⟩
        have hmk : m ≤ k := le_csSup hK_bdd hm.1
        have hinv_le : ((k : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ := by
          have hm1 : (m : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmk
          exact inv_anti₀ (by positivity) hm1
        exact ⟨Metric.ball_subset_ball hinv_le ht_ball, hty⟩
      · refine ⟨t₀, fun _ ↦ rfl, fun m hm ↦ ?_⟩
        by_cases hyp : y = p
        · subst hyp
          exact ⟨Metric.mem_ball_self (by positivity), hp⟩
        · have hy0_mem : y ∈ Metric.ball p (rSeq 0) ∩ S :=
            ⟨Metric.ball_subset_ball (hr_anti (Nat.zero_le m)) hm.1, hm.2⟩
          exact False.elim (hy0 ⟨hy0_mem, hyp⟩)
  let ψ : V → ℝ := fun y ↦ (hψ_ex y).choose
  have hψp : ψ p = t₀ := (hψ_ex p).choose_spec.1 rfl
  have hret : ∀ᶠ y in 𝓝[S] p, γ (ψ y) = y := by
    have hnhds : Metric.ball p (rSeq 0) ∩ S ∈ 𝓝[S] p := by
      rw [inter_comm]
      exact inter_mem_nhdsWithin S (Metric.ball_mem_nhds p (hr_pos 0))
    filter_upwards [hnhds] with y hy
    exact ((hψ_ex y).choose_spec.2 0 hy).2
  have hψ_cont : ContinuousWithinAt ψ S p := by
    rw [ContinuousWithinAt, hψp, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    rw [one_div] at hm
    have hnhds : Metric.ball p (rSeq m) ∩ S ∈ 𝓝[S] p := by
      rw [inter_comm]
      exact inter_mem_nhdsWithin S (Metric.ball_mem_nhds p (hr_pos m))
    filter_upwards [hnhds] with y hy
    exact (Metric.mem_ball.mp ((hψ_ex y).choose_spec.2 m hy).1).trans hm
  exact isBilateralTangentSubspace_of_hasDerivAt_retraction hγ hp hv' hmem hψ_cont hψp hret

/-- Bilateral tangent line from a regular differentiable curve that is continuous and injective on
a compact parameter interval $[t_0 - \delta, t_0 + \delta]$ covering a neighborhood of $p$ in
$S$. -/
theorem isBilateralTangentSubspace_of_hasDerivAt_injOn {S : Set V} {p v' : V} {γ : ℝ → V}
    {t₀ δ : ℝ} (hδ : 0 < δ) (hγ : HasDerivAt γ v' t₀) (hp : γ t₀ = p) (hv' : v' ≠ 0)
    (hcont : ContinuousOn γ (Icc (t₀ - δ) (t₀ + δ)))
    (hinj : InjOn γ (Icc (t₀ - δ) (t₀ + δ)))
    (hmem : ∀ᶠ t in 𝓝 t₀, γ t ∈ S) {V₀ : Set V} (hV₀ : V₀ ∈ 𝓝 p)
    (hcov : S ∩ V₀ ⊆ γ '' Icc (t₀ - δ) (t₀ + δ)) :
    IsBilateralTangentSubspace S p (Submodule.span ℝ {v'}) := by
  refine isBilateralTangentSubspace_of_hasDerivAt_nhds hγ hp hv' hmem ?_
  intro W hW
  rw [mem_map] at hW
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hW
  let η : ℝ := min ε δ
  have hη_pos : 0 < η := lt_min hε_pos hδ
  let K : Set ℝ := Icc (t₀ - δ) (t₀ + δ)
  let U : Set ℝ := Ioo (t₀ - η) (t₀ + η)
  have hKU_comp : IsCompact (K \ U) := isCompact_Icc.diff isOpen_Ioo
  have himg_closed : IsClosed (γ '' (K \ U)) :=
    (hKU_comp.image_of_continuousOn (hcont.mono sdiff_subset)).isClosed
  have hp_not_mem : p ∉ γ '' (K \ U) := by
    rintro ⟨t, ⟨htK, htU⟩, htp⟩
    have ht₀K : t₀ ∈ K := ⟨by linarith, by linarith⟩
    have ht₀_eq : t = t₀ := hinj htK ht₀K (htp.trans hp.symm)
    subst ht₀_eq
    exact htU ⟨by linarith, by linarith⟩
  have hcomp_nhds : (γ '' (K \ U))ᶜ ∈ 𝓝 p := himg_closed.isOpen_compl.mem_nhds hp_not_mem
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨V₀ ∩ (γ '' (K \ U))ᶜ, inter_mem hV₀ hcomp_nhds, ?_⟩
  rintro y ⟨⟨hyV₀, hy_not⟩, hyS⟩
  obtain ⟨t, htK, rfl⟩ := hcov ⟨hyS, hyV₀⟩
  have htU : t ∈ U := by
    by_contra hntU
    exact hy_not ⟨t, ⟨htK, hntU⟩, rfl⟩
  have ht_ball : t ∈ Metric.ball t₀ ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hη_le : η ≤ ε := min_le_left _ _
    exact ⟨by linarith [htU.1], by linarith [htU.2]⟩
  exact hε_sub ht_ball

/-- Bilateral tangent line from a $C^2$ regular local curve chart on $[t_0 - \delta, t_0 + \delta]$
covering a neighborhood of $p$ in $S$. -/
theorem isBilateralTangentSubspace_of_contDiff_two_injOn {S : Set V} {p : V} {γ : ℝ → V}
    {t₀ δ : ℝ} (hδ : 0 < δ) (hγ : ContDiff ℝ 2 γ) (hp : γ t₀ = p) (hv' : deriv γ t₀ ≠ 0)
    (hinj : InjOn γ (Icc (t₀ - δ) (t₀ + δ)))
    (hmem : ∀ᶠ t in 𝓝 t₀, γ t ∈ S) {V₀ : Set V} (hV₀ : V₀ ∈ 𝓝 p)
    (hcov : S ∩ V₀ ⊆ γ '' Icc (t₀ - δ) (t₀ + δ)) :
    IsBilateralTangentSubspace S p (Submodule.span ℝ {deriv γ t₀}) :=
  isBilateralTangentSubspace_of_hasDerivAt_injOn hδ
    ((hγ.differentiable (by norm_num)).differentiableAt.hasDerivAt) hp hv'
    hγ.continuous.continuousOn hinj hmem hV₀ hcov

/-- Bilateral tangent line to the image of a regular differentiable topological inducing curve. -/
theorem isBilateralTangentSubspace_range_of_isInducing {γ : ℝ → V} {v' : V} {t₀ : ℝ}
    (hγ : HasDerivAt γ v' t₀) (hv' : v' ≠ 0) (hind : Topology.IsInducing γ) :
    IsBilateralTangentSubspace (range γ) (γ t₀) (Submodule.span ℝ {v'}) := by
  refine isBilateralTangentSubspace_of_hasDerivAt_nhds hγ rfl hv'
    (Eventually.of_forall fun t ↦ mem_range_self t) ?_
  intro W hW
  rw [mem_map, hind.nhds_eq_comap, mem_comap] at hW
  obtain ⟨V₀, hV₀, hsub⟩ := hW
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨V₀, hV₀, ?_⟩
  rintro _ ⟨hyV₀, ⟨t, rfl⟩⟩
  exact hsub hyV₀

/-- Sharp curve chord-velocity reach inequality: if $\mathrm{range}(\gamma) \subseteq S$,
$\mathrm{ENNReal.ofReal}(R) \le \mathrm{reach}_{\mathrm{e}}(S)$ ($R > 0$), and
$(\mathbb{R} v')^\perp \subseteq N(S, \gamma(t))$, then
$\|v'\|^2 \|\gamma(s) - \gamma(t)\|^2 \bigl(1 - (\|\gamma(s) - \gamma(t)\| / (2 R))^2\bigr)
\le \langle v', \gamma(s) - \gamma(t) \rangle^2$. -/
theorem inner_curve_chord_sq_ge_of_le_federerReachEdist {S : Set V} {γ : ℝ → V} {v' : V}
    {t s R : ℝ} (hR : 0 < R) (hreach : ENNReal.ofReal R ≤ federerReachEdist S)
    (hγS : range γ ⊆ S)
    (hv' : ((Submodule.span ℝ {v'})ᗮ : Set V) ⊆ federerNormalCone S (γ t)) :
    ‖v'‖ ^ 2 * ‖γ s - γ t‖ ^ 2 * (1 - (‖γ s - γ t‖ / (2 * R)) ^ 2) ≤ ⟪v', γ s - γ t⟫ ^ 2 :=
  inner_tangent_sq_ge_of_le_federerReachEdist hR hreach (hγS (mem_range_self t))
    (hγS (mem_range_self s)) hv'

/-- Curve chord-velocity non-orthogonality below $2 R$: when $v' \ne 0$ and
$0 < \|\gamma(s) - \gamma(t)\| < 2 R$, $\langle v', \gamma(s) - \gamma(t) \rangle \ne 0$. -/
theorem inner_curve_chord_ne_zero_of_le_federerReachEdist {S : Set V} {γ : ℝ → V} {v' : V}
    {t s R : ℝ} (hR : 0 < R) (hreach : ENNReal.ofReal R ≤ federerReachEdist S)
    (hγS : range γ ⊆ S)
    (hv' : ((Submodule.span ℝ {v'})ᗮ : Set V) ⊆ federerNormalCone S (γ t))
    (hv'_ne : v' ≠ 0) (hpos : 0 < ‖γ s - γ t‖) (hlt : ‖γ s - γ t‖ < 2 * R) :
    ⟪v', γ s - γ t⟫ ≠ 0 :=
  inner_tangent_ne_zero_of_le_federerReachEdist hR hreach (hγS (mem_range_self t))
    (hγS (mem_range_self s)) hv' hv'_ne hpos hlt

/-- Sharp curve chord-velocity reach inequality for a regular differentiable curve with a
continuous local retraction on $S$. -/
theorem inner_curve_chord_sq_ge_of_hasDerivAt_retraction {S : Set V} {γ : ℝ → V} {v' : V}
    {t s R : ℝ} (hR : 0 < R) (hreach : ENNReal.ofReal R ≤ federerReachEdist S)
    (hγS : range γ ⊆ S) (hγ : HasDerivAt γ v' t) (hv' : v' ≠ 0)
    {ψ : V → ℝ} (hψ : ContinuousWithinAt ψ S (γ t)) (hψt : ψ (γ t) = t)
    (hret : ∀ᶠ y in 𝓝[S] (γ t), γ (ψ y) = y) :
    ‖v'‖ ^ 2 * ‖γ s - γ t‖ ^ 2 * (1 - (‖γ s - γ t‖ / (2 * R)) ^ 2) ≤ ⟪v', γ s - γ t⟫ ^ 2 :=
  inner_tangent_sq_ge_of_isBilateralTangentSubspace hR hreach (hγS (mem_range_self t))
    (hγS (mem_range_self s))
    (isBilateralTangentSubspace_of_hasDerivAt_retraction hγ rfl hv'
      (Eventually.of_forall fun r ↦ hγS (mem_range_self r)) hψ hψt hret)

/-- Curve chord-velocity non-orthogonality below $2 R$ for a regular differentiable curve with a
continuous local retraction on $S$. -/
theorem inner_curve_chord_ne_zero_of_hasDerivAt_retraction {S : Set V} {γ : ℝ → V} {v' : V}
    {t s R : ℝ} (hR : 0 < R) (hreach : ENNReal.ofReal R ≤ federerReachEdist S)
    (hγS : range γ ⊆ S) (hγ : HasDerivAt γ v' t) (hv' : v' ≠ 0)
    {ψ : V → ℝ} (hψ : ContinuousWithinAt ψ S (γ t)) (hψt : ψ (γ t) = t)
    (hret : ∀ᶠ y in 𝓝[S] (γ t), γ (ψ y) = y)
    (hpos : 0 < ‖γ s - γ t‖) (hlt : ‖γ s - γ t‖ < 2 * R) :
    ⟪v', γ s - γ t⟫ ≠ 0 :=
  inner_tangent_ne_zero_of_isBilateralTangentSubspace hR hreach (hγS (mem_range_self t))
    (hγS (mem_range_self s))
    (isBilateralTangentSubspace_of_hasDerivAt_retraction hγ rfl hv'
      (Eventually.of_forall fun r ↦ hγS (mem_range_self r)) hψ hψt hret)
    hv' hpos hlt

/-- Sharp curve chord-velocity reach inequality for a $C^2$ local curve chart on
$[t - \delta, t + \delta]$. -/
theorem inner_deriv_chord_sq_ge_of_contDiff_two_injOn {S : Set V} {γ : ℝ → V} {t s δ R : ℝ}
    (hR : 0 < R) (hreach : ENNReal.ofReal R ≤ federerReachEdist S) (hγS : range γ ⊆ S)
    (hδ : 0 < δ) (hγ : ContDiff ℝ 2 γ) (hv' : deriv γ t ≠ 0)
    (hinj : InjOn γ (Icc (t - δ) (t + δ))) {V₀ : Set V} (hV₀ : V₀ ∈ 𝓝 (γ t))
    (hcov : S ∩ V₀ ⊆ γ '' Icc (t - δ) (t + δ)) :
    ‖deriv γ t‖ ^ 2 * ‖γ s - γ t‖ ^ 2 * (1 - (‖γ s - γ t‖ / (2 * R)) ^ 2) ≤
      ⟪deriv γ t, γ s - γ t⟫ ^ 2 :=
  inner_tangent_sq_ge_of_isBilateralTangentSubspace hR hreach (hγS (mem_range_self t))
    (hγS (mem_range_self s))
    (isBilateralTangentSubspace_of_contDiff_two_injOn hδ hγ rfl hv' hinj
      (Eventually.of_forall fun r ↦ hγS (mem_range_self r)) hV₀ hcov)

/-- Curve chord-velocity non-orthogonality below $2 R$ for a $C^2$ local curve chart on
$[t - \delta, t + \delta]$. -/
theorem inner_deriv_chord_ne_zero_of_contDiff_two_injOn {S : Set V} {γ : ℝ → V} {t s δ R : ℝ}
    (hR : 0 < R) (hreach : ENNReal.ofReal R ≤ federerReachEdist S) (hγS : range γ ⊆ S)
    (hδ : 0 < δ) (hγ : ContDiff ℝ 2 γ) (hv' : deriv γ t ≠ 0)
    (hinj : InjOn γ (Icc (t - δ) (t + δ))) {V₀ : Set V} (hV₀ : V₀ ∈ 𝓝 (γ t))
    (hcov : S ∩ V₀ ⊆ γ '' Icc (t - δ) (t + δ))
    (hpos : 0 < ‖γ s - γ t‖) (hlt : ‖γ s - γ t‖ < 2 * R) :
    ⟪deriv γ t, γ s - γ t⟫ ≠ 0 :=
  inner_tangent_ne_zero_of_isBilateralTangentSubspace hR hreach (hγS (mem_range_self t))
    (hγS (mem_range_self s))
    (isBilateralTangentSubspace_of_contDiff_two_injOn hδ hγ rfl hv' hinj
      (Eventually.of_forall fun r ↦ hγS (mem_range_self r)) hV₀ hcov)
    hv' hpos hlt

/-- Sharp curve chord-velocity reach inequality for a $C^2$ topological embedding
$\gamma \colon \mathbb{R} \to V$. -/
theorem inner_deriv_chord_sq_ge_of_contDiff_two_isEmbedding {γ : ℝ → V} {t s R : ℝ}
    (hR : 0 < R) (hreach : ENNReal.ofReal R ≤ federerReachEdist (range γ))
    (hγ : ContDiff ℝ 2 γ) (hγ_emb : Topology.IsEmbedding γ) (hv' : deriv γ t ≠ 0) :
    ‖deriv γ t‖ ^ 2 * ‖γ s - γ t‖ ^ 2 * (1 - (‖γ s - γ t‖ / (2 * R)) ^ 2) ≤
      ⟪deriv γ t, γ s - γ t⟫ ^ 2 :=
  inner_tangent_sq_ge_of_isBilateralTangentSubspace hR hreach (mem_range_self t)
    (mem_range_self s)
    (isBilateralTangentSubspace_range_of_isInducing
      ((hγ.differentiable (by norm_num)).differentiableAt.hasDerivAt) hv' hγ_emb.isInducing)

/-- Curve chord-velocity non-orthogonality below $2 R$ for a $C^2$ topological embedding
$\gamma \colon \mathbb{R} \to V$ whenever $s \ne t$ and $\|\gamma(s) - \gamma(t)\| < 2 R$. -/
theorem inner_deriv_chord_ne_zero_of_contDiff_two_isEmbedding {γ : ℝ → V} {t s R : ℝ}
    (hR : 0 < R) (hreach : ENNReal.ofReal R ≤ federerReachEdist (range γ))
    (hγ : ContDiff ℝ 2 γ) (hγ_emb : Topology.IsEmbedding γ) (hv' : deriv γ t ≠ 0)
    (hst : s ≠ t) (hlt : ‖γ s - γ t‖ < 2 * R) :
    ⟪deriv γ t, γ s - γ t⟫ ≠ 0 :=
  inner_tangent_ne_zero_of_isBilateralTangentSubspace hR hreach (mem_range_self t)
    (mem_range_self s)
    (isBilateralTangentSubspace_range_of_isInducing
      ((hγ.differentiable (by norm_num)).differentiableAt.hasDerivAt) hv' hγ_emb.isInducing)
    hv' (norm_pos_iff.mpr (sub_ne_zero.mpr (hγ_emb.injective.ne hst))) hlt

end CurveTangentSpecialization

/-! ### Sharpness, counterexample, and smooth-curve witnesses -/

section SharpnessAndWitnesses

private lemma span_unit_vertical_eq_orthogonal_unit_horizontal :
    ((ℝ ∙ (!₂[(1 : ℝ), 0] - (0 : EuclideanSpace ℝ (Fin 2))))ᗮ :
      Submodule ℝ (EuclideanSpace ℝ (Fin 2))) =
      Submodule.span ℝ {!₂[(0 : ℝ), 1]} := by
  ext w
  simp only [sub_zero, Submodule.mem_orthogonal_singleton_iff_inner_left,
    Submodule.mem_span_singleton, PiLp.inner_apply, Fin.sum_univ_two]
  constructor
  · intro hw
    refine ⟨w 1, ?_⟩
    ext i; fin_cases i
    · simpa using hw.symm
    · simp
  · rintro ⟨c, rfl⟩
    simp

/-- Positive and exact sharpness witness on the unit circle $S(0, 1) \subseteq \mathbb{R}^2$
($R = 1$) at $p = (1, 0)$, $v' = (0, 1)$, and $q = (0, 1)$: every hypothesis of the normalized
tangent-chord reach inequality holds and equality is attained at $1 / 2$. -/
theorem unitCircle_normalized_inner_tangent_witness :
    let p : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let q : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let v' : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    p ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      q ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      IsBilateralTangentSubspace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) p
        (Submodule.span ℝ {v'}) ∧
      ENNReal.ofReal 1 ≤ federerReachEdist (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      v' ≠ 0 ∧ q ≠ p ∧
      1 - (‖q - p‖ / (2 * 1)) ^ 2 ≤ ⟪‖v'‖⁻¹ • v', ‖q - p‖⁻¹ • (q - p)⟫ ^ 2 ∧
      1 - (‖q - p‖ / (2 * 1)) ^ 2 = ⟪‖v'‖⁻¹ • v', ‖q - p‖⁻¹ • (q - p)⟫ ^ 2 := by
  intro p q v'
  have hp : p ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere, dist_zero_right]
    have hsq : ‖p‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [p]
    nlinarith [norm_nonneg p]
  have hq : q ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere, dist_zero_right]
    have hsq : ‖q‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [q]
    nlinarith [norm_nonneg q]
  have hbilat : IsBilateralTangentSubspace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) p
      (Submodule.span ℝ {v'}) := by
    simpa only [p, v', span_unit_vertical_eq_orthogonal_unit_horizontal] using
      isBilateralTangentSubspace_sphere zero_lt_one hp
  have hreach : ENNReal.ofReal 1 ≤ federerReachEdist (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [federerReachEdist_sphere (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one]
  have hv'_ne : v' ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h0
    simp [v'] at h1
  have hqp_ne : q ≠ p := by
    intro h0
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h0
    simp [p, q] at h1
  have hineq := inner_unit_tangent_sq_ge_of_isBilateralTangentSubspace zero_lt_one hreach hp hq
    hbilat hv'_ne hqp_ne
  have hv_norm : ‖v'‖ = 1 := by
    have hsq : ‖v'‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [v']
    nlinarith [norm_nonneg v']
  have hqp_sq : ‖q - p‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [p, q]; norm_num
  have hinner : ⟪v', q - p⟫ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [p, q, v']
  have heq : 1 - (‖q - p‖ / (2 * 1)) ^ 2 = ⟪‖v'‖⁻¹ • v', ‖q - p‖⁻¹ • (q - p)⟫ ^ 2 := by
    rw [real_inner_smul_left, real_inner_smul_right, hv_norm, hinner, inv_one, one_mul, mul_one]
    rw [div_pow, mul_one, inv_pow, hqp_sq]
    norm_num
  exact ⟨hp, hq, hbilat, hreach, hv'_ne, hqp_ne, hineq, heq⟩

/-- Necessity-of-normalization counterexample on the unit circle $S(0, 1) \subseteq \mathbb{R}^2$
($R = 1$): at $p = (1, 0)$, $v' = (0, 1)$, and $q = (\cos(\pi / 6), \sin(\pi / 6))$, all hypotheses
of the tangent reach bound hold with $\|v'\| = 1$ and $q \ne p$, yet the unnormalized inequality
$1 - (\|q - p\| / 2)^2 \le \langle v', q - p \rangle^2$ fails strictly
($\langle v', q - p \rangle^2 = 1 / 4 < 1 - (2 - \sqrt{3}) / 4$). -/
theorem unitCircle_unnormalized_inner_tangent_counterexample :
    let p : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let q : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos (Real.pi / 6), Real.sin (Real.pi / 6)]
    let v' : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    p ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      q ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      IsBilateralTangentSubspace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) p
        (Submodule.span ℝ {v'}) ∧
      ENNReal.ofReal 1 ≤ federerReachEdist (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      ‖v'‖ = 1 ∧ q ≠ p ∧
      ⟪v', q - p⟫ ^ 2 < 1 - (‖q - p‖ / (2 * 1)) ^ 2 := by
  intro p q v'
  have hp : p ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere, dist_zero_right]
    have hsq : ‖p‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [p]
    nlinarith [norm_nonneg p]
  have hq : q ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere, dist_zero_right]
    have hq0 : q 0 = Real.sqrt 3 / 2 := by simp [q, Real.cos_pi_div_six]
    have hq1 : q 1 = 1 / 2 := by simp [q, Real.sin_pi_div_six]
    have hsq : ‖q‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hq0, hq1, div_pow,
        Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [norm_nonneg q]
  have hbilat : IsBilateralTangentSubspace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) p
      (Submodule.span ℝ {v'}) := by
    simpa only [p, v', span_unit_vertical_eq_orthogonal_unit_horizontal] using
      isBilateralTangentSubspace_sphere zero_lt_one hp
  have hreach : ENNReal.ofReal 1 ≤ federerReachEdist (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [federerReachEdist_sphere (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one]
  have hv_norm : ‖v'‖ = 1 := by
    have hsq : ‖v'‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [v']
    nlinarith [norm_nonneg v']
  have hqp_ne : q ≠ p := by
    intro h0
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h0
    simp [p, q, Real.sin_pi_div_six] at h1
  have hinner_sq : ⟪v', q - p⟫ ^ 2 = 1 / 4 := by
    have hi : ⟪v', q - p⟫ = 1 / 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [p, q, v', Real.sin_pi_div_six]
    rw [hi]; norm_num
  have hqp_sq : ‖q - p‖ ^ 2 = 2 - Real.sqrt 3 := by
    have h0 : (q - p) 0 = Real.sqrt 3 / 2 - 1 := by simp [p, q, Real.cos_pi_div_six]
    have h1 : (q - p) 1 = 1 / 2 := by simp [p, q, Real.sin_pi_div_six]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, h0, h1]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hsqrt3_gt : 1 < Real.sqrt 3 := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have hqp_lt_one : ‖q - p‖ ^ 2 < 1 := by linarith
  have hlt : ⟪v', q - p⟫ ^ 2 < 1 - (‖q - p‖ / (2 * 1)) ^ 2 := by
    rw [hinner_sq, div_pow]
    linarith
  exact ⟨hp, hq, hbilat, hreach, hv_norm, hqp_ne, hlt⟩

/-- Existential counterexample showing that normalizing the chord $q - p$ is essential even for
unit-speed tangent vectors on sets of positive reach $R = 1$. -/
theorem exists_unnormalized_inner_tangent_false :
    ∃ (S : Set (EuclideanSpace ℝ (Fin 2))) (p q v' : EuclideanSpace ℝ (Fin 2)) (R : ℝ),
      0 < R ∧ ENNReal.ofReal R ≤ federerReachEdist S ∧ p ∈ S ∧ q ∈ S ∧
      IsBilateralTangentSubspace S p (Submodule.span ℝ {v'}) ∧ ‖v'‖ = 1 ∧ q ≠ p ∧
      ¬ (1 - (‖q - p‖ / (2 * R)) ^ 2 ≤ ⟪v', q - p⟫ ^ 2) := by
  obtain ⟨hp, hq, hbilat, hreach, hv_norm, hqp_ne, hlt⟩ :=
    unitCircle_unnormalized_inner_tangent_counterexample
  exact ⟨sphere 0 1, !₂[1, 0], !₂[Real.cos (Real.pi / 6), Real.sin (Real.pi / 6)], !₂[0, 1],
    1, zero_lt_one, hreach, hp, hq, hbilat, hv_norm, hqp_ne, not_le.mpr hlt⟩

/-- Non-vacuity witness for smooth embedded curves: the parabola $t \mapsto (t, t^2)$ in
$\mathbb{R}^2$ is $C^2$, a topological embedding, has nonzero velocity at $0$, and has bilateral
tangent line $\mathbb{R} (1, 0)$ at the origin. -/
theorem parabola_isBilateralTangentSubspace_witness :
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[t, t ^ 2]
    ContDiff ℝ 2 γ ∧ Topology.IsEmbedding γ ∧ deriv γ 0 ≠ 0 ∧
      IsBilateralTangentSubspace (range γ) (γ 0) (Submodule.span ℝ {deriv γ 0}) := by
  intro γ
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hγ_eq : γ = fun t : ℝ ↦ t • e₀ + (t ^ 2) • e₁ := by
    ext t i; fin_cases i <;> simp [γ, e₀, e₁]
  have hγ_contDiff : ContDiff ℝ 2 γ := by
    rw [hγ_eq]
    exact (contDiff_id.smul_const e₀).add ((contDiff_id.pow 2).smul_const e₁)
  have hleft_cont : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hleft_inv : Function.LeftInverse (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) γ :=
    fun t ↦ by simp [γ]
  have hγ_emb : Topology.IsEmbedding γ :=
    (hleft_inv.isClosedEmbedding hleft_cont hγ_contDiff.continuous).isEmbedding
  have hderiv0 : HasDerivAt γ e₀ 0 := by
    rw [hγ_eq]
    have h1 : HasDerivAt (fun t : ℝ ↦ t • e₀) ((1 : ℝ) • e₀) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const e₀
    have h2 : HasDerivAt (fun t : ℝ ↦ (t ^ 2) • e₁)
        (((2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1) • e₁) 0 :=
      ((hasDerivAt_id (0 : ℝ)).fun_pow 2).smul_const e₁
    simpa using h1.fun_add h2
  have hderiv_eq : deriv γ 0 = e₀ := hderiv0.deriv
  have hderiv_ne : deriv γ 0 ≠ 0 := by
    rw [hderiv_eq]
    intro h0
    have h00 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
    simp [e₀] at h00
  have hderiv_has : HasDerivAt γ (deriv γ 0) 0 := hderiv_eq.symm ▸ hderiv0
  exact ⟨hγ_contDiff, hγ_emb, hderiv_ne,
    isBilateralTangentSubspace_range_of_isInducing hderiv_has hderiv_ne hγ_emb.isInducing⟩

end SharpnessAndWitnesses

end Metric
