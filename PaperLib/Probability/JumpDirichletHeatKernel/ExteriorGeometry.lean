module

public import PaperLib.Probability.JumpDirichletHeatKernel.DomainGeometry

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.IntermediateValue

/-! # Exterior $C^{1,\eta}$ Domain Geometry for Jump Dirichlet Heat Kernels
Under standard Lean axioms, geometric foundations for exterior $C^{1,\eta}$ open sets in
$\mathbb{R}^d$:
exterior $C^{1,\eta}$ open sets and exterior ball witnesses, connectedness of ball complements
in dimension $d \ge 2$, structure of the unique unbounded connected component and finiteness of
bounded components, buffered rectifiable paths and equispaced buffered chains, uniform metric
quasiconvexity across all connected components of an exterior $C^{1,\eta}$ open set, radial
half-ball measure identities, and a 2D nonnegatively paired unit-vector helper.

## Main declarations
* Exterior $C^{1,\eta}$ open sets: `IsExteriorC1HolderOpenSet`, `isExteriorC1HolderOpenSet_iff`,
  `boundaryDist_compl_closedBall`, `isC1HolderOpenSet_compl_closedBall`,
  `exists_isExteriorC1HolderOpenSet`, and negative witnesses.
* Ball-complement connectedness: `isConnected_compl_closedBall`, `isConnected_compl_ball`.
* Unbounded component & finiteness: `unboundedConnectedComponent`,
  `mem_unboundedConnectedComponent_iff`, `compl_ball_subset_unboundedConnectedComponent`,
  `unboundedConnectedComponent_eq_connectedComponentIn`, `isConnected_unboundedConnectedComponent`,
  `not_isBounded_unboundedConnectedComponent`,
  `connectedComponentIn_subset_ball_of_notMem_unbounded`, `finite_boundedComponents`,
  `eq_unbounded_of_isConnected`.
* Buffered paths & chains: `HasBufferedRectifiablePaths`, `hasBufferedRectifiablePaths_iff`,
  `hasBufferedRectifiablePaths_compl_closedBall`,
  `not_hasBufferedRectifiablePaths_compl_closedBall_dim_one`, `exists_buffered_chain`.
* Component quasiconvexity: `exists_quasiconvex_components_of_isExteriorC1HolderOpenSet`,
  `IsExteriorC1HolderOpenSet.exists_quasiconvex_components`.
* Radial half-balls & 2D vector pair: `radialHalfBall`, `mem_radialHalfBall_iff`,
  `volume_real_radialHalfBall_eq_half`, `half_volume_ball_le_volume_radialHalfBall`,
  `exists_unit_nonneg_inner_pair`. -/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

private lemma norm_inv_smul_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']

/-! ### 1. Exterior $C^{1,\eta}$ Open Sets and Ball Complements -/

section ExteriorC1Holder

/-- An exterior $C^{1,\eta}$ open set $D \subseteq \mathbb{R}^d$ with parameters
$(\eta, r_0, \Lambda_0, R)$: $R > 0$, $D$ is a uniform $C^{1,\eta}$ open set with parameters
$(\eta, r_0, \Lambda_0)$, and its complement $D^c$ is nonempty and contained in $B(0, R)$. -/
def IsExteriorC1HolderOpenSet {d : ℕ} (η r₀ Λ₀ R : ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  0 < R ∧ IsC1HolderOpenSet η r₀ Λ₀ D ∧ Dᶜ.Nonempty ∧ Dᶜ ⊆ Metric.ball 0 R

/-- Definitional characterization of `IsExteriorC1HolderOpenSet`. -/
@[simp, grind =]
lemma isExteriorC1HolderOpenSet_iff {d : ℕ} (η r₀ Λ₀ R : ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) :
    IsExteriorC1HolderOpenSet η r₀ Λ₀ R D ↔
      0 < R ∧ IsC1HolderOpenSet η r₀ Λ₀ D ∧ Dᶜ.Nonempty ∧ Dᶜ ⊆ Metric.ball 0 R := Iff.rfl

section ExteriorAccessors

variable {d : ℕ} {η r₀ Λ₀ R : ℝ} {D : Set (EuclideanSpace ℝ (Fin d))}

/-- The enclosing ball radius $R$ of an exterior $C^{1,\eta}$ open set is positive. -/
lemma IsExteriorC1HolderOpenSet.R_pos (hD : IsExteriorC1HolderOpenSet η r₀ Λ₀ R D) : 0 < R := hD.1
/-- Every exterior $C^{1,\eta}$ open set is a uniform $C^{1,\eta}$ open set. -/
lemma IsExteriorC1HolderOpenSet.c1Holder (hD : IsExteriorC1HolderOpenSet η r₀ Λ₀ R D) :
    IsC1HolderOpenSet η r₀ Λ₀ D := hD.2.1
/-- The complement of an exterior $C^{1,\eta}$ open set is nonempty. -/
lemma IsExteriorC1HolderOpenSet.compl_nonempty (hD : IsExteriorC1HolderOpenSet η r₀ Λ₀ R D) :
    Dᶜ.Nonempty := hD.2.2.1
/-- The complement of an exterior $C^{1,\eta}$ open set lies inside $B(0, R)$. -/
lemma IsExteriorC1HolderOpenSet.compl_subset_ball (hD : IsExteriorC1HolderOpenSet η r₀ Λ₀ R D) :
    Dᶜ ⊆ Metric.ball 0 R := hD.2.2.2
/-- Every exterior $C^{1,\eta}$ open set is open. -/
lemma IsExteriorC1HolderOpenSet.isOpen (hD : IsExteriorC1HolderOpenSet η r₀ Λ₀ R D) : IsOpen D :=
  hD.c1Holder.isOpen
/-- The complement of an exterior $C^{1,\eta}$ open set is compact. -/
lemma IsExteriorC1HolderOpenSet.isCompact_compl (hD : IsExteriorC1HolderOpenSet η r₀ Λ₀ R D) :
    IsCompact Dᶜ := Metric.isCompact_of_isClosed_isBounded hD.isOpen.isClosed_compl
  (Metric.isBounded_ball.subset hD.compl_subset_ball)
/-- Enlarging the enclosing radius $R \le R'$ preserves `IsExteriorC1HolderOpenSet`. -/
theorem IsExteriorC1HolderOpenSet.mono_R {R' : ℝ} (hle : R ≤ R')
    (hD : IsExteriorC1HolderOpenSet η r₀ Λ₀ R D) : IsExteriorC1HolderOpenSet η r₀ Λ₀ R' D :=
  ⟨hD.R_pos.trans_le hle, hD.c1Holder, hD.compl_nonempty,
    hD.compl_subset_ball.trans (Metric.ball_subset_ball hle)⟩
/-- Shrinking the localization radius $0 < r_1 \le r_0$ preserves `IsExteriorC1HolderOpenSet`. -/
theorem IsExteriorC1HolderOpenSet.mono_r0 {r₁ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₀)
    (hD : IsExteriorC1HolderOpenSet η r₀ Λ₀ R D) : IsExteriorC1HolderOpenSet η r₁ Λ₀ R D :=
  ⟨hD.R_pos, hD.c1Holder.mono_r0 hr₁ hle, hD.compl_nonempty, hD.compl_subset_ball⟩
/-- Enlarging $\Lambda_0 \le \Lambda_1$ preserves `IsExteriorC1HolderOpenSet`. -/
theorem IsExteriorC1HolderOpenSet.mono_lambda {Λ₁ : ℝ} (hle : Λ₀ ≤ Λ₁)
    (hD : IsExteriorC1HolderOpenSet η r₀ Λ₀ R D) : IsExteriorC1HolderOpenSet η r₀ Λ₁ R D :=
  ⟨hD.R_pos, hD.c1Holder.mono_lambda hle, hD.compl_nonempty, hD.compl_subset_ball⟩

end ExteriorAccessors

/-- On the exterior of a closed ball $\overline{B}(x_0, R)^c$ ($R > 0$) in a real normed space,
the boundary distance at $x \notin \overline{B}(x_0, R)$ equals $\mathrm{dist}(x, x_0) - R$. -/
theorem boundaryDist_compl_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {R : ℝ} (hR : 0 < R) {x : E} (hx : x ∈ (Metric.closedBall x₀ R)ᶜ) :
    boundaryDist (Metric.closedBall x₀ R)ᶜ x = dist x x₀ - R := by
  have hx_gt : R < dist x x₀ := by simpa [Metric.mem_closedBall] using hx
  have hnorm_pos : 0 < ‖x - x₀‖ := by rw [← dist_eq_norm]; linarith
  let u : E := ‖x - x₀‖⁻¹ • (x - x₀); let y : E := x₀ + R • u
  have hu : ‖u‖ = 1 := norm_inv_smul_self (norm_pos_iff.mp hnorm_pos)
  have hy_mem : y ∈ Metric.closedBall x₀ R := by
    rw [Metric.mem_closedBall, dist_eq_norm]; simp [y, norm_smul, Real.norm_of_nonneg hR.le, hu]
  have hxy : dist x y = dist x x₀ - R := by
    have hsplit : x - y = (‖x - x₀‖ - R) • u := by
      calc x - y = (x - x₀) - R • u := by simp only [y]; abel
        _ = ‖x - x₀‖ • u - R • u := by
            simp only [u, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
        _ = (‖x - x₀‖ - R) • u := (sub_smul _ _ _).symm
    have hsub_nn : 0 ≤ ‖x - x₀‖ - R := sub_nonneg.mpr (by rw [← dist_eq_norm]; exact hx_gt.le)
    rw [dist_eq_norm, hsplit, norm_smul, Real.norm_of_nonneg hsub_nn, hu, mul_one, dist_eq_norm]
  refine le_antisymm
    ((boundaryDist_le_dist_of_notMem (notMem_compl_iff.mpr hy_mem)).trans_eq hxy) ?_
  rw [boundaryDist_def, compl_compl, Metric.le_infDist ⟨y, hy_mem⟩]
  intro z hz; linarith [Metric.mem_closedBall.mp hz, dist_triangle x z x₀]

private lemma norm_sub_eq_of_mem_frontier_compl_closedBall {F : Type*} [NormedAddCommGroup F]
    {x₀ Q : F} {R : ℝ} (hQ : Q ∈ frontier (Metric.closedBall x₀ R)ᶜ) : ‖Q - x₀‖ = R := by
  rw [frontier_compl] at hQ
  have hQ_le : ‖Q - x₀‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using
      (show Q ∈ Metric.closedBall x₀ R from
        (Metric.isClosed_closedBall (x := x₀) (ε := R)).closure_eq ▸ hQ.1)
  refine le_antisymm hQ_le (by_contra fun hlt ↦ hQ.2 ?_)
  exact interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
    (by rw [Metric.mem_ball, dist_eq_norm]; exact not_le.mp hlt)

/-- The exterior of any closed ball $\overline{B}(x_0, R)^c$ ($R > 0$) in $\mathbb{R}^d$ is a
uniform $C^{1,\eta}$ open set for every $\eta \in (0, 1]$. -/
theorem isC1HolderOpenSet_compl_closedBall {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    {R η : ℝ} (hR : 0 < R) (hη₀ : 0 < η) (hη₁ : η ≤ 1) :
    ∃ r₀ > 0, ∃ Λ₀ > 0, IsC1HolderOpenSet η r₀ Λ₀ (Metric.closedBall x₀ R)ᶜ := by
  obtain ⟨Λ₁, hΛ₁_pos, hB₁_all⟩ := exists_isC1HolderOpenSet_unitBall d
  have hB₁ := hB₁_all η ⟨hη₀, hη₁⟩
  let Λ₀ : ℝ := max Λ₁ (Λ₁ * R⁻¹ ^ η); have hΛ₀_pos : 0 < Λ₀ := lt_max_of_lt_left hΛ₁_pos
  refine ⟨R / 2, half_pos hR, Λ₀, hΛ₀_pos, hη₀, hη₁, half_pos hR, hΛ₀_pos,
    Metric.isClosed_closedBall.isOpen_compl, fun Q hQ ↦ ?_⟩
  have hQ_norm : ‖Q - x₀‖ = R := norm_sub_eq_of_mem_frontier_compl_closedBall hQ
  let Q₁ : EuclideanSpace ℝ (Fin d) := R⁻¹ • (Q - x₀)
  have hQ₁_norm : ‖Q₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hQ_norm, inv_mul_cancel₀ hR.ne']
  have hQ₁_front : Q₁ ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ⟨by rw [closure_ball _ one_ne_zero, Metric.mem_closedBall, dist_zero_right, hQ₁_norm],
      by rw [Metric.isOpen_ball.interior_eq, Metric.mem_ball, dist_zero_right, hQ₁_norm]
         exact lt_irrefl 1⟩
  obtain ⟨n₁, φ₁, hn₁, hφ₁0, hdiff₁, hfd₁0, hinv₁, hbd₁, hhol₁, hchart₁⟩ :=
    hB₁.2.2.2.2.2 Q₁ hQ₁_front
  let n : EuclideanSpace ℝ (Fin d) := -n₁
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ -R * φ₁ (R⁻¹ • u)
  have hφ_fderiv : ∀ u, HasFDerivAt φ (-fderiv ℝ φ₁ (R⁻¹ • u)) u := fun u ↦ by
    have hcomp : HasFDerivAt φ _ u :=
      ((hdiff₁ (R⁻¹ • u)).hasFDerivAt.comp u ((hasFDerivAt_id u).const_smul R⁻¹)).const_mul (-R)
    convert hcomp using 1; ext v
    simp only [neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    rw [← mul_assoc, neg_mul, mul_inv_cancel₀ hR.ne', neg_one_mul]
  have hφ_fd : ∀ u, fderiv ℝ φ u = -fderiv ℝ φ₁ (R⁻¹ • u) := fun u ↦ (hφ_fderiv u).fderiv
  refine ⟨n, φ, by simp [n, hn₁], by simp [φ, hφ₁0], fun u ↦ (hφ_fderiv u).differentiableAt,
    by rw [hφ_fd 0, smul_zero, hfd₁0, neg_zero],
    fun v t ↦ by simp only [φ, n, smul_add, smul_smul, smul_neg, ← neg_smul, hinv₁],
    fun u ↦ by rw [hφ_fd u, norm_neg]; exact (hbd₁ _).trans (le_max_left _ _),
    fun u v ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hφ_fd u, hφ_fd v, show -fderiv ℝ φ₁ (R⁻¹ • u) - -fderiv ℝ φ₁ (R⁻¹ • v) =
      fderiv ℝ φ₁ (R⁻¹ • v) - fderiv ℝ φ₁ (R⁻¹ • u) by abel]
    have hstep := hhol₁ (R⁻¹ • v) (R⁻¹ • u)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), norm_sub_rev v u,
      Real.mul_rpow (inv_nonneg.mpr hR.le) (norm_nonneg _), ← mul_assoc] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (norm_nonneg _) _))
  · let y := R⁻¹ • (x - x₀)
    have hy_sub : y - Q₁ = R⁻¹ • (x - Q) := by
      simp only [y, Q₁, ← smul_sub, show x - x₀ - (Q - x₀) = x - Q by abel]
    have hy_ball : y ∈ Metric.ball Q₁ (1 / 2) := by
      rw [Metric.mem_ball, dist_eq_norm, hy_sub, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
      have hmul := mul_lt_mul_of_pos_left (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
        (inv_pos.mpr hR)
      rwa [mul_div_assoc', inv_mul_cancel₀ hR.ne'] at hmul
    have hx_iff : x ∈ (Metric.closedBall x₀ R)ᶜ ↔ 1 < ‖y‖ := by
      simp only [mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le, y, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hR.le), ← div_eq_inv_mul, one_lt_div hR]
    have hphi_iff : φ (x - Q) < ⟪x - Q, n⟫ ↔ ⟪y - Q₁, n₁⟫ < φ₁ (y - Q₁) := by
      have hinner : ⟪x - Q, n⟫ = -R * ⟪y - Q₁, n₁⟫ := by
        rw [hy_sub, inner_smul_left, RCLike.conj_to_real, show n = -n₁ from rfl, inner_neg_right,
          neg_mul, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
      simp only [φ, ← hy_sub, hinner, neg_mul, neg_lt_neg_iff, mul_lt_mul_iff_right₀ hR]
    rw [hx_iff, hphi_iff]; constructor
    · intro hy_gt; by_contra hle; push Not at hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · linarith [show ‖y‖ < 1 by
          simpa [Metric.mem_ball, dist_zero_right] using (hchart₁ y hy_ball).mpr hlt]
      · have hyQ : ‖y - Q₁‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
        let ε : ℝ := min ((1 / 2 - ‖y - Q₁‖) / 2) ((‖y‖ - 1) / 2)
        have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
        have hεn : ‖ε • n₁‖ = ε := by rw [norm_smul, Real.norm_of_nonneg hε_pos.le, hn₁, mul_one]
        let z := y + ε • n₁
        have hz_ball : z ∈ Metric.ball Q₁ (1 / 2) := by
          rw [Metric.mem_ball, dist_eq_norm, show z - Q₁ = (y - Q₁) + ε • n₁ by simp only [z]; abel]
          have hεl : ε ≤ (1 / 2 - ‖y - Q₁‖) / 2 := min_le_left _ _
          linarith [norm_add_le (y - Q₁) (ε • n₁)]
        have hz_epi : φ₁ (z - Q₁) < ⟪z - Q₁, n₁⟫ := by
          rw [show z - Q₁ = (y - Q₁) + ε • n₁ by simp only [z]; abel, hinv₁, inner_add_left,
            inner_smul_left, real_inner_self_eq_norm_sq, hn₁, one_pow, mul_one,
            RCLike.conj_to_real]; linarith
        have hzB : ‖z‖ < 1 := by
          simpa [Metric.mem_ball, dist_zero_right] using (hchart₁ z hz_ball).mpr hz_epi
        have htri : ‖y‖ ≤ ‖z‖ + ‖ε • n₁‖ := by simpa [z] using norm_sub_le z (ε • n₁)
        linarith [min_le_right ((1 / 2 - ‖y - Q₁‖) / 2) ((‖y‖ - 1) / 2)]
    · intro hlt; by_contra hle; push Not at hle
      have hy_cl : y ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
        rw [closure_ball _ one_ne_zero, Metric.mem_closedBall, dist_zero_right]; exact hle
      have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪z - Q₁, n₁⟫ - φ₁ (z - Q₁)) :=
        ((continuous_id.sub continuous_const).inner continuous_const).sub
          (hdiff₁.continuous.comp (continuous_id.sub continuous_const))
      obtain ⟨w, ⟨hw_ball, hw_neg⟩, hwB⟩ := mem_closure_iff.mp hy_cl _
        (Metric.isOpen_ball.inter (isOpen_lt hcont continuous_const)) ⟨hy_ball, sub_neg.mpr hlt⟩
      have hw_lt : ⟪w - Q₁, n₁⟫ - φ₁ (w - Q₁) < 0 := hw_neg
      linarith [(hchart₁ w hw_ball).mp hwB]

/-- Positive non-vacuity witness on nontrivial $\mathbb{R}^d$ ($d \ge 1$): the exterior of the
closed unit ball $\overline{B}(0, 1)^c$ satisfies `IsExteriorC1HolderOpenSet` with $R = 2$ for
every $\eta \in (0, 1]$. -/
theorem exists_isExteriorC1HolderOpenSet {d : ℕ} (hd : 1 ≤ d) {η : ℝ} (hη₀ : 0 < η)
    (hη₁ : η ≤ 1) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) ∧
      ∃ r₀ > 0, ∃ Λ₀ > 0,
        IsExteriorC1HolderOpenSet η r₀ Λ₀ 2
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ := by
  refine ⟨nontrivial_euclideanSpace_of_one_le hd, ?_⟩
  obtain ⟨r₀, hr₀, Λ₀, hΛ₀, hC1⟩ :=
    isC1HolderOpenSet_compl_closedBall (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one hη₀ hη₁
  exact ⟨r₀, hr₀, Λ₀, hΛ₀, by norm_num, hC1,
    by rw [compl_compl]; exact ⟨0, Metric.mem_closedBall_self zero_le_one⟩,
    by rw [compl_compl]; exact Metric.closedBall_subset_ball one_lt_two⟩

/-- Negative non-tautology witness: in dimension $d \ge 1$, no open ball $B(x_0, r)$ satisfies
`IsExteriorC1HolderOpenSet` for any parameters $(\eta, r_0, \Lambda_0, R)$. -/
theorem not_isExteriorC1HolderOpenSet_ball {d : ℕ} (hd : 1 ≤ d) (x₀ : EuclideanSpace ℝ (Fin d))
    (r η r₀ Λ₀ R : ℝ) : ¬ IsExteriorC1HolderOpenSet η r₀ Λ₀ R (Metric.ball x₀ r) := by
  intro hD
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let t : ℝ := max r (R + ‖x₀‖) + 1; let z : EuclideanSpace ℝ (Fin d) := x₀ + t • e₀
  have ht_pos : 0 < t := by
    linarith [add_pos_of_pos_of_nonneg hD.R_pos (norm_nonneg x₀), le_max_right r (R + ‖x₀‖)]
  have hz_not_ball : z ∈ (Metric.ball x₀ r)ᶜ := by
    rw [mem_compl_iff, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le, he₀, mul_one, not_lt]; linarith [le_max_left r (R + ‖x₀‖)]
  have hz_in_R : ‖z‖ < R := by
    simpa only [Metric.mem_ball, dist_zero_right] using hD.compl_subset_ball hz_not_ball
  have htri : t ≤ ‖z‖ + ‖x₀‖ := by
    have h1 := norm_sub_le z x₀
    rwa [show z - x₀ = t • e₀ by simp only [z]; abel, norm_smul,
      Real.norm_of_nonneg ht_pos.le, he₀, mul_one] at h1
  linarith [le_max_right r (R + ‖x₀‖)]

/-- Negative witness: `Set.univ` fails `IsExteriorC1HolderOpenSet` because its complement is empty.
-/
theorem not_isExteriorC1HolderOpenSet_univ {d : ℕ} (η r₀ Λ₀ R : ℝ) :
    ¬ IsExteriorC1HolderOpenSet η r₀ Λ₀ R (Set.univ : Set (EuclideanSpace ℝ (Fin d))) :=
  fun hD ↦ by simpa using hD.compl_nonempty

/-- Negative witness: `IsExteriorC1HolderOpenSet` fails whenever $R \le 0$. -/
theorem not_isExteriorC1HolderOpenSet_R_nonpos {d : ℕ} {η r₀ Λ₀ R : ℝ}
    (hR : R ≤ 0) (D : Set (EuclideanSpace ℝ (Fin d))) :
    ¬ IsExteriorC1HolderOpenSet η r₀ Λ₀ R D := fun hD ↦ not_lt_of_ge hR hD.R_pos

end ExteriorC1Holder

/-! ### 2. Connectedness of Ball Complements in Dimension $d \ge 2$ -/

section ConnectedBallComplement

private lemma isConnected_radial_image {d : ℕ} (hd : 2 ≤ d) (x₀ : EuclideanSpace ℝ (Fin d))
    {I : Set ℝ} (hI_conn : IsConnected I) (hI_pos : ∀ t ∈ I, 0 < t) :
    IsConnected {y : EuclideanSpace ℝ (Fin d) | ‖y - x₀‖ ∈ I} := by
  have hrank : (1 : Cardinal) < Module.rank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast (by omega : 1 < d)
  let f : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) := fun p ↦ x₀ + p.2 • (p.1 - x₀)
  have hf_cont : Continuous f :=
    continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const))
  have himg : f '' (Metric.sphere x₀ 1 ×ˢ I) = {y | ‖y - x₀‖ ∈ I} := by
    ext y; constructor
    · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
      have hu1 : ‖u - x₀‖ = 1 := by simpa only [Metric.mem_sphere, dist_eq_norm] using hu
      rwa [mem_ofPred_eq, show f (u, t) - x₀ = t • (u - x₀) by simp only [f]; abel,
        norm_smul, Real.norm_of_nonneg (hI_pos t ht).le, hu1, mul_one]
    · intro hy; have ht_pos : 0 < ‖y - x₀‖ := hI_pos _ hy
      refine ⟨(x₀ + ‖y - x₀‖⁻¹ • (y - x₀), ‖y - x₀‖), ⟨?_, hy⟩, ?_⟩
      · rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left]
        exact norm_inv_smul_self (norm_pos_iff.mp ht_pos)
      · simp only [f, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul,
          add_sub_cancel]
  rw [← himg]
  exact ((isConnected_sphere hrank x₀ zero_le_one).prod hI_conn).image f hf_cont.continuousOn

/-- In dimension $d \ge 2$, the complement of any closed ball $\overline{B}(x_0, R)^c$ is
connected. -/
theorem isConnected_compl_closedBall {d : ℕ} (hd : 2 ≤ d) (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    IsConnected (Metric.closedBall x₀ R)ᶜ := by
  by_cases hR : R < 0
  · rw [Metric.closedBall_eq_empty.mpr hR, compl_empty]; exact isConnected_univ
  · push Not at hR
    rw [show (Metric.closedBall x₀ R)ᶜ = {y | ‖y - x₀‖ ∈ Ioi R} by
      ext y; simp [Metric.mem_closedBall, dist_eq_norm]]
    exact isConnected_radial_image hd x₀ isConnected_Ioi fun _ ht ↦ hR.trans_lt ht

/-- In dimension $d \ge 2$, the complement of any open ball $B(x_0, R)^c$ is connected. -/
theorem isConnected_compl_ball {d : ℕ} (hd : 2 ≤ d) (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    IsConnected (Metric.ball x₀ R)ᶜ := by
  by_cases hR : R ≤ 0
  · rw [Metric.ball_eq_empty.mpr hR, compl_empty]; exact isConnected_univ
  · push Not at hR
    rw [show (Metric.ball x₀ R)ᶜ = {y | ‖y - x₀‖ ∈ Ici R} by
      ext y; simp [Metric.mem_ball, dist_eq_norm]]
    exact isConnected_radial_image hd x₀ isConnected_Ici fun _ ht ↦ hR.trans_le ht

end ConnectedBallComplement

/-! ### 3. Unbounded Connected Component and Finiteness of Bounded Components -/

section UnboundedComponentAndFiniteness

/-- The union of all unbounded connected components of $D \subseteq \mathbb{R}^d$. For an exterior
$C^{1,\eta}$ open set in dimension $d \ge 2$, this is the unique unbounded connected component
of $D$. -/
noncomputable def unboundedConnectedComponent {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ (x ∈ D) (_ : ¬ Bornology.IsBounded (connectedComponentIn D x)), connectedComponentIn D x

/-- Definitional unfolding of `unboundedConnectedComponent`. -/
lemma unboundedConnectedComponent_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) :
    unboundedConnectedComponent D =
      ⋃ (x ∈ D) (_ : ¬ Bornology.IsBounded (connectedComponentIn D x)),
        connectedComponentIn D x := rfl

/-- Membership characterization for `unboundedConnectedComponent`: $z$ lies in the union of
unbounded components of $D$ iff $z \in D$ and `connectedComponentIn D z` is unbounded. -/
@[simp, grind =]
lemma mem_unboundedConnectedComponent_iff {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {z : EuclideanSpace ℝ (Fin d)} :
    z ∈ unboundedConnectedComponent D ↔
      z ∈ D ∧ ¬ Bornology.IsBounded (connectedComponentIn D z) := by
  simp only [unboundedConnectedComponent_def, mem_iUnion, exists_prop]
  exact ⟨fun ⟨x, _, hunb, hzx⟩ ↦
    ⟨connectedComponentIn_subset D x hzx, by rwa [← connectedComponentIn_eq hzx]⟩,
    fun ⟨hzD, hunb⟩ ↦ ⟨z, hzD, hunb, mem_connectedComponentIn hzD⟩⟩

/-- `unboundedConnectedComponent D` is a subset of $D$. -/
lemma unboundedConnectedComponent_subset {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) :
    unboundedConnectedComponent D ⊆ D := fun _ hz ↦ (mem_unboundedConnectedComponent_iff.mp hz).1

private lemma not_isBounded_compl_ball {d : ℕ} (hd : 1 ≤ d) (R : ℝ) :
    ¬ Bornology.IsBounded (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ := by
  intro hbdd; obtain ⟨C, hC⟩ := hbdd.subset_closedBall 0
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let t : ℝ := max (max R C) 0 + 1; have ht_pos : 0 < t := by linarith [le_max_right (max R C) 0]
  have hmem : t • e₀ ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ := by
    rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le,
      he₀, mul_one, not_lt]; linarith [le_max_left R C, le_max_left (max R C) 0]
  have hle : ‖t • e₀‖ ≤ C := by simpa only [Metric.mem_closedBall, dist_zero_right] using hC hmem
  rw [norm_smul, Real.norm_of_nonneg ht_pos.le, he₀, mul_one] at hle
  linarith [le_max_right R C, le_max_left (max R C) 0]

/-- For an exterior $C^{1,\eta}$ open set $D$ in dimension $d \ge 2$, the entire exterior of
$B(0, R)$ is contained in `unboundedConnectedComponent D`. -/
theorem IsExteriorC1HolderOpenSet.compl_ball_subset_unboundedConnectedComponent {d : ℕ}
    (hd : 2 ≤ d) {η r₀ Λ₀ R : ℝ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsExteriorC1HolderOpenSet η r₀ Λ₀ R D) :
    (Metric.ball 0 R)ᶜ ⊆ unboundedConnectedComponent D := fun x hx ↦ by
  have hsubD : (Metric.ball 0 R)ᶜ ⊆ D := compl_subset_comm.mp hD.compl_subset_ball
  rw [mem_unboundedConnectedComponent_iff]
  exact ⟨hsubD hx, fun hbdd ↦ not_isBounded_compl_ball (d := d) (by omega) R
    (hbdd.subset ((isConnected_compl_ball hd 0 R).isPreconnected.subset_connectedComponentIn
      hx hsubD))⟩

/-- For an exterior $C^{1,\eta}$ open set $D$ in dimension $d \ge 2$, any unbounded connected
component of $D$ equals `unboundedConnectedComponent D`. -/
theorem IsExteriorC1HolderOpenSet.unboundedConnectedComponent_eq_connectedComponentIn {d : ℕ}
    (hd : 2 ≤ d) {η r₀ Λ₀ R : ℝ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsExteriorC1HolderOpenSet η r₀ Λ₀ R D) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ D) (hunb : ¬ Bornology.IsBounded (connectedComponentIn D x)) :
    unboundedConnectedComponent D = connectedComponentIn D x := by
  have hsubD : (Metric.ball 0 R)ᶜ ⊆ D := compl_subset_comm.mp hD.compl_subset_ball
  have hconn := isConnected_compl_ball hd 0 R
  have hmeet : ∀ y ∈ D, ¬ Bornology.IsBounded (connectedComponentIn D y) →
      ∃ w ∈ connectedComponentIn D y, w ∈ (Metric.ball 0 R)ᶜ := fun y _ hyu ↦ by
    by_contra hno; push Not at hno
    exact hyu (Metric.isBounded_ball.subset fun w hw ↦ by
      have := hno w hw; rwa [mem_compl_iff, not_not] at this)
  obtain ⟨w₁, hw₁_comp, hw₁_out⟩ := hmeet x hx hunb
  ext y; constructor
  · intro hy; obtain ⟨hyD, hy_unb⟩ := mem_unboundedConnectedComponent_iff.mp hy
    obtain ⟨w₂, hw₂_comp, hw₂_out⟩ := hmeet y hyD hy_unb
    have h12 : connectedComponentIn D w₁ = connectedComponentIn D w₂ := connectedComponentIn_eq
      (hconn.isPreconnected.subset_connectedComponentIn hw₁_out hsubD hw₂_out)
    have hxy : connectedComponentIn D y = connectedComponentIn D x := by
      rw [connectedComponentIn_eq hw₂_comp, ← h12, ← connectedComponentIn_eq hw₁_comp]
    rw [← hxy]; exact mem_connectedComponentIn hyD
  · intro hy; rw [mem_unboundedConnectedComponent_iff]
    exact ⟨connectedComponentIn_subset D x hy, by rwa [← connectedComponentIn_eq hy]⟩

/-- For an exterior $C^{1,\eta}$ open set $D$ in dimension $d \ge 2$,
`unboundedConnectedComponent D` is connected. -/
theorem IsExteriorC1HolderOpenSet.isConnected_unboundedConnectedComponent {d : ℕ} (hd : 2 ≤ d)
    {η r₀ Λ₀ R : ℝ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsExteriorC1HolderOpenSet η r₀ Λ₀ R D) :
    IsConnected (unboundedConnectedComponent D) := by
  obtain ⟨x₀, hx₀⟩ := (isConnected_compl_ball hd 0 R).nonempty
  obtain ⟨hx₀D, hx₀_unb⟩ := mem_unboundedConnectedComponent_iff.mp
    (hD.compl_ball_subset_unboundedConnectedComponent hd hx₀)
  rw [hD.unboundedConnectedComponent_eq_connectedComponentIn hd hx₀D hx₀_unb]
  exact isConnected_connectedComponentIn_iff.mpr hx₀D

/-- For an exterior $C^{1,\eta}$ open set $D$ in dimension $d \ge 2$,
`unboundedConnectedComponent D` is unbounded. -/
theorem IsExteriorC1HolderOpenSet.not_isBounded_unboundedConnectedComponent {d : ℕ} (hd : 2 ≤ d)
    {η r₀ Λ₀ R : ℝ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsExteriorC1HolderOpenSet η r₀ Λ₀ R D) :
    ¬ Bornology.IsBounded (unboundedConnectedComponent D) := fun hbdd ↦
  not_isBounded_compl_ball (d := d) (by omega) R
    (hbdd.subset (hD.compl_ball_subset_unboundedConnectedComponent hd))

/-- Any point $x \in D \setminus \mathrm{unboundedConnectedComponent}(D)$ of an exterior
$C^{1,\eta}$ open set ($d \ge 2$) belongs to a bounded connected component contained in $B(0, R)$.
-/
theorem IsExteriorC1HolderOpenSet.connectedComponentIn_subset_ball_of_notMem_unbounded {d : ℕ}
    (hd : 2 ≤ d) {η r₀ Λ₀ R : ℝ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsExteriorC1HolderOpenSet η r₀ Λ₀ R D) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ D) (hx_not : x ∉ unboundedConnectedComponent D) :
    connectedComponentIn D x ⊆ Metric.ball 0 R ∧
      Bornology.IsBounded (connectedComponentIn D x) := by
  have hbdd : Bornology.IsBounded (connectedComponentIn D x) :=
    by_contra fun hunb ↦ hx_not (mem_unboundedConnectedComponent_iff.mpr ⟨hx, hunb⟩)
  refine ⟨fun y hy ↦ by_contra fun hy_out ↦ ?_, hbdd⟩
  have hy_unb := (mem_unboundedConnectedComponent_iff.mp
    (hD.compl_ball_subset_unboundedConnectedComponent hd hy_out)).2
  rw [connectedComponentIn_eq hy] at hbdd; exact hy_unb hbdd

/-- An exterior $C^{1,\eta}$ open set in dimension $d \ge 2$ has only finitely many bounded
connected components. -/
theorem IsExteriorC1HolderOpenSet.finite_boundedComponents {d : ℕ} (hd : 2 ≤ d)
    {η r₀ Λ₀ R : ℝ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsExteriorC1HolderOpenSet η r₀ Λ₀ R D) :
    Set.Finite {U : Set (EuclideanSpace ℝ (Fin d)) |
      (∃ x ∈ D, U = connectedComponentIn D x) ∧ Bornology.IsBounded U} := by
  classical
  let S : Set (Set (EuclideanSpace ℝ (Fin d))) :=
    {U | (∃ x ∈ D, U = connectedComponentIn D x) ∧ Bornology.IsBounded U}
  let δ : ℝ := corkscrewConst Λ₀ * r₀
  have hδ_pos : 0 < δ := mul_pos (corkscrewConst_pos hD.c1Holder.lambda_pos) hD.c1Holder.r0_pos
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).totallyBounded (δ / 2) (half_pos hδ_pos)
  have hrep : ∀ U : S, ∃ x ∈ D, U.1 = connectedComponentIn D x ∧ x ∈ Metric.closedBall 0 R := by
    rintro ⟨U, ⟨⟨x, hxD, rfl⟩, hbdd⟩⟩
    have hx_not : x ∉ unboundedConnectedComponent D := fun hmem ↦
      (mem_unboundedConnectedComponent_iff.mp hmem).2 hbdd
    exact ⟨x, hxD, rfl, Metric.ball_subset_closedBall
      ((hD.connectedComponentIn_subset_ball_of_notMem_unbounded hd hxD hx_not).1
        (mem_connectedComponentIn hxD))⟩
  let rep : S → EuclideanSpace ℝ (Fin d) := fun U ↦ Classical.choose (hrep U)
  have hrep_spec : ∀ U : S, rep U ∈ D ∧ U.1 = connectedComponentIn D (rep U) ∧
      rep U ∈ Metric.closedBall 0 R := fun U ↦ Classical.choose_spec (hrep U)
  have hcenter : ∀ U : S, ∃ c ∈ t, rep U ∈ Metric.ball c (δ / 2) := fun U ↦ by
    simpa only [mem_iUnion, exists_prop] using ht_cov (hrep_spec U).2.2
  let f : S → t := fun U ↦ ⟨Classical.choose (hcenter U), (Classical.choose_spec (hcenter U)).1⟩
  have hf_inj : Function.Injective f := fun U V hUV ↦ by
    have hc_eq : (f U : EuclideanSpace ℝ (Fin d)) = (f V : EuclideanSpace ℝ (Fin d)) :=
      congr_arg Subtype.val hUV
    have h1 := Metric.mem_ball.mp (Classical.choose_spec (hcenter U)).2
    have h2 : dist (f U : EuclideanSpace ℝ (Fin d)) (rep V) < δ / 2 := by
      rw [dist_comm]; exact Metric.mem_ball.mp (hc_eq ▸ (Classical.choose_spec (hcenter V)).2)
    have hdist_lt : ‖rep U - rep V‖ < δ := by
      rw [← dist_eq_norm]; linarith [dist_triangle (rep U) (f U : EuclideanSpace ℝ (Fin d)) (rep V)]
    apply Subtype.ext; rw [(hrep_spec U).2.1, (hrep_spec V).2.1]; by_contra hne
    linarith [hD.c1Holder.le_dist_of_connectedComponentIn_ne (hrep_spec U).1 (hrep_spec V).1 hne]
  have : Finite t := ht_fin.to_subtype; exact Set.finite_coe_iff.mp (Finite.of_injective f hf_inj)

/-- If an exterior $C^{1,\eta}$ open set $D$ in dimension $d \ge 2$ is connected, then
`unboundedConnectedComponent D = D`. -/
theorem IsExteriorC1HolderOpenSet.eq_unbounded_of_isConnected {d : ℕ} (hd : 2 ≤ d)
    {η r₀ Λ₀ R : ℝ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsExteriorC1HolderOpenSet η r₀ Λ₀ R D) (hconn : IsConnected D) :
    unboundedConnectedComponent D = D := by
  obtain ⟨x₀, hx₀⟩ := (isConnected_compl_ball hd 0 R).nonempty
  obtain ⟨hx₀D, hx₀_unb⟩ := mem_unboundedConnectedComponent_iff.mp
    (hD.compl_ball_subset_unboundedConnectedComponent hd hx₀)
  rw [hD.unboundedConnectedComponent_eq_connectedComponentIn hd hx₀D hx₀_unb,
    hconn.isPreconnected.connectedComponentIn hx₀D]

end UnboundedComponentAndFiniteness

/-! ### 4. Buffered Rectifiable Paths and Equispaced Chains -/

section BufferedPaths

/-- Predicate that $D \subseteq \mathbb{R}^d$ admits $(l_1, l_2)$-buffered rectifiable paths:
$l_1 \ge 1$, $l_2 > 0$, and whenever $r > 0$ satisfies $r \le \min(\delta_D(x), \delta_D(y))$ for
$x, y \in D$, there exists a continuous path $\gamma : [0, 1] \to D$ from $x$ to $y$ of variation
at most $l_1 \|x - y\|$ keeping $\delta_D(\gamma(s)) \ge l_2 r$ for all $s \in [0, 1]$. -/
def HasBufferedRectifiablePaths {d : ℕ} (l₁ l₂ : ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  1 ≤ l₁ ∧ 0 < l₂ ∧
    ∀ r > 0, ∀ x ∈ D, ∀ y ∈ D, r ≤ min (boundaryDist D x) (boundaryDist D y) →
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin d),
        ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧ MapsTo γ (Icc 0 1) D ∧
          eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (l₁ * ‖x - y‖) ∧
          ∀ s ∈ Icc 0 1, l₂ * r ≤ boundaryDist D (γ s)

/-- Definitional characterization of `HasBufferedRectifiablePaths`. -/
@[simp, grind =]
lemma hasBufferedRectifiablePaths_iff {d : ℕ} (l₁ l₂ : ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) :
    HasBufferedRectifiablePaths l₁ l₂ D ↔
      1 ≤ l₁ ∧ 0 < l₂ ∧
        ∀ r > 0, ∀ x ∈ D, ∀ y ∈ D, r ≤ min (boundaryDist D x) (boundaryDist D y) →
          ∃ γ : ℝ → EuclideanSpace ℝ (Fin d),
            ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧ MapsTo γ (Icc 0 1) D ∧
              eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (l₁ * ‖x - y‖) ∧
              ∀ s ∈ Icc 0 1, l₂ * r ≤ boundaryDist D (γ s) := Iff.rfl

private lemma exists_unit_orthogonal {d : ℕ} (hd : 2 ≤ d) (u : EuclideanSpace ℝ (Fin d)) :
    ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ = 1 ∧ ⟪u, w⟫ = 0 := by
  let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨1, by omega⟩
  have hi_ne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₁ 1
  have hinner_s : ∀ i : Fin d, ⟪u, EuclideanSpace.single i (1 : ℝ)⟫ = u i := fun i ↦ by
    simp [EuclideanSpace.inner_single_right]
  by_cases h0 : u i₀ = 0 ∧ u i₁ = 0
  · exact ⟨e₀, by simp [e₀], by rw [hinner_s i₀, h0.1]⟩
  · let v : EuclideanSpace ℝ (Fin d) := u i₁ • e₀ - u i₀ • e₁
    have hv_ne : v ≠ 0 := fun hv0 ↦ h0
      ⟨by simpa [v, e₀, e₁, hi_ne.symm] using congr_arg (· i₁) hv0,
       by simpa [v, e₀, e₁, hi_ne] using congr_arg (· i₀) hv0⟩
    refine ⟨‖v‖⁻¹ • v, norm_inv_smul_self hv_ne, ?_⟩
    rw [inner_smul_right, show v = u i₁ • e₀ - u i₀ • e₁ from rfl, inner_sub_right,
      inner_smul_right, inner_smul_right, hinner_s i₀, hinner_s i₁]; ring

private lemma path_concat {E : Type*} [PseudoMetricSpace E] {P : E → Prop} {a b c : E}
    {L₁ L₂ : ℝ≥0∞} {γ₁ γ₂ : ℝ → E}
    (hc₁ : ContinuousOn γ₁ (Icc 0 1)) (h0₁ : γ₁ 0 = a) (h1₁ : γ₁ 1 = b)
    (hP₁ : ∀ s ∈ Icc 0 1, P (γ₁ s)) (hv₁ : eVariationOn γ₁ (Icc 0 1) ≤ L₁)
    (hc₂ : ContinuousOn γ₂ (Icc 0 1)) (h0₂ : γ₂ 0 = b) (h1₂ : γ₂ 1 = c)
    (hP₂ : ∀ s ∈ Icc 0 1, P (γ₂ s)) (hv₂ : eVariationOn γ₂ (Icc 0 1) ≤ L₂) :
    ∃ γ : ℝ → E, ContinuousOn γ (Icc 0 1) ∧ γ 0 = a ∧ γ 1 = c ∧
      (∀ s ∈ Icc 0 1, P (γ s)) ∧ eVariationOn γ (Icc 0 1) ≤ L₁ + L₂ := by
  let γ : ℝ → E := fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)
  have hEq1 : EqOn γ (fun t ↦ γ₁ (2 * t)) (Icc (0 : ℝ) (1 / 2)) :=
    fun _ ht ↦ by simp only [γ, ht.2, ↓reduceIte]
  have hEq2 : EqOn γ (fun t ↦ γ₂ (2 * t - 1)) (Icc (1 / 2 : ℝ) 1) := fun t ht ↦ by
    dsimp only [γ]; split_ifs with hle
    · have : t = 1 / 2 := le_antisymm hle ht.1; subst this; norm_num [h1₁, h0₂]
    · rfl
  have hm1 : MapsTo (fun t : ℝ ↦ 2 * t) (Icc 0 (1 / 2)) (Icc 0 1) :=
    fun _ ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩
  have hm2 : MapsTo (fun t : ℝ ↦ 2 * t - 1) (Icc (1 / 2) 1) (Icc 0 1) :=
    fun _ ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩
  have hcont : ContinuousOn γ (Icc (0 : ℝ) 1) := by
    rw [← Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (hc₁.comp (continuous_const.mul continuous_id).continuousOn hm1).congr hEq1
    · exact (hc₂.comp
        ((continuous_const.mul continuous_id).sub continuous_const).continuousOn hm2).congr hEq2
  have hvar : eVariationOn γ (Icc (0 : ℝ) 1) ≤ L₁ + L₂ := by
    have hadd := eVariationOn.Icc_add_Icc γ (s := Set.univ) (a := (0 : ℝ)) (b := 1 / 2) (c := 1)
      (by norm_num) (by norm_num) (mem_univ _)
    simp only [univ_inter] at hadd; rw [← hadd]
    exact add_le_add
      (by rw [eVariationOn.congr hEq1]; exact (eVariationOn.comp_le_of_monotoneOn γ₁ _
        (fun _ _ _ _ h ↦ by linarith) hm1).trans hv₁)
      (by rw [eVariationOn.congr hEq2]; exact (eVariationOn.comp_le_of_monotoneOn γ₂ _
        (fun _ _ _ _ h ↦ by linarith) hm2).trans hv₂)
  refine ⟨γ, hcont, by simp [γ, h0₁],
    by dsimp only [γ]; split_ifs <;> [linarith; norm_num [h1₂]], fun s hs ↦ ?_, hvar⟩
  by_cases hle : s ≤ 1 / 2
  · rw [hEq1 ⟨hs.1, hle⟩]; exact hP₁ _ (hm1 ⟨hs.1, hle⟩)
  · push Not at hle; rw [hEq2 ⟨hle.le, hs.2⟩]; exact hP₂ _ (hm2 ⟨hle.le, hs.2⟩)

private lemma path_reverse {E : Type*} [PseudoMetricSpace E] {P : E → Prop} {a b : E}
    {L : ℝ≥0∞} {γ : ℝ → E}
    (hc : ContinuousOn γ (Icc 0 1)) (h0 : γ 0 = a) (h1 : γ 1 = b)
    (hP : ∀ s ∈ Icc 0 1, P (γ s)) (hv : eVariationOn γ (Icc 0 1) ≤ L) :
    ∃ γ' : ℝ → E, ContinuousOn γ' (Icc 0 1) ∧ γ' 0 = b ∧ γ' 1 = a ∧
      (∀ s ∈ Icc 0 1, P (γ' s)) ∧ eVariationOn γ' (Icc 0 1) ≤ L := by
  have hmap : MapsTo (fun t : ℝ ↦ 1 - t) (Icc 0 1) (Icc 0 1) :=
    fun _ ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩
  exact ⟨fun t ↦ γ (1 - t), hc.comp (continuous_const.sub continuous_id).continuousOn hmap,
    by simp [h1], by simp [h0], fun s hs ↦ hP _ (hmap hs),
    (eVariationOn.comp_le_of_antitoneOn γ _ (fun _ _ _ _ h ↦ by linarith) hmap).trans hv⟩

private lemma segment_path_props {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : E) :
    let γ : ℝ → E := fun t ↦ (1 - t) • a + t • b
    ContinuousOn γ (Icc 0 1) ∧ γ 0 = a ∧ γ 1 = b ∧
      eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal ‖a - b‖ := by
  intro γ
  have hlip : LipschitzWith ‖a - b‖₊ γ := LipschitzWith.of_dist_le_mul fun s t ↦ by
    rw [dist_eq_norm, show γ s - γ t = (s - t) • (b - a) by simp only [γ]; module,
      norm_smul, Real.norm_eq_abs, ← Real.dist_eq, norm_sub_rev, coe_nnNorm, mul_comm]
  have hvar : eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal ‖a - b‖ := by
    have hcomp := hlip.lipschitzOnWith.comp_eVariationOn_le
      (mapsTo_univ (id : ℝ → ℝ) (Icc (0 : ℝ) 1))
    rwa [Function.comp_id, eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one,
      ← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at hcomp
  exact ⟨hlip.continuous.continuousOn, by simp [γ], by simp [γ], hvar⟩

private lemma norm_orthonormal_lincomb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : ⟪u, w⟫ = 0) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ‖a • u + b • w‖ = 1 := by
  have hsq : ‖a • u + b • w‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu, hw,
      mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right, huw, mul_zero,
      mul_zero, mul_zero, add_zero, hab]
  nlinarith [norm_nonneg (a • u + b • w)]

/-- In dimension $d \ge 2$, the complement of a closed ball $\overline{B}(x_0, R)^c$ ($R > 0$)
admits $(3, 1)$-buffered rectifiable paths via a circular arc at the inner radius followed by a
radial segment to the outer radius. -/
theorem hasBufferedRectifiablePaths_compl_closedBall {d : ℕ} (hd : 2 ≤ d)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    HasBufferedRectifiablePaths 3 1 (Metric.closedBall x₀ R)ᶜ := by
  let D : Set (EuclideanSpace ℝ (Fin d)) := (Metric.closedBall x₀ R)ᶜ
  refine ⟨by norm_num, zero_lt_one, fun r hr x hx y hy hbd ↦ ?_⟩
  suffices hmain : ∀ a b : EuclideanSpace ℝ (Fin d),
      a ∈ D → b ∈ D → r ≤ min (boundaryDist D a) (boundaryDist D b) → ‖a - x₀‖ ≤ ‖b - x₀‖ →
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin d),
        ContinuousOn γ (Icc 0 1) ∧ γ 0 = a ∧ γ 1 = b ∧ MapsTo γ (Icc 0 1) D ∧
          eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (3 * ‖a - b‖) ∧
          ∀ s ∈ Icc 0 1, 1 * r ≤ boundaryDist D (γ s) by
    rcases le_total ‖x - x₀‖ ‖y - x₀‖ with hle | hle
    · exact hmain x y hx hy hbd hle
    · obtain ⟨γ, hc, h0, h1, hm, hv, hbuf⟩ := hmain y x hy hx (by rwa [min_comm]) hle
      obtain ⟨γ', hc', h0', h1', hP', hv'⟩ :=
        path_reverse (P := fun z ↦ z ∈ D ∧ 1 * r ≤ boundaryDist D z) hc h0 h1
          (fun s hs ↦ ⟨hm hs, hbuf s hs⟩) hv
      rw [norm_sub_rev] at hv'
      exact ⟨γ', hc', h0', h1', fun s hs ↦ (hP' s hs).1, hv', fun s hs ↦ (hP' s hs).2⟩
  intro a b ha hb hbd_ab hnorm_le
  set r₁ : ℝ := ‖a - x₀‖; set r₂ : ℝ := ‖b - x₀‖
  have ha_bd : boundaryDist D a = r₁ - R := by
    rw [boundaryDist_compl_closedBall x₀ hR ha, dist_eq_norm]
  have hr₁_ge : R + r ≤ r₁ := by linarith [hbd_ab.trans (min_le_left _ _)]
  have hr₁_pos : 0 < r₁ := by linarith
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans_le hnorm_le
  let u : EuclideanSpace ℝ (Fin d) := r₁⁻¹ • (a - x₀)
  let v : EuclideanSpace ℝ (Fin d) := r₂⁻¹ • (b - x₀)
  have hu : ‖u‖ = 1 := norm_inv_smul_self (norm_pos_iff.mp hr₁_pos)
  have hv : ‖v‖ = 1 := norm_inv_smul_self (norm_pos_iff.mp hr₂_pos)
  have ha_eq : a = x₀ + r₁ • u := by
    simp only [u, smul_smul, mul_inv_cancel₀ hr₁_pos.ne', one_smul, add_sub_cancel]
  have hb_eq : b = x₀ + r₂ • v := by
    simp only [v, smul_smul, mul_inv_cancel₀ hr₂_pos.ne', one_smul, add_sub_cancel]
  let c : ℝ := ⟪u, v⟫; let θ : ℝ := Real.arccos c
  have hc_abs : |c| ≤ 1 := by simpa only [hu, hv, mul_one] using abs_real_inner_le_norm u v
  have hθ_nn : 0 ≤ θ := Real.arccos_nonneg c; have hθ_pi : θ ≤ Real.pi := Real.arccos_le_pi c
  have hcos_θ : Real.cos θ = c := Real.cos_arccos (abs_le.mp hc_abs).1 (abs_le.mp hc_abs).2
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ_nn hθ_pi
  have hw_ex : ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ = 1 ∧ ⟪u, w⟫ = 0 ∧
      v = Real.cos θ • u + Real.sin θ • w := by
    let p : EuclideanSpace ℝ (Fin d) := v - c • u
    have hp_orth : ⟪u, p⟫ = 0 := by
      change ⟪u, v - c • u⟫ = 0
      rw [inner_sub_right, inner_smul_right u u c, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
      change c - c = 0; ring
    have hp_sq : ‖p‖ ^ 2 = Real.sin θ ^ 2 := by
      change ‖v - c • u‖ ^ 2 = Real.sin θ ^ 2
      rw [norm_sub_sq_real, hv, one_pow, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs,
        inner_smul_right, real_inner_comm u v, Real.sin_sq, hcos_θ]
      change 1 - 2 * (c * c) + c ^ 2 = 1 - c ^ 2; ring
    have hp_norm : ‖p‖ = Real.sin θ := by
      have h := congr_arg Real.sqrt hp_sq
      rwa [Real.sqrt_sq (norm_nonneg p), Real.sqrt_sq hsin_nn] at h
    by_cases hp0 : p = 0
    · obtain ⟨w, hw1, hwu⟩ := exists_unit_orthogonal hd u
      refine ⟨w, hw1, hwu, ?_⟩
      rw [show Real.sin θ = 0 by rw [← hp_norm, hp0, norm_zero], zero_smul, add_zero, hcos_θ]
      exact sub_eq_zero.mp hp0
    · have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
      refine ⟨‖p‖⁻¹ • p, norm_inv_smul_self hp0, by rw [inner_smul_right, hp_orth, mul_zero], ?_⟩
      rw [hcos_θ, ← hp_norm, smul_smul ‖p‖ ‖p‖⁻¹ p, mul_inv_cancel₀ hp_pos.ne', one_smul]
      simp only [p, add_sub_cancel]
  obtain ⟨w, hw, huw, hv_dec⟩ := hw_ex
  have hbuf_ge : ∀ z : EuclideanSpace ℝ (Fin d), r₁ ≤ ‖z - x₀‖ →
      z ∈ D ∧ 1 * r ≤ boundaryDist D z := fun z hz ↦ by
    have hzD : z ∈ D := by rw [mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le]; linarith
    exact ⟨hzD, by rw [boundaryDist_compl_closedBall x₀ hR hzD, dist_eq_norm]; linarith⟩
  let b' : EuclideanSpace ℝ (Fin d) := x₀ + r₁ • v
  let γ₁ : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun t ↦ x₀ + r₁ • (Real.cos (t * θ) • u + Real.sin (t * θ) • w)
  have hγ₁_deriv : ∀ t : ℝ, HasDerivAt γ₁
      ((r₁ * θ) • ((-Real.sin (t * θ)) • u + Real.cos (t * θ) • w)) t := fun t ↦ by
    have ht : HasDerivAt (fun s : ℝ ↦ s * θ) θ t := by simpa using (hasDerivAt_id t).mul_const θ
    convert (((ht.cos.smul_const u).add (ht.sin.smul_const w)).const_smul r₁).const_add x₀ using 1
    module
  let K₁ : ℝ≥0 := ⟨r₁ * θ, mul_nonneg hr₁_pos.le hθ_nn⟩
  have hγ₁_lip : LipschitzWith K₁ γ₁ :=
    lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hγ₁_deriv t).differentiableAt) fun t ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, (hγ₁_deriv t).deriv, norm_smul,
        Real.norm_of_nonneg (mul_nonneg hr₁_pos.le hθ_nn),
        norm_orthonormal_lincomb hu hw huw (by rw [neg_sq, Real.sin_sq_add_cos_sq]), mul_one]; rfl
  have hγ₁_var : eVariationOn γ₁ (Icc 0 1) ≤ ENNReal.ofReal (r₁ * θ) := by
    have hcomp := hγ₁_lip.lipschitzOnWith.comp_eVariationOn_le
      (mapsTo_univ (id : ℝ → ℝ) (Icc (0 : ℝ) 1))
    rwa [Function.comp_id, eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one,
      ← ENNReal.ofReal_coe_nnreal] at hcomp
  have hγ₁_norm : ∀ t : ℝ, ‖γ₁ t - x₀‖ = r₁ := fun t ↦ by
    rw [show γ₁ t - x₀ = r₁ • (Real.cos (t * θ) • u + Real.sin (t * θ) • w) by simp only [γ₁]; abel,
      norm_smul, Real.norm_of_nonneg hr₁_pos.le,
      norm_orthonormal_lincomb hu hw huw (Real.cos_sq_add_sin_sq _), mul_one]
  obtain ⟨hγ₂_c, hγ₂_0, hγ₂_1, hγ₂_v⟩ := segment_path_props b' b
  have hb'b : ‖b' - b‖ = r₂ - r₁ := by
    rw [show b' - b = (r₁ - r₂) • v by simp only [b', hb_eq]; module, norm_smul,
      Real.norm_eq_abs, hv, mul_one, abs_sub_comm, abs_of_nonneg (by linarith)]
  have hγ₂_n : ∀ t ∈ Icc (0 : ℝ) 1, r₁ ≤ ‖((1 - t) • b' + t • b) - x₀‖ := fun t ⟨ht0, ht1⟩ ↦ by
    rw [show (1 - t) • b' + t • b - x₀ = ((1 - t) * r₁ + t * r₂) • v by
        simp only [b', hb_eq]; module,
      norm_smul, Real.norm_of_nonneg (by nlinarith only [ht0, ht1, hr₁_pos, hr₂_pos]), hv, mul_one]
    nlinarith only [ht0, ht1, hnorm_le]
  obtain ⟨γ, hγ_c, hγ_0, hγ_1, hγ_P, hγ_v⟩ :=
    path_concat (P := fun z ↦ z ∈ D ∧ 1 * r ≤ boundaryDist D z) (a := a)
      hγ₁_lip.continuous.continuousOn (by simp [γ₁, ha_eq])
      (by simp only [γ₁, b', one_mul, ← hv_dec]) (fun s _ ↦ hbuf_ge _ (hγ₁_norm s).ge) hγ₁_var
      hγ₂_c hγ₂_0 hγ₂_1 (fun s hs ↦ hbuf_ge _ (hγ₂_n s hs)) (hb'b ▸ hγ₂_v)
  have hrad_le : r₂ - r₁ ≤ ‖a - b‖ := by
    have h1 := norm_sub_norm_le (b - x₀) (a - x₀)
    rwa [show (b - x₀) - (a - x₀) = b - a by abel, norm_sub_rev b a] at h1
  have hchord_le : 2 * r₁ * Real.sin (θ / 2) ≤ ‖a - b‖ := by
    have hsin_h : 0 ≤ Real.sin (θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hθ_nn])
        (by linarith only [hθ_pi, Real.pi_pos])
    have hsq_l : (2 * r₁ * Real.sin (θ / 2)) ^ 2 = 2 * r₁ ^ 2 * (1 - c) := by
      have h1 := Real.cos_two_mul' (θ / 2); have h2 := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h1
      rw [← hcos_θ, show Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 by linarith only [h1, h2]]; ring
    have hsq_r : ‖a - b‖ ^ 2 = (r₂ - r₁) ^ 2 + 2 * r₁ * r₂ * (1 - c) := by
      rw [show a - b = r₁ • u - r₂ • v by rw [ha_eq, hb_eq]; abel, norm_sub_sq_real, norm_smul r₁ u,
        norm_smul r₂ v, Real.norm_of_nonneg hr₁_pos.le, Real.norm_of_nonneg hr₂_pos.le, hu, hv,
        mul_one, mul_one, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      change r₁ ^ 2 - 2 * (r₁ * (r₂ * c)) + r₂ ^ 2 = (r₂ - r₁) ^ 2 + 2 * r₁ * r₂ * (1 - c); ring
    have hsq_le : (2 * r₁ * Real.sin (θ / 2)) ^ 2 ≤ ‖a - b‖ ^ 2 := by
      rw [hsq_l, hsq_r]
      linarith only [sq_nonneg (r₂ - r₁), mul_nonneg (mul_nonneg hr₁_pos.le
        (sub_nonneg.mpr hnorm_le)) (sub_nonneg.mpr (abs_le.mp hc_abs).2)]
    nlinarith only [hsq_le, norm_nonneg (a - b), hr₁_pos, hsin_h]
  have harc_le : r₁ * θ ≤ (Real.pi / 2) * ‖a - b‖ := by
    have hθ_le : θ ≤ Real.pi * Real.sin (θ / 2) := by
      have hm := mul_le_mul_of_nonneg_left (Real.mul_le_sin (x := θ / 2)
        (by linarith only [hθ_nn]) (by linarith only [hθ_pi])) Real.pi_pos.le
      rwa [show Real.pi * (2 / Real.pi * (θ / 2)) = θ by field_simp] at hm
    calc r₁ * θ ≤ r₁ * (Real.pi * Real.sin (θ / 2)) := mul_le_mul_of_nonneg_left hθ_le hr₁_pos.le
      _ = (Real.pi / 2) * (2 * r₁ * Real.sin (θ / 2)) := by ring
      _ ≤ (Real.pi / 2) * ‖a - b‖ := mul_le_mul_of_nonneg_left hchord_le (by positivity)
  refine ⟨γ, hγ_c, hγ_0, hγ_1, fun s hs ↦ (hγ_P s hs).1, hγ_v.trans ?_, fun s hs ↦ (hγ_P s hs).2⟩
  rw [← ENNReal.ofReal_add (mul_nonneg hr₁_pos.le hθ_nn) (sub_nonneg.mpr hnorm_le)]
  exact ENNReal.ofReal_le_ofReal
    (by nlinarith only [harc_le, hrad_le, Real.pi_lt_four, norm_nonneg (a - b)])

/-- Negative witness: in dimension $d = 1$, the exterior of a closed ball $\overline{B}(x_0, R)^c$
($R > 0$) is disconnected and fails `HasBufferedRectifiablePaths` for all $(l_1, l_2)$. -/
theorem not_hasBufferedRectifiablePaths_compl_closedBall_dim_one
    (x₀ : EuclideanSpace ℝ (Fin 1)) {R : ℝ} (hR : 0 < R) (l₁ l₂ : ℝ) :
    ¬ HasBufferedRectifiablePaths l₁ l₂ (Metric.closedBall x₀ R)ᶜ := by
  rintro ⟨_, _, hpath⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let x := x₀ + (2 * R) • e₀; let y := x₀ - (2 * R) • e₀
  have hx_d : dist x x₀ = 2 * R := by
    rw [dist_eq_norm, show x - x₀ = (2 * R) • e₀ by simp only [x]; abel, norm_smul,
      Real.norm_of_nonneg (by positivity), he₀, mul_one]
  have hy_d : dist y x₀ = 2 * R := by
    rw [dist_eq_norm, show y - x₀ = (-(2 * R)) • e₀ by simp only [y]; module, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), he₀, mul_one]
  have hxD : x ∈ (Metric.closedBall x₀ R)ᶜ := by
    rw [mem_compl_iff, Metric.mem_closedBall, hx_d, not_le]; linarith
  have hyD : y ∈ (Metric.closedBall x₀ R)ᶜ := by
    rw [mem_compl_iff, Metric.mem_closedBall, hy_d, not_le]; linarith
  obtain ⟨γ, hcont, h0, h1, hmaps, _, _⟩ := hpath R hR x hxD y hyD (by
    rw [boundaryDist_compl_closedBall x₀ hR hxD, boundaryDist_compl_closedBall x₀ hR hyD,
      hx_d, hy_d]; exact le_min (by linarith) (by linarith))
  let f : ℝ → ℝ := fun s ↦ (γ s - x₀) 0
  have hf_cont : ContinuousOn f (Icc 0 1) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.comp_continuousOn (hcont.sub continuousOn_const)
  have hf0 : f 0 = 2 * R := by simp [f, h0, x, e₀]
  have hf1 : f 1 = -(2 * R) := by simp [f, h1, y, e₀]
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' zero_le_one hf_cont
    (show (0 : ℝ) ∈ Icc (f 1) (f 0) from ⟨by linarith, by linarith⟩)
  have hnorm0 : ‖γ s - x₀‖ = 0 := by
    rw [EuclideanSpace.norm_eq]; simp [show (γ s).ofLp 0 - x₀.ofLp 0 = 0 from hfs]
  exact hmaps hs (by rw [Metric.mem_closedBall, dist_eq_norm, hnorm0]; exact hR.le)

private lemma exists_time_chain_of_path {E : Type*} [NormedAddCommGroup E]
    {γ : ℝ → E} {L : ℝ} (hL : 0 ≤ L) (hcont : ContinuousOn γ (Icc 0 1))
    (hvar : eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal L) {k : ℕ} (hk : 1 ≤ k) :
    ∃ t : Fin (k + 1) → ℝ, t 0 = 0 ∧ t ⟨k, Nat.lt_succ_self k⟩ = 1 ∧
      (∀ i, t i ∈ Icc (0 : ℝ) 1) ∧
      ∀ i : Fin k, ‖γ (t i.succ) - γ (t i.castSucc)‖ ≤ L / (k : ℝ) := by
  have hk_ne0 : k ≠ 0 := Nat.ne_of_gt hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hvar_lt_top : eVariationOn γ (Icc 0 1) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvar
  let V : ℝ → ℝ := fun s ↦ (eVariationOn γ (Icc 0 s)).toReal
  have hV_fin : ∀ {s : ℝ}, s ≤ 1 → eVariationOn γ (Icc 0 s) ≠ ⊤ := fun hs ↦
    ne_top_of_le_ne_top hvar_lt_top (eVariationOn.mono γ (Icc_subset_Icc_right hs))
  have hV_mono : ∀ {a b : ℝ}, a ≤ b → b ≤ 1 → V a ≤ V b := fun hab hb ↦
    ENNReal.toReal_mono (hV_fin hb) (eVariationOn.mono γ (Icc_subset_Icc_right hab))
  have hV1_le : V 1 ≤ L :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvar).trans_eq (ENNReal.toReal_ofReal hL)
  let target : Fin (k + 1) → ℝ := fun i ↦ ((i.val : ℝ) / (k : ℝ)) * V 1
  let S : Fin (k + 1) → Set ℝ := fun i ↦ {s ∈ Icc (0 : ℝ) 1 | target i ≤ V s}
  have h1S : ∀ i : Fin (k + 1), (1 : ℝ) ∈ S i := fun i ↦
    ⟨⟨zero_le_one, le_rfl⟩, (mul_le_mul_of_nonneg_right
      ((div_le_one hk_pos).mpr (by exact_mod_cast Nat.lt_succ_iff.mp i.isLt))
      ENNReal.toReal_nonneg).trans_eq (one_mul _)⟩
  have hS_bdd : ∀ i : Fin (k + 1), BddBelow (S i) := fun _ ↦ ⟨0, fun _ hs ↦ hs.1.1⟩
  let t : Fin (k + 1) → ℝ := fun i ↦ if i.val = 0 then 0 else if i.val = k then 1 else sInf (S i)
  have ht_mem : ∀ i : Fin (k + 1), t i ∈ Icc (0 : ℝ) 1 := fun i ↦ by
    dsimp only [t]; split_ifs
    exacts [⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩,
      ⟨le_csInf ⟨1, h1S i⟩ fun _ hs ↦ hs.1.1, csInf_le (hS_bdd i) (h1S i)⟩]
  have ht_mono : ∀ i : Fin k, t i.castSucc ≤ t i.succ := fun i ↦ by
    dsimp only [t]; by_cases h0 : i.val = 0
    · simp only [Fin.val_castSucc, Fin.val_succ, h0, ↓reduceIte, Nat.add_eq_zero_iff,
        one_ne_zero, and_false]
      split_ifs; exacts [zero_le_one, le_csInf ⟨1, h1S i.succ⟩ fun _ hs ↦ hs.1.1]
    · by_cases hk1 : i.val + 1 = k
      · simp only [Fin.val_castSucc, Fin.val_succ, h0, i.isLt.ne, hk1, hk_ne0, ↓reduceIte]
        exact csInf_le (hS_bdd i.castSucc) (h1S i.castSucc)
      · simp only [Fin.val_castSucc, Fin.val_succ, h0, i.isLt.ne, hk1, ↓reduceIte,
          Nat.add_eq_zero_iff, one_ne_zero, and_false]
        refine csInf_le_csInf (hS_bdd i.castSucc) ⟨1, h1S i.succ⟩ fun s hs ↦ ⟨hs.1, ?_⟩
        exact (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i.val) hk_pos.le)
          ENNReal.toReal_nonneg).trans hs.2
  have hVa_ge : ∀ (i : Fin k) {a : ℝ}, t i.castSucc < a → a ≤ 1 → target i.castSucc ≤ V a :=
    fun i a ha ha1 ↦ by
      by_cases h0 : i.val = 0
      · simp only [target, Fin.val_castSucc, h0, Nat.cast_zero, zero_div, zero_mul]
        exact ENNReal.toReal_nonneg
      · rw [show t i.castSucc = sInf (S i.castSucc) by dsimp only [t]; simp [h0, i.isLt.ne]] at ha
        obtain ⟨s₀, hs₀, hs₀_lt⟩ := exists_lt_of_csInf_lt ⟨1, h1S i.castSucc⟩ ha
        exact hs₀.2.trans (hV_mono hs₀_lt.le ha1)
  have hVb_le : ∀ (i : Fin k) {b : ℝ}, 0 ≤ b → b < t i.succ → V b ≤ target i.succ :=
    fun i b hb0 hb ↦ by
      by_cases hk1 : i.val + 1 = k
      · rw [show target i.succ = V 1 by dsimp only [target]; simp [hk1, div_self hk_pos.ne']]
        exact hV_mono (hb.le.trans (ht_mem i.succ).2) le_rfl
      · rw [show t i.succ = sInf (S i.succ) by dsimp only [t]; simp [hk1]] at hb
        by_contra hlt; push Not at hlt
        exact (not_le_of_gt hb) (csInf_le (hS_bdd i.succ)
          ⟨⟨hb0, hb.le.trans (csInf_le (hS_bdd i.succ) (h1S i.succ))⟩, hlt.le⟩)
  refine ⟨t, by simp [t], by simp [t, hk_ne0], ht_mem, fun i ↦ ?_⟩
  rcases eq_or_lt_of_le (ht_mono i) with heq | hlt
  · rw [heq, sub_self, norm_zero]; positivity
  · set t₀ : ℝ := t i.castSucc; set t₁ : ℝ := t i.succ
    have hdist_le : dist (γ t₀) (γ t₁) ≤ V 1 / (k : ℝ) := le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨δ₀, hδ₀, hc₀⟩ :=
        Metric.continuousWithinAt_iff.mp (hcont t₀ (ht_mem i.castSucc)) (ε / 2) (half_pos hε)
      obtain ⟨δ₁, hδ₁, hc₁⟩ :=
        Metric.continuousWithinAt_iff.mp (hcont t₁ (ht_mem i.succ)) (ε / 2) (half_pos hε)
      set δ := min (min (δ₀ / 2) (δ₁ / 2)) ((t₁ - t₀) / 3)
      have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hδ₀) (half_pos hδ₁)) (by linarith)
      set a := t₀ + δ; set b := t₁ - δ
      have hab : a < b := by linarith [min_le_right (min (δ₀ / 2) (δ₁ / 2)) ((t₁ - t₀) / 3)]
      have ha_m : a ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [(ht_mem i.castSucc).1], by linarith [hab, (ht_mem i.succ).2]⟩
      have hb_m : b ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha_m.1, hab], by linarith [(ht_mem i.succ).2]⟩
      have ha_n : dist (γ a) (γ t₀) < ε / 2 := hc₀ ha_m (by
        rw [Real.dist_eq, show a - t₀ = δ by dsimp only [a]; ring, abs_of_pos hδ_pos]
        exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₀))
      have hb_n : dist (γ b) (γ t₁) < ε / 2 := hc₁ hb_m (by
        rw [Real.dist_eq, show b - t₁ = -δ by dsimp only [b]; ring, abs_neg, abs_of_pos hδ_pos]
        exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₁))
      have hadd := eVariationOn.Icc_add_Icc γ (s := Set.univ) ha_m.1 hab.le (mem_univ a)
      simp only [univ_inter] at hadd
      have hVab_fin : eVariationOn γ (Icc a b) ≠ ⊤ :=
        ne_top_of_le_ne_top hvar_lt_top (eVariationOn.mono γ (Icc_subset_Icc ha_m.1 hb_m.2))
      have hV_diff : (eVariationOn γ (Icc a b)).toReal = V b - V a := by
        have : V a + (eVariationOn γ (Icc a b)).toReal = V b := by
          dsimp only [V]; rw [← ENNReal.toReal_add (hV_fin ha_m.2) hVab_fin, hadd]
        linarith
      have hdist_ab : dist (γ a) (γ b) ≤ V b - V a := by
        rw [← hV_diff, dist_edist]
        exact ENNReal.toReal_mono hVab_fin
          (eVariationOn.edist_le γ ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩)
      have hVa := hVa_ge i (show t₀ < a by dsimp only [a]; linarith) ha_m.2
      have hVb := hVb_le i hb_m.1 (show b < t₁ by dsimp only [b]; linarith)
      have htar : target i.succ - target i.castSucc = V 1 / (k : ℝ) := by
        dsimp only [target, Fin.val_succ, Fin.val_castSucc]; push_cast; ring
      have htri := (dist_triangle (γ t₀) (γ a) (γ t₁)).trans
        (add_le_add_right (dist_triangle (γ a) (γ b) (γ t₁)) _)
      rw [dist_comm (γ t₀) (γ a)] at htri; linarith
    rw [← dist_eq_norm, dist_comm]
    exact hdist_le.trans (div_le_div_of_nonneg_right hV1_le hk_pos.le)

/-- Equispaced buffered chain sampling: given `HasBufferedRectifiablePaths l₁ l₂ D` and $k \ge 1$,
any $x, y \in D$ with $r \le \min(\delta_D(x), \delta_D(y))$ ($r > 0$) are joined by a $k$-step
chain $z_0 = x, \dots, z_k = y$ in $D$ with $\delta_D(z_i) \ge l_2 r$ and
$\|z_{i+1} - z_i\| \le l_1 \|x - y\| / k$ for every step. -/
theorem HasBufferedRectifiablePaths.exists_buffered_chain {d : ℕ} {l₁ l₂ : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hbuf : HasBufferedRectifiablePaths l₁ l₂ D)
    {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ D) (hy : y ∈ D) (hbd : r ≤ min (boundaryDist D x) (boundaryDist D y)) :
    ∃ z : Fin (k + 1) → EuclideanSpace ℝ (Fin d),
      z 0 = x ∧ z ⟨k, Nat.lt_succ_self k⟩ = y ∧
      (∀ i, z i ∈ D ∧ l₂ * r ≤ boundaryDist D (z i)) ∧
      ∀ i : Fin k, ‖z i.succ - z i.castSucc‖ ≤ l₁ * ‖x - y‖ / (k : ℝ) := by
  obtain ⟨γ, hcont, h0, h1, hmaps, hvar, hdist⟩ := hbuf.2.2 r hr x hx y hy hbd
  obtain ⟨t, ht0, htk, ht_mem, hstep⟩ :=
    exists_time_chain_of_path (mul_nonneg (zero_le_one.trans hbuf.1) (norm_nonneg _)) hcont hvar hk
  exact ⟨fun i ↦ γ (t i), by dsimp only; rw [ht0, h0], by dsimp only; rw [htk, h1],
    fun i ↦ ⟨hmaps (ht_mem i), hdist (t i) (ht_mem i)⟩, hstep⟩

end BufferedPaths

/-! ### 5. Metric Quasiconvexity of Connected Components of Exterior $C^{1,\eta}$ Open Sets -/

section QuasiconvexComponents

private lemma exists_chain_of_isOpen_isConnected {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    {δ : ℝ} (hδ : 0 < δ) {a b : EuclideanSpace ℝ (Fin d)} (ha : a ∈ U) (hb : b ∈ U) :
    ∃ (m : ℕ) (w : ℕ → EuclideanSpace ℝ (Fin d)),
      w 0 = a ∧ w m = b ∧ (∀ i ≤ m, w i ∈ U) ∧ ∀ i < m, ‖w i - w (i + 1)‖ < δ := by
  let V : Set (EuclideanSpace ℝ (Fin d)) :=
    {c ∈ U | ∃ (m : ℕ) (w : ℕ → EuclideanSpace ℝ (Fin d)),
      w 0 = a ∧ w m = c ∧ (∀ i ≤ m, w i ∈ U) ∧ ∀ i < m, ‖w i - w (i + 1)‖ < δ}
  have hext : ∀ {p q : EuclideanSpace ℝ (Fin d)}, p ∈ V → q ∈ U → ‖p - q‖ < δ → q ∈ V := by
    rintro p q ⟨_, m, w, h0, hm, hmem, hstep⟩ hqU hpq
    refine ⟨hqU, m + 1, fun i ↦ if i ≤ m then w i else q, by simp [h0], by simp,
      fun i _ ↦ by dsimp only; split_ifs with h; exacts [hmem i h, hqU], fun i hi ↦ ?_⟩
    dsimp only; by_cases him : i < m
    · simp only [him.le, show i + 1 ≤ m from him, ↓reduceIte]; exact hstep i him
    · have him' : i = m := by omega
      simp only [him', le_rfl, show ¬ m + 1 ≤ m by omega, ↓reduceIte, hm]; exact hpq
  have hV_open : IsOpen V := Metric.isOpen_iff.mpr fun p hp ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open p hp.1
    exact ⟨min ε δ, lt_min hε hδ, fun q hq ↦ hext hp
      (hball (Metric.mem_ball.mpr ((Metric.mem_ball.mp hq).trans_le (min_le_left _ _))))
      (by rw [← dist_eq_norm, dist_comm]
          exact (Metric.mem_ball.mp hq).trans_le (min_le_right _ _))⟩
  have hUV_open : IsOpen (U \ V) := Metric.isOpen_iff.mpr fun p ⟨hpU, hpV⟩ ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open p hpU
    refine ⟨min ε δ, lt_min hε hδ, fun q hq ↦
      ⟨hball (Metric.mem_ball.mpr ((Metric.mem_ball.mp hq).trans_le (min_le_left _ _))),
        fun hqV ↦ hpV (hext hqV hpU ?_)⟩⟩
    rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hq).trans_le (min_le_right _ _)
  have haV : a ∈ V :=
    ⟨ha, 0, fun _ ↦ a, rfl, rfl, fun _ _ ↦ ha, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  have hbV : b ∈ V := by_contra fun hb_notV ↦ by
    obtain ⟨_, _, hzV, hzUV⟩ := hU_conn.isPreconnected V (U \ V) hV_open hUV_open
      (fun u hu ↦ by by_cases h : u ∈ V; exacts [Or.inl h, Or.inr ⟨hu, h⟩])
      ⟨a, ha, haV⟩ ⟨b, hb, ⟨hb, hb_notV⟩⟩
    exact hzUV.2 hzV
  exact hbV.2

private lemma exists_local_path_c1Holder {d : ℕ} {η r₁ Λ₀ : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsC1HolderOpenSet η r₁ Λ₀ U) (hUc : Uᶜ.Nonempty)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) (hy : y ∈ U)
    (hclose : ‖x - y‖ < corkscrewConst Λ₀ * r₁ / 4) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin d),
      ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧ MapsTo γ (Icc 0 1) U ∧
        eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal ((3 + 2 * Λ₀) * ‖x - y‖) := by
  have hΛ₀ := hU.lambda_pos; have hr₁ := hU.r0_pos
  let δ : ℝ := corkscrewConst Λ₀ * r₁
  have hδ_pos : 0 < δ := mul_pos (corkscrewConst_pos hΛ₀) hr₁
  have hδ_lt_half : δ < r₁ / 2 := by
    have : corkscrewConst Λ₀ < 1 / 2 := by
      rw [corkscrewConst_def, one_div]; exact inv_strictAnti₀ two_pos (by linarith)
    nlinarith
  have hprod : (1 + Λ₀) * δ = r₁ / 2 := by
    have : (1 + Λ₀) ≠ 0 := by linarith
    simp only [δ, corkscrewConst_def]; field_simp
  by_cases hfar : δ / 4 ≤ boundaryDist U x
  · obtain ⟨hc, h0, h1, hv⟩ := segment_path_props x y
    have hyB : y ∈ Metric.ball x (δ / 4) := by
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]; exact hclose
    exact ⟨fun t ↦ (1 - t) • x + t • y, hc, h0, h1, fun t ⟨ht0, ht1⟩ ↦
      ball_subset_of_le_boundaryDist hfar (convex_ball x (δ / 4)
        (Metric.mem_ball_self (by positivity)) hyB (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)),
      hv.trans (ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg (x - y)]))⟩
  · push Not at hfar
    obtain ⟨Q, hQ_compl, hQ_dist⟩ := hU.isOpen.isClosed_compl.exists_infDist_eq_dist hUc x
    have hxQ_lt : ‖x - Q‖ < δ / 4 := by rwa [← dist_eq_norm, ← hQ_dist, ← boundaryDist_def]
    have hyQ_lt : ‖y - Q‖ < δ / 2 := by
      have htri := norm_add_le (y - x) (x - Q)
      rw [show (y - x) + (x - Q) = y - Q by abel, norm_sub_rev y x] at htri; linarith
    have hQ_front : Q ∈ frontier U := by
      refine ⟨mem_closure_iff_seq_limit.mpr ⟨fun k : ℕ ↦ Q + ((k : ℝ) + 2)⁻¹ • (x - Q),
        fun k ↦ by_contra fun hp_not ↦ ?_, ?_⟩, by rw [hU.isOpen.interior_eq]; exact hQ_compl⟩
      · have hinv_pos : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
        have hinv_lt1 : ((k : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        have hxQ_pos : 0 < dist x Q := by
          rw [← hQ_dist, ← boundaryDist_def]; exact boundaryDist_pos_of_isOpen hU.isOpen hUc hx
        have hdist_lt : dist x (Q + ((k : ℝ) + 2)⁻¹ • (x - Q)) < dist x Q := by
          rw [dist_eq_norm, show x - (Q + ((k : ℝ) + 2)⁻¹ • (x - Q)) =
            (1 - ((k : ℝ) + 2)⁻¹) • (x - Q) by module,
            norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm]; nlinarith
        linarith [Metric.infDist_le_dist_of_mem (x := x) (show _ ∈ Uᶜ from hp_not)]
      · simpa only [zero_smul, add_zero] using (tendsto_const_nhds.add
          ((tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).smul tendsto_const_nhds) :
          Tendsto (fun k : ℕ ↦ Q + ((k : ℝ) + 2)⁻¹ • (x - Q)) atTop (𝓝 (Q + (0 : ℝ) • (x - Q))))
    obtain ⟨n, φ, hn, _, hdiff, _, hinv, hbd, _, hchart⟩ := hU.2.2.2.2.2 Q hQ_front
    have hlip : ∀ u v : EuclideanSpace ℝ (Fin d), |φ u - φ v| ≤ Λ₀ * ‖u - v‖ := fun u v ↦ by
      simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun w _ ↦ hdiff w) (fun w _ ↦ hbd w) (mem_univ v) (mem_univ u)
    let h : ℝ := (1 + Λ₀) * ‖x - y‖; have hh_nn : 0 ≤ h := mul_nonneg (by linarith) (norm_nonneg _)
    have hh_lt : h < r₁ / 2 :=
      (mul_lt_mul_of_pos_left (by linarith : ‖x - y‖ < δ) (by linarith)).trans_eq hprod
    let x' := x + h • n; let y' := y + h • n
    have hlift_seg : ∀ z ∈ U, ‖z - Q‖ < δ / 2 →
        MapsTo (fun t : ℝ ↦ (1 - t) • z + t • (z + h • n)) (Icc 0 1) U :=
      fun z hzU hzQ t ⟨ht0, ht1⟩ ↦ by
      have hsplit : (1 - t) • z + t • (z + h • n) - Q = (z - Q) + (t * h) • n := by module
      have htn : ‖(t * h) • n‖ = t * h := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg ht0 hh_nn), hn, mul_one]
      have hball_t : (1 - t) • z + t • (z + h • n) ∈ Metric.ball Q r₁ := by
        rw [Metric.mem_ball, dist_eq_norm, hsplit]
        linarith [norm_add_le (z - Q) ((t * h) • n), mul_le_of_le_one_left hh_nn ht1]
      have hz_epi := (hchart z (by rw [Metric.mem_ball, dist_eq_norm]; linarith)).mp hzU
      rw [hchart _ hball_t, hsplit, hinv, inner_add_left, inner_smul_left,
        real_inner_self_eq_norm_sq, hn, one_pow, mul_one, RCLike.conj_to_real]; nlinarith
    have htop_seg : MapsTo (fun t : ℝ ↦ (1 - t) • x' + t • y') (Icc 0 1) U := fun t ⟨ht0, ht1⟩ ↦ by
      let p := (1 - t) • x + t • y
      have hsplit : (1 - t) • x' + t • y' - Q = (p - Q) + h • n := by simp only [x', y', p]; module
      have hpQ : ‖p - Q‖ < δ / 2 := by
        have htri := norm_add_le ((1 - t) • (x - Q)) (t • (y - Q))
        rw [show (1 - t) • (x - Q) + t • (y - Q) = p - Q by simp only [p]; module, norm_smul,
          norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1), Real.norm_of_nonneg ht0] at htri
        rcases eq_or_lt_of_le ht0 with rfl | ht0'
        · simp only [sub_zero, one_mul, zero_mul, add_zero] at htri; linarith
        · linarith [mul_le_mul_of_nonneg_left (show ‖x - Q‖ ≤ δ / 2 by linarith)
            (sub_nonneg.mpr ht1), mul_lt_mul_of_pos_left hyQ_lt ht0']
      have hball_t : (1 - t) • x' + t • y' ∈ Metric.ball Q r₁ := by
        rw [Metric.mem_ball, dist_eq_norm, hsplit]
        have hhn : ‖h • n‖ = h := by rw [norm_smul, Real.norm_of_nonneg hh_nn, hn, mul_one]
        linarith [norm_add_le (p - Q) (h • n)]
      have hx_epi := (hchart x (by rw [Metric.mem_ball, dist_eq_norm]; linarith)).mp hx
      have hpx_norm : ‖p - x‖ ≤ ‖x - y‖ := by
        rw [show p - x = t • (y - x) by simp only [p]; module, norm_smul,
          Real.norm_of_nonneg ht0, norm_sub_rev]; exact mul_le_of_le_one_left (norm_nonneg _) ht1
      have hφ_diff : φ (p - Q) - φ (x - Q) ≤ Λ₀ * ‖x - y‖ := by
        have h1 := (le_abs_self _).trans (hlip (p - Q) (x - Q))
        rw [show (p - Q) - (x - Q) = p - x by abel] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hpx_norm hΛ₀.le)
      have hinner_diff : -‖x - y‖ ≤ ⟪p - x, n⟫ := by
        linarith [(abs_le.mp (show |⟪p - x, n⟫| ≤ ‖p - x‖ by
          simpa only [hn, mul_one] using abs_real_inner_le_norm (p - x) n)).1]
      rw [hchart _ hball_t, hsplit, hinv, inner_add_left, inner_smul_left,
        real_inner_self_eq_norm_sq, hn, one_pow, mul_one, RCLike.conj_to_real,
        show ⟪p - Q, n⟫ = ⟪x - Q, n⟫ + ⟪p - x, n⟫ by
          rw [show p - Q = (x - Q) + (p - x) by abel, inner_add_left]]; linarith
    obtain ⟨hc1, h01, h11, hv1⟩ := segment_path_props x x'
    obtain ⟨hc2, h02, h12, hv2⟩ := segment_path_props x' y'
    obtain ⟨hc3, h03, h13, hv3⟩ := segment_path_props y y'
    obtain ⟨γ₃, hc3', h03', h13', hm3', hv3'⟩ :=
      path_reverse (P := (· ∈ U)) hc3 h03 h13 (hlift_seg y hy hyQ_lt) hv3
    obtain ⟨γ₁₂, hc12, h012, h112, hm12, hv12⟩ := path_concat (P := (· ∈ U))
      hc1 h01 h11 (hlift_seg x hx (by linarith)) hv1 hc2 h02 h12 htop_seg hv2
    obtain ⟨γ, hc, h0, h1, hm, hv⟩ :=
      path_concat (P := (· ∈ U)) hc12 h012 h112 hm12 hv12 hc3' h03' h13' hm3' hv3'
    have hnorm_lift : ∀ z : EuclideanSpace ℝ (Fin d), ‖z - (z + h • n)‖ = h := fun z ↦ by
      rw [show z - (z + h • n) = (-h) • n by module, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg hh_nn, hn, mul_one]
    refine ⟨γ, hc, h0, h1, hm, hv.trans ?_⟩
    rw [hnorm_lift x, show ‖x' - y'‖ = ‖x - y‖ by simp only [x', y']; congr 1; abel, hnorm_lift y,
      ← ENNReal.ofReal_add hh_nn (norm_nonneg _),
      ← ENNReal.ofReal_add (add_nonneg hh_nn (norm_nonneg _)) hh_nn]
    exact ENNReal.ofReal_le_ofReal (by simp only [h]; linarith)

private lemma mem_compl_closedBall_and_boundaryDist {d : ℕ} {R : ℝ} (hR : 0 < R)
    {w : EuclideanSpace ℝ (Fin d)} (hw : 2 * R ≤ ‖w‖) :
    w ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ ∧
      R ≤ boundaryDist (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ w := by
  have hwE : w ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ := by
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]; linarith
  exact ⟨hwE, by rw [boundaryDist_compl_closedBall 0 hR hwE, dist_zero_right]; linarith⟩

private lemma exists_loop_erased_path {d : ℕ} {η r₁ Λ₀ R : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsC1HolderOpenSet η r₁ Λ₀ U) (hUc : Uᶜ.Nonempty)
    (hR : 0 < R) (h_ext : ∀ w ∈ U, w ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * R) →
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ ⊆ U)
    (hbuf : HasBufferedRectifiablePaths 3 1 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ)
    {F : Finset (EuclideanSpace ℝ (Fin d))} {m : ℕ}
    {w : ℕ → EuclideanSpace ℝ (Fin d)} {b : ℕ → Option (EuclideanSpace ℝ (Fin d))}
    (hm_mem : ∀ k ≤ m, w k ∈ U)
    (hm_step : ∀ k < m, ‖w k - w (k + 1)‖ < corkscrewConst Λ₀ * r₁ / 4 / 4)
    (hb : ∀ k, (w k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * R) ∧
        ∃ p ∈ F, b k = some p ∧ w k ∈ Metric.ball p (corkscrewConst Λ₀ * r₁ / 4 / 4)) ∨
      (w k ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * R) ∧ b k = none))
    (hmB : w m ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * R)) :
    ∀ (n : ℕ) (S : Finset (Option (EuclideanSpace ℝ (Fin d)))) (i : ℕ),
      S.card ≤ n → i ≤ m → (∀ k, i ≤ k → k ≤ m → b k ∈ S) →
      ‖w i‖ ≤ 2 * R + corkscrewConst Λ₀ * r₁ / 4 / 4 →
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin d), ContinuousOn γ (Icc 0 1) ∧ γ 0 = w i ∧ γ 1 = w m ∧
        MapsTo γ (Icc 0 1) U ∧ eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal ((n : ℝ) *
          (2 * ((3 + 2 * Λ₀) * (corkscrewConst Λ₀ * r₁ / 4)) +
            3 * (4 * R + corkscrewConst Λ₀ * r₁ / 4))) := by
  set c₁ : ℝ := corkscrewConst Λ₀ * r₁ / 4; set C_loc : ℝ := 3 + 2 * Λ₀
  set B₂ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (2 * R)
  have hc₁_pos : 0 < c₁ := by
    have := corkscrewConst_pos hU.lambda_pos; have := hU.r0_pos; positivity
  have hC_nn : 0 ≤ C_loc := by have := hU.lambda_pos; positivity
  intro n; induction n with
  | zero =>
    intro S i hcard hi hS _
    exact absurd (hS i le_rfl hi) (by simp [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)])
  | succ n ih =>
    intro S i hcard hi hS hwi
    let J := (Finset.Icc i m).filter (fun k ↦ b k = b i)
    have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hi⟩, rfl⟩
    let j := J.max' ⟨i, hiJ⟩; have hjJ : j ∈ J := Finset.max'_mem J ⟨i, hiJ⟩
    have hij : i ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hjJ).1).1
    have hjm : j ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hjJ).1).2
    have hbj : b j = b i := (Finset.mem_filter.mp hjJ).2
    have hj_max : ∀ k, j < k → k ≤ m → b k ≠ b i := fun k hjk hkm hk ↦
      Nat.not_lt_of_ge (Finset.le_max' J k (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hij.trans hjk.le, hkm⟩, hk⟩)) hjk
    have hconn : ∃ γ : ℝ → EuclideanSpace ℝ (Fin d), ContinuousOn γ (Icc 0 1) ∧ γ 0 = w i ∧
        γ 1 = w j ∧ MapsTo γ (Icc 0 1) U ∧
        eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (C_loc * c₁ + 3 * (4 * R + c₁)) := by
      rcases hb i with ⟨_, p, _, hbi, hwiB⟩ | ⟨hwi_out, hbi⟩
      · have hwjB : w j ∈ Metric.ball p (c₁ / 4) := by
          rcases hb j with ⟨_, _, _, hbq, hwq⟩ | ⟨_, hbn⟩
          · rw [hbj, hbi] at hbq; cases Option.some.inj hbq; exact hwq
          · rw [hbj, hbi] at hbn; cases hbn
        have hclose : ‖w i - w j‖ < c₁ := by
          rw [← dist_eq_norm]
          have h1 := Metric.mem_ball.mp hwiB; have h2 := Metric.mem_ball.mp hwjB
          rw [dist_comm] at h2; linarith [dist_triangle (w i) p (w j)]
        obtain ⟨γ, hc, h0, h1, hm, hv⟩ :=
          exists_local_path_c1Holder hU hUc (hm_mem i hi) (hm_mem j hjm) hclose
        exact ⟨γ, hc, h0, h1, hm, hv.trans (ENNReal.ofReal_le_ofReal
          (by nlinarith [mul_le_mul_of_nonneg_left hclose.le hC_nn]))⟩
      · have hjm_lt : j < m := lt_of_le_of_ne hjm fun h ↦ by
          rcases hb m with ⟨_, _, _, hbm, _⟩ | ⟨hm_not, _⟩
          · rw [← h, hbj, hbi] at hbm; cases hbm
          · exact hm_not hmB
        have hj1_B : ‖w (j + 1)‖ ≤ 2 * R := by
          rcases hb (j + 1) with ⟨hw1B, _⟩ | ⟨_, hbn1⟩
          · simpa only [B₂, Metric.mem_closedBall, dist_zero_right] using hw1B
          · exact absurd (hbn1.trans hbi.symm) (hj_max (j + 1) (Nat.lt_succ_self j) hjm_lt)
        have hwj_n : ‖w j‖ ≤ 2 * R + c₁ / 4 := by
          have h2 := norm_add_le (w j - w (j + 1)) (w (j + 1))
          rw [sub_add_cancel] at h2; linarith [hm_step j hjm_lt]
        have hwj_out : w j ∉ B₂ := by
          rcases hb j with ⟨_, _, _, hbp, _⟩ | ⟨hwj_n, _⟩
          · rw [hbj, hbi] at hbp; cases hbp
          · exact hwj_n
        have hsubU := h_ext (w i) (hm_mem i hi) hwi_out
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hwi_out hwj_out
        have ⟨hwiE, hwi_bd⟩ := mem_compl_closedBall_and_boundaryDist hR hwi_out.le
        have ⟨hwjE, hwj_bd⟩ := mem_compl_closedBall_and_boundaryDist hR hwj_out.le
        obtain ⟨γ, hc, h0, h1, hm, hv, _⟩ :=
          hbuf.2.2 R hR (w i) hwiE (w j) hwjE (le_min hwi_bd hwj_bd)
        exact ⟨γ, hc, h0, h1, fun s hs ↦ hsubU (hm hs), hv.trans (ENNReal.ofReal_le_ofReal
          (by nlinarith [norm_sub_le (w i) (w j), mul_nonneg hC_nn hc₁_pos.le]))⟩
    rcases eq_or_lt_of_le hjm with hjm_eq | hjm_lt
    · obtain ⟨γ, hc, h0, h1, hm, hv⟩ := hconn; rw [hjm_eq] at h1
      have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
      exact ⟨γ, hc, h0, h1, hm, hv.trans (ENNReal.ofReal_le_ofReal
        (by nlinarith [mul_nonneg hC_nn hc₁_pos.le]))⟩
    · have hclose_j : ‖w j - w (j + 1)‖ < c₁ := by linarith [hm_step j hjm_lt]
      obtain ⟨γ₁, hc1, h01, h11, hm1, hv1⟩ := hconn
      obtain ⟨γ₂, hc2, h02, h12, hm2, hv2⟩ :=
        exists_local_path_c1Holder hU hUc (hm_mem j hjm) (hm_mem (j + 1) hjm_lt) hclose_j
      have hwj1_n : ‖w (j + 1)‖ ≤ 2 * R + c₁ / 4 := by
        rcases hb (j + 1) with ⟨hw1B, _⟩ | ⟨_, hbn1⟩
        · linarith [show ‖w (j + 1)‖ ≤ 2 * R by
            simpa only [B₂, Metric.mem_closedBall, dist_zero_right] using hw1B]
        · rcases hb j with ⟨hwjB, _⟩ | ⟨_, hbnj⟩
          · have h1 : ‖w j‖ ≤ 2 * R := by
              simpa only [B₂, Metric.mem_closedBall, dist_zero_right] using hwjB
            have h2 := norm_add_le (w (j + 1) - w j) (w j)
            rw [sub_add_cancel, norm_sub_rev] at h2; linarith [hm_step j hjm_lt]
          · exact absurd (hbn1.trans (hbnj.symm.trans hbj))
              (hj_max (j + 1) (Nat.lt_succ_self j) hjm_lt)
      obtain ⟨γ₃, hc3, h03, h13, hm3, hv3⟩ := ih (S.erase (b i)) (j + 1)
        (by have := Finset.card_erase_lt_of_mem (hS i le_rfl hi); omega) hjm_lt
        (fun k hk1 hk2 ↦ Finset.mem_erase.mpr ⟨hj_max k hk1 hk2,
          hS k (hij.trans (Nat.le_of_lt hk1)) hk2⟩) hwj1_n
      obtain ⟨γ₁₂, hc12, h012, h112, hm12, hv12⟩ :=
        path_concat (P := (· ∈ U)) hc1 h01 h11 hm1 hv1 hc2 h02 h12 hm2 hv2
      obtain ⟨γ, hc, h0, h1, hm, hv⟩ :=
        path_concat (P := (· ∈ U)) hc12 h012 h112 hm12 hv12 hc3 h03 h13 hm3 hv3
      refine ⟨γ, hc, h0, h1, hm, hv.trans ?_⟩
      have h2le : ENNReal.ofReal ((3 + 2 * Λ₀) * ‖w j - w (j + 1)‖) ≤ ENNReal.ofReal (C_loc * c₁) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hclose_j.le hC_nn)
      refine (add_le_add (add_le_add le_rfl h2le) le_rfl).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; push_cast; ring

/-- Domain-uniform metric quasiconvexity for exterior $C^{1,\eta}$ open sets in dimension
$d \ge 2$: the quasiconvexity constant $q_1 \ge 1$ depends only on $(d, r_0, \Lambda_0, R)$,
uniformly over every $\eta$, every exterior $C^{1,\eta}$ open set $D$, and every connected
component of $D$. -/
theorem exists_quasiconvex_components_of_isExteriorC1HolderOpenSet {d : ℕ} (hd : 2 ≤ d)
    {r₀ Λ₀ R : ℝ} (hr₀ : 0 < r₀) (hΛ₀ : 0 < Λ₀) (hR : 0 < R) :
    ∃ q₁ ≥ 1, ∀ {η : ℝ} {D : Set (EuclideanSpace ℝ (Fin d))},
      IsExteriorC1HolderOpenSet η r₀ Λ₀ R D →
      ∀ z ∈ D, IsMetricQuasiconvex q₁ (connectedComponentIn D z) := by
  classical
  let r₁ : ℝ := corkscrewConst Λ₀ * r₀; let c₁ : ℝ := corkscrewConst Λ₀ * r₁ / 4
  have hr₁_pos : 0 < r₁ := mul_pos (corkscrewConst_pos hΛ₀) hr₀
  have hc₁_pos : 0 < c₁ := by have := corkscrewConst_pos hΛ₀; positivity
  let C_loc : ℝ := 3 + 2 * Λ₀
  let B₂ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (2 * R)
  obtain ⟨F₀, _, hF_fin, hB₂_cov⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
    (2 * R)).elim_finite_subcover_image
    (fun (p : EuclideanSpace ℝ (Fin d)) (_ : p ∈ B₂) ↦ Metric.isOpen_ball (x := p) (ε := c₁ / 4))
    fun p hp ↦ mem_biUnion hp (Metric.mem_ball_self (by positivity))
  let F := hF_fin.toFinset
  have hF_cov : B₂ ⊆ ⋃ p ∈ F, Metric.ball p (c₁ / 4) := fun x hx ↦ by
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hB₂_cov hx)
    exact mem_biUnion (hF_fin.mem_toFinset.mpr hp) hxp
  let S₀ : Finset (Option (EuclideanSpace ℝ (Fin d))) := insert none (F.image some)
  let M_bd : ℝ := (S₀.card : ℝ) * (2 * (C_loc * c₁) + 3 * (4 * R + c₁))
  have hMbd_nn : 0 ≤ M_bd := by positivity
  let q₁ : ℝ := max C_loc (3 + (M_bd + 12 * R) / c₁)
  have hq₁_ge1 : 1 ≤ q₁ := le_trans (by simp only [C_loc]; linarith) (le_max_left _ _)
  have hq₁_far : 3 + (M_bd + 12 * R) / c₁ ≤ q₁ := le_max_right _ _
  have hbuf_ball :=
    hasBufferedRectifiablePaths_compl_closedBall hd (0 : EuclideanSpace ℝ (Fin d)) hR
  refine ⟨q₁, hq₁_ge1, fun {η} {D} hD z₀ hz₀ ↦ ?_⟩
  let U := connectedComponentIn D z₀
  have hU : IsC1HolderOpenSet η r₁ Λ₀ U := hD.c1Holder.connectedComponentIn z₀
  have hU_conn : IsConnected U := isConnected_connectedComponentIn_iff.mpr hz₀
  have hUc : Uᶜ.Nonempty := compl_connectedComponentIn_nonempty hD.compl_nonempty z₀
  have h_ext_sub : ∀ w ∈ U, w ∉ B₂ → (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ ⊆ U :=
    fun w hwU hw_out ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hw_out
      have hw_unb := mem_unboundedConnectedComponent_iff.mp
        (hD.compl_ball_subset_unboundedConnectedComponent hd
          (by rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]; linarith))
      rw [show U = unboundedConnectedComponent D by
        rw [hD.unboundedConnectedComponent_eq_connectedComponentIn hd hw_unb.1 hw_unb.2]
        exact connectedComponentIn_eq hwU]
      exact (compl_subset_compl.mpr Metric.ball_subset_closedBall).trans
        (hD.compl_ball_subset_unboundedConnectedComponent hd)
  have hpath_bd : ∀ x ∈ U, ∀ y ∈ U, x ∈ B₂ → y ∈ B₂ →
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin d), ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
        MapsTo γ (Icc 0 1) U ∧ eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal M_bd := by
    intro x hxU y hyU hxB hyB
    obtain ⟨m, w, hw0, hwm, hm_mem, hm_step⟩ :=
      exists_chain_of_isOpen_isConnected hU.isOpen hU_conn (by positivity : 0 < c₁ / 4) hxU hyU
    let b : ℕ → Option (EuclideanSpace ℝ (Fin d)) := fun k ↦
      if hk : w k ∈ B₂ then some (Classical.choose (mem_iUnion₂.mp (hF_cov hk))) else none
    have hb : ∀ k, (w k ∈ B₂ ∧ ∃ p ∈ F, b k = some p ∧ w k ∈ Metric.ball p (c₁ / 4)) ∨
        (w k ∉ B₂ ∧ b k = none) := fun k ↦ by
      by_cases hk : w k ∈ B₂
      · exact Or.inl ⟨hk, _, (Classical.choose_spec (mem_iUnion₂.mp (hF_cov hk))).1,
          by simp only [b, hk, ↓reduceDIte], (Classical.choose_spec (mem_iUnion₂.mp (hF_cov hk))).2⟩
      · exact Or.inr ⟨hk, by simp only [b, hk, ↓reduceDIte]⟩
    have hS : ∀ k, b k ∈ S₀ := fun k ↦ by
      by_cases hk : w k ∈ B₂
      · simp only [b, hk, ↓reduceDIte]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
          (Classical.choose_spec (mem_iUnion₂.mp (hF_cov hk))).1)
      · simp only [b, hk, ↓reduceDIte]; exact Finset.mem_insert_self _ _
    have hw0_n : ‖w 0‖ ≤ 2 * R + c₁ / 4 := by
      linarith [show ‖w 0‖ ≤ 2 * R by
        simpa only [hw0, B₂, Metric.mem_closedBall, dist_zero_right] using hxB]
    obtain ⟨γ, hc, h0, h1, hm, hv⟩ := exists_loop_erased_path hU hUc hR h_ext_sub hbuf_ball
      hm_mem hm_step hb (by rwa [hwm]) S₀.card S₀ 0 le_rfl (Nat.zero_le m) (fun k _ _ ↦ hS k) hw0_n
    exact ⟨γ, hc, by rwa [hw0] at h0, by rwa [hwm] at h1, hm, hv⟩
  have hmixed : ∀ u ∈ U, ∀ v ∈ U, u ∈ B₂ → v ∉ B₂ → c₁ ≤ ‖u - v‖ →
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin d), ContinuousOn γ (Icc 0 1) ∧ γ 0 = u ∧ γ 1 = v ∧
        MapsTo γ (Icc 0 1) U ∧ eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (q₁ * ‖u - v‖) := by
    intro u huU v hvU huB hvB huv
    have hsubU := h_ext_sub v hvU hvB; rw [Metric.mem_closedBall, dist_zero_right, not_le] at hvB
    let w₀ : EuclideanSpace ℝ (Fin d) := (2 * R) • EuclideanSpace.single ⟨0, by omega⟩ 1
    have hw₀_n : ‖w₀‖ = 2 * R := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity),
        show ‖EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)‖ = 1 by simp, mul_one]
    have ⟨hw₀_ext, hw₀_bd⟩ := mem_compl_closedBall_and_boundaryDist hR hw₀_n.ge
    have ⟨hv_ext, hv_bd⟩ := mem_compl_closedBall_and_boundaryDist hR hvB.le
    obtain ⟨γ₁, hc1, h01, h11, hm1, hv1⟩ := hpath_bd u huU w₀ (hsubU hw₀_ext) huB
      (by rw [Metric.mem_closedBall, dist_zero_right, hw₀_n])
    obtain ⟨γ₂, hc2, h02, h12, hm2, hv2, _⟩ :=
      hbuf_ball.2.2 R hR w₀ hw₀_ext v hv_ext (le_min hw₀_bd hv_bd)
    obtain ⟨γ, hc, h0, h1, hm, hv⟩ := path_concat (P := (· ∈ U)) hc1 h01 h11 hm1 hv1
      hc2 h02 h12 (fun s hs ↦ hsubU (hm2 hs)) hv2
    refine ⟨γ, hc, h0, h1, hm, hv.trans ?_⟩
    rw [← ENNReal.ofReal_add hMbd_nn (mul_nonneg (by norm_num) (norm_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    have hu_le : ‖u‖ ≤ 2 * R := by simpa only [B₂, Metric.mem_closedBall, dist_zero_right] using huB
    have hwv : ‖w₀ - v‖ ≤ 4 * R + ‖u - v‖ := by
      have h1 := norm_add_le (w₀ - u) (u - v); rw [sub_add_sub_cancel] at h1
      linarith [norm_sub_le w₀ u]
    have hdiv : M_bd + 12 * R ≤ (M_bd + 12 * R) / c₁ * ‖u - v‖ :=
      (div_mul_cancel₀ _ hc₁_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_left huv (by positivity))
    nlinarith [norm_nonneg (u - v)]
  refine ⟨hq₁_ge1, fun x hxU y hyU ↦ ?_⟩
  by_cases hclose : ‖x - y‖ < c₁
  · obtain ⟨γ, hc, h0, h1, hm, hv⟩ := exists_local_path_c1Holder hU hUc hxU hyU hclose
    exact ⟨γ, hc, h0, h1, hm, hv.trans (ENNReal.ofReal_le_ofReal (by
      rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))⟩
  · push Not at hclose; by_cases hxB : x ∈ B₂
    · by_cases hyB : y ∈ B₂
      · obtain ⟨γ, hc, h0, h1, hm, hv⟩ := hpath_bd x hxU y hyU hxB hyB
        refine ⟨γ, hc, h0, h1, hm, hv.trans (ENNReal.ofReal_le_ofReal ?_)⟩; rw [dist_eq_norm]
        have hdiv : M_bd ≤ (M_bd + 12 * R) / c₁ * ‖x - y‖ :=
          (div_mul_cancel₀ _ hc₁_pos.ne').symm.trans_le (mul_le_mul
            (div_le_div_of_nonneg_right (by linarith) hc₁_pos.le) hclose hc₁_pos.le (by positivity))
        nlinarith [norm_nonneg (x - y)]
      · simpa only [dist_eq_norm] using hmixed x hxU y hyU hxB hyB hclose
    · by_cases hyB : y ∈ B₂
      · obtain ⟨γr, hcr, h0r, h1r, hmr, hvr⟩ := hmixed y hyU x hxU hyB hxB (by rwa [norm_sub_rev])
        obtain ⟨γ, hc, h0, h1, hm, hv⟩ := path_reverse (P := (· ∈ U)) hcr h0r h1r hmr hvr
        rw [norm_sub_rev, ← dist_eq_norm] at hv; exact ⟨γ, hc, h0, h1, hm, hv⟩
      · have hsubU := h_ext_sub x hxU hxB
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hxB hyB
        have ⟨hx_e, hx_bd⟩ := mem_compl_closedBall_and_boundaryDist hR hxB.le
        have ⟨hy_e, hy_bd⟩ := mem_compl_closedBall_and_boundaryDist hR hyB.le
        obtain ⟨γ, hc, h0, h1, hm, hv, _⟩ := hbuf_ball.2.2 R hR x hx_e y hy_e (le_min hx_bd hy_bd)
        refine ⟨γ, hc, h0, h1, fun s hs ↦ hsubU (hm hs), hv.trans (ENNReal.ofReal_le_ofReal ?_)⟩
        rw [dist_eq_norm]
        have h3 : (3 : ℝ) ≤ q₁ := (show (3 : ℝ) ≤ 3 + (M_bd + 12 * R) / c₁ by
          linarith [show 0 ≤ (M_bd + 12 * R) / c₁ by positivity]).trans hq₁_far
        exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)

/-- Every exterior $C^{1,\eta}$ open set $D \subseteq \mathbb{R}^d$ ($d \ge 2$) admits a uniform
quasiconvexity constant $q_1 \ge 1$ valid across all connected components of $D$. -/
theorem IsExteriorC1HolderOpenSet.exists_quasiconvex_components {d : ℕ} (hd : 2 ≤ d)
    {η r₀ Λ₀ R : ℝ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsExteriorC1HolderOpenSet η r₀ Λ₀ R D) :
    ∃ q₁ ≥ 1, ∀ z ∈ D, IsMetricQuasiconvex q₁ (connectedComponentIn D z) := by
  obtain ⟨q₁, hq₁, hqc⟩ := exists_quasiconvex_components_of_isExteriorC1HolderOpenSet hd
    hD.c1Holder.r0_pos hD.c1Holder.lambda_pos hD.R_pos
  exact ⟨q₁, hq₁, hqc hD⟩

end QuasiconvexComponents

/-! ### 6. Radial Half-Ball Geometry and 2D Nonnegatively Paired Unit Vector -/

section RadialHalfBallAndPair

/-- The outward radial half-ball $\{z \in B(y, r) \mid 0 \le \langle z - y, y \rangle\}$ centered
at $y \in \mathbb{R}^d$. -/
def radialHalfBall {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) := {z ∈ Metric.ball y r | 0 ≤ ⟪z - y, y⟫}
/-- Definitional unfolding of `radialHalfBall`. -/
lemma radialHalfBall_def {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    radialHalfBall y r = {z ∈ Metric.ball y r | 0 ≤ ⟪z - y, y⟫} := rfl
/-- Membership characterization for `radialHalfBall`. -/
@[simp, grind =]
lemma mem_radialHalfBall_iff {d : ℕ} {y z : EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    z ∈ radialHalfBall y r ↔ z ∈ Metric.ball y r ∧ 0 ≤ ⟪z - y, y⟫ := Iff.rfl
/-- Every radial half-ball is contained in its parent ball. -/
lemma radialHalfBall_subset_ball {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    radialHalfBall y r ⊆ Metric.ball y r := fun _ hz ↦ hz.1
/-- Every radial half-ball is Borel measurable. -/
lemma measurableSet_radialHalfBall {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    MeasurableSet (radialHalfBall y r) := by
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪z - y, y⟫) :=
    (continuous_id.sub continuous_const).inner continuous_const
  exact Metric.isOpen_ball.measurableSet.inter (isClosed_le continuous_const hcont).measurableSet
/-- Every point $z$ in the outward radial half-ball at $y$ satisfies $\|y\| \le \|z\|$. -/
lemma norm_ge_of_mem_radialHalfBall {d : ℕ} {y z : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hz : z ∈ radialHalfBall y r) : ‖y‖ ≤ ‖z‖ := by
  have hsq : ‖y‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [show z = (z - y) + y by abel, norm_add_sq_real]; nlinarith [sq_nonneg ‖z - y‖, hz.2]
  nlinarith [norm_nonneg y, norm_nonneg z]
/-- Every point $z$ in the outward radial half-ball at $y$ has $0 \le \langle z, y \rangle$. -/
lemma inner_nonneg_of_mem_radialHalfBall {d : ℕ} {y z : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hz : z ∈ radialHalfBall y r) : 0 ≤ ⟪z, y⟫ := by
  rw [show z = (z - y) + y by abel, inner_add_left, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖y‖, hz.2]
/-- If $R < \|y\|$, the outward radial half-ball at $y$ stays outside $\overline{B}(0, R)$. -/
lemma radialHalfBall_subset_compl_closedBall {d : ℕ} {y : EuclideanSpace ℝ (Fin d)} {R r : ℝ}
    (hy : R < ‖y‖) : radialHalfBall y r ⊆ (Metric.closedBall 0 R)ᶜ := fun _ hz ↦ by
  rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
  exact hy.trans_le (norm_ge_of_mem_radialHalfBall hz)
/-- For $y \neq 0$, the Lebesgue volume of the outward radial half-ball equals half the volume of
the ball $B(y, r)$. -/
theorem volume_real_radialHalfBall_eq_half {d : ℕ} {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0)
    (r : ℝ) : volume.real (radialHalfBall y r) = (1 / 2 : ℝ) * volume.real (Metric.ball y r) := by
  let Hpos := radialHalfBall y r
  let Hneg : Set (EuclideanSpace ℝ (Fin d)) := {z ∈ Metric.ball y r | ⟪z - y, y⟫ ≤ 0}
  let Hzero : Set (EuclideanSpace ℝ (Fin d)) := {z ∈ Metric.ball y r | ⟪z - y, y⟫ = 0}
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪z - y, y⟫) :=
    (continuous_id.sub continuous_const).inner continuous_const
  have hHneg_m : MeasurableSet Hneg :=
    Metric.isOpen_ball.measurableSet.inter (isClosed_le hcont continuous_const).measurableSet
  have hunion : Hpos ∪ Hneg = Metric.ball y r := by
    ext z; simp only [Hpos, Hneg, mem_union, mem_radialHalfBall_iff, mem_ofPred_eq]
    exact ⟨by rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb,
      fun hb ↦ (le_total 0 ⟪z - y, y⟫).imp (⟨hb, ·⟩) (⟨hb, ·⟩)⟩
  have hinter : Hpos ∩ Hneg = Hzero := by
    ext z; simp only [Hpos, Hneg, Hzero, mem_inter_iff, mem_radialHalfBall_iff, mem_ofPred_eq]
    exact ⟨fun ⟨⟨hb, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨hb, le_antisymm h2 h1⟩,
      fun ⟨hb, h0⟩ ↦ ⟨⟨hb, h0.ge⟩, ⟨hb, h0.le⟩⟩⟩
  have hpre : (fun z : EuclideanSpace ℝ (Fin d) ↦ (-1 : ℝ) • z) ⁻¹'
      ((fun w ↦ (2 : ℝ) • y + w) ⁻¹' Hpos) = Hneg := by
    ext z; simp only [Hpos, Hneg, mem_preimage, mem_radialHalfBall_iff, mem_ofPred_eq,
      Metric.mem_ball, dist_eq_norm, show (2 : ℝ) • y + (-1 : ℝ) • z - y = -(z - y) by module,
      norm_neg, inner_neg_left, Left.nonneg_neg_iff]
  have hvol_eq : volume Hneg = volume Hpos := by
    rw [← hpre, Measure.addHaar_preimage_smul volume (r := (-1 : ℝ)) (by norm_num),
      measure_preimage_add]; simp
  have hzero_vol : volume Hzero = 0 := by
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := LinearMap.ker ((innerSL ℝ y).toLinearMap)
    have hS_ne : S ≠ ⊤ := fun htop ↦ by
      have h0 : ⟪y, y⟫ = 0 := show y ∈ S from htop ▸ Submodule.mem_top
      rw [real_inner_self_eq_norm_sq] at h0; exact hy (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
    refine measure_mono_null (t := (fun w ↦ w + (-y)) ⁻¹' (S : Set _)) (fun z hz ↦ by
      change ⟪y, z + -y⟫ = 0; rw [← sub_eq_add_neg, real_inner_comm]; exact hz.2) ?_
    rw [measure_preimage_add_right volume (-y) (S : Set _)]
    exact Measure.addHaar_submodule volume S hS_ne
  have hball_eq : volume (Metric.ball y r) = volume Hpos + volume Hpos := by
    have h := measure_union_add_inter (μ := volume) Hpos hHneg_m
    rwa [hunion, hinter, hzero_vol, add_zero, hvol_eq] at h
  have hfin : volume Hpos ≠ ⊤ := ne_top_of_le_ne_top Metric.isBounded_ball.measure_lt_top.ne
    (measure_mono (radialHalfBall_subset_ball y r))
  linarith [show volume.real (Metric.ball y r) = volume.real Hpos + volume.real Hpos by
    rw [measureReal_def, hball_eq, ENNReal.toReal_add hfin hfin, ← measureReal_def]]

/-- For every center $y \in \mathbb{R}^d$ (including $y = 0$) and every $r \in \mathbb{R}$,
the outward radial half-ball has volume at least half the volume of $B(y, r)$. -/
theorem half_volume_ball_le_volume_radialHalfBall {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (1 / 2 : ℝ) * volume.real (Metric.ball y r) ≤ volume.real (radialHalfBall y r) := by
  by_cases hy : y = 0
  · subst hy
    rw [show radialHalfBall (0 : EuclideanSpace ℝ (Fin d)) r = Metric.ball 0 r by
      ext z; simp [radialHalfBall_def], measureReal_def]
    linarith [ENNReal.toReal_nonneg (a := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r))]
  · exact (volume_real_radialHalfBall_eq_half hy r).ge

/-- In dimension $d \ge 2$, any pair of vectors $x, y \in \mathbb{R}^d$ admits a common unit
vector $v$ satisfying $0 \le \langle x, v \rangle$ and $0 \le \langle y, v \rangle$. -/
theorem exists_unit_nonneg_inner_pair {d : ℕ} (hd : 2 ≤ d) (x y : EuclideanSpace ℝ (Fin d)) :
    ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧ 0 ≤ ⟪x, v⟫ ∧ 0 ≤ ⟪y, v⟫ := by
  by_cases hx : x = 0
  · subst hx; by_cases hy : y = 0
    · subst hy; exact ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp, by simp, by simp⟩
    · exact ⟨‖y‖⁻¹ • y, norm_inv_smul_self hy, by simp,
        by rw [inner_smul_right, real_inner_self_eq_norm_sq]; positivity⟩
  · by_cases hy : y = 0
    · subst hy; exact ⟨‖x‖⁻¹ • x, norm_inv_smul_self hx,
        by rw [inner_smul_right, real_inner_self_eq_norm_sq]; positivity, by simp⟩
    · have hx_p : 0 < ‖x‖ := norm_pos_iff.mpr hx; have hy_p : 0 < ‖y‖ := norm_pos_iff.mpr hy
      let ux := ‖x‖⁻¹ • x; let uy := ‖y‖⁻¹ • y
      have hux : ‖ux‖ = 1 := norm_inv_smul_self hx; have huy : ‖uy‖ = 1 := norm_inv_smul_self hy
      have hx_eq : x = ‖x‖ • ux := by simp only [ux, smul_smul, mul_inv_cancel₀ hx_p.ne', one_smul]
      have hy_eq : y = ‖y‖ • uy := by simp only [uy, smul_smul, mul_inv_cancel₀ hy_p.ne', one_smul]
      by_cases hsum : ux + uy = 0
      · obtain ⟨v, hv1, huv⟩ := exists_unit_orthogonal hd ux
        exact ⟨v, hv1, by rw [hx_eq, inner_smul_left, RCLike.conj_to_real, huv, mul_zero],
          by rw [hy_eq, eq_neg_of_add_eq_zero_right hsum, inner_smul_left, RCLike.conj_to_real,
            inner_neg_left, huv, neg_zero, mul_zero]⟩
      · have hs_p : 0 < ‖ux + uy‖ := norm_pos_iff.mpr hsum
        have hcs : -1 ≤ ⟪ux, uy⟫ := (abs_le.mp (by
          simpa only [hux, huy, mul_one] using abs_real_inner_le_norm ux uy)).1
        refine ⟨‖ux + uy‖⁻¹ • (ux + uy), norm_inv_smul_self hsum, ?_, ?_⟩
        · rw [hx_eq, inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_add_right,
            real_inner_self_eq_norm_sq, hux, one_pow]
          exact mul_nonneg hx_p.le (mul_nonneg (inv_nonneg.mpr hs_p.le) (by linarith))
        · rw [hy_eq, inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_add_right,
            real_inner_comm ux uy, real_inner_self_eq_norm_sq, huy, one_pow]
          exact mul_nonneg hy_p.le (mul_nonneg (inv_nonneg.mpr hs_p.le) (by linarith))

end RadialHalfBallAndPair
end ProbabilityTheory
end
