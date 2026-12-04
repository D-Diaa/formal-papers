module

public import PaperLib.Geometry.Convex.LpMinkowski.FirstInequality

import PaperLib.Geometry.Convex.Blaschke
import PaperLib.Geometry.Convex.DualCurvature.Variational
import PaperLib.Geometry.Convex.MixedVolume.AleksandrovFenchel
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import TauCeti.Analysis.Convex.Measure

/-!
# Lutwak's Even $L_p$-Minkowski Existence and Uniqueness Theorem

This module establishes Lutwak's even $L_p$-Minkowski existence and uniqueness theorem for finite
Borel measures on the unit sphere $S_E = \mathrm{sphere}(0, 1)$ of a nontrivial finite-dimensional
real inner product space $E$ ($n = \dim_{\mathbb{R}} E \ge 1$):

- **Necessity (all $p \in \mathbb{R}$)**: for any origin-symmetric convex body $K$ with
  $0 \in \mathrm{int}(K)$, `Convex.lpSurfaceAreaMeasure p K` is antipodally invariant
  (`(lpSurfaceAreaMeasure p K).map Neg.neg = lpSurfaceAreaMeasure p K`) and not concentrated on any
  great subsphere (`lpSurfaceAreaMeasure p K {u | ⟪u.1, v.1⟫ ≠ 0} ≠ 0` for all $v \in S_E$),
  bundled as `Convex.lpSurfaceAreaMeasure_even_and_inner_ne_zero`.
- **Variational existence ($0 < p$)**: for every antipodally invariant finite Borel measure $\mu$
  on $S_E$ that is not concentrated on any great subsphere, maximizing Lebesgue volume over
  origin-symmetric convex bodies $Q$ normalized by
  $\frac{1}{n} \int_{S_E} h_Q(u)^p \, d\mu(u) = 1$ yields an origin-symmetric convex body $Q_0$
  with $0 \in \mathrm{int}(Q_0)$ satisfying `lpSurfaceAreaMeasure p Q₀ = volume.real Q₀ • μ`
  (`Convex.exists_isOriginSymmetric_lpSurfaceAreaMeasure_eq_volumeReal_smul`). Rescaling yields:
  - for $p \ne n$, an origin-symmetric convex body $K$ with $0 \in \mathrm{int}(K)$ and
    `lpSurfaceAreaMeasure p K = μ` (`Convex.exists_isOriginSymmetric_lpSurfaceAreaMeasure_eq`),
    giving the exact characterization `Convex.exists_isOriginSymmetric_lpSurfaceAreaMeasure_eq_iff`;
  - for $p = n$, an origin-symmetric convex body $K$ with $0 \in \mathrm{int}(K)$ and a constant
    $c > 0$ with `lpSurfaceAreaMeasure n K = ENNReal.ofReal c • μ`
    (`Convex.exists_isOriginSymmetric_lpSurfaceAreaMeasure_finrank_eq_smul`).
- **Even $L_p$-Minkowski uniqueness ($1 \le p$)**:
  - for $1 \le p$ and $p \ne n$, any two origin-symmetric convex bodies $K, L$ containing $0$ in
    their interiors with `lpSurfaceAreaMeasure p K = lpSurfaceAreaMeasure p L` satisfy $K = L$
    (`Convex.eq_of_isOriginSymmetric_lpSurfaceAreaMeasure_eq`), yielding `ExistsUnique` for
    $1 \le p$, $p \ne n$ (`Convex.existsUnique_isOriginSymmetric_lpSurfaceAreaMeasure_eq`);
  - for $p = n$ (all $n \ge 1$, including $n = 1$), any two origin-symmetric convex bodies $K, L$
    containing $0$ in their interiors have equal $L_n$-surface area measures if and only if
    $L = c \cdot K$ for some $c > 0$
    (`Convex.exists_pos_smul_eq_of_isOriginSymmetric_lpSurfaceAreaMeasure_finrank_eq`,
    `Convex.lpSurfaceAreaMeasure_finrank_eq_iff_of_isOriginSymmetric`).
- **Concrete planar witnesses on `EuclideanSpace ℝ (Fin 2)`**:
  non-vacuity for the spherical measure `toSphere` at $p = 3$ and sharpness of the
  great-subsphere non-concentration hypothesis via an antipodal Dirac pair.

## Main declarations

- `Convex.lpSurfaceAreaMeasure_even_and_inner_ne_zero`
- `Convex.exists_isOriginSymmetric_lpSurfaceAreaMeasure_eq_volumeReal_smul`,
  `Convex.exists_isOriginSymmetric_lpSurfaceAreaMeasure_eq`,
  `Convex.exists_isOriginSymmetric_lpSurfaceAreaMeasure_eq_iff`,
  `Convex.exists_isOriginSymmetric_lpSurfaceAreaMeasure_finrank_eq_smul`
- `Convex.eq_of_isOriginSymmetric_lpSurfaceAreaMeasure_eq`,
  `Convex.existsUnique_isOriginSymmetric_lpSurfaceAreaMeasure_eq`,
  `Convex.exists_pos_smul_eq_of_isOriginSymmetric_lpSurfaceAreaMeasure_finrank_eq`,
  `Convex.lpSurfaceAreaMeasure_finrank_eq_iff_of_isOriginSymmetric`
- `Convex.existsUnique_isOriginSymmetric_lpSurfaceAreaMeasure_three_toSphere_finTwo`,
  `Convex.not_exists_lpSurfaceAreaMeasure_eq_antipodal_dirac_finTwo`
-/

@[expose] public section
noncomputable section

open Bornology Filter MeasureTheory Metric Module Real Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Convex

open _root_.PaperLib.Convex

/-! ### Private analytic, geometric, and measure-theoretic helpers -/

private lemma ne_zero_of_sphere_unit {E : Type*} [NormedAddCommGroup E] (u : sphere (0 : E) 1) :
    (u : E) ≠ 0 := fun h0 ↦ by simpa [h0] using norm_eq_of_mem_sphere u

private lemma innerSupportFun_pos_of_zero_mem_int {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E))
    (u : sphere (0 : E) 1) : 0 < K.innerSupportFun u.1 := by
  obtain ⟨r, hr, hrK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hle := K.inner_le_innerSupportFun u.1 (hrK <| by
    rw [mem_closedBall_zero_iff, norm_smul r u.1, Real.norm_of_nonneg hr.le,
      norm_eq_of_mem_sphere u, mul_one])
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow,
    mul_one] at hle
  exact hr.trans_le hle

private lemma continuous_innerSupportFun_sphere_rpow_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E)) (a : ℝ) :
    Continuous (fun u : sphere (0 : E) 1 ↦ K.innerSupportFun u.1 ^ a) :=
  (continuous_innerSupportFun_sphere K).rpow_const fun u ↦
    Or.inl (innerSupportFun_pos_of_zero_mem_int K h0 u).ne'

private lemma integrable_of_continuous_sphere {E F : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    {μ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure μ]
    {f : sphere (0 : E) 1 → F} (hf : Continuous f) : Integrable f μ := by
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma volumeReal_smul_set {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    {c : ℝ} (hc : 0 ≤ c) (S : Set E) :
    volume.real (c • S) = c ^ Module.finrank ℝ E * volume.real S := by
  rw [Measure.real, Measure.addHaar_smul_of_nonneg volume hc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hc _), ← Measure.real]

private lemma volumeReal_pos_of_nonempty_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasureSpace E] [(volume : Measure E).IsAddHaarMeasure] {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) : 0 < volume.real (K : Set E) :=
  ENNReal.toReal_pos
    (ne_of_gt ((isOpen_interior.measure_pos volume hK).trans_le (measure_mono interior_subset)))
    K.isCompact.measure_lt_top.ne

private lemma nonempty_interior_of_volumeReal_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {K : ConvexBody E}
    (hpos : 0 < volume.real (K : Set E)) : (interior (K : Set E)).Nonempty := by
  refine K.convex.addHaar_pos_iff_interior_nonempty (μ := volume) |>.mp ?_
  exact pos_iff_ne_zero.mpr fun h0 ↦ by simp [Measure.real, h0] at hpos

private lemma zero_mem_interior_of_isOriginSymmetric_nonempty_interior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ConvexBody E}
    (hsym : K.IsOriginSymmetric) (hint : (interior (K : Set E)).Nonempty) :
    (0 : E) ∈ interior (K : Set E) := by
  obtain ⟨x, hx⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr, fun y hy ↦ ?_⟩)
  have hy1 : x + y ∈ (K : Set E) := hball (by simpa [dist_eq_norm] using hy)
  have hy2 : -(x - y) ∈ (K : Set E) :=
    hsym.neg_mem (hball (by simpa [dist_eq_norm, norm_neg] using hy))
  have hmid : y = (1 / 2 : ℝ) • (x + y) + (1 / 2 : ℝ) • (-(x - y)) := by
    rw [smul_neg, ← sub_eq_add_neg, ← smul_sub]
    have hsub : (x + y) - (x - y) = (2 : ℝ) • y := by rw [two_smul]; abel
    rw [hsub, smul_smul]; norm_num
  rw [hmid]
  exact K.convex hy1 hy2 (by norm_num) (by norm_num) (by norm_num)

private lemma isOriginSymmetric_of_tendsto {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Q : ℕ → ConvexBody E} {Q₀ : ConvexBody E}
    (htend : Tendsto Q atTop (𝓝 Q₀)) (hsym : ∀ k, (Q k).IsOriginSymmetric) :
    Q₀.IsOriginSymmetric := by
  rw [ConvexBody.isOriginSymmetric_iff]
  intro x hx
  rw [← SetLike.mem_coe, mem_iff_forall_inner_le_supportFun Q₀.isCompact.isClosed
    Q₀.convex Q₀.nonempty Q₀.isBounded] at hx ⊢
  intro u
  rcases eq_or_ne u 0 with rfl | hu0
  · simp [supportFun_zero_right Q₀.nonempty]
  · let v : sphere (0 : E) 1 := ⟨‖u‖⁻¹ • u, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]⟩
    have hu_eq : u = ‖u‖ • v.1 := by
      simp [v, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu0)]
    have hsupp_tend : ∀ w : sphere (0 : E) 1,
        Tendsto (fun k ↦ (Q k).innerSupportFun w.1) atTop (𝓝 (Q₀.innerSupportFun w.1)) := by
      intro w
      have h := Metric.tendstoUniformly_iff.mp (tendstoUniformly_supportFun_of_tendsto htend)
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [h ε hε] with k hk
      simpa [supportFun_eq_innerSupportFun, Real.dist_eq, abs_sub_comm] using hk w
    have hneg_eq : Q₀.innerSupportFun (-v.1) = Q₀.innerSupportFun v.1 := by
      have ht1 := hsupp_tend (-v)
      have ht2 : Tendsto (fun k ↦ (Q k).innerSupportFun (-v).1) atTop
          (𝓝 (Q₀.innerSupportFun v.1)) := by
        refine (hsupp_tend v).congr fun k ↦ ?_
        exact ((hsym k).innerSupportFun_neg v.1).symm
      exact tendsto_nhds_unique ht1 ht2
    rw [hu_eq, real_inner_smul_right,
      supportFun_smul_of_nonneg Q₀.nonempty Q₀.isBounded v.1 (norm_nonneg u)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg u)
    rw [supportFun_eq_innerSupportFun, ← hneg_eq, ← supportFun_eq_innerSupportFun, inner_neg_left,
      ← inner_neg_right]
    exact hx (-v.1)

private lemma innerSupportFun_closedBall_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {r : ℝ} (hr : 0 ≤ r) (u : E) :
    (ConvexBody.closedBall (0 : E) _ hr).innerSupportFun u = r * ‖u‖ := by
  rw [ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_closedBall,
    map_zero, zero_add, LinearIsometryEquiv.norm_map]

private lemma zero_mem_interior_closedBall_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {r : ℝ} (hr : 0 < r) :
    (0 : E) ∈ interior ((ConvexBody.closedBall (0 : E) _ hr.le : ConvexBody E) : Set E) := by
  rw [ConvexBody.coe_closedBall, interior_closedBall _ hr.ne']
  exact mem_ball_self hr

private lemma rpow_le_max_of_mem_Icc {r R x : ℝ} (hr : 0 < r) (hx : x ∈ Icc r R) (a : ℝ) :
    x ^ a ≤ max (r ^ a) (R ^ a) := by
  rcases le_or_gt 0 a with ha | ha
  · exact (rpow_le_rpow (hr.le.trans hx.1) hx.2 ha).trans (le_max_right _ _)
  · exact (rpow_le_rpow_of_nonpos hr hx.1 ha.le).trans (le_max_left _ _)

private lemma integral_neg_sphere_of_map_neg_eq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure (sphere (0 : E) 1)}
    (hμ_even : μ.map Neg.neg = μ) (f : sphere (0 : E) 1 → ℝ) :
    ∫ u, f (-u) ∂μ = ∫ u, f u ∂μ := by
  let negHomeo : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 := Homeomorph.neg (sphere (0 : E) 1)
  have hcoe : (negHomeo : sphere (0 : E) 1 → sphere (0 : E) 1) = Neg.neg := rfl
  have hemb : MeasurableEmbedding (Neg.neg : sphere (0 : E) 1 → sphere (0 : E) 1) :=
    hcoe ▸ negHomeo.measurableEmbedding
  conv_rhs => rw [← hμ_even]
  exact (hemb.integral_map f).symm

/-! ### Section 1: Spherical inner-moment coercivity and circumradius bound -/

section MomentCoercivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integral_abs_inner_rpow_pos {p : ℝ} (hp : 0 < p)
    {μ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure μ]
    (hμ : ∀ v : sphere (0 : E) 1, μ {u : sphere (0 : E) 1 | ⟪u.1, v.1⟫ ≠ 0} ≠ 0)
    (v : sphere (0 : E) 1) :
    0 < ∫ u : sphere (0 : E) 1, |⟪u.1, v.1⟫| ^ p ∂μ := by
  let f : sphere (0 : E) 1 → ℝ := fun u ↦ |⟪u.1, v.1⟫| ^ p
  have hf_cont : Continuous f :=
    ((continuous_subtype_val.inner continuous_const).abs).rpow_const fun _ ↦ Or.inr hp.le
  have hf_nn : 0 ≤ f := fun u ↦ rpow_nonneg (abs_nonneg _) p
  rw [integral_pos_iff_support_of_nonneg hf_nn (integrable_of_continuous_sphere hf_cont)]
  have hsupp : Function.support f = {u : sphere (0 : E) 1 | ⟪u.1, v.1⟫ ≠ 0} := by
    ext u
    simp only [Function.mem_support, f, mem_ofPred_eq]
    exact ⟨fun h h0 ↦ h (by rw [h0, abs_zero, zero_rpow hp.ne']),
      fun h ↦ (rpow_pos_of_pos (abs_pos.mpr h) p).ne'⟩
  rw [hsupp]
  exact pos_iff_ne_zero.mpr (hμ v)

private lemma continuous_integral_abs_inner_rpow {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F] {p : ℝ} (hp : 0 < p)
    (μ : Measure (sphere (0 : F) 1)) [IsFiniteMeasure μ] :
    Continuous (fun v : sphere (0 : F) 1 ↦ ∫ u : sphere (0 : F) 1, |⟪u.1, v.1⟫| ^ p ∂μ) := by
  refine continuous_of_dominated
    (F := fun (v u : sphere (0 : F) 1) ↦ |⟪u.1, v.1⟫| ^ p) (bound := fun _ ↦ (1 : ℝ))
    (fun v ↦ (((continuous_subtype_val.inner continuous_const).abs).rpow_const
      fun _ ↦ Or.inr hp.le).aestronglyMeasurable)
    (fun v ↦ Eventually.of_forall fun u ↦ ?_) (integrable_const 1)
    (Eventually.of_forall fun u ↦ ((continuous_const.inner continuous_subtype_val).abs).rpow_const
      fun _ ↦ Or.inr hp.le)
  have hle : |⟪u.1, v.1⟫| ≤ 1 := by
    calc |⟪u.1, v.1⟫| ≤ ‖u.1‖ * ‖v.1‖ := abs_real_inner_le_norm u.1 v.1
      _ = 1 := by rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v, mul_one]
  rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (abs_nonneg _) p)]
  exact (rpow_le_rpow (abs_nonneg _) hle hp.le).trans_eq (one_rpow p)

private lemma exists_pos_forall_le_inv_finrank_mul_integral_abs_inner_rpow [Nontrivial E]
    {p : ℝ} (hp : 0 < p) {μ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure μ]
    (hμ : ∀ v : sphere (0 : E) 1, μ {u : sphere (0 : E) 1 | ⟪u.1, v.1⟫ ≠ 0} ≠ 0) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ v : sphere (0 : E) 1,
      m₀ ≤ (Module.finrank ℝ E : ℝ)⁻¹ * ∫ u : sphere (0 : E) 1, |⟪u.1, v.1⟫| ^ p ∂μ := by
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  obtain ⟨x_ne, hx_ne⟩ := exists_ne (0 : E)
  let v₀ : sphere (0 : E) 1 := ⟨‖x_ne‖⁻¹ • x_ne, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne)]⟩
  let Φ : sphere (0 : E) 1 → ℝ := fun v ↦
    (Module.finrank ℝ E : ℝ)⁻¹ * ∫ u : sphere (0 : E) 1, |⟪u.1, v.1⟫| ^ p ∂μ
  have hΦ_cont : Continuous Φ := continuous_const.mul (continuous_integral_abs_inner_rpow hp μ)
  obtain ⟨v_min, _, hv_min⟩ := isCompact_univ.exists_isMinOn ⟨v₀, mem_univ v₀⟩ hΦ_cont.continuousOn
  have hn_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  refine ⟨Φ v_min, mul_pos (inv_pos.mpr hn_pos) (integral_abs_inner_rpow_pos hp hμ v_min),
    fun v ↦ hv_min (mem_univ v)⟩

private lemma subset_closedBall_of_isOriginSymmetric_integral_le {p m₀ : ℝ} (hp : 0 < p)
    (hm₀ : 0 < m₀) {μ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure μ]
    (hcoerc : ∀ v : sphere (0 : E) 1,
      m₀ ≤ (Module.finrank ℝ E : ℝ)⁻¹ * ∫ u : sphere (0 : E) 1, |⟪u.1, v.1⟫| ^ p ∂μ)
    {Q : ConvexBody E} (hQ_sym : Q.IsOriginSymmetric)
    (hI : (Module.finrank ℝ E : ℝ)⁻¹ *
      ∫ u : sphere (0 : E) 1, Q.innerSupportFun u.1 ^ p ∂μ ≤ 1) :
    (Q : Set E) ⊆ closedBall (0 : E) (m₀ ^ (-(1 / p))) := by
  intro x hx
  rw [mem_closedBall_zero_iff]
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [norm_zero]; exact rpow_nonneg hm₀.le _
  · let vx : sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]⟩
    have hx_eq : x = ‖x‖ • vx.1 := by
      simp [vx, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0)]
    have habs_le : ∀ u : sphere (0 : E) 1, |⟪u.1, x⟫| ≤ Q.innerSupportFun u.1 := fun u ↦ by
      rw [real_inner_comm]
      refine abs_le.mpr ⟨?_, Q.inner_le_innerSupportFun u.1 hx⟩
      have hneg := Q.inner_le_innerSupportFun u.1 (hQ_sym.neg_mem hx)
      rw [inner_neg_left] at hneg
      linarith
    have hpt_le : ∀ u : sphere (0 : E) 1,
        ‖x‖ ^ p * |⟪u.1, vx.1⟫| ^ p ≤ Q.innerSupportFun u.1 ^ p := fun u ↦ by
      rw [← mul_rpow (norm_nonneg x) (abs_nonneg _), ← abs_of_nonneg (norm_nonneg x), ← abs_mul]
      have hinner : ‖x‖ * ⟪u.1, vx.1⟫ = ⟪u.1, x⟫ := by
        conv_rhs => rw [hx_eq, real_inner_smul_right]
      rw [hinner]
      exact rpow_le_rpow (abs_nonneg _) (habs_le u) hp.le
    have hf1_int : Integrable (fun u : sphere (0 : E) 1 ↦ ‖x‖ ^ p * |⟪u.1, vx.1⟫| ^ p) μ :=
      integrable_of_continuous_sphere (continuous_const.mul
        (((continuous_subtype_val.inner continuous_const).abs).rpow_const fun _ ↦ Or.inr hp.le))
    have hf2_int : Integrable (fun u : sphere (0 : E) 1 ↦ Q.innerSupportFun u.1 ^ p) μ :=
      integrable_of_continuous_sphere
        ((continuous_innerSupportFun_sphere Q).rpow_const fun _ ↦ Or.inr hp.le)
    have hint_le := integral_mono hf1_int hf2_int hpt_le
    rw [integral_const_mul] at hint_le
    have hn_nn : 0 ≤ (Module.finrank ℝ E : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    have hmul_le : ‖x‖ ^ p * m₀ ≤ 1 := by
      calc ‖x‖ ^ p * m₀
          ≤ ‖x‖ ^ p * ((Module.finrank ℝ E : ℝ)⁻¹ *
              ∫ u : sphere (0 : E) 1, |⟪u.1, vx.1⟫| ^ p ∂μ) :=
            mul_le_mul_of_nonneg_left (hcoerc vx) (rpow_nonneg (norm_nonneg x) p)
        _ = (Module.finrank ℝ E : ℝ)⁻¹ *
              (‖x‖ ^ p * ∫ u : sphere (0 : E) 1, |⟪u.1, vx.1⟫| ^ p ∂μ) := by ring
        _ ≤ (Module.finrank ℝ E : ℝ)⁻¹ *
              ∫ u : sphere (0 : E) 1, Q.innerSupportFun u.1 ^ p ∂μ :=
            mul_le_mul_of_nonneg_left hint_le hn_nn
        _ ≤ 1 := hI
    have hnorm_p : ‖x‖ ^ p ≤ m₀⁻¹ := by
      have hdiv : ‖x‖ ^ p ≤ 1 / m₀ := (le_div_iff₀ hm₀).mpr hmul_le
      rwa [one_div] at hdiv
    have hrpow := rpow_le_rpow (rpow_nonneg (norm_nonneg x) p) hnorm_p (one_div_nonneg.mpr hp.le)
    rwa [← rpow_mul (norm_nonneg x), mul_one_div_cancel hp.ne', rpow_one,
      inv_rpow hm₀.le, ← rpow_neg hm₀.le] at hrpow

end MomentCoercivity

/-! ### Section 2: Necessity (evenness and great-subsphere positivity) -/

section Necessity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **Necessity in Lutwak's Even $L_p$-Minkowski Theorem**: for every `p : ℝ` and every
origin-symmetric convex body `K : ConvexBody E` with `0 ∈ interior (K : Set E)`, the $L_p$-surface
area measure `lpSurfaceAreaMeasure p K` is antipodally invariant (`map Neg.neg` equals itself) and
assigns strictly positive mass outside every great subsphere `{u | ⟪u.1, v.1⟫ = 0}`. -/
theorem lpSurfaceAreaMeasure_even_and_inner_ne_zero (p : ℝ) {K : ConvexBody E}
    (hsym : K.IsOriginSymmetric) (h0 : (0 : E) ∈ interior (K : Set E)) :
    (lpSurfaceAreaMeasure p K).map Neg.neg = lpSurfaceAreaMeasure p K ∧
      ∀ v : sphere (0 : E) 1, lpSurfaceAreaMeasure p K {u | ⟪u.1, v.1⟫ ≠ 0} ≠ 0 :=
  ⟨lpSurfaceAreaMeasure_map_neg_of_isOriginSymmetric p hsym,
    lpSurfaceAreaMeasure_inner_ne_zero_ne_zero p h0⟩

end Necessity

/-! ### Section 3: Variational maximization and Euler–Lagrange existence ($0 < p$) -/

section ParametricSphereIntegrals

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma tendsto_integral_innerSupportFun_rpow {p : ℝ} (hp : 0 < p)
    (μ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure μ]
    {Qseq : ℕ → ConvexBody E} {Q₀ : ConvexBody E} (htend : Tendsto Qseq atTop (𝓝 Q₀)) :
    Tendsto (fun m ↦ ∫ u : sphere (0 : E) 1, (Qseq m).innerSupportFun u.1 ^ p ∂μ) atTop
      (𝓝 (∫ u : sphere (0 : E) 1, Q₀.innerSupportFun u.1 ^ p ∂μ)) := by
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hdist_tend : Tendsto (fun m ↦ dist (Qseq m) Q₀) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp htend
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hdist_tend.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨R₀, hR₀⟩ := Q₀.isBounded.subset_closedBall (0 : E)
  set B := (max R₀ 0 + 2) ^ p
  let F : ℕ → sphere (0 : E) 1 → ℝ := fun m u ↦ (Qseq m).innerSupportFun u.1 ^ p
  let F₀ : sphere (0 : E) 1 → ℝ := fun u ↦ Q₀.innerSupportFun u.1 ^ p
  have hQ₀_le : ∀ u : sphere (0 : E) 1, |Q₀.innerSupportFun u.1| ≤ max R₀ 0 := fun u ↦ by
    obtain ⟨x, hx, hxu⟩ := Q₀.exists_mem_inner_eq_innerSupportFun u.1
    rw [← hxu]
    calc |⟪x, u.1⟫| ≤ ‖x‖ * ‖u.1‖ := abs_real_inner_le_norm x u.1
      _ = ‖x‖ := by rw [norm_eq_of_mem_sphere u, mul_one]
      _ ≤ max R₀ 0 := (mem_closedBall_zero_iff.mp (hR₀ hx)).trans (le_max_left R₀ 0)
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F (k + M₀)) μ := fun k ↦
    ((continuous_innerSupportFun_sphere (Qseq (k + M₀))).rpow_const
      fun _ ↦ Or.inr hp.le).aestronglyMeasurable
  have hF_bound : ∀ k : ℕ, ∀ᵐ u ∂μ, ‖F (k + M₀) u‖ ≤ B := fun k ↦ Eventually.of_forall fun u ↦ by
    have hd : dist (Qseq (k + M₀)) Q₀ < 1 := hM₀ (k + M₀) (Nat.le_add_left M₀ k)
    have hdiff : |(Qseq (k + M₀)).innerSupportFun u.1 - Q₀.innerSupportFun u.1| ≤
        dist (Qseq (k + M₀)) Q₀ := by
      simpa [supportFun_eq_innerSupportFun] using abs_supportFun_sub_le_dist (Qseq (k + M₀)) Q₀ u
    have hle : (Qseq (k + M₀)).innerSupportFun u.1 ≤ max R₀ 0 + 2 := by
      linarith [(abs_le.mp hdiff).2, (abs_le.mp (hQ₀_le u)).2]
    rcases le_or_gt 0 ((Qseq (k + M₀)).innerSupportFun u.1) with hnn | hneg
    · rw [Real.norm_eq_abs]; dsimp [F]
      rw [abs_of_nonneg (rpow_nonneg hnn p)]
      exact rpow_le_rpow hnn hle hp.le
    · rw [Real.norm_eq_abs]; dsimp [F]
      rw [rpow_def_of_neg hneg]
      calc |exp (log ((Qseq (k + M₀)).innerSupportFun u.1) * p) * cos (p * π)|
          = exp (log (|(Qseq (k + M₀)).innerSupportFun u.1|) * p) * |cos (p * π)| := by
            rw [abs_mul, abs_of_pos (exp_pos _), log_abs]
        _ ≤ exp (log (|(Qseq (k + M₀)).innerSupportFun u.1|) * p) * 1 :=
            mul_le_mul_of_nonneg_left (abs_cos_le_one _) (exp_pos _).le
        _ = |(Qseq (k + M₀)).innerSupportFun u.1| ^ p := by
            rw [mul_one, ← rpow_def_of_pos (abs_pos.mpr hneg.ne) p]
        _ ≤ (max R₀ 0 + 2) ^ p := rpow_le_rpow (abs_nonneg _)
            (abs_le.mpr ⟨by linarith [(abs_le.mp hdiff).1, (abs_le.mp (hQ₀_le u)).1], hle⟩) hp.le
  have hsupp_unif := Metric.tendstoUniformly_iff.mp (tendstoUniformly_supportFun_of_tendsto htend)
  have hF_tend : ∀ᵐ u ∂μ, Tendsto (fun k ↦ F (k + M₀) u) atTop (𝓝 (F₀ u)) :=
    Eventually.of_forall fun u ↦ by
      have hu_tend : Tendsto (fun m ↦ (Qseq m).innerSupportFun u.1) atTop
          (𝓝 (Q₀.innerSupportFun u.1)) := by
        rw [Metric.tendsto_nhds]; intro ε hε
        filter_upwards [hsupp_unif ε hε] with m hm
        simpa [supportFun_eq_innerSupportFun, Real.dist_eq, abs_sub_comm] using hm u
      exact ((hu_tend.comp (tendsto_add_atTop_nat M₀)).rpow_const (Or.inr hp.le))
  exact (tendsto_add_atTop_iff_nat M₀).mp
    (tendsto_integral_of_dominated_convergence (fun _ ↦ B) hF_meas (integrable_const B)
      hF_bound hF_tend)

private lemma hasDerivAt_integral_add_mul_rpow {p : ℝ} (hp : 0 < p)
    (μ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure μ]
    (Q₀ : ConvexBody E) (h0Q₀ : (0 : E) ∈ interior (Q₀ : Set E))
    {g : sphere (0 : E) 1 → ℝ} (hg : Continuous g) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ u : sphere (0 : E) 1, (Q₀.innerSupportFun u.1 + t * g u) ^ p ∂μ)
      (p * ∫ u : sphere (0 : E) 1, g u * Q₀.innerSupportFun u.1 ^ (p - 1) ∂μ) 0 := by
  by_cases hnt : Nontrivial E
  · have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    obtain ⟨x_ne, hx_ne⟩ := exists_ne (0 : E)
    let u₀ : sphere (0 : E) 1 := ⟨‖x_ne‖⁻¹ • x_ne, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne)]⟩
    have hQ₀_orig := (isOriginConvexBody_toConvexBody_iff Q₀).mpr h0Q₀
    obtain ⟨r₀, hr₀, R₀, hR₀_ge, hrQ₀, hQ₀R⟩ :=
      hQ₀_orig.exists_closedBall_subset_and_subset_closedBall
    have hQ₀_Icc : ∀ u : sphere (0 : E) 1, Q₀.innerSupportFun u.1 ∈ Icc r₀ R₀ := fun u ↦ by
      rw [← supportFun_eq_innerSupportFun]
      exact ⟨by simpa [norm_eq_of_mem_sphere u] using
          le_supportFun_of_closedBall_subset Q₀.isBounded hr₀.le hrQ₀ u.1,
        by simpa [norm_eq_of_mem_sphere u] using
          supportFun_le_of_subset_closedBall Q₀.nonempty (hr₀.trans_le hR₀_ge).le hQ₀R u.1⟩
    obtain ⟨wg, _, hwg⟩ := isCompact_univ.exists_isMaxOn ⟨u₀, mem_univ u₀⟩ hg.abs.continuousOn
    set Mg := max (|g wg|) 1
    have hMg_pos : 0 < Mg := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hg_le : ∀ u : sphere (0 : E) 1, |g u| ≤ Mg := fun u ↦
      (hwg (mem_univ u)).trans (le_max_left _ _)
    set δ := r₀ / (2 * Mg)
    have hδ_pos : 0 < δ := div_pos hr₀ (mul_pos two_pos hMg_pos)
    have ht_Icc : ∀ t ∈ Metric.ball (0 : ℝ) δ, ∀ u : sphere (0 : E) 1,
        Q₀.innerSupportFun u.1 + t * g u ∈ Icc (r₀ / 2) (R₀ + r₀ / 2) := fun t ht u ↦ by
      have ht_abs : |t| < δ := by simpa [Real.dist_eq] using ht
      have htg : |t * g u| < r₀ / 2 := by
        rw [abs_mul]
        calc |t| * |g u| ≤ |t| * Mg := mul_le_mul_of_nonneg_left (hg_le u) (abs_nonneg t)
          _ < (r₀ / (2 * Mg)) * Mg := mul_lt_mul_of_pos_right ht_abs hMg_pos
          _ = r₀ / 2 := by field_simp
      exact ⟨by linarith [(hQ₀_Icc u).1, (abs_lt.mp htg).1],
        by linarith [(hQ₀_Icc u).2, (abs_lt.mp htg).2]⟩
    let F : ℝ → sphere (0 : E) 1 → ℝ := fun t u ↦ (Q₀.innerSupportFun u.1 + t * g u) ^ p
    let F' : ℝ → sphere (0 : E) 1 → ℝ := fun t u ↦
      p * (Q₀.innerSupportFun u.1 + t * g u) ^ (p - 1) * g u
    set B := p * max ((r₀ / 2) ^ (p - 1)) ((R₀ + r₀ / 2) ^ (p - 1)) * Mg
    have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) μ :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos) fun t ht ↦
        (((continuous_innerSupportFun_sphere Q₀).add (continuous_const.mul hg)).rpow_const
          fun u ↦ Or.inl (lt_of_lt_of_le (half_pos hr₀) (ht_Icc t ht u).1).ne').aestronglyMeasurable
    have hF0_int : Integrable (F 0) μ :=
      integrable_of_continuous_sphere
        (((continuous_innerSupportFun_sphere Q₀).add (continuous_const.mul hg)).rpow_const
          fun _ ↦ Or.inr hp.le)
    have hF'0_meas : AEStronglyMeasurable (F' 0) μ :=
      ((continuous_const.mul
        (((continuous_innerSupportFun_sphere Q₀).add (continuous_const.mul hg)).rpow_const
          fun u ↦ Or.inl (by simpa using (innerSupportFun_pos_of_zero_mem_int Q₀ h0Q₀ u).ne'))).mul
        hg).aestronglyMeasurable
    have h_bound : ∀ᵐ u ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) δ, ‖F' t u‖ ≤ B :=
      Eventually.of_forall fun u t ht ↦ by
        have hmem := ht_Icc t ht u
        have hpos : 0 < Q₀.innerSupportFun u.1 + t * g u :=
          lt_of_lt_of_le (half_pos hr₀) hmem.1
        rw [Real.norm_eq_abs]
        dsimp [F']
        rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos (rpow_pos_of_pos hpos _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (rpow_le_max_of_mem_Icc (half_pos hr₀) hmem (p - 1)) hp.le) (hg_le u)
          (abs_nonneg _) (by positivity)
    have h_diff : ∀ᵐ u ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) δ, HasDerivAt (F · u) (F' t u) t :=
      Eventually.of_forall fun u t ht ↦ by
        have hpos : 0 < Q₀.innerSupportFun u.1 + t * g u :=
          lt_of_lt_of_le (half_pos hr₀) (ht_Icc t ht u).1
        have hlin : HasDerivAt (fun s : ℝ ↦ Q₀.innerSupportFun u.1 + s * g u) (g u) t := by
          simpa using ((hasDerivAt_id t).mul_const (g u)).const_add (Q₀.innerSupportFun u.1)
        exact (hlin.rpow_const (Or.inl hpos.ne')).congr_deriv (by dsimp [F']; ring)
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds 0 hδ_pos) hF_meas hF0_int hF'0_meas h_bound
      (integrable_const B) h_diff).2
    have hF'0_eq : ∫ u, F' 0 u ∂μ = p * ∫ u, g u * Q₀.innerSupportFun u.1 ^ (p - 1) ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      simp only [F', zero_mul, add_zero]; ring
    rwa [hF'0_eq] at hd
  · have hemp : IsEmpty (sphere (0 : E) 1) := ⟨fun u ↦ ne_zero_of_sphere_unit u
      ((not_nontrivial_iff_subsingleton.mp hnt).elim u.1 0)⟩
    simp [integral_of_isEmpty, hasDerivAt_const]

end ParametricSphereIntegrals

section VariationalExistence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

private lemma continuous_haar_volume_real :
    Continuous (fun Q : ConvexBody E ↦ volume.real (Q : Set E)) := by
  obtain ⟨c, _, hvol, _⟩ := exists_pos_smul_euclidean_transport (E := E)
  set n := Module.finrank ℝ E
  let Φ : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := (stdOrthonormalBasis ℝ E).repr
  have hmap_cont : Continuous (fun Q : ConvexBody E ↦ Q.map Φ.toContinuousLinearMap) := by
    refine Isometry.continuous fun A B ↦ ?_
    rw [edist_dist, edist_dist, ← ConvexBody.hausdorffDist_coe, ← ConvexBody.hausdorffDist_coe,
      ConvexBody.coe_map, ConvexBody.coe_map]
    change ENNReal.ofReal (Metric.hausdorffDist (Φ '' (A : Set E)) (Φ '' (B : Set E))) =
      ENNReal.ofReal (Metric.hausdorffDist (A : Set E) (B : Set E))
    rw [Metric.hausdorffDist_image Φ.isometry]
  have hfun : (fun Q : ConvexBody E ↦ volume.real (Q : Set E)) =
      fun Q : ConvexBody E ↦ (c : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        ((Q.map Φ.toContinuousLinearMap : ConvexBody (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n))) := by
    ext Q
    rw [hvol (Q : Set E), ConvexBody.coe_map]
    rfl
  rw [hfun]
  exact continuous_const.mul ((ConvexBody.continuous_volume_real
    (V := EuclideanSpace ℝ (Fin n))).comp hmap_cont)

private lemma exists_volume_maximizer_normalized [Nontrivial E] {p : ℝ} (hp : 0 < p)
    {μ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure μ]
    (hμ_inner : ∀ v : sphere (0 : E) 1, μ {u : sphere (0 : E) 1 | ⟪u.1, v.1⟫ ≠ 0} ≠ 0) :
    let n := Module.finrank ℝ E
    let Ke : Set (ConvexBody E) :=
      {Q | Q.IsOriginSymmetric ∧ (0 : E) ∈ interior (Q : Set E) ∧
        (n : ℝ)⁻¹ * ∫ u : sphere (0 : E) 1, Q.innerSupportFun u.1 ^ p ∂μ = 1}
    ∃ Q₀ ∈ Ke, ∀ Q ∈ Ke, volume.real (Q : Set E) ≤ volume.real (Q₀ : Set E) := by
  set n := Module.finrank ℝ E
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  obtain ⟨m₀, hm₀_pos, hcoerc⟩ :=
    exists_pos_forall_le_inv_finrank_mul_integral_abs_inner_rpow hp hμ_inner
  set R₀ := m₀ ^ (-(1 / p))
  have hR₀_pos : 0 < R₀ := rpow_pos_of_pos hm₀_pos _
  let Ip : ConvexBody E → ℝ := fun Q ↦
    (n : ℝ)⁻¹ * ∫ u : sphere (0 : E) 1, Q.innerSupportFun u.1 ^ p ∂μ
  let Ke : Set (ConvexBody E) :=
    {Q | Q.IsOriginSymmetric ∧ (0 : E) ∈ interior (Q : Set E) ∧ Ip Q = 1}
  -- Step 1: Construct a concrete ball witness Q_star ∈ Ke
  obtain ⟨x_ne, hx_ne⟩ := exists_ne (0 : E)
  let v₀ : sphere (0 : E) 1 := ⟨‖x_ne‖⁻¹ • x_ne, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne)]⟩
  have hμ_univ_pos : 0 < μ.real univ := by
    have hne : μ univ ≠ 0 := fun h0 ↦ hμ_inner v₀ (measure_mono_null (subset_univ _) h0)
    exact ENNReal.toReal_pos hne (measure_lt_top μ univ).ne
  set α := ((n : ℝ) / μ.real univ) ^ (1 / p)
  have hα_pos : 0 < α := rpow_pos_of_pos (div_pos hn_pos hμ_univ_pos) _
  let Q_star : ConvexBody E := ConvexBody.closedBall (0 : E) _ hα_pos.le
  have hQ_star_mem : Q_star ∈ Ke := by
    refine ⟨ConvexBody.isOriginSymmetric_closedBall_zero hα_pos.le,
      zero_mem_interior_closedBall_zero (E := E) hα_pos, ?_⟩
    dsimp [Ip, Q_star]
    have hsupp : (fun u : sphere (0 : E) 1 ↦
        (ConvexBody.closedBall (0 : E) _ hα_pos.le).innerSupportFun u.1 ^ p) =
        fun _ ↦ α ^ p := funext fun u ↦ by
      rw [innerSupportFun_closedBall_zero hα_pos.le, norm_eq_of_mem_sphere u, mul_one]
    have hαp : α ^ p = (n : ℝ) / μ.real univ := by
      dsimp [α]; rw [← rpow_mul (div_nonneg hn_pos.le hμ_univ_pos.le),
        one_div_mul_cancel hp.ne', rpow_one]
    rw [hsupp, integral_const, smul_eq_mul, hαp]
    field_simp [hn_pos.ne', hμ_univ_pos.ne']
  -- Step 2: Uniform circumradius and volume bound on Ke
  have hKe_sub : ∀ Q ∈ Ke, (Q : Set E) ⊆ closedBall (0 : E) R₀ := fun Q hQ ↦
    subset_closedBall_of_isOriginSymmetric_integral_le hp hm₀_pos hcoerc hQ.1 hQ.2.2.le
  set V_R₀ := volume.real (closedBall (0 : E) R₀)
  have hvol_bdd : BddAbove ((fun Q : ConvexBody E ↦ volume.real (Q : Set E)) '' Ke) :=
    ⟨V_R₀, by
      rintro _ ⟨Q, hQ, rfl⟩
      exact measureReal_mono (hKe_sub Q hQ) (isCompact_closedBall _ _).measure_lt_top.ne⟩
  have hKe_img_ne : ((fun Q : ConvexBody E ↦ volume.real (Q : Set E)) '' Ke).Nonempty :=
    ⟨volume.real (Q_star : Set E), Q_star, hQ_star_mem, rfl⟩
  set M := sSup ((fun Q : ConvexBody E ↦ volume.real (Q : Set E)) '' Ke)
  have hM_pos : 0 < M := lt_of_lt_of_le
    (volumeReal_pos_of_nonempty_interior ⟨0, hQ_star_mem.2.1⟩)
    (le_csSup hvol_bdd ⟨Q_star, hQ_star_mem, rfl⟩)
  -- Step 3: Maximizing sequence and Blaschke selection
  have hex_seq : ∀ k : ℕ, ∃ Q ∈ Ke, M - ((k : ℝ) + 1)⁻¹ < volume.real (Q : Set E) := fun k ↦ by
    have hlt : M - ((k : ℝ) + 1)⁻¹ < M := sub_lt_self M (by positivity)
    obtain ⟨_, ⟨Q, hQ, rfl⟩, hQ_gt⟩ := exists_lt_of_lt_csSup hKe_img_ne hlt
    exact ⟨Q, hQ, hQ_gt⟩
  choose Qseq hQseq_mem hQseq_gt using hex_seq
  have hQseq_le : ∀ k : ℕ, volume.real (Qseq k : Set E) ≤ M := fun k ↦
    le_csSup hvol_bdd ⟨Qseq k, hQseq_mem k, rfl⟩
  obtain ⟨Q₀, φ, hφ_mono, htend⟩ := ConvexBody.blaschke_selection hR₀_pos.le
    (fun k x hx ↦ mem_closedBall_zero_iff.mp (hKe_sub (Qseq k) (hQseq_mem k) hx))
  -- Step 4: Pass symmetry, volume, Ip = 1, and interior positivity to Q₀
  have hQ₀_sym : Q₀.IsOriginSymmetric :=
    isOriginSymmetric_of_tendsto htend (fun k ↦ (hQseq_mem (φ k)).1)
  have hvol_subseq : Tendsto (fun k ↦ volume.real (Qseq (φ k) : Set E)) atTop (𝓝 M) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
      (Eventually.of_forall fun k ↦ (hQseq_gt (φ k)).le)
      (Eventually.of_forall fun k ↦ hQseq_le (φ k))
    have hinv : Tendsto (fun k : ℕ ↦ (((φ k : ℕ) : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub hinv
  have hvol_cont : Tendsto (fun k ↦ volume.real (Qseq (φ k) : Set E)) atTop
      (𝓝 (volume.real (Q₀ : Set E))) := by
    simpa [Function.comp_def] using continuous_haar_volume_real.continuousAt.tendsto.comp htend
  have hQ₀_vol : volume.real (Q₀ : Set E) = M := tendsto_nhds_unique hvol_cont hvol_subseq
  have hIp_tend : Tendsto (fun k ↦ Ip (Qseq (φ k))) atTop (𝓝 (Ip Q₀)) :=
    (tendsto_integral_innerSupportFun_rpow hp μ htend).const_mul (n : ℝ)⁻¹
  have hIp_const : Tendsto (fun k ↦ Ip (Qseq (φ k))) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ((hQseq_mem (φ k)).2.2).symm)
  have hQ₀_Ip : Ip Q₀ = 1 := tendsto_nhds_unique hIp_tend hIp_const
  have h0Q₀ : (0 : E) ∈ interior (Q₀ : Set E) :=
    zero_mem_interior_of_isOriginSymmetric_nonempty_interior hQ₀_sym
      (nonempty_interior_of_volumeReal_pos (hQ₀_vol.symm ▸ hM_pos))
  exact ⟨Q₀, ⟨hQ₀_sym, h0Q₀, hQ₀_Ip⟩, fun Q hQ ↦ hQ₀_vol ▸ le_csSup hvol_bdd ⟨Q, hQ, rfl⟩⟩

private lemma euler_lagrange_even_test [Nontrivial E] {p : ℝ} (hp : 0 < p)
    {μ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure μ]
    {Q₀ : ConvexBody E} (hQ₀_sym : Q₀.IsOriginSymmetric)
    (h0Q₀ : (0 : E) ∈ interior (Q₀ : Set E))
    (hQ₀_Ip : (Module.finrank ℝ E : ℝ)⁻¹ *
      ∫ u : sphere (0 : E) 1, Q₀.innerSupportFun u.1 ^ p ∂μ = 1)
    (hQ₀_max : ∀ Q : ConvexBody E, Q.IsOriginSymmetric → (0 : E) ∈ interior (Q : Set E) →
      (Module.finrank ℝ E : ℝ)⁻¹ * ∫ u : sphere (0 : E) 1, Q.innerSupportFun u.1 ^ p ∂μ = 1 →
      volume.real (Q : Set E) ≤ volume.real (Q₀ : Set E))
    {g : sphere (0 : E) 1 → ℝ} (hg_cont : Continuous g) (hg_even : ∀ u, g (-u) = g u) :
    ∫ u : sphere (0 : E) 1, g u * Q₀.innerSupportFun u.1 ^ (p - 1) ∂μ =
      (volume.real (Q₀ : Set E))⁻¹ * ∫ u : sphere (0 : E) 1, g u ∂lpSurfaceAreaMeasure 1 Q₀ := by
  set n := Module.finrank ℝ E
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  set V₀ := volume.real (Q₀ : Set E)
  have hV₀_pos : 0 < V₀ := volumeReal_pos_of_nonempty_interior ⟨0, h0Q₀⟩
  let V : ℝ → ℝ := fun t ↦
    volume.real (wulffShape (fun u : sphere (0 : E) 1 ↦ Q₀.innerSupportFun u.1 + t * g u))
  let J : ℝ → ℝ := fun t ↦
    (n : ℝ)⁻¹ * ∫ u : sphere (0 : E) 1, (Q₀.innerSupportFun u.1 + t * g u) ^ p ∂μ
  let Φ : ℝ → ℝ := fun t ↦ V t ^ (-p / (n : ℝ)) * J t
  have hV0_eq : V 0 = V₀ := by
    dsimp [V, V₀]
    simp only [zero_mul, add_zero]
    rw [wulffShape_innerSupportFun_eq Q₀]
  have hJ0_eq : J 0 = 1 := by
    dsimp [J]; simp only [zero_mul, add_zero]; exact hQ₀_Ip
  have hdV : HasDerivAt V (∫ u, g u ∂lpSurfaceAreaMeasure 1 Q₀) 0 :=
    hasDerivAt_volumeReal_wulffShape Q₀ h0Q₀ hg_cont
  have hdJ : HasDerivAt J
      ((n : ℝ)⁻¹ * (p * ∫ u, g u * Q₀.innerSupportFun u.1 ^ (p - 1) ∂μ)) 0 :=
    (hasDerivAt_integral_add_mul_rpow hp μ Q₀ h0Q₀ hg_cont).const_mul (n : ℝ)⁻¹
  have hdVrpow : HasDerivAt (fun t ↦ V t ^ (-p / (n : ℝ)))
      ((-p / (n : ℝ)) * V₀ ^ (-p / (n : ℝ) - 1) * ∫ u, g u ∂lpSurfaceAreaMeasure 1 Q₀) 0 := by
    have h := HasDerivAt.rpow_const (p := -p / (n : ℝ)) hdV (Or.inl (hV0_eq.symm ▸ hV₀_pos).ne')
    rw [hV0_eq] at h
    exact h.congr_deriv (by ring)
  have hdΦ : HasDerivAt Φ
      ((-p / (n : ℝ)) * V₀ ^ (-p / (n : ℝ) - 1) * (∫ u, g u ∂lpSurfaceAreaMeasure 1 Q₀) * 1 +
        V₀ ^ (-p / (n : ℝ)) *
          ((n : ℝ)⁻¹ * (p * ∫ u, g u * Q₀.innerSupportFun u.1 ^ (p - 1) ∂μ))) 0 := by
    have h := hdVrpow.mul hdJ
    rwa [hV0_eq, hJ0_eq] at h
  -- Local optimality: Φ 0 ≤ Φ t for t near 0
  have hQ₀_orig := (isOriginConvexBody_toConvexBody_iff Q₀).mpr h0Q₀
  obtain ⟨r₀, hr₀, _, _, hrQ₀, _⟩ := hQ₀_orig.exists_closedBall_subset_and_subset_closedBall
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  obtain ⟨x_ne, hx_ne⟩ := exists_ne (0 : E)
  let u₀ : sphere (0 : E) 1 := ⟨‖x_ne‖⁻¹ • x_ne, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne)]⟩
  obtain ⟨wg, _, hwg⟩ := isCompact_univ.exists_isMaxOn ⟨u₀, mem_univ u₀⟩ hg_cont.abs.continuousOn
  set Mg := max (|g wg|) 1
  have hMg_pos : 0 < Mg := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set δ := r₀ / (2 * Mg)
  have hδ_pos : 0 < δ := div_pos hr₀ (mul_pos two_pos hMg_pos)
  have hloc_min : IsLocalMin Φ 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with t ht
    have ht_abs : |t| < δ := by simpa [Real.dist_eq] using ht
    let ft : C(sphere (0 : E) 1, ℝ) :=
      ⟨fun u ↦ Q₀.innerSupportFun u.1 + t * g u,
        (continuous_innerSupportFun_sphere Q₀).add (continuous_const.mul hg_cont)⟩
    have hft_pos : ∀ u : sphere (0 : E) 1, 0 < ft u := fun u ↦ by
      have hQ₀_lo : r₀ ≤ Q₀.innerSupportFun u.1 := by
        rw [← supportFun_eq_innerSupportFun]
        simpa [norm_eq_of_mem_sphere u] using
          le_supportFun_of_closedBall_subset Q₀.isBounded hr₀.le hrQ₀ u.1
      have htg : |t * g u| < r₀ / 2 := by
        rw [abs_mul]
        calc |t| * |g u| ≤ |t| * Mg :=
              mul_le_mul_of_nonneg_left ((hwg (mem_univ u)).trans (le_max_left _ _)) (abs_nonneg t)
          _ < (r₀ / (2 * Mg)) * Mg := mul_lt_mul_of_pos_right ht_abs hMg_pos
          _ = r₀ / 2 := by field_simp
      change 0 < Q₀.innerSupportFun u.1 + t * g u
      linarith [(abs_lt.mp htg).1]
    have hft_even : ∀ u : sphere (0 : E) 1, ft (-u) = ft u := fun u ↦ by
      change Q₀.innerSupportFun (-u).1 + t * g (-u) = Q₀.innerSupportFun u.1 + t * g u
      rw [coe_neg_sphere, hQ₀_sym.innerSupportFun_neg, hg_even u]
    let Wt : ConvexBody E := wulffShapeBody ft hft_pos
    have hWt_sym : Wt.IsOriginSymmetric := isOriginSymmetric_wulffShapeBody ft hft_pos hft_even
    have h0Wt : (0 : E) ∈ interior (Wt : Set E) := zero_mem_interior_wulffShapeBody ft hft_pos
    have hVt_eq : V t = volume.real (Wt : Set E) := by
      change V t = volume.real ((wulffShapeBody ft hft_pos : ConvexBody E) : Set E)
      rw [coe_wulffShapeBody]; rfl
    have hVt_pos : 0 < V t := hVt_eq ▸ volumeReal_pos_of_nonempty_interior ⟨0, h0Wt⟩
    set It := (n : ℝ)⁻¹ * ∫ u : sphere (0 : E) 1, Wt.innerSupportFun u.1 ^ p ∂μ
    have hIt_pos : 0 < It := by
      refine mul_pos (inv_pos.mpr hn_pos) ?_
      have hf_cont : Continuous (fun u : sphere (0 : E) 1 ↦ Wt.innerSupportFun u.1 ^ p) :=
        continuous_innerSupportFun_sphere_rpow_aux Wt h0Wt p
      have hf_nn : 0 ≤ (fun u : sphere (0 : E) 1 ↦ Wt.innerSupportFun u.1 ^ p) :=
        fun u ↦ rpow_nonneg (innerSupportFun_pos_of_zero_mem_int Wt h0Wt u).le p
      rw [integral_pos_iff_support_of_nonneg hf_nn (integrable_of_continuous_sphere hf_cont)]
      have hsupp_univ : Function.support
          (fun u : sphere (0 : E) 1 ↦ Wt.innerSupportFun u.1 ^ p) = univ :=
        eq_univ_of_forall fun u ↦
          (rpow_pos_of_pos (innerSupportFun_pos_of_zero_mem_int Wt h0Wt u) p).ne'
      rw [hsupp_univ, pos_iff_ne_zero]
      intro hμ0
      have hQ0 : (n : ℝ)⁻¹ * ∫ u : sphere (0 : E) 1, Q₀.innerSupportFun u.1 ^ p ∂μ = 0 := by
        have hzero : μ = 0 := Measure.measure_univ_eq_zero.mp hμ0
        simp [hzero]
      linarith [hQ₀_Ip]
    have hIt_le_Jt : It ≤ J t := by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
      refine integral_mono
        (integrable_of_continuous_sphere (continuous_innerSupportFun_sphere_rpow_aux Wt h0Wt p))
        (integrable_of_continuous_sphere
          (ft.continuous.rpow_const fun _ ↦ Or.inr hp.le))
        fun u ↦ rpow_le_rpow (innerSupportFun_pos_of_zero_mem_int Wt h0Wt u).le
          (innerSupportFun_wulffShapeBody_le ft hft_pos u) hp.le
    set c := It ^ (-(1 / p))
    have hc_pos : 0 < c := rpow_pos_of_pos hIt_pos _
    let Qt : ConvexBody E := c • Wt
    have hQt_sym : Qt.IsOriginSymmetric := hWt_sym.smul c
    have h0Qt : (0 : E) ∈ interior (Qt : Set E) := zero_mem_interior_smul_convexBody h0Wt hc_pos
    have hQt_Ip : (n : ℝ)⁻¹ * ∫ u : sphere (0 : E) 1, Qt.innerSupportFun u.1 ^ p ∂μ = 1 := by
      have hsupp : (fun u : sphere (0 : E) 1 ↦ Qt.innerSupportFun u.1 ^ p) =
          fun u ↦ c ^ p * Wt.innerSupportFun u.1 ^ p := funext fun u ↦ by
        dsimp [Qt]
        rw [ConvexBody.innerSupportFun_smul hc_pos.le,
          mul_rpow hc_pos.le (innerSupportFun_pos_of_zero_mem_int Wt h0Wt u).le]
      have hcp : c ^ p = It⁻¹ := by
        dsimp [c]
        rw [← rpow_mul hIt_pos.le, neg_mul, one_div_mul_cancel hp.ne', rpow_neg_one]
      rw [hsupp, integral_const_mul, ← mul_assoc, mul_comm (n : ℝ)⁻¹ (c ^ p), mul_assoc]
      change c ^ p * It = 1
      rw [hcp, inv_mul_cancel₀ hIt_pos.ne']
    have hvol_le : volume.real (Qt : Set E) ≤ V₀ := hQ₀_max Qt hQt_sym h0Qt hQt_Ip
    have hQt_vol : volume.real (Qt : Set E) = It ^ (-(n : ℝ) / p) * V t := by
      change volume.real ((c • Wt : ConvexBody E) : Set E) = It ^ (-(n : ℝ) / p) * V t
      rw [ConvexBody.coe_smul, volumeReal_smul_set hc_pos.le, ← hVt_eq, ← rpow_natCast c]
      congr 1
      dsimp [c]
      rw [← rpow_mul hIt_pos.le]
      congr 1; ring
    rw [hQt_vol] at hvol_le
    -- Raise hvol_le : It ^ (-n/p) * V t ≤ V₀ to power -p/n ( wait: raise to power p/n! )
    have hrpow := rpow_le_rpow
      (mul_nonneg (rpow_nonneg hIt_pos.le _) hVt_pos.le) hvol_le (div_nonneg hp.le hn_pos.le)
    rw [mul_rpow (rpow_nonneg hIt_pos.le _) hVt_pos.le, ← rpow_mul hIt_pos.le,
      show (-(n : ℝ) / p) * (p / (n : ℝ)) = -1 by field_simp [hp.ne', hn_pos.ne']] at hrpow
    -- Now hrpow : It ^ (-1) * V t ^ (p / n) ≤ V₀ ^ (p / n)
    rw [rpow_neg_one] at hrpow
    have hIt_ge : V₀ ^ (-p / (n : ℝ)) ≤ V t ^ (-p / (n : ℝ)) * It := by
      have h1 : V t ^ (p / (n : ℝ)) ≤ It * V₀ ^ (p / (n : ℝ)) :=
        (inv_mul_le_iff₀ hIt_pos).mp hrpow
      have h2 := mul_le_mul_of_nonneg_left h1
        (mul_nonneg (rpow_nonneg hVt_pos.le (-p / (n : ℝ)))
          (rpow_nonneg hV₀_pos.le (-p / (n : ℝ))))
      have hVt_canc : V t ^ (-p / (n : ℝ)) * V t ^ (p / (n : ℝ)) = 1 := by
        rw [← rpow_add hVt_pos, neg_div, neg_add_cancel, rpow_zero]
      have hV₀_canc : V₀ ^ (-p / (n : ℝ)) * V₀ ^ (p / (n : ℝ)) = 1 := by
        rw [← rpow_add hV₀_pos, neg_div, neg_add_cancel, rpow_zero]
      calc V₀ ^ (-p / (n : ℝ))
          = V₀ ^ (-p / (n : ℝ)) * (V t ^ (-p / (n : ℝ)) * V t ^ (p / (n : ℝ))) := by
              rw [hVt_canc, mul_one]
        _ = (V t ^ (-p / (n : ℝ)) * V₀ ^ (-p / (n : ℝ))) * V t ^ (p / (n : ℝ)) := by ring
        _ ≤ (V t ^ (-p / (n : ℝ)) * V₀ ^ (-p / (n : ℝ))) * (It * V₀ ^ (p / (n : ℝ))) := h2
        _ = V t ^ (-p / (n : ℝ)) * It * (V₀ ^ (-p / (n : ℝ)) * V₀ ^ (p / (n : ℝ))) := by ring
        _ = V t ^ (-p / (n : ℝ)) * It := by rw [hV₀_canc, mul_one]
    change V 0 ^ (-p / (n : ℝ)) * J 0 ≤ V t ^ (-p / (n : ℝ)) * J t
    rw [hV0_eq, hJ0_eq, mul_one]
    exact hIt_ge.trans (mul_le_mul_of_nonneg_left hIt_le_Jt (rpow_nonneg hVt_pos.le _))
  have hderiv_zero := hloc_min.hasDerivAt_eq_zero hdΦ
  have hfactor : V₀ ^ (-p / (n : ℝ) - 1) = V₀ ^ (-p / (n : ℝ)) * V₀⁻¹ := by
    rw [sub_eq_add_neg, rpow_add hV₀_pos, rpow_neg_one]
  rw [hfactor] at hderiv_zero
  have hpos_fac : 0 < (p / (n : ℝ)) * V₀ ^ (-p / (n : ℝ)) :=
    mul_pos (div_pos hp hn_pos) (rpow_pos_of_pos hV₀_pos _)
  have hlin : (p / (n : ℝ)) * V₀ ^ (-p / (n : ℝ)) *
      (∫ u, g u * Q₀.innerSupportFun u.1 ^ (p - 1) ∂μ -
        V₀⁻¹ * ∫ u, g u ∂lpSurfaceAreaMeasure 1 Q₀) = 0 := by
    calc (p / (n : ℝ)) * V₀ ^ (-p / (n : ℝ)) *
          (∫ u, g u * Q₀.innerSupportFun u.1 ^ (p - 1) ∂μ -
            V₀⁻¹ * ∫ u, g u ∂lpSurfaceAreaMeasure 1 Q₀)
        = (-p / (n : ℝ) * (V₀ ^ (-p / (n : ℝ)) * V₀⁻¹) *
            ∫ u, g u ∂lpSurfaceAreaMeasure 1 Q₀) * 1 +
          V₀ ^ (-p / (n : ℝ)) * ((n : ℝ)⁻¹ *
            (p * ∫ u, g u * Q₀.innerSupportFun u.1 ^ (p - 1) ∂μ)) := by ring
      _ = 0 := hderiv_zero
  exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left hpos_fac.ne')

/-- **Volume-Scaled Variational Existence Theorem ($0 < p$)**: for every `p > 0` and every even
finite Borel measure `μ` on `sphere (0 : E) 1` (`μ.map Neg.neg = μ`) that is not concentrated on
any great subsphere, there exists an origin-symmetric convex body `Q₀ : ConvexBody E` with
`0 ∈ interior (Q₀ : Set E)` such that
`lpSurfaceAreaMeasure p Q₀ = ENNReal.ofReal (volume.real (Q₀ : Set E)) • μ`. -/
theorem exists_isOriginSymmetric_lpSurfaceAreaMeasure_eq_volumeReal_smul [Nontrivial E]
    {p : ℝ} (hp : 0 < p) {μ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure μ]
    (hμ_even : μ.map Neg.neg = μ)
    (hμ_inner : ∀ v : sphere (0 : E) 1, μ {u : sphere (0 : E) 1 | ⟪u.1, v.1⟫ ≠ 0} ≠ 0) :
    ∃ Q₀ : ConvexBody E, Q₀.IsOriginSymmetric ∧ (0 : E) ∈ interior (Q₀ : Set E) ∧
      lpSurfaceAreaMeasure p Q₀ = ENNReal.ofReal (volume.real (Q₀ : Set E)) • μ := by
  obtain ⟨Q₀, ⟨hQ₀_sym, h0Q₀, hQ₀_Ip⟩, hQ₀_max⟩ :=
    exists_volume_maximizer_normalized hp hμ_inner
  set V₀ := volume.real (Q₀ : Set E)
  have hV₀_pos : 0 < V₀ := volumeReal_pos_of_nonempty_interior ⟨0, h0Q₀⟩
  have : IsFiniteMeasure (lpSurfaceAreaMeasure p Q₀) := isFiniteMeasure_lpSurfaceAreaMeasure p Q₀
  have : IsFiniteMeasure (lpSurfaceAreaMeasure 1 Q₀) := isFiniteMeasure_lpSurfaceAreaMeasure 1 Q₀
  have : IsFiniteMeasure (ENNReal.ofReal V₀ • μ) :=
    ⟨by rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)⟩
  refine ⟨Q₀, hQ₀_sym, h0Q₀, ?_⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φb ↦ ?_
  let φ : sphere (0 : E) 1 → ℝ := φb
  have hφ_cont : Continuous φ := φb.continuous
  let φ_even : sphere (0 : E) 1 → ℝ := fun u ↦ (1 / 2 : ℝ) * (φ u + φ (-u))
  let g : sphere (0 : E) 1 → ℝ := fun u ↦ Q₀.innerSupportFun u.1 ^ (1 - p) * φ_even u
  have hφ_even_cont : Continuous φ_even :=
    continuous_const.mul (hφ_cont.add (hφ_cont.comp continuous_neg))
  have hg_cont : Continuous g :=
    (continuous_innerSupportFun_sphere_rpow_aux Q₀ h0Q₀ (1 - p)).mul hφ_even_cont
  have hg_even : ∀ u : sphere (0 : E) 1, g (-u) = g u := fun u ↦ by
    change Q₀.innerSupportFun (-u).1 ^ (1 - p) * ((1 / 2 : ℝ) * (φ (-u) + φ (- -u))) =
      Q₀.innerSupportFun u.1 ^ (1 - p) * ((1 / 2 : ℝ) * (φ u + φ (-u)))
    rw [coe_neg_sphere, hQ₀_sym.innerSupportFun_neg, neg_neg, add_comm (φ (-u)) (φ u)]
  have hel := euler_lagrange_even_test hp hQ₀_sym h0Q₀ hQ₀_Ip
    (fun Q h1 h2 h3 ↦ hQ₀_max Q ⟨h1, h2, h3⟩) hg_cont hg_even
  have hLHS : ∫ u, g u * Q₀.innerSupportFun u.1 ^ (p - 1) ∂μ = ∫ u, φ u ∂μ := by
    have h1 : (fun u : sphere (0 : E) 1 ↦ g u * Q₀.innerSupportFun u.1 ^ (p - 1)) = φ_even :=
      funext fun u ↦ by
        have hpos := innerSupportFun_pos_of_zero_mem_int Q₀ h0Q₀ u
        dsimp [g]
        rw [mul_right_comm, ← rpow_add hpos, show (1 - p) + (p - 1) = 0 by ring, rpow_zero,
          one_mul]
    rw [h1]
    dsimp [φ_even]
    rw [integral_const_mul, integral_add (f := φ) (g := fun u ↦ φ (-u))
      (integrable_of_continuous_sphere hφ_cont)
      (integrable_of_continuous_sphere (hφ_cont.comp continuous_neg)),
      integral_neg_sphere_of_map_neg_eq hμ_even φ]
    ring
  have hRHS : ∫ u, g u ∂lpSurfaceAreaMeasure 1 Q₀ = ∫ u, φ u ∂lpSurfaceAreaMeasure p Q₀ := by
    rw [integral_lpSurfaceAreaMeasure_eq_integral_one p Q₀ h0Q₀ φ]
    have hS1_even := lpSurfaceAreaMeasure_map_neg_of_isOriginSymmetric 1 hQ₀_sym
    let ψ : sphere (0 : E) 1 → ℝ := fun u ↦ φ u * Q₀.innerSupportFun u.1 ^ (1 - p)
    have hψ_cont : Continuous ψ :=
      hφ_cont.mul (continuous_innerSupportFun_sphere_rpow_aux Q₀ h0Q₀ (1 - p))
    have h1 : (fun u : sphere (0 : E) 1 ↦ g u) =
        fun u ↦ (1 / 2 : ℝ) * (ψ u + ψ (-u)) := funext fun u ↦ by
      change Q₀.innerSupportFun u.1 ^ (1 - p) * ((1 / 2 : ℝ) * (φ u + φ (-u))) =
        (1 / 2 : ℝ) * (φ u * Q₀.innerSupportFun u.1 ^ (1 - p) +
          φ (-u) * Q₀.innerSupportFun (-u).1 ^ (1 - p))
      rw [coe_neg_sphere, hQ₀_sym.innerSupportFun_neg]
      ring
    rw [h1, integral_const_mul, integral_add (f := ψ) (g := fun u ↦ ψ (-u))
      (integrable_of_continuous_sphere hψ_cont)
      (integrable_of_continuous_sphere (hψ_cont.comp continuous_neg)),
      integral_neg_sphere_of_map_neg_eq hS1_even ψ]
    dsimp [ψ]; ring
  rw [hLHS, hRHS] at hel
  change ∫ u, φ u ∂lpSurfaceAreaMeasure p Q₀ = ∫ u, φ u ∂(ENNReal.ofReal V₀ • μ)
  rw [integral_smul_measure, ENNReal.toReal_ofReal hV₀_pos.le, smul_eq_mul, hel,
    mul_inv_cancel_left₀ hV₀_pos.ne']

/-- **Lutwak's Even $L_p$-Minkowski Existence Theorem ($0 < p$, $p \ne \dim_{\mathbb{R}} E$)**:
for every `0 < p` with `p ≠ dim_ℝ E` and every even finite Borel measure `μ` on `sphere (0 : E) 1`
not concentrated on any great subsphere, there exists an origin-symmetric convex body
`K : ConvexBody E` with `0 ∈ interior (K : Set E)` such that `lpSurfaceAreaMeasure p K = μ`. -/
theorem exists_isOriginSymmetric_lpSurfaceAreaMeasure_eq [Nontrivial E]
    {p : ℝ} (hp : 0 < p) (hpn : p ≠ (Module.finrank ℝ E : ℝ))
    {μ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure μ]
    (hμ_even : μ.map Neg.neg = μ)
    (hμ_inner : ∀ v : sphere (0 : E) 1, μ {u : sphere (0 : E) 1 | ⟪u.1, v.1⟫ ≠ 0} ≠ 0) :
    ∃ K : ConvexBody E, K.IsOriginSymmetric ∧ (0 : E) ∈ interior (K : Set E) ∧
      lpSurfaceAreaMeasure p K = μ := by
  set n := Module.finrank ℝ E
  obtain ⟨Q₀, hQ₀_sym, h0Q₀, hQ₀_eq⟩ :=
    exists_isOriginSymmetric_lpSurfaceAreaMeasure_eq_volumeReal_smul hp hμ_even hμ_inner
  set V₀ := volume.real (Q₀ : Set E)
  have hV₀_pos : 0 < V₀ := volumeReal_pos_of_nonempty_interior ⟨0, h0Q₀⟩
  have hnp_ne : (n : ℝ) - p ≠ 0 := sub_ne_zero.mpr hpn.symm
  set c := V₀ ^ (-((n : ℝ) - p)⁻¹)
  have hc_pos : 0 < c := rpow_pos_of_pos hV₀_pos _
  refine ⟨c • Q₀, hQ₀_sym.smul c, zero_mem_interior_smul_convexBody h0Q₀ hc_pos, ?_⟩
  rw [lpSurfaceAreaMeasure_smul p Q₀ hc_pos, hQ₀_eq, smul_smul,
    ← ENNReal.ofReal_mul (rpow_nonneg hc_pos.le _)]
  have hprod : c ^ ((n : ℝ) - p) * V₀ = 1 := by
    dsimp [c]
    rw [← rpow_mul hV₀_pos.le, neg_mul, inv_mul_cancel₀ hnp_ne, rpow_neg_one,
      inv_mul_cancel₀ hV₀_pos.ne']
  rw [hprod, ENNReal.ofReal_one, one_smul]

/-- **Exact Characterization of Even $L_p$-Surface Area Measures ($0 < p$, $p \ne \dim E$)**:
for `0 < p` with `p ≠ dim_ℝ E`, a finite Borel measure `μ` on `sphere (0 : E) 1` equals
`lpSurfaceAreaMeasure p K` for some origin-symmetric convex body `K : ConvexBody E` with
`0 ∈ interior (K : Set E)` if and only if `μ` is even and not concentrated on any great
subsphere. -/
theorem exists_isOriginSymmetric_lpSurfaceAreaMeasure_eq_iff [Nontrivial E]
    {p : ℝ} (hp : 0 < p) (hpn : p ≠ (Module.finrank ℝ E : ℝ))
    (μ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure μ] :
    (∃ K : ConvexBody E, K.IsOriginSymmetric ∧ (0 : E) ∈ interior (K : Set E) ∧
        lpSurfaceAreaMeasure p K = μ) ↔
      μ.map Neg.neg = μ ∧
        ∀ v : sphere (0 : E) 1, μ {u : sphere (0 : E) 1 | ⟪u.1, v.1⟫ ≠ 0} ≠ 0 := by
  refine ⟨?_, fun ⟨heven, hinner⟩ ↦
    exists_isOriginSymmetric_lpSurfaceAreaMeasure_eq hp hpn heven hinner⟩
  rintro ⟨K, hsym, h0, rfl⟩
  exact lpSurfaceAreaMeasure_even_and_inner_ne_zero p hsym h0

/-- **Critical-Exponent Even $L_n$-Minkowski Existence Theorem ($p = \dim_{\mathbb{R}} E$)**:
for every even finite Borel measure `μ` on `sphere (0 : E) 1` not concentrated on any great
subsphere, there exist an origin-symmetric convex body `K : ConvexBody E` with
`0 ∈ interior (K : Set E)` and a constant `c > 0` such that
`lpSurfaceAreaMeasure (Module.finrank ℝ E) K = ENNReal.ofReal c • μ`. -/
theorem exists_isOriginSymmetric_lpSurfaceAreaMeasure_finrank_eq_smul [Nontrivial E]
    {μ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure μ]
    (hμ_even : μ.map Neg.neg = μ)
    (hμ_inner : ∀ v : sphere (0 : E) 1, μ {u : sphere (0 : E) 1 | ⟪u.1, v.1⟫ ≠ 0} ≠ 0) :
    ∃ (K : ConvexBody E) (c : ℝ), K.IsOriginSymmetric ∧ (0 : E) ∈ interior (K : Set E) ∧
      0 < c ∧
      lpSurfaceAreaMeasure (Module.finrank ℝ E : ℝ) K = ENNReal.ofReal c • μ := by
  have hn_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  obtain ⟨Q₀, hQ₀_sym, h0Q₀, hQ₀_eq⟩ :=
    exists_isOriginSymmetric_lpSurfaceAreaMeasure_eq_volumeReal_smul hn_pos hμ_even hμ_inner
  exact ⟨Q₀, volume.real (Q₀ : Set E), hQ₀_sym, h0Q₀,
    volumeReal_pos_of_nonempty_interior ⟨0, h0Q₀⟩, hQ₀_eq⟩

end VariationalExistence

/-! ### Section 4: Even $L_p$-Minkowski uniqueness ($1 \le p$) -/

section EvenUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **Lutwak's Even $L_p$-Minkowski Uniqueness Theorem ($1 \le p$, $p \ne \dim_{\mathbb{R}} E$)**:
if `1 ≤ p`, `p ≠ dim_ℝ E`, and two origin-symmetric convex bodies `K, L : ConvexBody E` with
`0 ∈ interior K` and `0 ∈ interior L` satisfy
`lpSurfaceAreaMeasure p K = lpSurfaceAreaMeasure p L`, then `K = L`. -/
theorem eq_of_isOriginSymmetric_lpSurfaceAreaMeasure_eq [Nontrivial E] {p : ℝ} (hp : 1 ≤ p)
    (hpn : p ≠ (Module.finrank ℝ E : ℝ)) {K L : ConvexBody E}
    (hK_sym : K.IsOriginSymmetric) (hL_sym : L.IsOriginSymmetric)
    (h0K : (0 : E) ∈ interior (K : Set E)) (h0L : (0 : E) ∈ interior (L : Set E))
    (heq : lpSurfaceAreaMeasure p K = lpSurfaceAreaMeasure p L) :
    K = L := by
  rcases lt_or_eq_of_le hp with hp_gt | rfl
  · exact eq_of_lpSurfaceAreaMeasure_eq hp_gt hpn h0K h0L heq
  · set n := Module.finrank ℝ E
    have hn_ge_two : 2 ≤ n := by
      have hn1 : 1 ≤ n := Module.finrank_pos
      have hn_ne : n ≠ 1 := fun h1 ↦ hpn (by simp [n, h1])
      omega
    have hn_sub_ne : n - 2 ≠ 0 ∨ n = 2 := by omega
    have hn_pred_ne : n - 1 ≠ 0 := by omega
    set VK := volume.real (K : Set E)
    set VL := volume.real (L : Set E)
    have hVK_pos : 0 < VK := volumeReal_pos_of_nonempty_interior ⟨0, h0K⟩
    have hVL_pos : 0 < VL := volumeReal_pos_of_nonempty_interior ⟨0, h0L⟩
    have hV1_KL : (n : ℝ)⁻¹ * ∫ u, L.innerSupportFun u.1 ∂lpSurfaceAreaMeasure 1 K = VL := by
      have h := inv_finrank_mul_integral_rpow_lpSurfaceAreaMeasure_self 1 L h0L
      simp only [rpow_one] at h
      simpa [n, VK, VL, heq] using h
    have hV1_LK : (n : ℝ)⁻¹ * ∫ u, K.innerSupportFun u.1 ∂lpSurfaceAreaMeasure 1 L = VK := by
      have h := inv_finrank_mul_integral_rpow_lpSurfaceAreaMeasure_self 1 K h0K
      simp only [rpow_one] at h
      simpa [n, VK, VL, ← heq] using h
    have hineq1 : VK ^ (n - 1) * VL ≤ VL ^ n := by
      have h := classical_minkowski_first_inequality_lpSurfaceAreaMeasure_one K L h0K
      simpa only [show Module.finrank ℝ E = n from rfl, hV1_KL] using h
    have hineq2 : VL ^ (n - 1) * VK ≤ VK ^ n := by
      have h := classical_minkowski_first_inequality_lpSurfaceAreaMeasure_one L K h0L
      simpa only [show Module.finrank ℝ E = n from rfl, hV1_LK] using h
    have hpow_split (x : ℝ) : x ^ n = x ^ (n - 1) * x := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_add, pow_one]
    have hVK_pow_le : VK ^ (n - 1) ≤ VL ^ (n - 1) :=
      le_of_mul_le_mul_right (hineq1.trans_eq (hpow_split VL)) hVL_pos
    have hVL_pow_le : VL ^ (n - 1) ≤ VK ^ (n - 1) :=
      le_of_mul_le_mul_right (hineq2.trans_eq (hpow_split VK)) hVK_pos
    have hVK_eq_VL : VK = VL :=
      (pow_left_inj₀ hVK_pos.le hVL_pos.le hn_pred_ne).mp (le_antisymm hVK_pow_le hVL_pow_le)
    have hcls_eq : VK ^ (n - 1) * VL =
        ((n : ℝ)⁻¹ * ∫ u, L.innerSupportFun u.1 ∂lpSurfaceAreaMeasure 1 K) ^ n := by
      rw [hV1_KL, hVK_eq_VL, ← hpow_split VL]
    have hhom : IsHomotheticSet (K : Set E) (L : Set E) :=
      (classical_minkowski_first_inequality_lpSurfaceAreaMeasure_one_eq_iff h0K ⟨0, h0L⟩).mp hcls_eq
    obtain ⟨c, hc_pos, hKL_smul⟩ := hL_sym.exists_pos_smul_eq_of_isHomotheticSet hK_sym hhom.symm
    have hc_pow : c ^ n = 1 := by
      have hV : VL = c ^ n * VK := by
        change volume.real (L : Set E) = c ^ n * VK
        rw [hKL_smul, ConvexBody.coe_smul, volumeReal_smul_set hc_pos.le]
      nlinarith [hVK_eq_VL, hVK_pos]
    have hc1 : c = 1 := (pow_left_inj₀ hc_pos.le zero_le_one Module.finrank_pos.ne').mp
      (by simpa using hc_pow)
    rw [hKL_smul, hc1, one_smul]

/-- **Lutwak's Even $L_p$-Minkowski Existence and Uniqueness Theorem (`ExistsUnique`, $1 \le p$,
$p \ne \dim_{\mathbb{R}} E$)**: for every `1 ≤ p` with `p ≠ dim_ℝ E` and every even finite Borel
measure `μ` on `sphere (0 : E) 1` not concentrated on any great subsphere, there exists a unique
origin-symmetric convex body `K : ConvexBody E` containing `0` in its interior such that
`lpSurfaceAreaMeasure p K = μ`. -/
theorem existsUnique_isOriginSymmetric_lpSurfaceAreaMeasure_eq [Nontrivial E]
    {p : ℝ} (hp : 1 ≤ p) (hpn : p ≠ (Module.finrank ℝ E : ℝ))
    {μ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure μ]
    (hμ_even : μ.map Neg.neg = μ)
    (hμ_inner : ∀ v : sphere (0 : E) 1, μ {u : sphere (0 : E) 1 | ⟪u.1, v.1⟫ ≠ 0} ≠ 0) :
    ∃! K : ConvexBody E, K.IsOriginSymmetric ∧ (0 : E) ∈ interior (K : Set E) ∧
      lpSurfaceAreaMeasure p K = μ := by
  obtain ⟨K, hK_sym, h0K, hK_eq⟩ :=
    exists_isOriginSymmetric_lpSurfaceAreaMeasure_eq (zero_lt_one.trans_le hp) hpn hμ_even hμ_inner
  refine ⟨K, ⟨hK_sym, h0K, hK_eq⟩, fun L ⟨hL_sym, h0L, hL_eq⟩ ↦ ?_⟩
  exact eq_of_isOriginSymmetric_lpSurfaceAreaMeasure_eq hp hpn hL_sym hK_sym h0L h0K
    (hL_eq.trans hK_eq.symm)

/-- **Critical-Exponent Even $L_n$-Minkowski Dilation Uniqueness
(All $\dim_{\mathbb{R}} E \ge 1$)**: for any nontrivial finite-dimensional real inner product
space `E` (including `dim_ℝ E = 1`), if two origin-symmetric convex bodies `K, L : ConvexBody E`
containing `0` in their interiors satisfy
`lpSurfaceAreaMeasure (dim_ℝ E) K = lpSurfaceAreaMeasure (dim_ℝ E) L`, then `L = c • K` for some
`c > 0`. -/
theorem exists_pos_smul_eq_of_isOriginSymmetric_lpSurfaceAreaMeasure_finrank_eq [Nontrivial E]
    {K L : ConvexBody E} (hK_sym : K.IsOriginSymmetric) (hL_sym : L.IsOriginSymmetric)
    (h0K : (0 : E) ∈ interior (K : Set E)) (h0L : (0 : E) ∈ interior (L : Set E))
    (heq : lpSurfaceAreaMeasure (Module.finrank ℝ E : ℝ) K =
      lpSurfaceAreaMeasure (Module.finrank ℝ E : ℝ) L) :
    ∃ c : ℝ, 0 < c ∧ L = c • K := by
  set n := Module.finrank ℝ E
  have hn_pos : 1 ≤ n := Module.finrank_pos
  by_cases hn_gt : 1 < n
  · exact exists_pos_smul_eq_of_lpSurfaceAreaMeasure_finrank_eq hn_gt h0K h0L heq
  · have hn1 : n = 1 := by omega
    have hcls_eq : volume.real (K : Set E) ^ (n - 1) * volume.real (L : Set E) =
        ((n : ℝ)⁻¹ * ∫ u, L.innerSupportFun u.1 ∂lpSurfaceAreaMeasure 1 K) ^ n := by
      have hV1 : (n : ℝ)⁻¹ * ∫ u, L.innerSupportFun u.1 ∂lpSurfaceAreaMeasure 1 K =
          volume.real (L : Set E) := by
        have h := inv_finrank_mul_integral_rpow_lpSurfaceAreaMeasure_self 1 L h0L
        simp only [rpow_one] at h
        have heq1 : lpSurfaceAreaMeasure 1 K = lpSurfaceAreaMeasure 1 L := by
          simpa [n, hn1] using heq
        simpa only [show Module.finrank ℝ E = n from rfl, heq1] using h
      rw [hV1, hn1, Nat.sub_self, pow_zero, one_mul, pow_one]
    have hhom : IsHomotheticSet (K : Set E) (L : Set E) :=
      (classical_minkowski_first_inequality_lpSurfaceAreaMeasure_one_eq_iff h0K ⟨0, h0L⟩).mp hcls_eq
    exact hL_sym.exists_pos_smul_eq_of_isHomotheticSet hK_sym hhom.symm

/-- **Exact Characterization of Equality of Critical-Exponent $L_n$-Surface Area Measures for
Origin-Symmetric Bodies (All $\dim_{\mathbb{R}} E \ge 1$)**: for origin-symmetric convex bodies
`K, L : ConvexBody E` with `0 ∈ interior K` and `0 ∈ interior L`,
`lpSurfaceAreaMeasure (dim_ℝ E) K = lpSurfaceAreaMeasure (dim_ℝ E) L` holds iff `L = c • K` for
some `c > 0`. -/
theorem lpSurfaceAreaMeasure_finrank_eq_iff_of_isOriginSymmetric [Nontrivial E]
    {K L : ConvexBody E} (hK_sym : K.IsOriginSymmetric) (hL_sym : L.IsOriginSymmetric)
    (h0K : (0 : E) ∈ interior (K : Set E)) (h0L : (0 : E) ∈ interior (L : Set E)) :
    lpSurfaceAreaMeasure (Module.finrank ℝ E : ℝ) K =
        lpSurfaceAreaMeasure (Module.finrank ℝ E : ℝ) L ↔
      ∃ c : ℝ, 0 < c ∧ L = c • K := by
  refine ⟨exists_pos_smul_eq_of_isOriginSymmetric_lpSurfaceAreaMeasure_finrank_eq
    hK_sym hL_sym h0K h0L, ?_⟩
  rintro ⟨c, hc, rfl⟩
  rw [lpSurfaceAreaMeasure_smul _ K hc, sub_self, rpow_zero, ENNReal.ofReal_one, one_smul]

end EvenUniqueness

/-! ### Section 5: Concrete planar witnesses and sharpness on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarWitnesses

private lemma zero_mem_interior_unitBall_finTwo :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
      interior (ConvexBody.unitBall 2 : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [ConvexBody.coe_unitBall, interior_closedBall _ one_ne_zero]
  exact mem_ball_self zero_lt_one

/-- **Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` (`p = 3`)**: the spherical Lebesgue
measure `(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere` satisfies all hypotheses of
Lutwak's even $L_p$-Minkowski theorem at `p = 3 ≠ 2`, and its unique realizing origin-symmetric
convex body is `ConvexBody.unitBall 2`. -/
theorem existsUnique_isOriginSymmetric_lpSurfaceAreaMeasure_three_toSphere_finTwo :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let σ := (volume : Measure E2).toSphere
    (σ.map Neg.neg = σ ∧ ∀ v : sphere (0 : E2) 1, σ {u | ⟪u.1, v.1⟫ ≠ 0} ≠ 0) ∧
      (∃! K : ConvexBody E2, K.IsOriginSymmetric ∧ (0 : E2) ∈ interior (K : Set E2) ∧
        lpSurfaceAreaMeasure 3 K = σ) ∧
      lpSurfaceAreaMeasure 3 (ConvexBody.unitBall 2) = σ := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let σ := (volume : Measure E2).toSphere
  have hB_sym : (ConvexBody.unitBall 2).IsOriginSymmetric := by
    rw [ConvexBody.unitBall_def]
    exact ConvexBody.isOriginSymmetric_closedBall_zero zero_le_one
  have hB_eq : lpSurfaceAreaMeasure 3 (ConvexBody.unitBall 2) = σ :=
    lpSurfaceAreaMeasure_unitBall_finTwo 3
  have hnec : σ.map Neg.neg = σ ∧ ∀ v : sphere (0 : E2) 1, σ {u | ⟪u.1, v.1⟫ ≠ 0} ≠ 0 := by
    rw [← hB_eq]
    exact lpSurfaceAreaMeasure_even_and_inner_ne_zero 3 hB_sym zero_mem_interior_unitBall_finTwo
  have hpn : (3 : ℝ) ≠ (Module.finrank ℝ E2 : ℝ) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have : IsFiniteMeasure σ := by
    rw [← hB_eq]; exact isFiniteMeasure_lpSurfaceAreaMeasure 3 (ConvexBody.unitBall 2)
  exact ⟨hnec, existsUnique_isOriginSymmetric_lpSurfaceAreaMeasure_eq (by norm_num : (1 : ℝ) ≤ 3)
    hpn hnec.1 hnec.2, hB_eq⟩

/-- **Sharpness of Great-Subsphere Non-Concentration on `EuclideanSpace ℝ (Fin 2)`**:
for `e₀ = (1, 0) ∈ S¹`, the antipodal Dirac sum `μ = dirac e₀ + dirac (-e₀)` is a nonzero even
finite Borel measure on `S¹`, yet for every `p : ℝ` there is no convex body `K` with
`0 ∈ interior K` satisfying `lpSurfaceAreaMeasure p K = μ` because `μ` concentrates on the line
spanned by `e₀` (orthogonal to `e₁ = (0, 1)`). -/
theorem not_exists_lpSurfaceAreaMeasure_eq_antipodal_dirac_finTwo (p : ℝ) :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let e₀ : sphere (0 : E2) 1 := ⟨EuclideanSpace.single 0 1, by
      rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
    let μ : Measure (sphere (0 : E2) 1) := Measure.dirac e₀ + Measure.dirac (-e₀)
    IsFiniteMeasure μ ∧ μ ≠ 0 ∧ μ.map Neg.neg = μ ∧
      ¬ ∃ K : ConvexBody E2, (0 : E2) ∈ interior (K : Set E2) ∧ lpSurfaceAreaMeasure p K = μ := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let e₀ : sphere (0 : E2) 1 := ⟨EuclideanSpace.single 0 1, by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
  let e₁ : sphere (0 : E2) 1 := ⟨EuclideanSpace.single 1 1, by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
  let μ : Measure (sphere (0 : E2) 1) := Measure.dirac e₀ + Measure.dirac (-e₀)
  have hfin : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hne : μ ≠ 0 := by
    intro h0
    have h1 : μ univ = 0 := by rw [h0]; simp
    dsimp [μ] at h1
    simp at h1
  have heven : μ.map Neg.neg = μ := by
    dsimp [μ]
    rw [Measure.map_add _ _ measurable_neg, Measure.map_dirac' measurable_neg,
      Measure.map_dirac' measurable_neg, neg_neg, add_comm]
  refine ⟨hfin, hne, heven, ?_⟩
  rintro ⟨K, h0K, hK_eq⟩
  have hpos := lpSurfaceAreaMeasure_inner_ne_zero_ne_zero p h0K e₁
  rw [hK_eq] at hpos
  refine hpos ?_
  let s : Set (sphere (0 : E2) 1) := {u | ⟪u.1, e₁.1⟫ ≠ 0}
  have hs_meas : MeasurableSet s :=
    (isOpen_ne_fun (continuous_subtype_val.inner continuous_const) continuous_const).measurableSet
  have horth : ⟪(EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : E2),
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : E2)⟫ = 0 := by
    rw [EuclideanSpace.inner_single_left]; simp
  have he₀_not : e₀ ∉ s := fun h ↦ h horth
  have hne₀_not : -e₀ ∉ s := fun h ↦ h (by
    change ⟪-e₀.1, e₁.1⟫ = 0
    rw [inner_neg_left, horth, neg_zero])
  dsimp [μ]
  rw [add_apply, Measure.dirac_apply' _ hs_meas, Measure.dirac_apply' _ hs_meas,
    indicator_of_notMem he₀_not, indicator_of_notMem hne₀_not, add_zero]

end PlanarWitnesses

end Convex

end
