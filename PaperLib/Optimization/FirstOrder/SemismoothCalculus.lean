module

public import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Multifunction-Relative Semismoothness, Shapiro's Lemma, and Piecewise-Affine Maps

Core theory of multifunction-relative semismoothness and strong semismoothness on real normed
spaces (Qi–Sun, Sun–Sun, Zhao–Sun–Toh): compact upper-semicontinuous generalized-Jacobian
multifunctions (`IsCompactUSCAt`), right directional derivatives (`HasRightDirDerivAt`), Shapiro's
finite-dimensional Bouligand approximation lemma, algebraic / affine-composition / finite `PiLp 2`
block-diagonal closure laws, and finite closed-cover piecewise-affine strong semismoothness.

## Main declarations

- `Optimization.IsCompactUSCAt`, `Optimization.isCompactUSCAt_def`,
  `Optimization.isCompactUSCAt_iff`, `Optimization.isCompactUSCAt_of_closed_graph`,
  `Optimization.isCompactUSCAt_clarkeJacobian`: compact upper-semicontinuous multifunctions and
  compactness/USC of `VariationalAnalysis.clarkeJacobian`.
- `Optimization.HasRightDirDerivAt`, `Optimization.hasRightDirDerivAt_def`,
  `Optimization.hasRightDirDerivAt_iff`, `Optimization.HasRightDirDerivAt.eventually_norm_sub_le`:
  right directional differentiability, Lipschitzness, and Shapiro's lemma.
- `Optimization.IsSemismoothWrtAt`, `Optimization.IsStronglySemismoothWrtAt`,
  `Optimization.isStronglySemismoothWrtAt_affine`, `Optimization.IsStronglySemismoothWrtAt.add`,
  `Optimization.IsStronglySemismoothWrtAt.smul`, `Optimization.IsStronglySemismoothWrtAt.sub`,
  `Optimization.IsStronglySemismoothWrtAt.id_sub`,
  `Optimization.IsStronglySemismoothWrtAt.comp_affine`: semismoothness definitions and calculus.
- `Optimization.piLpBlockDiagCLM`, `Optimization.blockDiagSet`,
  `Optimization.isStronglySemismoothWrtAt_blockDiag`: finite `PiLp 2` block-diagonal products.
- `Optimization.lipschitzWith_of_piecewiseAffine`, `Optimization.isCompactUSCAt_piecewiseAffine`,
  `Optimization.isStronglySemismoothWrtAt_of_piecewiseAffine`,
  `Optimization.clarkeJacobian_subset_piecewiseAffine`,
  `Optimization.hasRightDirDerivAt_of_piecewiseAffine_convex`,
  `Optimization.isStronglySemismoothWrtAt_piecewiseAffine_convex`,
  `Optimization.isStronglySemismoothWrtAt_clarkeJacobian_of_piecewiseAffine_convex`:
  piecewise-affine strong semismoothness wrt active-piece and Clarke generalized Jacobians.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise

namespace Optimization

/-! ### Section 1: Multifunction-Relative Semismoothness and Shapiro's Lemma -/

section SemismoothCore

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Upper semicontinuity with compact values of a continuous-linear-map multifunction `𝓜` at `x`:
`𝓜 x` is compact, and for every `ε > 0`, near `x`, `𝓜 y` is nonempty and contained in the open
`ε`-neighborhood of `𝓜 x`. -/
def IsCompactUSCAt (𝓜 : E → Set (E →L[ℝ] F)) (x : E) : Prop :=
  IsCompact (𝓜 x) ∧
    ∀ ε > 0, ∀ᶠ y in 𝓝 x, (𝓜 y).Nonempty ∧ ∀ M ∈ 𝓜 y, ∃ M₀ ∈ 𝓜 x, ‖M - M₀‖ < ε

/-- Definitional unfolding of `IsCompactUSCAt`. -/
theorem isCompactUSCAt_def (𝓜 : E → Set (E →L[ℝ] F)) (x : E) :
    IsCompactUSCAt 𝓜 x = (IsCompact (𝓜 x) ∧
      ∀ ε > 0, ∀ᶠ y in 𝓝 x, (𝓜 y).Nonempty ∧ ∀ M ∈ 𝓜 y, ∃ M₀ ∈ 𝓜 x, ‖M - M₀‖ < ε) := rfl

@[simp, grind =]
theorem isCompactUSCAt_iff {𝓜 : E → Set (E →L[ℝ] F)} {x : E} :
    IsCompactUSCAt 𝓜 x ↔ IsCompact (𝓜 x) ∧
      ∀ ε > 0, ∀ᶠ y in 𝓝 x, (𝓜 y).Nonempty ∧ ∀ M ∈ 𝓜 y, ∃ M₀ ∈ 𝓜 x, ‖M - M₀‖ < ε := Iff.rfl

theorem IsCompactUSCAt.isCompact {𝓜 : E → Set (E →L[ℝ] F)} {x : E} (h : IsCompactUSCAt 𝓜 x) :
    IsCompact (𝓜 x) := h.1

theorem IsCompactUSCAt.nonempty {𝓜 : E → Set (E →L[ℝ] F)} {x : E} (h : IsCompactUSCAt 𝓜 x) :
    (𝓜 x).Nonempty := (h.2 1 zero_lt_one).self_of_nhds.1

theorem IsCompactUSCAt.eventually_nonempty {𝓜 : E → Set (E →L[ℝ] F)} {x : E}
    (h : IsCompactUSCAt 𝓜 x) : ∀ᶠ y in 𝓝 x, (𝓜 y).Nonempty :=
  (h.2 1 zero_lt_one).mono fun _ hy ↦ hy.1

/-- A compact-USC multifunction is locally uniformly operator-norm bounded near `x`. -/
theorem IsCompactUSCAt.exists_bound {𝓜 : E → Set (E →L[ℝ] F)} {x : E} (h : IsCompactUSCAt 𝓜 x) :
    ∃ B ≥ 0, ∀ᶠ y in 𝓝 x, ∀ M ∈ 𝓜 y, ‖M‖ ≤ B := by
  obtain ⟨R, hR⟩ := h.isCompact.isBounded.subset_closedBall (0 : E →L[ℝ] F)
  refine ⟨max R 0 + 1, by positivity, (h.2 1 zero_lt_one).mono fun y hy M hM ↦ ?_⟩
  obtain ⟨M₀, hM₀, hlt⟩ := hy.2 M hM
  have hM₀_le : ‖M₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hM₀
  calc ‖M‖ = ‖(M - M₀) + M₀‖ := by abel_nf
    _ ≤ ‖M - M₀‖ + ‖M₀‖ := norm_add_le _ _
    _ ≤ 1 + max R 0 := add_le_add hlt.le (hM₀_le.trans (le_max_left R 0))
    _ = max R 0 + 1 := add_comm _ _

/-- In finite dimensions, local nonemptiness, local uniform boundedness, and sequential closed
graph at `x` imply `IsCompactUSCAt`. -/
theorem isCompactUSCAt_of_closed_graph [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {𝓜 : E → Set (E →L[ℝ] F)} {x : E} (hne : ∀ᶠ y in 𝓝 x, (𝓜 y).Nonempty)
    {B : ℝ} (hbd : ∀ᶠ y in 𝓝 x, ∀ M ∈ 𝓜 y, ‖M‖ ≤ B)
    (hcg : ∀ (z : ℕ → E) (Ms : ℕ → E →L[ℝ] F) (M : E →L[ℝ] F),
      Tendsto z atTop (𝓝 x) → (∀ n, Ms n ∈ 𝓜 (z n)) → Tendsto Ms atTop (𝓝 M) → M ∈ 𝓜 x) :
    IsCompactUSCAt 𝓜 x := by
  have hcpt : IsCompact (𝓜 x) := (isCompact_closedBall (0 : E →L[ℝ] F) B).of_isClosed_subset
    (isSeqClosed_iff_isClosed.1 fun _ _ hMs hM ↦ hcg _ _ _ tendsto_const_nhds hMs hM)
    fun M hM ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hbd.self_of_nhds M hM
  refine ⟨hcpt, fun ε hε ↦ hne.and ?_⟩
  by_contra hnot; obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.1 hbd
  have hfail (n : ℕ) : ∃ y ∈ Metric.ball x (min r₀ ((n + 1 : ℝ)⁻¹)),
      ∃ M ∈ 𝓜 y, ∀ M₀ ∈ 𝓜 x, ε ≤ ‖M - M₀‖ := by
    by_contra hall; push Not at hall
    exact hnot (Filter.mem_of_superset (Metric.ball_mem_nhds x (lt_min hr₀ (by positivity))) hall)
  choose z hz Ms hMs hdist using hfail
  have hz_tend : Tendsto z atTop (𝓝 x) := Metric.tendsto_atTop.2 fun δ hδ ↦ by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn ↦ (Metric.mem_ball.1 (hz n)).trans_le ((min_le_right _ _).trans ?_)⟩
    have hle : ((N : ℝ) + 1) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
    exact (inv_anti₀ (by positivity) hle).trans (by simpa [one_div] using hN.le)
  obtain ⟨M₀, _, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : E →L[ℝ] F) B).tendsto_subseq fun n ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      hball₀ ((Metric.mem_ball.1 (hz n)).trans_le (min_le_left _ _)) (Ms n) (hMs n)
  have hM₀_mem : M₀ ∈ 𝓜 x :=
    hcg (z ∘ φ) (Ms ∘ φ) M₀ (hz_tend.comp hφ.tendsto_atTop) (fun k ↦ hMs (φ k)) hlim
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.1 hlim ε hε
  exact (hdist (φ k) M₀ hM₀_mem).not_gt (by simpa [dist_eq_norm] using hk k le_rfl)

/-- In finite dimensions, `VariationalAnalysis.clarkeJacobian G` is compact and upper
semicontinuous at any point where `G` is locally Lipschitz. -/
theorem isCompactUSCAt_clarkeJacobian [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {G : E → F} {K : ℝ≥0} {U : Set E} {x : E} (hU : U ∈ 𝓝 x) (hG : LipschitzOnWith K G U) :
    IsCompactUSCAt (VariationalAnalysis.clarkeJacobian G) x :=
  isCompactUSCAt_of_closed_graph
    (Filter.mem_of_superset (interior_mem_nhds.2 hU) fun _ hy ↦
      VariationalAnalysis.nonempty_clarkeJacobian
        (Filter.mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset) hG)
    (B := (K : ℝ))
    (Filter.mem_of_superset (interior_mem_nhds.2 hU) fun _ hy _ hM ↦
      VariationalAnalysis.norm_le_of_mem_clarkeJacobian
        (Filter.mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset) hG hM)
    (fun _ _ _ hz hMs hM ↦ VariationalAnalysis.mem_clarkeJacobian_of_tendsto hU hG hz hMs hM)

/-- Right directional differentiability of `G : E → F` at `x` with directional derivative `D`:
for every `v : E`, `t⁻¹ • (G (x + t • v) - G x) → D v` as `t → 0⁺`. -/
def HasRightDirDerivAt (G : E → F) (D : E → F) (x : E) : Prop :=
  ∀ v : E, Tendsto (fun t : ℝ ↦ t⁻¹ • (G (x + t • v) - G x)) (𝓝[>] (0 : ℝ)) (𝓝 (D v))

/-- Definitional unfolding of `HasRightDirDerivAt`. -/
theorem hasRightDirDerivAt_def (G : E → F) (D : E → F) (x : E) :
    HasRightDirDerivAt G D x =
      ∀ v : E, Tendsto (fun t : ℝ ↦ t⁻¹ • (G (x + t • v) - G x)) (𝓝[>] (0 : ℝ)) (𝓝 (D v)) := rfl

@[simp, grind =]
theorem hasRightDirDerivAt_iff {G : E → F} {D : E → F} {x : E} :
    HasRightDirDerivAt G D x ↔
      ∀ v : E, Tendsto (fun t : ℝ ↦ t⁻¹ • (G (x + t • v) - G x)) (𝓝[>] (0 : ℝ)) (𝓝 (D v)) :=
  Iff.rfl

theorem HasRightDirDerivAt.unique {G : E → F} {D₁ D₂ : E → F} {x : E}
    (h₁ : HasRightDirDerivAt G D₁ x) (h₂ : HasRightDirDerivAt G D₂ x) : D₁ = D₂ :=
  funext fun v ↦ tendsto_nhds_unique (h₁ v) (h₂ v)

theorem HasRightDirDerivAt.map_zero {G : E → F} {D : E → F} {x : E}
    (h : HasRightDirDerivAt G D x) : D 0 = 0 :=
  tendsto_nhds_unique (h 0) (by simp)

theorem HasRightDirDerivAt.map_smul_nonneg {G : E → F} {D : E → F} {x : E}
    (h : HasRightDirDerivAt G D x) {c : ℝ} (hc : 0 ≤ c) (v : E) : D (c • v) = c • D v := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp [h.map_zero]
  · have ht : Tendsto (fun t : ℝ ↦ t * c) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.2 ⟨by
          simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).mono_left
            nhdsWithin_le_nhds).mul_const c,
        eventually_nhdsWithin_of_forall fun t ht ↦ mul_pos ht hcpos⟩
    have hcomp := ((h v).comp ht).const_smul c
    refine tendsto_nhds_unique (h (c • v)) (hcomp.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
    simp only [Function.comp_def, smul_smul]
    congr 1
    · field_simp [hcpos.ne', ht0.ne']

/-- If `G` is locally `K`-Lipschitz at `x`, then its right directional derivative `D` is globally
`K`-Lipschitz. -/
theorem HasRightDirDerivAt.lipschitzWith {G : E → F} {D : E → F} {K : ℝ≥0} {U : Set E} {x : E}
    (hU : U ∈ 𝓝 x) (hG : LipschitzOnWith K G U) (hD : HasRightDirDerivAt G D x) :
    LipschitzWith K D := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun t : ℝ ↦ x + t • u) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (ht0.smul_const u)
  have hv : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (ht0.smul_const v)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      dist (t⁻¹ • (G (x + t • u) - G x)) (t⁻¹ • (G (x + t • v) - G x)) ≤ K * dist u v := by
    filter_upwards [self_mem_nhdsWithin, hu.eventually hU, hv.eventually hU] with t ht htu htv
    rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.2 ht.le), ← dist_eq_norm]
    have hlip := (lipschitzOnWith_iff_dist_le_mul.1 hG) _ htu _ htv
    have hd : dist (x + t • u) (x + t • v) = t * dist u v := by
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.le,
        dist_eq_norm]
    rw [hd] at hlip
    calc t⁻¹ * dist (G (x + t • u)) (G (x + t • v))
        ≤ t⁻¹ * (K * (t * dist u v)) := mul_le_mul_of_nonneg_left hlip (inv_nonneg.2 ht.le)
      _ = K * dist u v := by field_simp [ht.ne']
  exact le_of_tendsto ((hD u).dist (hD v)) hev

/-- **Shapiro's Lemma**: in finite dimensions, the right directional derivative of a locally
Lipschitz map is a Fréchet-directional (Bouligand) approximation. -/
theorem HasRightDirDerivAt.eventually_norm_sub_le [FiniteDimensional ℝ E] {G : E → F} {D : E → F}
    {K : ℝ≥0} {U : Set E} {x : E} (hU : U ∈ 𝓝 x) (hG : LipschitzOnWith K G U)
    (hD : HasRightDirDerivAt G D x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝 (0 : E), ‖G (x + h) - G x - D h‖ ≤ ε * ‖h‖ := by
  by_contra hnot
  have hDlip := hD.lipschitzWith hU hG
  have hfail (n : ℕ) : ∃ h ∈ Metric.ball (0 : E) ((n + 1 : ℝ)⁻¹),
      ε * ‖h‖ < ‖G (x + h) - G x - D h‖ := by
    by_contra hall; push Not at hall
    exact hnot (Filter.mem_of_superset (Metric.ball_mem_nhds 0 (by positivity)) hall)
  choose h hh hgt using hfail
  have hne (n : ℕ) : h n ≠ 0 := by
    intro h0; have := hgt n; simp [h0, hD.map_zero] at this
  have htn_pos (n : ℕ) : 0 < ‖h n‖ := norm_pos_iff.2 (hne n)
  let u (n : ℕ) : E := (‖h n‖)⁻¹ • h n
  have hu_mem (n : ℕ) : u n ∈ Metric.sphere (0 : E) 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ (htn_pos n).ne']
  obtain ⟨u₀, _, φ, hφ, hu_lim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hu_mem
  have h_tend : Tendsto (fun k ↦ h (φ k)) atTop (𝓝 (0 : E)) :=
    Metric.tendsto_atTop.2 fun δ hδ ↦ by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine ⟨N, fun k hk ↦ (Metric.mem_ball.1 (hh (φ k))).trans_le ?_⟩
      have hle : ((N : ℝ) + 1) ≤ (φ k : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (hk.trans (hφ.id_le k)) 1
      exact (inv_anti₀ (by positivity) hle).trans (by simpa [one_div] using hN.le)
  have ht_tend : Tendsto (fun k ↦ ‖h (φ k)‖) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using h_tend.norm, .of_forall fun k ↦ htn_pos (φ k)⟩
  have hdir := ((hD u₀).comp ht_tend).eventually (Metric.ball_mem_nhds (D u₀) (half_pos hε))
  have hx1 : ∀ᶠ k in atTop, x + h (φ k) ∈ U :=
    (by simpa using (tendsto_const_nhds (x := x)).add h_tend : Tendsto _ _ (𝓝 x)).eventually hU
  have ht_nhds : Tendsto (fun k ↦ ‖h (φ k)‖) atTop (𝓝 (0 : ℝ)) :=
    ht_tend.mono_right nhdsWithin_le_nhds
  have hx2 : ∀ᶠ k in atTop, x + ‖h (φ k)‖ • u₀ ∈ U :=
    (by simpa using (tendsto_const_nhds (x := x)).add (ht_nhds.smul_const u₀) :
      Tendsto _ _ (𝓝 x)).eventually hU
  have hu_close : ∀ᶠ k in atTop, (2 * (K : ℝ)) * ‖u (φ k) - u₀‖ < ε / 2 := by
    have h0 : Tendsto (fun k ↦ (2 * (K : ℝ)) * ‖u (φ k) - u₀‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 2 * (K : ℝ))).mul
        (tendsto_iff_norm_sub_tendsto_zero.1 hu_lim)
    exact h0.eventually (Iio_mem_nhds (half_pos hε))
  obtain ⟨k, hdir_k, hx1_k, hx2_k, hu_k⟩ := (hdir.and (hx1.and (hx2.and hu_close))).exists
  set t := ‖h (φ k)‖
  have ht0 : 0 < t := htn_pos (φ k)
  have hdecomp : h (φ k) = t • u (φ k) := by
    simp [u, t, smul_smul, mul_inv_cancel₀ ht0.ne']
  have h1 : ‖G (x + h (φ k)) - G (x + t • u₀)‖ ≤ K * t * ‖u (φ k) - u₀‖ := by
    have hl := (lipschitzOnWith_iff_dist_le_mul.1 hG) _ hx1_k _ hx2_k
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, hdecomp, ← smul_sub, norm_smul,
      Real.norm_of_nonneg ht0.le] at hl
    rw [← hdecomp] at hl
    linarith
  have h2 : ‖G (x + t • u₀) - G x - t • D u₀‖ < (ε / 2) * t := by
    have hb : ‖t⁻¹ • (G (x + t • u₀) - G x) - D u₀‖ < ε / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hdir_k
    have hsm : G (x + t • u₀) - G x - t • D u₀ =
        t • (t⁻¹ • (G (x + t • u₀) - G x) - D u₀) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
    rw [hsm, norm_smul, Real.norm_of_nonneg ht0.le]
    nlinarith
  have h3 : ‖t • D u₀ - D (h (φ k))‖ ≤ K * t * ‖u (φ k) - u₀‖ := by
    rw [hdecomp, hD.map_smul_nonneg ht0.le, ← smul_sub, norm_smul, Real.norm_of_nonneg ht0.le,
      norm_sub_rev]
    have hl := lipschitzWith_iff_dist_le_mul.1 hDlip (u (φ k)) u₀
    rw [dist_eq_norm, dist_eq_norm] at hl
    nlinarith
  have htri : ‖G (x + h (φ k)) - G x - D (h (φ k))‖ ≤
      ‖G (x + h (φ k)) - G (x + t • u₀)‖ + ‖G (x + t • u₀) - G x - t • D u₀‖ +
        ‖t • D u₀ - D (h (φ k))‖ := by
    calc ‖G (x + h (φ k)) - G x - D (h (φ k))‖
        = ‖(G (x + h (φ k)) - G (x + t • u₀)) +
            ((G (x + t • u₀) - G x - t • D u₀) + (t • D u₀ - D (h (φ k))))‖ := by abel_nf
      _ ≤ ‖G (x + h (φ k)) - G (x + t • u₀)‖ +
            ‖(G (x + t • u₀) - G x - t • D u₀) + (t • D u₀ - D (h (φ k)))‖ := norm_add_le _ _
      _ ≤ _ := by linarith [norm_add_le (G (x + t • u₀) - G x - t • D u₀) (t • D u₀ - D (h (φ k)))]
  have hlt := hgt (φ k)
  change ε * t < ‖G (x + h (φ k)) - G x - D (h (φ k))‖ at hlt
  have hmul : (2 * (K : ℝ)) * t * ‖u (φ k) - u₀‖ < (ε / 2) * t := by nlinarith
  linarith

theorem _root_.HasFDerivAt.hasRightDirDerivAt {G : E → F} {L : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt G L x) : HasRightDirDerivAt G L x := by
  intro v
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hc : HasDerivAt (fun t : ℝ ↦ G (x + t • v)) (L v) 0 :=
    (by simpa using h : HasFDerivAt G L (x + (0 : ℝ) • v)).comp_hasDerivAt 0 hline
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hc).mono_left
    (nhdsWithin_mono 0 (s := Ioi 0) (t := {0}ᶜ) fun _ ht ↦ ne_of_gt ht)
  exact hslope.congr fun t ↦ by simp [slope_def_module]

/-- Semismoothness of `G : E → F` at `x` with respect to a multifunction `𝓜`:
local Lipschitz continuity, compact-USC `𝓜` at `x`, right directional differentiability at `x`,
and `o(‖h‖)` generalized Jacobian approximation. -/
def IsSemismoothWrtAt (G : E → F) (𝓜 : E → Set (E →L[ℝ] F)) (x : E) : Prop :=
  (∃ (K : ℝ≥0) (U : Set E), U ∈ 𝓝 x ∧ LipschitzOnWith K G U) ∧
    IsCompactUSCAt 𝓜 x ∧
    (∃ D, HasRightDirDerivAt G D x) ∧
    ∀ ε > 0, ∀ᶠ h in 𝓝 (0 : E), ∀ M ∈ 𝓜 (x + h), ‖G (x + h) - G x - M h‖ ≤ ε * ‖h‖

/-- Definitional unfolding of `IsSemismoothWrtAt`. -/
theorem isSemismoothWrtAt_def (G : E → F) (𝓜 : E → Set (E →L[ℝ] F)) (x : E) :
    IsSemismoothWrtAt G 𝓜 x =
      ((∃ (K : ℝ≥0) (U : Set E), U ∈ 𝓝 x ∧ LipschitzOnWith K G U) ∧
        IsCompactUSCAt 𝓜 x ∧ (∃ D, HasRightDirDerivAt G D x) ∧
        ∀ ε > 0, ∀ᶠ h in 𝓝 (0 : E), ∀ M ∈ 𝓜 (x + h), ‖G (x + h) - G x - M h‖ ≤ ε * ‖h‖) := rfl

@[simp, grind =]
theorem isSemismoothWrtAt_iff {G : E → F} {𝓜 : E → Set (E →L[ℝ] F)} {x : E} :
    IsSemismoothWrtAt G 𝓜 x ↔
      (∃ (K : ℝ≥0) (U : Set E), U ∈ 𝓝 x ∧ LipschitzOnWith K G U) ∧
        IsCompactUSCAt 𝓜 x ∧ (∃ D, HasRightDirDerivAt G D x) ∧
        ∀ ε > 0, ∀ᶠ h in 𝓝 (0 : E), ∀ M ∈ 𝓜 (x + h), ‖G (x + h) - G x - M h‖ ≤ ε * ‖h‖ :=
  Iff.rfl

/-- Strong semismoothness of `G : E → F` at `x` with respect to a multifunction `𝓜`:
local Lipschitz continuity, compact-USC `𝓜` at `x`, right directional differentiability at `x`,
and `O(‖h‖ ^ 2)` generalized Jacobian approximation. -/
def IsStronglySemismoothWrtAt (G : E → F) (𝓜 : E → Set (E →L[ℝ] F)) (x : E) : Prop :=
  (∃ (K : ℝ≥0) (U : Set E), U ∈ 𝓝 x ∧ LipschitzOnWith K G U) ∧
    IsCompactUSCAt 𝓜 x ∧
    (∃ D, HasRightDirDerivAt G D x) ∧
    ∃ C ≥ 0, ∀ᶠ h in 𝓝 (0 : E), ∀ M ∈ 𝓜 (x + h), ‖G (x + h) - G x - M h‖ ≤ C * ‖h‖ ^ 2

/-- Definitional unfolding of `IsStronglySemismoothWrtAt`. -/
theorem isStronglySemismoothWrtAt_def (G : E → F) (𝓜 : E → Set (E →L[ℝ] F)) (x : E) :
    IsStronglySemismoothWrtAt G 𝓜 x =
      ((∃ (K : ℝ≥0) (U : Set E), U ∈ 𝓝 x ∧ LipschitzOnWith K G U) ∧
        IsCompactUSCAt 𝓜 x ∧ (∃ D, HasRightDirDerivAt G D x) ∧
        ∃ C ≥ 0, ∀ᶠ h in 𝓝 (0 : E), ∀ M ∈ 𝓜 (x + h), ‖G (x + h) - G x - M h‖ ≤ C * ‖h‖ ^ 2) :=
  rfl

@[simp, grind =]
theorem isStronglySemismoothWrtAt_iff {G : E → F} {𝓜 : E → Set (E →L[ℝ] F)} {x : E} :
    IsStronglySemismoothWrtAt G 𝓜 x ↔
      (∃ (K : ℝ≥0) (U : Set E), U ∈ 𝓝 x ∧ LipschitzOnWith K G U) ∧
        IsCompactUSCAt 𝓜 x ∧ (∃ D, HasRightDirDerivAt G D x) ∧
        ∃ C ≥ 0, ∀ᶠ h in 𝓝 (0 : E), ∀ M ∈ 𝓜 (x + h), ‖G (x + h) - G x - M h‖ ≤ C * ‖h‖ ^ 2 :=
  Iff.rfl

/-- Strong semismoothness implies semismoothness with respect to the same multifunction. -/
theorem IsStronglySemismoothWrtAt.isSemismoothWrtAt {G : E → F} {𝓜 : E → Set (E →L[ℝ] F)} {x : E}
    (h : IsStronglySemismoothWrtAt G 𝓜 x) : IsSemismoothWrtAt G 𝓜 x := by
  obtain ⟨hlip, husc, hdir, C, hC, hquad⟩ := h
  refine ⟨hlip, husc, hdir, fun ε hε ↦ ?_⟩
  have hC1 : (0 : ℝ) < C + 1 := by linarith
  have hball : ∀ᶠ h in 𝓝 (0 : E), ‖h‖ < ε / (C + 1) :=
    Filter.mem_of_superset (Metric.ball_mem_nhds (0 : E) (div_pos hε hC1)) fun h hh ↦ by
      simpa [Metric.mem_ball, dist_zero_right] using hh
  filter_upwards [hquad, hball] with h hh hlt M hM
  calc ‖G (x + h) - G x - M h‖ ≤ C * ‖h‖ ^ 2 := hh M hM
    _ = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hlt.le hC).trans (by
          rw [mul_div_assoc']; exact (div_le_iff₀ hC1).2 (by nlinarith)))
        (norm_nonneg h)

/-- Every continuous affine map `y ↦ A y + b` is strongly semismooth wrt `{A}` (with `C = 0`). -/
theorem isStronglySemismoothWrtAt_affine (A : E →L[ℝ] F) (b : F) (x : E) :
    IsStronglySemismoothWrtAt (fun y ↦ A y + b) (fun _ ↦ {A}) x := by
  refine ⟨⟨‖A‖₊, univ, univ_mem, ?_⟩, ⟨isCompact_singleton, fun ε hε ↦ .of_forall fun _ ↦
      ⟨singleton_nonempty A, fun M hM ↦ ⟨A, mem_singleton A, by
        rw [mem_singleton_iff.1 hM, sub_self, norm_zero]; exact hε⟩⟩⟩,
    ⟨A, ((A.hasFDerivAt (x := x)).add_const b).hasRightDirDerivAt⟩,
    0, le_rfl, .of_forall fun h M hM ↦ ?_⟩
  · refine lipschitzOnWith_iff_dist_le_mul.2 fun y _ z _ ↦ ?_
    simpa [dist_eq_norm, map_sub] using A.le_opNorm (y - z)
  · simp [mem_singleton_iff.1 hM, map_add]

/-- Closure of `IsCompactUSCAt` under pointwise Minkowski addition. -/
theorem IsCompactUSCAt.add {𝓜₁ 𝓜₂ : E → Set (E →L[ℝ] F)} {x : E}
    (h₁ : IsCompactUSCAt 𝓜₁ x) (h₂ : IsCompactUSCAt 𝓜₂ x) :
    IsCompactUSCAt (fun y ↦ 𝓜₁ y + 𝓜₂ y) x := by
  refine ⟨h₁.isCompact.add h₂.isCompact, fun ε hε ↦ ?_⟩
  filter_upwards [h₁.2 (ε / 2) (half_pos hε), h₂.2 (ε / 2) (half_pos hε)] with y hy₁ hy₂
  refine ⟨hy₁.1.add hy₂.1, fun M hM ↦ ?_⟩
  obtain ⟨M₁, hM₁, M₂, hM₂, rfl⟩ := Set.mem_add.1 hM
  obtain ⟨N₁, hN₁, hd₁⟩ := hy₁.2 M₁ hM₁
  obtain ⟨N₂, hN₂, hd₂⟩ := hy₂.2 M₂ hM₂
  refine ⟨N₁ + N₂, Set.add_mem_add hN₁ hN₂, ?_⟩
  calc ‖(M₁ + M₂) - (N₁ + N₂)‖ = ‖(M₁ - N₁) + (M₂ - N₂)‖ := by abel_nf
    _ ≤ ‖M₁ - N₁‖ + ‖M₂ - N₂‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hd₁ hd₂
    _ = ε := add_halves ε

/-- Closure of `IsCompactUSCAt` under pointwise scalar multiplication. -/
theorem IsCompactUSCAt.smul {𝓜 : E → Set (E →L[ℝ] F)} {x : E} (c : ℝ)
    (h : IsCompactUSCAt 𝓜 x) : IsCompactUSCAt (fun y ↦ (c • ·) '' 𝓜 y) x := by
  refine ⟨h.isCompact.image (continuous_id.const_smul c), fun ε hε ↦ ?_⟩
  filter_upwards [h.2 (ε / (|c| + 1)) (div_pos hε (by positivity))] with y hy
  refine ⟨hy.1.image _, fun M hM ↦ ?_⟩
  obtain ⟨A, hA, rfl⟩ := hM
  obtain ⟨A₀, hA₀, hd⟩ := hy.2 A hA
  refine ⟨c • A₀, mem_image_of_mem _ hA₀, ?_⟩
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  calc |c| * ‖A - A₀‖ ≤ |c| * (ε / (|c| + 1)) := mul_le_mul_of_nonneg_left hd.le (abs_nonneg c)
    _ < ε := by
        rw [mul_div_assoc']; exact (div_lt_iff₀ (by positivity)).2 (by nlinarith [abs_nonneg c])

/-- Closure of `IsStronglySemismoothWrtAt` under addition. -/
theorem IsStronglySemismoothWrtAt.add {G₁ G₂ : E → F} {𝓜₁ 𝓜₂ : E → Set (E →L[ℝ] F)} {x : E}
    (h₁ : IsStronglySemismoothWrtAt G₁ 𝓜₁ x) (h₂ : IsStronglySemismoothWrtAt G₂ 𝓜₂ x) :
    IsStronglySemismoothWrtAt (fun y ↦ G₁ y + G₂ y) (fun y ↦ 𝓜₁ y + 𝓜₂ y) x := by
  obtain ⟨⟨K₁, U₁, hU₁, hl₁⟩, hu₁, ⟨D₁, hd₁⟩, C₁, hC₁, hq₁⟩ := h₁
  obtain ⟨⟨K₂, U₂, hU₂, hl₂⟩, hu₂, ⟨D₂, hd₂⟩, C₂, hC₂, hq₂⟩ := h₂
  refine ⟨⟨K₁ + K₂, U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂,
      (hl₁.mono inter_subset_left).add (hl₂.mono inter_subset_right)⟩, hu₁.add hu₂,
    ⟨fun v ↦ D₁ v + D₂ v, fun v ↦ ?_⟩, C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩
  · simpa [add_sub_add_comm, smul_add] using (hd₁ v).add (hd₂ v)
  · filter_upwards [hq₁, hq₂] with h hh₁ hh₂ M hM
    obtain ⟨M₁, hM₁, M₂, hM₂, rfl⟩ := Set.mem_add.1 hM
    calc ‖G₁ (x + h) + G₂ (x + h) - (G₁ x + G₂ x) - (M₁ + M₂) h‖
        = ‖(G₁ (x + h) - G₁ x - M₁ h) + (G₂ (x + h) - G₂ x - M₂ h)‖ := by
            simp only [add_apply]; abel_nf
      _ ≤ ‖G₁ (x + h) - G₁ x - M₁ h‖ + ‖G₂ (x + h) - G₂ x - M₂ h‖ := norm_add_le _ _
      _ ≤ C₁ * ‖h‖ ^ 2 + C₂ * ‖h‖ ^ 2 := add_le_add (hh₁ M₁ hM₁) (hh₂ M₂ hM₂)
      _ = (C₁ + C₂) * ‖h‖ ^ 2 := by ring

/-- Closure of `IsStronglySemismoothWrtAt` under scalar multiplication. -/
theorem IsStronglySemismoothWrtAt.smul {G : E → F} {𝓜 : E → Set (E →L[ℝ] F)} {x : E} (c : ℝ)
    (h : IsStronglySemismoothWrtAt G 𝓜 x) :
    IsStronglySemismoothWrtAt (fun y ↦ c • G y) (fun y ↦ (c • ·) '' 𝓜 y) x := by
  obtain ⟨⟨K, U, hU, hl⟩, hu, ⟨D, hd⟩, C, hC, hq⟩ := h
  refine ⟨⟨‖c‖₊ * K, U, hU, ?_⟩, hu.smul c, ⟨fun v ↦ c • D v, fun v ↦ ?_⟩,
    |c| * C, mul_nonneg (abs_nonneg c) hC, ?_⟩
  · refine lipschitzOnWith_iff_dist_le_mul.2 fun y hy z hz ↦ ?_
    rw [dist_eq_norm, ← smul_sub, norm_smul, NNReal.coe_mul, coe_nnNorm, mul_assoc, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left
      ((lipschitzOnWith_iff_dist_le_mul.1 hl) _ hy _ hz) (norm_nonneg c)
  · simpa [← smul_sub, smul_comm _ c] using (hd v).const_smul c
  · filter_upwards [hq] with h hh M hM
    obtain ⟨A, hA, rfl⟩ := hM
    calc ‖c • G (x + h) - c • G x - (c • A) h‖
        = ‖c • (G (x + h) - G x - A h)‖ := by simp only [smul_apply, smul_sub]
      _ = |c| * ‖G (x + h) - G x - A h‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |c| * (C * ‖h‖ ^ 2) := mul_le_mul_of_nonneg_left (hh A hA) (abs_nonneg c)
      _ = |c| * C * ‖h‖ ^ 2 := by ring

/-- Closure of `IsStronglySemismoothWrtAt` under subtraction `G₁ - G₂`. -/
theorem IsStronglySemismoothWrtAt.sub {G₁ G₂ : E → F} {𝓜₁ 𝓜₂ : E → Set (E →L[ℝ] F)} {x : E}
    (h₁ : IsStronglySemismoothWrtAt G₁ 𝓜₁ x) (h₂ : IsStronglySemismoothWrtAt G₂ 𝓜₂ x) :
    IsStronglySemismoothWrtAt (fun y ↦ G₁ y - G₂ y) (fun y ↦ 𝓜₁ y + ((-1 : ℝ) • ·) '' 𝓜₂ y) x := by
  simpa [sub_eq_add_neg] using h₁.add (h₂.smul (-1))

/-- Closure of `IsStronglySemismoothWrtAt` under `id - G` on an endomorphism `G : E → E`. -/
theorem IsStronglySemismoothWrtAt.id_sub {G : E → E} {𝓜 : E → Set (E →L[ℝ] E)} {x : E}
    (h : IsStronglySemismoothWrtAt G 𝓜 x) :
    IsStronglySemismoothWrtAt (fun y ↦ y - G y)
      (fun y ↦ (fun M ↦ ContinuousLinearMap.id ℝ E - M) '' 𝓜 y) x := by
  have h1 := (isStronglySemismoothWrtAt_affine (ContinuousLinearMap.id ℝ E) 0 x).sub h
  have hfun : (fun y : E ↦ (ContinuousLinearMap.id ℝ E) y + 0 - G y) = fun y ↦ y - G y := by
    ext y; simp
  have hset : (fun y : E ↦ {ContinuousLinearMap.id ℝ E} + ((-1 : ℝ) • ·) '' 𝓜 y) =
      fun y ↦ (fun M ↦ ContinuousLinearMap.id ℝ E - M) '' 𝓜 y := by
    ext y M
    constructor
    · rintro ⟨A, hA, B, ⟨N, hN, rfl⟩, rfl⟩
      exact ⟨N, hN, by rw [mem_singleton_iff.1 hA]; simp [sub_eq_add_neg]⟩
    · rintro ⟨N, hN, rfl⟩
      exact ⟨ContinuousLinearMap.id ℝ E, mem_singleton _, (-1 : ℝ) • N, ⟨N, hN, rfl⟩, by
        simp [sub_eq_add_neg]⟩
  rwa [hfun, hset] at h1

/-- Closure of `IsStronglySemismoothWrtAt` under continuous linear pre- and post-composition
`y ↦ B (G (A y + c))`. -/
theorem IsStronglySemismoothWrtAt.comp_affine {E' F' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {G : E → F} {𝓜 : E → Set (E →L[ℝ] F)} (B : F →L[ℝ] F') (A : E' →L[ℝ] E) (c : E) {x : E'}
    (h : IsStronglySemismoothWrtAt G 𝓜 (A x + c)) :
    IsStronglySemismoothWrtAt (fun y ↦ B (G (A y + c)))
      (fun y ↦ (fun M ↦ B.comp (M.comp A)) '' 𝓜 (A y + c)) x := by
  obtain ⟨⟨K, U, hU, hl⟩, hu, ⟨D, hd⟩, C, hC, hq⟩ := h
  have hAff : Continuous (fun y : E' ↦ A y + c) := A.continuous.add continuous_const
  refine ⟨⟨‖B‖₊ * K * ‖A‖₊, (fun y ↦ A y + c) ⁻¹' U, hAff.continuousAt.preimage_mem_nhds hU, ?_⟩,
    ⟨hu.isCompact.image ?_, fun ε hε ↦ ?_⟩, ⟨fun v ↦ B (D (A v)), fun v ↦ ?_⟩,
    ‖B‖ * C * ‖A‖ ^ 2, by positivity, ?_⟩
  · refine lipschitzOnWith_iff_dist_le_mul.2 fun y hy z hz ↦ ?_
    have h1 := B.le_opNorm (G (A y + c) - G (A z + c))
    have h2 := (lipschitzOnWith_iff_dist_le_mul.1 hl) _ hy _ hz
    have h3 : ‖A (y - z)‖ ≤ ‖A‖ * ‖y - z‖ := A.le_opNorm (y - z)
    simp only [dist_eq_norm, map_sub, NNReal.coe_mul, coe_nnNorm] at h1 h2 ⊢
    have h4 : A y + c - (A z + c) = A (y - z) := by rw [map_sub]; abel
    rw [h4] at h2
    calc ‖B (G (A y + c)) - B (G (A z + c))‖
        ≤ ‖B‖ * ‖G (A y + c) - G (A z + c)‖ := h1
      _ ≤ ‖B‖ * (K * ‖A (y - z)‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg B)
      _ ≤ ‖B‖ * (K * (‖A‖ * ‖y - z‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 K.coe_nonneg) (norm_nonneg B)
      _ = ‖B‖ * K * ‖A‖ * ‖y - z‖ := by ring
  · exact (ContinuousLinearMap.compL ℝ E' F F' B).continuous.comp
      ((ContinuousLinearMap.compL ℝ E' E F).flip A).continuous
  · let den : ℝ := ‖B‖ * ‖A‖ + 1
    filter_upwards [hAff.continuousAt.preimage_mem_nhds
      (hu.2 (ε / den) (div_pos hε (by positivity)))] with y hy
    refine ⟨hy.1.image _, fun M hM ↦ ?_⟩
    obtain ⟨N, hN, rfl⟩ := hM
    obtain ⟨N₀, hN₀, hdN⟩ := hy.2 N hN
    refine ⟨B.comp (N₀.comp A), mem_image_of_mem _ hN₀, ?_⟩
    have hcomp : B.comp (N.comp A) - B.comp (N₀.comp A) = B.comp ((N - N₀).comp A) := by
      ext v; simp
    rw [hcomp]
    have hle : ‖B.comp ((N - N₀).comp A)‖ ≤ ‖B‖ * ‖A‖ * ‖N - N₀‖ := by
      calc ‖B.comp ((N - N₀).comp A)‖
          ≤ ‖B‖ * ‖(N - N₀).comp A‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖B‖ * (‖N - N₀‖ * ‖A‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg B)
        _ = ‖B‖ * ‖A‖ * ‖N - N₀‖ := by ring
    calc ‖B.comp ((N - N₀).comp A)‖
        ≤ ‖B‖ * ‖A‖ * (ε / den) := hle.trans (mul_le_mul_of_nonneg_left hdN.le (by positivity))
      _ < ε := by
          rw [mul_div_assoc']
          exact (div_lt_iff₀ (by positivity)).2
            (by nlinarith [mul_nonneg (norm_nonneg B) (norm_nonneg A)])
  · have hstep := (B.continuous.tendsto (D (A v))).comp (hd (A v))
    refine hstep.congr fun t ↦ ?_
    simp [map_add, map_sub, map_smul, add_assoc, add_comm c]
  · have hA0 : Tendsto A (𝓝 (0 : E')) (𝓝 (0 : E)) := by
      simpa using A.continuous.tendsto (0 : E')
    filter_upwards [hA0.eventually hq] with h hh M hM
    obtain ⟨N, hN, rfl⟩ := hM
    have heq : A (x + h) + c = (A x + c) + A h := by rw [map_add]; abel
    rw [heq] at hN ⊢
    have hdiff : B (G (A x + c + A h)) - B (G (A x + c)) - B.comp (N.comp A) h =
        B (G (A x + c + A h) - G (A x + c) - N (A h)) := by
      simp [map_sub]
    rw [hdiff]
    calc ‖B (G (A x + c + A h) - G (A x + c) - N (A h))‖
        ≤ ‖B‖ * ‖G (A x + c + A h) - G (A x + c) - N (A h)‖ := B.le_opNorm _
      _ ≤ ‖B‖ * (C * ‖A h‖ ^ 2) := mul_le_mul_of_nonneg_left (hh N hN) (norm_nonneg B)
      _ ≤ ‖B‖ * (C * (‖A‖ * ‖h‖) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm h) 2) hC) (norm_nonneg B)
      _ = ‖B‖ * C * ‖A‖ ^ 2 * ‖h‖ ^ 2 := by ring

end SemismoothCore

section BlockDiagonal

variable {ι : Type*} [Fintype ι] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Block-diagonal continuous linear operator on `PiLp 2 (fun _ : ι ↦ E)` acting as `M i` on block
`i`. -/
noncomputable def piLpBlockDiagCLM (M : ι → E →L[ℝ] F) :
    PiLp 2 (fun _ : ι ↦ E) →L[ℝ] PiLp 2 (fun _ : ι ↦ F) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ M i (x i))
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }
    ((Finset.univ.sup fun i ↦ ‖M i‖₊ : ℝ≥0) : ℝ)
    (fun x ↦ by
      set B : ℝ := ((Finset.univ.sup fun i ↦ ‖M i‖₊ : ℝ≥0) : ℝ)
      have hB : 0 ≤ B := NNReal.coe_nonneg _
      refine le_of_sq_le_sq ?_ (mul_nonneg hB (norm_nonneg x))
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hMi : ‖M i‖ ≤ B := by
        exact_mod_cast Finset.le_sup (f := fun j ↦ ‖M j‖₊) (Finset.mem_univ i)
      have h1 : ‖M i (x i)‖ ≤ B * ‖x i‖ :=
        (M i).le_opNorm (x i) |>.trans (mul_le_mul_of_nonneg_right hMi (norm_nonneg _))
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2)

/-- Definitional unfolding of `piLpBlockDiagCLM`. -/
theorem piLpBlockDiagCLM_def (M : ι → E →L[ℝ] F) (x : PiLp 2 (fun _ : ι ↦ E)) :
    piLpBlockDiagCLM M x = WithLp.toLp 2 (fun i ↦ M i (x i)) := rfl

@[simp, grind =]
theorem piLpBlockDiagCLM_apply (M : ι → E →L[ℝ] F) (x : PiLp 2 (fun _ : ι ↦ E)) (i : ι) :
    piLpBlockDiagCLM M x i = M i (x i) := rfl

theorem norm_blockDiagCLM_le (M : ι → E →L[ℝ] F) {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ i, ‖M i‖ ≤ B) : ‖piLpBlockDiagCLM M‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun x ↦ ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg hB (norm_nonneg x))
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : ‖M i (x i)‖ ≤ B * ‖x i‖ :=
    (M i).le_opNorm (x i) |>.trans (mul_le_mul_of_nonneg_right (hM i) (norm_nonneg _))
  simpa [piLpBlockDiagCLM_apply, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2

theorem continuous_blockDiagCLM : Continuous (piLpBlockDiagCLM (ι := ι) (E := E) (F := F)) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun M₁ M₂ ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, dist_eq_norm]
  have hsub : piLpBlockDiagCLM M₁ - piLpBlockDiagCLM M₂ =
      piLpBlockDiagCLM (fun i ↦ M₁ i - M₂ i) := by
    ext x i; simp
  rw [hsub]
  exact norm_blockDiagCLM_le _ dist_nonneg fun i ↦ by
    simpa [dist_eq_norm] using dist_le_pi_dist M₁ M₂ i

/-- Block-diagonal product multifunction `x ↦ {piLpBlockDiagCLM M | ∀ i, M i ∈ 𝓜 i (x i)}`. -/
noncomputable def blockDiagSet (𝓜 : ι → E → Set (E →L[ℝ] F)) (x : PiLp 2 (fun _ : ι ↦ E)) :
    Set (PiLp 2 (fun _ : ι ↦ E) →L[ℝ] PiLp 2 (fun _ : ι ↦ F)) :=
  piLpBlockDiagCLM '' Set.pi Set.univ (fun i ↦ 𝓜 i (x i))

/-- Definitional unfolding of `blockDiagSet`. -/
theorem blockDiagSet_def (𝓜 : ι → E → Set (E →L[ℝ] F)) (x : PiLp 2 (fun _ : ι ↦ E)) :
    blockDiagSet 𝓜 x = piLpBlockDiagCLM '' Set.pi Set.univ (fun i ↦ 𝓜 i (x i)) := rfl

@[simp, grind =]
theorem mem_blockDiagSet_iff {𝓜 : ι → E → Set (E →L[ℝ] F)} {x : PiLp 2 (fun _ : ι ↦ E)}
    {T : PiLp 2 (fun _ : ι ↦ E) →L[ℝ] PiLp 2 (fun _ : ι ↦ F)} :
    T ∈ blockDiagSet 𝓜 x ↔
      ∃ M : ι → E →L[ℝ] F, (∀ i, M i ∈ 𝓜 i (x i)) ∧ piLpBlockDiagCLM M = T := by
  simp [blockDiagSet]

/-- Strong semismoothness is preserved by finite `PiLp 2` block-diagonal products. -/
theorem isStronglySemismoothWrtAt_blockDiag {G : ι → E → F} {𝓜 : ι → E → Set (E →L[ℝ] F)}
    {x : PiLp 2 (fun _ : ι ↦ E)} (h : ∀ i, IsStronglySemismoothWrtAt (G i) (𝓜 i) (x i)) :
    IsStronglySemismoothWrtAt (fun y : PiLp 2 (fun _ : ι ↦ E) ↦ WithLp.toLp 2 (fun i ↦ G i (y i)))
      (blockDiagSet 𝓜) x := by
  classical
  choose K U hU hl using fun i ↦ (h i).1
  choose D hd using fun i ↦ (h i).2.2.1
  choose C hC hq using fun i ↦ (h i).2.2.2
  let Kmax : ℝ≥0 := Finset.univ.sup K
  let Cmax : ℝ := ((Finset.univ.sup fun i ↦ Real.toNNReal (C i) : ℝ≥0) : ℝ)
  have hCmax_nn : 0 ≤ Cmax := NNReal.coe_nonneg _
  have hC_le (i : ι) : C i ≤ Cmax := by
    have h1 : Real.toNNReal (C i) ≤ Finset.univ.sup fun j ↦ Real.toNNReal (C j) :=
      Finset.le_sup (f := fun j ↦ Real.toNNReal (C j)) (Finset.mem_univ i)
    have h2 : ((Real.toNNReal (C i) : ℝ≥0) : ℝ) ≤ Cmax := by exact_mod_cast h1
    rwa [Real.coe_toNNReal (C i) (hC i)] at h2
  refine ⟨⟨Kmax, ⋂ i, (fun y : PiLp 2 (fun _ : ι ↦ E) ↦ y i) ⁻¹' U i,
      Filter.iInter_mem.2 fun i ↦
        (PiLp.continuous_apply 2 _ i).continuousAt.preimage_mem_nhds (hU i),
      ?_⟩, ⟨(isCompact_univ_pi fun i ↦ (h i).2.1.isCompact).image continuous_blockDiagCLM,
      fun ε hε ↦ ?_⟩,
    ⟨fun v ↦ WithLp.toLp 2 (fun i ↦ D i (v i)), fun v ↦ ?_⟩, Cmax, hCmax_nn, ?_⟩
  · refine lipschitzOnWith_iff_dist_le_mul.2 fun y hy z hz ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    refine le_of_sq_le_sq ?_ (mul_nonneg Kmax.coe_nonneg (norm_nonneg _))
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hyi : y i ∈ U i := (mem_iInter.1 hy) i
    have hzi : z i ∈ U i := (mem_iInter.1 hz) i
    have hlip := (lipschitzOnWith_iff_dist_le_mul.1 (hl i)) _ hyi _ hzi
    rw [dist_eq_norm, dist_eq_norm] at hlip
    have hKi : (K i : ℝ) ≤ (Kmax : ℝ) := by
      exact_mod_cast Finset.le_sup (f := K) (Finset.mem_univ i)
    have h1 : ‖G i (y i) - G i (z i)‖ ≤ (Kmax : ℝ) * ‖y i - z i‖ :=
      hlip.trans (mul_le_mul_of_nonneg_right hKi (norm_nonneg _))
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
  · have hev : ∀ᶠ y : PiLp 2 (fun _ : ι ↦ E) in 𝓝 x, ∀ i,
        (𝓜 i (y i)).Nonempty ∧ ∀ M ∈ 𝓜 i (y i), ∃ M₀ ∈ 𝓜 i (x i), ‖M - M₀‖ < ε :=
      Filter.eventually_all.2 fun i ↦
        (PiLp.continuous_apply 2 _ i).continuousAt.preimage_mem_nhds ((h i).2.1.2 ε hε)
    refine hev.mono fun y hy ↦ ⟨?_, fun T hT ↦ ?_⟩
    · choose M hM using fun i ↦ (hy i).1
      exact ⟨piLpBlockDiagCLM M, mem_blockDiagSet_iff.2 ⟨M, hM, rfl⟩⟩
    · obtain ⟨M, hM, rfl⟩ := mem_blockDiagSet_iff.1 hT
      choose M₀ hM₀ hlt using fun i ↦ (hy i).2 (M i) (hM i)
      refine ⟨piLpBlockDiagCLM M₀, mem_blockDiagSet_iff.2 ⟨M₀, hM₀, rfl⟩, ?_⟩
      by_cases hne : (Finset.univ : Finset ι).Nonempty
      · let δ : ℝ := Finset.univ.sup' hne fun i ↦ ‖M i - M₀ i‖
        have hδ_lt : δ < ε := (Finset.sup'_lt_iff hne).2 fun i _ ↦ hlt i
        have hδ_nn : 0 ≤ δ := (norm_nonneg _).trans (Finset.le_sup' (f := fun i ↦ ‖M i - M₀ i‖)
          (Finset.mem_univ hne.choose))
        have hsub : piLpBlockDiagCLM M - piLpBlockDiagCLM M₀ =
            piLpBlockDiagCLM (fun i ↦ M i - M₀ i) := by
          ext z i; simp
        rw [hsub]
        exact (norm_blockDiagCLM_le _ hδ_nn fun i ↦
          Finset.le_sup' (f := fun j ↦ ‖M j - M₀ j‖) (Finset.mem_univ i)).trans_lt hδ_lt
      · have hemp : IsEmpty ι := Finset.univ_eq_empty_iff.1 (Finset.not_nonempty_iff_eq_empty.1 hne)
        have heq : piLpBlockDiagCLM M - piLpBlockDiagCLM M₀ = 0 := by ext z i; exact hemp.elim i
        simpa [heq] using hε
  · have hpi : Tendsto (fun t : ℝ ↦ fun i ↦ t⁻¹ • (G i (x i + t • v i) - G i (x i)))
        (𝓝[>] (0 : ℝ)) (𝓝 fun i ↦ D i (v i)) := tendsto_pi_nhds.2 fun i ↦ hd i (v i)
    exact ((PiLp.continuous_toLp 2 (fun _ : ι ↦ F)).tendsto _).comp hpi
  · have hev : ∀ᶠ h : PiLp 2 (fun _ : ι ↦ E) in 𝓝 0, ∀ i,
        ∀ M ∈ 𝓜 i (x i + h i), ‖G i (x i + h i) - G i (x i) - M (h i)‖ ≤ C i * ‖h i‖ ^ 2 :=
      Filter.eventually_all.2 fun i ↦
        ((by simpa using (PiLp.continuous_apply 2 _ i).tendsto (0 : PiLp 2 (fun _ : ι ↦ E)) :
          Tendsto (fun y : PiLp 2 (fun _ : ι ↦ E) ↦ y i) (𝓝 0) (𝓝 0)).eventually (hq i))
    refine hev.mono fun h hh T hT ↦ ?_
    obtain ⟨M, hM, rfl⟩ := mem_blockDiagSet_iff.1 hT
    refine le_of_sq_le_sq ?_ (mul_nonneg hCmax_nn (sq_nonneg _))
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2]
    have hsum : ∑ i : ι, ‖G i (x i + h i) - G i (x i) - M i (h i)‖ ^ 2 ≤
        ∑ i : ι, Cmax ^ 2 * (‖h i‖ ^ 2) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 : ‖G i (x i + h i) - G i (x i) - M i (h i)‖ ≤ Cmax * ‖h i‖ ^ 2 :=
        (hh i (M i) (hM i)).trans (mul_le_mul_of_nonneg_right (hC_le i) (sq_nonneg _))
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hsq : ∑ i : ι, (‖h i‖ ^ 2) ^ 2 ≤ (∑ i : ι, ‖h i‖ ^ 2) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ sq_nonneg _
    calc ∑ i : ι, ‖(WithLp.toLp 2 fun j ↦ G j ((x + h) j)) i -
            (WithLp.toLp 2 fun j ↦ G j (x j)) i - (piLpBlockDiagCLM M h) i‖ ^ 2
        = ∑ i : ι, ‖G i (x i + h i) - G i (x i) - M i (h i)‖ ^ 2 := rfl
      _ ≤ ∑ i : ι, Cmax ^ 2 * (‖h i‖ ^ 2) ^ 2 := hsum
      _ = Cmax ^ 2 * ∑ i : ι, (‖h i‖ ^ 2) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ Cmax ^ 2 * (∑ i : ι, ‖h i‖ ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (sq_nonneg Cmax)

end BlockDiagonal

/-! ### Section 2: Piecewise-Affine Maps and Concrete Metric Projections -/

section PiecewiseAffine

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous map covered by finitely many closed pieces on each of which it agrees with a
continuous affine map `y ↦ A i y + b i` is globally `(Finset.univ.sup fun i ↦ ‖A i‖₊)`-Lipschitz. -/
theorem lipschitzWith_of_piecewiseAffine {ι : Type*} [Fintype ι] {G : E → F}
    (hcont : Continuous G) {P : ι → Set E} (hP_closed : ∀ i, IsClosed (P i))
    (hP_cov : ⋃ i, P i = Set.univ) (A : ι → E →L[ℝ] F) (b : ι → F)
    (hG_eq : ∀ i, ∀ y ∈ P i, G y = A i y + b i) :
    LipschitzWith (Finset.univ.sup fun i ↦ ‖A i‖₊) G := by
  classical
  let K : ℝ≥0 := Finset.univ.sup fun i ↦ ‖A i‖₊
  have hK_lip (i : ι) : LipschitzWith K (fun y ↦ A i y + b i) := by
    refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub]
    have hAi : ‖A i‖ ≤ K := by
      exact_mod_cast Finset.le_sup (f := fun j ↦ ‖A j‖₊) (Finset.mem_univ i)
    exact (A i).le_opNorm (y - z) |>.trans (mul_le_mul_of_nonneg_right hAi (norm_nonneg _))
  refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
  let f (t : ℝ) : E := (1 - t) • y + t • z
  have hf_cont : Continuous f :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | dist (G (f t)) (G y) ≤ K * t * dist z y}
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_le ((hcont.comp hf_cont).dist continuous_const) (by fun_prop))
  have hsup_mem : sSup S ∈ S :=
    hS_closed.csSup_mem ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [f]⟩ (bddAbove_Icc.mono fun _ ht ↦ ht.1)
  have h1 : sSup S = 1 := by
    by_contra hlt1
    have ht0_lt : sSup S < 1 := lt_of_le_of_ne hsup_mem.1.2 hlt1
    set t₀ : ℝ := sSup S
    have hbad_nhds : ∃ δ > 0, ∀ t ∈ Ioo t₀ (min 1 (t₀ + δ)), ∃ i, f t ∈ P i ∧ f t₀ ∈ P i := by
      have hint : (⋂ i ∈ {i | f t₀ ∉ P i}, f ⁻¹' (P i)ᶜ) ∈ 𝓝 t₀ :=
        (Filter.biInter_mem (Set.toFinite {i | f t₀ ∉ P i})).2 fun i hi ↦
          ((hP_closed i).isOpen_compl.preimage hf_cont).mem_nhds hi
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hint
      refine ⟨δ, hδ, fun t ht ↦ ?_⟩
      have hmem : t ∈ Metric.ball t₀ δ := Metric.mem_ball.2
        (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 ht.1)]
            linarith [ht.2, min_le_right 1 (t₀ + δ)])
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hP_cov ▸ mem_univ (f t))
      refine ⟨i, hi, by_contra fun h0 ↦ ?_⟩
      exact (by simpa using (mem_iInter₂.1 (hball hmem)) i h0 : f t ∉ P i) hi
    obtain ⟨δ, hδ, hpiece⟩ := hbad_nhds
    let t₁ : ℝ := (t₀ + min 1 (t₀ + δ)) / 2
    have ht₁_mem : t₁ ∈ Ioo t₀ (min 1 (t₀ + δ)) := by
      have hlt : t₀ < min 1 (t₀ + δ) := lt_min ht0_lt (by linarith)
      exact ⟨by dsimp [t₁]; linarith, by dsimp [t₁]; linarith⟩
    obtain ⟨i, hti, ht0i⟩ := hpiece t₁ ht₁_mem
    have hstep : dist (G (f t₁)) (G (f t₀)) ≤ K * (t₁ - t₀) * dist z y := by
      rw [hG_eq i _ hti, hG_eq i _ ht0i]
      calc dist (A i (f t₁) + b i) (A i (f t₀) + b i)
          ≤ K * dist (f t₁) (f t₀) := (lipschitzWith_iff_dist_le_mul.1 (hK_lip i)) _ _
        _ = K * ((t₁ - t₀) * dist z y) := by
            congr 1; rw [dist_eq_norm, dist_eq_norm]
            have hdiff : f t₁ - f t₀ = (t₁ - t₀) • (z - y) := by simp only [f]; module
            rw [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht₁_mem.1.le)]
        _ = K * (t₁ - t₀) * dist z y := by ring
    have ht₁_in : t₁ ∈ S :=
      ⟨⟨hsup_mem.1.1.trans ht₁_mem.1.le, ht₁_mem.2.le.trans (min_le_left _ _)⟩, by
        calc dist (G (f t₁)) (G y)
            ≤ dist (G (f t₁)) (G (f t₀)) + dist (G (f t₀)) (G y) := dist_triangle _ _ _
          _ ≤ K * (t₁ - t₀) * dist z y + K * t₀ * dist z y := add_le_add hstep hsup_mem.2
          _ = K * t₁ * dist z y := by ring⟩
    exact ht₁_mem.1.not_ge (le_csSup (bddAbove_Icc.mono fun _ ht ↦ ht.1) ht₁_in)
  have hmem1 := (h1 ▸ hsup_mem).2
  simpa [f, dist_comm, K] using hmem1

/-- Finite closed-cover piecewise-affine strong semismoothness (`C = 0`): if `G : E → F` is
continuous and covered by finitely many closed pieces `P i` on each of which `G y = A i y + b i`,
and `G` is right directionally differentiable at `x`, then `G` is strongly semismooth at `x` wrt
any compact-USC multifunction `𝓜` whose values near `x` lie in `convexHull ℝ {A i | y ∈ P i}`. -/
theorem isStronglySemismoothWrtAt_of_piecewiseAffine
    {ι : Type*} [Finite ι] {G : E → F} (hcont : Continuous G) {P : ι → Set E}
    (hP_closed : ∀ i, IsClosed (P i)) (hP_cov : ⋃ i, P i = Set.univ)
    (A : ι → E →L[ℝ] F) (b : ι → F) (hG_eq : ∀ i, ∀ y ∈ P i, G y = A i y + b i)
    {x : E} (hdir : ∃ D, HasRightDirDerivAt G D x) {𝓜 : E → Set (E →L[ℝ] F)}
    (h𝓜_usc : IsCompactUSCAt 𝓜 x)
    (h𝓜_sub : ∀ᶠ y in 𝓝 x, 𝓜 y ⊆ convexHull ℝ {T | ∃ i, y ∈ P i ∧ A i = T}) :
    IsStronglySemismoothWrtAt G 𝓜 x := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  refine ⟨⟨_, univ, univ_mem,
      (lipschitzWith_of_piecewiseAffine hcont hP_closed hP_cov A b hG_eq).lipschitzOnWith⟩,
    h𝓜_usc, hdir, 0, le_rfl, ?_⟩
  have hint : (⋂ i ∈ {i | x ∉ P i}, (P i)ᶜ) ∈ 𝓝 x :=
    (Filter.biInter_mem (Set.toFinite {i | x ∉ P i})).2 fun i hi ↦
      (hP_closed i).isOpen_compl.mem_nhds hi
  have hshift : Tendsto (fun h : E ↦ x + h) (𝓝 (0 : E)) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (tendsto_id : Tendsto id (𝓝 (0 : E)) (𝓝 (0 : E)))
  filter_upwards [hshift.eventually hint, hshift.eventually h𝓜_sub] with h hxnot h𝓜_h M hM
  have hAff_eq : ∀ T ∈ {T | ∃ i, x + h ∈ P i ∧ A i = T}, G (x + h) - G x - T h = 0 := by
    rintro T ⟨i, hxh, rfl⟩
    have hxi : x ∈ P i := by_contra fun hx0 ↦
      (by simpa using (mem_iInter₂.1 hxnot) i hx0 : x + h ∉ P i) hxh
    rw [hG_eq i _ hxh, hG_eq i _ hxi, map_add]; abel
  have hzero : G (x + h) - G x - M h = 0 := by
    refine convexHull_min (t := {T : E →L[ℝ] F | G (x + h) - G x - T h = 0})
      (fun T hT ↦ hAff_eq T hT) ?_ (h𝓜_h hM)
    intro T₁ hT₁ T₂ hT₂ a b _ _ hab
    change G (x + h) - G x - (a • T₁ + b • T₂) h = 0
    simp only [add_apply, smul_apply]
    calc G (x + h) - G x - (a • T₁ h + b • T₂ h)
        = (a + b) • (G (x + h) - G x) - (a • T₁ h + b • T₂ h) := by rw [hab, one_smul]
      _ = a • (G (x + h) - G x - T₁ h) + b • (G (x + h) - G x - T₂ h) := by
            rw [add_smul, smul_sub, smul_sub]; module
      _ = 0 := by rw [hT₁, hT₂, smul_zero, smul_zero, add_zero]
  simp [hzero]

/-- For a continuous piecewise-affine map covered by finitely many closed pieces `P i`,
`clarkeJacobian G y ⊆ convexHull ℝ {A i | y ∈ P i}` everywhere. -/
theorem clarkeJacobian_subset_piecewiseAffine [FiniteDimensional ℝ E]
    {ι : Type*} [Finite ι] {G : E → F} {P : ι → Set E}
    (hP_closed : ∀ i, IsClosed (P i)) (hP_cov : ⋃ i, P i = Set.univ)
    (A : ι → E →L[ℝ] F) (b : ι → F) (hG_eq : ∀ i, ∀ y ∈ P i, G y = A i y + b i) (y : E) :
    VariationalAnalysis.clarkeJacobian G y ⊆ convexHull ℝ {T | ∃ i, y ∈ P i ∧ A i = T} := by
  classical
  have hdiff_mem : ∀ z, DifferentiableAt ℝ G z → ∃ i, z ∈ P i ∧ fderiv ℝ G z = A i := by
    intro z hz
    by_contra hno; push Not at hno
    let L := fderiv ℝ G z
    let K_sub (i : ι) : Set E := {v | A i v = L v}
    have hK_closed (i : ι) : IsClosed (K_sub i) := isClosed_eq (A i).continuous L.continuous
    have hK_nwd (i : ι) (hzi : z ∈ P i) : IsNowhereDense (K_sub i) := by
      change interior (closure (K_sub i)) = ∅
      rw [(hK_closed i).closure_eq, eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hv)
      have hAe : A i = L := by
        ext w; rcases eq_or_ne w 0 with rfl | hw
        · simp
        · have hw0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
          have hmem : v + (r / (2 * ‖w‖)) • w ∈ Metric.ball v r := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
              (div_nonneg hr.le (by positivity))]
            calc r / (2 * ‖w‖) * ‖w‖ = r / 2 := by field_simp [hw0]
              _ < r := half_lt_self hr
          have h1 := interior_subset (hball hmem); have h0 := interior_subset hv
          simp only [K_sub, Set.mem_ofPred_eq, map_add, map_smul] at h1 h0
          rw [h0] at h1
          exact smul_right_injective F (div_pos hr (by positivity)).ne' (add_left_cancel h1)
      exact hno i hzi hAe.symm
    have hmeagre : (⋃ i ∈ {i | z ∈ P i}, K_sub i) ≠ Set.univ := by
      have hbaire : interior (⋃ i ∈ {i | z ∈ P i}, K_sub i) = ∅ :=
        interior_biUnion_of_isClosed (fun i _ ↦ hK_closed i)
          (Set.toFinite {i | z ∈ P i}).countable (fun i hi ↦ hK_nwd i hi)
      intro hu; have : (interior (Set.univ : Set E)).Nonempty := ⟨0, by simp⟩
      rw [← hu, hbaire] at this; exact not_nonempty_empty this
    obtain ⟨v, hv⟩ := (ne_univ_iff_exists_notMem _).1 hmeagre
    simp only [mem_iUnion, Set.mem_ofPred_eq, exists_prop, not_exists, not_and, K_sub] at hv
    have hint : (⋂ i ∈ {i | z ∉ P i}, (P i)ᶜ) ∈ 𝓝 z :=
      (Filter.biInter_mem (Set.toFinite {i | z ∉ P i})).2 fun i hi ↦
        (hP_closed i).isOpen_compl.mem_nhds hi
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hint
    have hv0 : v ≠ 0 := by
      intro hv0; obtain ⟨i, hi⟩ := mem_iUnion.1 (hP_cov ▸ mem_univ z); exact hv i hi (by simp [hv0])
    let t (n : ℕ) : ℝ := (δ / (2 * ‖v‖)) / (n + 1)
    have ht_pos (n : ℕ) : 0 < t n := div_pos (div_pos hδ (by positivity)) (by positivity)
    have hmem (n : ℕ) : z + t n • v ∈ Metric.ball z δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (ht_pos n).le]
      have hle : t n * ‖v‖ ≤ δ / 2 := by
        have hmul : (δ / (2 * ‖v‖)) * ‖v‖ = δ / 2 := by field_simp [norm_ne_zero_iff.2 hv0]
        calc t n * ‖v‖ = (δ / (2 * ‖v‖)) * ‖v‖ / (n + 1) := by simp only [t]; ring
          _ = (δ / 2) / (n + 1) := by rw [hmul]
          _ ≤ δ / 2 := div_le_self (half_pos hδ).le (by linarith)
      linarith
    choose idx hidx using fun n : ℕ ↦ mem_iUnion.1 (hP_cov ▸ mem_univ (z + t n • v))
    obtain ⟨i, hi_inf⟩ := Finite.exists_infinite_fiber idx
    obtain ⟨φ, hφ, hφ_eq⟩ := Nat.exists_strictMono_subsequence (P := fun n ↦ idx n = i) fun N ↦ by
      obtain ⟨n, hn1, hn2⟩ := (Set.infinite_coe_iff.1 hi_inf).exists_gt N
      exact ⟨n, hn2, hn1⟩
    have hzi : z ∈ P i := by_contra fun hz0 ↦
      (by simpa using (mem_iInter₂.1 (hball (hmem (φ 0)))) i hz0 : z + t (φ 0) • v ∉ P i)
        (hφ_eq 0 ▸ hidx (φ 0))
    have ht_gt : Tendsto (fun k ↦ t (φ k)) atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun k ↦ ht_pos (φ k)⟩
      have h0 : Tendsto (fun n : ℕ ↦ (δ / (2 * ‖v‖)) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        have ht1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
          simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        simpa using (tendsto_const_nhds (x := δ / (2 * ‖v‖))).mul ht1
      exact (h0.comp hφ.tendsto_atTop).congr fun k ↦ by simp [t, div_eq_mul_inv]
    have hL : Tendsto (fun k ↦ (t (φ k))⁻¹ • (G (z + t (φ k) • v) - G z)) atTop (𝓝 (L v)) :=
      (hz.hasFDerivAt.hasRightDirDerivAt v).comp ht_gt
    have hconst : (fun k ↦ (t (φ k))⁻¹ • (G (z + t (φ k) • v) - G z)) = fun _ ↦ A i v := by
      ext k; rw [hG_eq i _ (hφ_eq k ▸ hidx (φ k)), hG_eq i _ hzi]
      have hsub : A i (z + t (φ k) • v) + b i - (A i z + b i) = t (φ k) • A i v := by
        rw [map_add, map_smul]; abel
      rw [hsub, smul_smul, inv_mul_cancel₀ (ht_pos (φ k)).ne', one_smul]
    rw [hconst] at hL
    exact hv i hzi (tendsto_nhds_unique hL tendsto_const_nhds).symm
  refine convexHull_mono ?_
  rintro M ⟨u, huy, hud, huf⟩
  have hint : (⋂ i ∈ {i | y ∉ P i}, (P i)ᶜ) ∈ 𝓝 y :=
    (Filter.biInter_mem (Set.toFinite {i | y ∉ P i})).2 fun i hi ↦
      (hP_closed i).isOpen_compl.mem_nhds hi
  obtain ⟨N, hN⟩ := eventually_atTop.1 (huy.eventually hint)
  choose idx hidx_mem hidx_eq using fun k : ℕ ↦ hdiff_mem (u (k + N)) (hud (k + N))
  obtain ⟨i, hi_inf⟩ := Finite.exists_infinite_fiber idx
  obtain ⟨φ, hφ, hφ_eq⟩ := Nat.exists_strictMono_subsequence (P := fun k ↦ idx k = i) fun K ↦ by
    obtain ⟨k, hk1, hk2⟩ := (Set.infinite_coe_iff.1 hi_inf).exists_gt K
    exact ⟨k, hk2, hk1⟩
  have hyi : y ∈ P i := by_contra fun hy0 ↦
    (by simpa using (mem_iInter₂.1 (hN (φ 0 + N) (Nat.le_add_left N (φ 0)))) i hy0 :
      u (φ 0 + N) ∉ P i) (hφ_eq 0 ▸ hidx_mem (φ 0))
  have hMeq : M = A i :=
    tendsto_nhds_unique (huf.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop))
      (tendsto_const_nhds.congr fun k ↦ ((hidx_eq (φ k)).trans (congrArg A (hφ_eq k))).symm)
  exact ⟨i, hyi, hMeq.symm⟩

/-- Every continuous piecewise-affine map on finitely many closed convex pieces `P i` is right
directionally differentiable everywhere. -/
theorem hasRightDirDerivAt_of_piecewiseAffine_convex {ι : Type*} [Finite ι] {G : E → F}
    {P : ι → Set E} (hP_closed : ∀ i, IsClosed (P i)) (hP_convex : ∀ i, Convex ℝ (P i))
    (hP_cov : ⋃ i, P i = Set.univ) (A : ι → E →L[ℝ] F) (b : ι → F)
    (hG_eq : ∀ i, ∀ y ∈ P i, G y = A i y + b i) (x : E) :
    ∃ D, HasRightDirDerivAt G D x := by
  classical
  have hray (v : E) : ∃ i, x ∈ P i ∧ ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, x + t • v ∈ P i := by
    have hint : (⋂ i ∈ {i | x ∉ P i}, (P i)ᶜ) ∈ 𝓝 x :=
      (Filter.biInter_mem (Set.toFinite {i | x ∉ P i})).2 fun i hi ↦
        (hP_closed i).isOpen_compl.mem_nhds hi
    have hshift : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 (0 : ℝ)) (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).add
        ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).smul_const v)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hshift.eventually hint)
    let t (n : ℕ) : ℝ := (δ / 2) / (n + 1)
    have ht_pos (n : ℕ) : 0 < t n := div_pos (half_pos hδ) (by positivity)
    choose idx hidx using fun n : ℕ ↦ mem_iUnion.1 (hP_cov ▸ mem_univ (x + t n • v))
    obtain ⟨i, hi_inf⟩ := Finite.exists_infinite_fiber idx
    obtain ⟨φ, hφ, hφ_eq⟩ := Nat.exists_strictMono_subsequence (P := fun n ↦ idx n = i) fun N ↦ by
      obtain ⟨n, hn1, hn2⟩ := (Set.infinite_coe_iff.1 hi_inf).exists_gt N
      exact ⟨n, hn2, hn1⟩
    have hxi : x ∈ P i := by_contra fun hx0 ↦ by
      have hmem : t (φ 0) ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (ht_pos (φ 0)).le]
        have : t (φ 0) ≤ δ / 2 := div_le_self (half_pos hδ).le (by linarith)
        linarith
      exact (by simpa using (mem_iInter₂.1 (hball hmem)) i hx0 : x + t (φ 0) • v ∉ P i)
        (hφ_eq 0 ▸ hidx (φ 0))
    refine ⟨i, hxi, t (φ 0), ht_pos (φ 0), fun s hs ↦ ?_⟩
    have hmem : (1 - s / t (φ 0)) • x + (s / t (φ 0)) • (x + t (φ 0) • v) ∈ P i :=
      (hP_convex i).segment_subset hxi (hφ_eq 0 ▸ hidx (φ 0))
        ⟨1 - s / t (φ 0), s / t (φ 0), sub_nonneg.2 ((div_le_one (ht_pos (φ 0))).2 hs.2.le),
          div_nonneg hs.1.le (ht_pos (φ 0)).le, sub_add_cancel _ _, rfl⟩
    have heq : (1 - s / t (φ 0)) • x + (s / t (φ 0)) • (x + t (φ 0) • v) = x + s • v := by
      rw [smul_add, smul_smul, div_mul_cancel₀ s (ht_pos (φ 0)).ne', ← add_assoc, ← add_smul,
        sub_add_cancel, one_smul]
    rwa [heq] at hmem
  choose idx hidx_x δ hδ hidx_ray using hray
  refine ⟨fun v ↦ A (idx v) v, fun v ↦ ?_⟩
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [Ioo_mem_nhdsGT (hδ v)] with t ht
  rw [hG_eq (idx v) _ (hidx_ray v t ht), hG_eq (idx v) _ (hidx_x v)]
  have hsub : A (idx v) (x + t • v) + b (idx v) - (A (idx v) x + b (idx v)) = t • A (idx v) v := by
    rw [map_add, map_smul]; abel
  rw [hsub, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul]

/-- A continuous piecewise-affine map on finitely many closed convex pieces is strongly semismooth
everywhere wrt `VariationalAnalysis.clarkeJacobian G`. -/
theorem isStronglySemismoothWrtAt_clarkeJacobian_of_piecewiseAffine_convex
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {ι : Type*} [Finite ι] {G : E → F}
    (hcont : Continuous G) {P : ι → Set E} (hP_closed : ∀ i, IsClosed (P i))
    (hP_convex : ∀ i, Convex ℝ (P i)) (hP_cov : ⋃ i, P i = Set.univ)
    (A : ι → E →L[ℝ] F) (b : ι → F) (hG_eq : ∀ i, ∀ y ∈ P i, G y = A i y + b i) (x : E) :
    IsStronglySemismoothWrtAt G (VariationalAnalysis.clarkeJacobian G) x := by
  have : Fintype ι := Fintype.ofFinite ι
  exact isStronglySemismoothWrtAt_of_piecewiseAffine hcont hP_closed hP_cov A b hG_eq
    (hasRightDirDerivAt_of_piecewiseAffine_convex hP_closed hP_convex hP_cov A b hG_eq x)
    (isCompactUSCAt_clarkeJacobian univ_mem
      (lipschitzWith_of_piecewiseAffine hcont hP_closed hP_cov A b hG_eq).lipschitzOnWith)
    (.of_forall fun y ↦ clarkeJacobian_subset_piecewiseAffine hP_closed hP_cov A b hG_eq y)


/-- For a finite closed cover `P : ι → Set E` of `univ`, the active-piece Jacobian multifunction
`y ↦ {A i | y ∈ P i}` is compact and upper semicontinuous at every `x : E`. -/
theorem isCompactUSCAt_piecewiseAffine {ι : Type*} [Finite ι] {P : ι → Set E}
    (hP_closed : ∀ i, IsClosed (P i)) (hP_cov : ⋃ i, P i = Set.univ)
    (A : ι → E →L[ℝ] F) (x : E) :
    IsCompactUSCAt (fun y ↦ {T | ∃ i, y ∈ P i ∧ A i = T}) x := by
  have hfin : ({T | ∃ i, x ∈ P i ∧ A i = T} : Set (E →L[ℝ] F)).Finite :=
    (Set.toFinite {i | x ∈ P i}).image A
  refine ⟨hfin.isCompact, fun ε hε ↦ ?_⟩
  have hint : (⋂ i ∈ {i | x ∉ P i}, (P i)ᶜ) ∈ 𝓝 x :=
    (Filter.biInter_mem (Set.toFinite {i | x ∉ P i})).2 fun i hi ↦
      (hP_closed i).isOpen_compl.mem_nhds hi
  refine Filter.mem_of_superset hint fun y hy ↦ ⟨?_, fun M hM ↦ ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hP_cov ▸ mem_univ y)
    exact ⟨A i, i, hi, rfl⟩
  · obtain ⟨i, hyi, rfl⟩ := hM
    have hxi : x ∈ P i := by_contra fun hx0 ↦
      (by simpa using (mem_iInter₂.1 hy) i hx0 : y ∉ P i) hyi
    exact ⟨A i, ⟨i, hxi, rfl⟩, by simpa using hε⟩

/-- A continuous piecewise-affine map on finitely many closed convex pieces is strongly semismooth
everywhere wrt its finite active-piece Jacobian multifunction `y ↦ {A i | y ∈ P i}`. -/
theorem isStronglySemismoothWrtAt_piecewiseAffine_convex {ι : Type*} [Finite ι] {G : E → F}
    (hcont : Continuous G) {P : ι → Set E} (hP_closed : ∀ i, IsClosed (P i))
    (hP_convex : ∀ i, Convex ℝ (P i)) (hP_cov : ⋃ i, P i = Set.univ)
    (A : ι → E →L[ℝ] F) (b : ι → F) (hG_eq : ∀ i, ∀ y ∈ P i, G y = A i y + b i) (x : E) :
    IsStronglySemismoothWrtAt G (fun y ↦ {T | ∃ i, y ∈ P i ∧ A i = T}) x :=
  isStronglySemismoothWrtAt_of_piecewiseAffine hcont hP_closed hP_cov A b hG_eq
    (hasRightDirDerivAt_of_piecewiseAffine_convex hP_closed hP_convex hP_cov A b hG_eq x)
    (isCompactUSCAt_piecewiseAffine hP_closed hP_cov A x)
    (.of_forall fun _ ↦ subset_convexHull _ _)

end PiecewiseAffine

end Optimization
